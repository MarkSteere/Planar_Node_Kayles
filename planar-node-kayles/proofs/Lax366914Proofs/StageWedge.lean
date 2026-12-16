import Lax366914Proofs.Wedge
import Lax366914Proofs.SplitStep
import Mathlib.Tactic.Choose

/-!
Stage 2. The input is an arbitrary drawing of a skeleton. Each base has
two selected rays and a third ray to the far endpoint of its home arc.
A new hub can add a fourth ray to a different base only from this far
endpoint. Requiring the new hub to land in the corresponding open sets
allows every base to retain its original choice of sector.
-/

namespace Lax366914Proofs.Geo

open SimpleGraph Lax68.StraightLineDrawings Lax68.Planar
open Lax366914Proofs.DrawingProbe

set_option autoImplicit false

variable {I V : Type*}

/-- Insert a hub at each designated base, joining it to the base and
the two selected neighbors. All other edges are kept. -/
def batch (G : SimpleGraph V) (x P Q y : I → V) : SimpleGraph V where
  Adj a b := a ≠ b ∧ (G.Adj a b ∨ ∃ i,
    (a = y i ∧ (b = x i ∨ b = P i ∨ b = Q i)) ∨
    (b = y i ∧ (a = x i ∨ a = P i ∨ a = Q i)))
  symm := by
    constructor
    rintro a b ⟨hab,h|⟨i,h⟩⟩
    · exact ⟨hab.symm,.inl h.symm⟩
    · exact ⟨hab.symm,.inr ⟨i,h.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The already inserted hubs are indexed by the finite set s. -/
private def partialBatch (G : SimpleGraph V) (x P Q y : I → V) (s : Finset I) :
    SimpleGraph V where
  Adj a b := a ≠ b ∧ (G.Adj a b ∨ ∃ i ∈ s,
    (a = y i ∧ (b = x i ∨ b = P i ∨ b = Q i)) ∨
    (b = y i ∧ (a = x i ∨ a = P i ∨ a = Q i)))
  symm := by
    constructor
    rintro a b ⟨hab,h|⟨i,hi,h⟩⟩
    · exact ⟨hab.symm,.inl h.symm⟩
    · exact ⟨hab.symm,.inr ⟨i,hi,h.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem partialBatch_empty (G : SimpleGraph V) (x P Q y : I → V) :
    partialBatch G x P Q y ∅ = G := by
  ext a b
  simp only [partialBatch,Finset.notMem_empty, false_and, exists_false, or_false]
  exact ⟨And.right,fun h => ⟨h.ne,h⟩⟩

private theorem partialBatch_univ [Fintype I] (G : SimpleGraph V) (x P Q y : I → V) :
    partialBatch G x P Q y Finset.univ = batch G x P Q y := by
  ext a b
  simp only [partialBatch,batch, Finset.mem_univ, true_and]

private theorem partialBatch_old [DecidableEq I] {G : SimpleGraph V} {x P Q y : I → V}
    {s : Finset I} {i : I} {a b : V}
    (h : (partialBatch G x P Q y (insert i s)).Adj a b)
    (ha : a ≠ y i) (hb : b ≠ y i) : (partialBatch G x P Q y s).Adj a b := by
  refine ⟨h.ne,?_⟩
  rcases h.2 with hG | ⟨j,hj,hj'⟩
  · exact .inl hG
  rcases Finset.mem_insert.mp hj with rfl|hj
  · exact False.elim (hj'.elim (fun t => ha t.1) (fun t => hb t.1))
  exact .inr ⟨j,hj,hj'⟩

private theorem partialBatch_new {G : SimpleGraph V} {x P Q y : I → V}
    (hy : Function.Injective y) (hP : ∀ i, G.Adj (x i) (P i)) (hQ : ∀ i, G.Adj (x i) (Q i))
    (hfresh : ∀ i a, ¬ G.Adj (y i) a)
    {s : Finset I} {i : I} {a : V}
    (h : (partialBatch G x P Q y s).Adj (y i) a) (ha : a ≠ x i) :
    a = P i ∨ a = Q i := by
  rcases h.2 with hG | ⟨j,_,⟨hij,hj⟩ | ⟨_,hj⟩⟩
  · exact (hfresh i _ hG).elim
  · obtain rfl := hy hij
    exact hj.resolve_left ha
  · rcases hj with he | he | he
    · exact (hfresh i _ (he.symm ▸ hP j)).elim
    · exact (hfresh i _ (he.symm ▸ (hP j).symm)).elim
    · exact (hfresh i _ (he.symm ▸ (hQ j).symm)).elim

/-- Simultaneous wedge expansion. A prior hub can be one additional
neighbor at a base. A guard suffices for this neighbor in any order. -/
theorem batch_planar [Finite I] [Finite V] (G : SimpleGraph V) (x P Q Z y : I → V)
    (hG : IsPlanar G) (hx : Function.Injective x) (hy : Function.Injective y)
    (hP : ∀ i, G.Adj (x i) (P i)) (hQ : ∀ i, G.Adj (x i) (Q i))
    (hZ : ∀ i, G.Adj (x i) (Z i)) (hpq : ∀ i, P i ≠ Q i)
    (hzp : ∀ i, Z i ≠ P i) (hzq : ∀ i, Z i ≠ Q i)
    (hthree : ∀ i a, G.Adj (x i) a → a = P i ∨ a = Q i ∨ a = Z i)
    (hfresh : ∀ i a, ¬ G.Adj (y i) a)
    (hfar : ∀ i j, i ≠ j → (x i = P j ∨ x i = Q j) → x j = Z i) :
    IsPlanar (batch G x P Q y) := by
  classical
  obtain ⟨D⟩ := hG
  choose U w hU hz hready using
    fun i => wedge_guard D (hP i) (hQ i) (hZ i) (hpq i) (hzp i) (hzq i)
  have fixed : ∀ a b, G.Adj a b → ∀ i, a ≠ y i := by
    intro a b hab i he
    exact hfresh i _ (he ▸ hab)
  have xfree (i : I) := fixed _ _ (hP i)
  have pfree (i : I) := fixed _ _ (hP i).symm
  have qfree (i : I) := fixed _ _ (hQ i).symm
  have zfree (i : I) := fixed _ _ (hZ i).symm
  -- At each step retain the skeleton positions. Every earlier hub
  -- affecting a different base lies in the region chosen for that base.
  have build (s : Finset I) :
      ∃ E : StraightLineDrawing (partialBatch G x P Q y s),
        (∀ a, (∀ j, a ≠ y j) → E.point a = D.point a) ∧
        (∀ j ∈ s, ∀ i, i ≠ j → (x i = P j ∨ x i = Q j) → E.point (y j) ∈ U i) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [partialBatch_empty]
      exact ⟨D,fun _ _ => rfl,fun _ h => (Finset.notMem_empty _ h).elim⟩
    | @insert i s hi ih =>
      obtain ⟨E,he,hu⟩ := ih
      let H := partialBatch G x P Q y (insert i s)
      let p := fun a => if a = y i then E.point (x i) else E.point a
      have pfix (a : V) (ha : ∀ j, a ≠ y j) : p a = D.point a := by
        simp only [p,if_neg (ha i),he a ha]
      have pxy : p (y i) = p (x i) := by
        simp only [p,if_pos rfl,if_neg (xfree i i)]
      have hnew : ∀ a, H.Adj (y i) a → a ≠ x i → a = P i ∨ a = Q i :=
        fun _ ha => partialBatch_new hy hP hQ hfresh ha
      have hbase : ∀ a, H.Adj (x i) a → a ≠ y i → a = P i ∨ a = Q i ∨ p a ∈ U i := by
        intro a ha hay
        rcases ha.2 with hg | ⟨j,hj,⟨hbad,_⟩ | ⟨rfl,hj'⟩⟩
        · rcases hthree i a hg with hp | hq | rfl
          · exact .inl hp
          · exact .inr (.inl hq)
          · exact .inr (.inr ((pfix _ (zfree i)).symm ▸ hz i))
        · exact (xfree i j hbad).elim
        · have hji : j ≠ i := fun e => hay (congrArg y e)
          have hj₀ := (Finset.mem_insert.mp hj).resolve_left hji
          have hj₁ := hj'.resolve_left (hx.ne hji.symm)
          refine .inr (.inr ?_)
          simp only [p,if_neg hay]
          exact hu j hj₀ i hji.symm hj₁
      have hw := hready i H p (y i) (pfix _ (xfree i)) (pfix _ (pfree i))
        (pfix _ (qfree i)) pxy hbase hnew
      have hnear : ∀ {a}, H.Adj (y i) a → a ≠ x i → (partialBatch G x P Q y s).Adj (x i) a := by
        intro a ha han
        rcases hnew a ha han with rfl|rfl
        · exact ⟨(hP i).ne,.inl (hP i)⟩
        · exact ⟨(hQ i).ne,.inl (hQ i)⟩
      -- At displacement zero the new point is precisely the far endpoint
      -- seen by each affected base. The intersection is open and contains it.
      let J := {j : I // j ≠ i ∧ (x j = P i ∨ x j = Q i)}
      let O := ⋂ j : J, U j.val
      have hop : IsOpen O := isOpen_iInter_of_finite fun j : J => hU j.val
      have hm : E.point (x i) ∈ O := by
        apply Set.mem_iInter.mpr
        intro j
        rw [he _ (xfree i),hfar j.val i j.property.1 j.property.2]
        exact hz j.val
      obtain ⟨E',he',_,_,_,_,hu'⟩ :=
        add_in E (xfree i i) (H := H) partialBatch_old hnear hw hop hm
      refine ⟨E',?_,?_⟩
      · intro a ha
        exact (he' a (ha i)).trans (he a ha)
      · intro j hj k hkj hk
        rcases Finset.mem_insert.mp hj with rfl|hj
        · exact Set.mem_iInter.mp hu' ⟨k,hkj,hk⟩
        · rw [he' (y j) (hy.ne (fun e => hi (e ▸ hj)))]
          exact hu j hj k hkj hk
  let := Fintype.ofFinite I
  obtain ⟨D',_⟩ := build Finset.univ
  rw [← partialBatch_univ G x P Q y]
  exact ⟨D'⟩

end Lax366914Proofs.Geo
