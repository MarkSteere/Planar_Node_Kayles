import Lax366914Proofs.Insert

/-!
Stage 4. Each remaining transition subdivides a different edge. These
subdivisions preserve the three rays at each of the hubs drawn in Stage 2.
Then add only the required reply vertices. Each new reply sees two actions,
so it never changes the rays at a hub that remains to be processed.
-/
set_option autoImplicit false

namespace Lax366914Proofs.Geo

open Lax68.Planar
variable {I V : Type*}

/-- For each processed index, join a fresh label to two endpoints. For
a subdivision also remove the original edge between those endpoints. -/
private def finishingGraph (F : SimpleGraph V) (p q z : I → V) (cut : Prop)
    (s : Finset I) : SimpleGraph V where
  Adj a b := a ≠ b ∧
    ((F.Adj a b ∧ (cut → ∀ i ∈ s, a = p i → b ≠ q i) ∧
                  (cut → ∀ i ∈ s, b = p i → a ≠ q i)) ∨
      (∃ i ∈ s, a = z i ∧ (b = p i ∨ b = q i)) ∨
      (∃ i ∈ s, b = z i ∧ (a = p i ∨ a = q i)))
  symm := by
    constructor
    rintro a b ⟨hne,h⟩
    refine ⟨hne.symm,?_⟩
    rcases h with ⟨hab,h₁,h₂⟩ | h | h
    · exact .inl ⟨hab.symm,h₂,h₁⟩
    · exact .inr (.inr h)
    · exact .inr (.inl h)
  loopless := ⟨fun _ h => h.1 rfl⟩

section Batch
variable {F : SimpleGraph V} {p q z : I → V} {cut : Prop} {s : Finset I} {a b : V}

private lemma batch_start (p q z : I → V) (cut : Prop) (h : IsPlanar F) :
    IsPlanar (finishingGraph F p q z cut ∅) := by
  apply mono h
  rintro a b ⟨_,hab | ⟨i,hi,_⟩ | ⟨i,hi,_⟩⟩
  · exact hab.1
  · exact (Finset.notMem_empty i hi).elim
  · exact (Finset.notMem_empty i hi).elim

private lemma batch_only [DecidableEq I] {i : I}
    (h : (finishingGraph F p q z cut (insert i s)).Adj a b)
    (ha : a ≠ z i) (hb : b ≠ z i) : (finishingGraph F p q z cut s).Adj a b := by
  refine ⟨h.ne,?_⟩
  rcases h.2 with ⟨hab,h₁,h₂⟩ | ⟨j,hj,he,hb'⟩ | ⟨j,hj,he,ha'⟩
  · exact .inl ⟨hab,fun hc j hj => h₁ hc j (Finset.mem_insert_of_mem hj),
      fun hc j hj => h₂ hc j (Finset.mem_insert_of_mem hj)⟩
  · rcases Finset.mem_insert.mp hj with rfl | hj
    · exact (ha he).elim
    · exact .inr (.inl ⟨j,hj,he,hb'⟩)
  · rcases Finset.mem_insert.mp hj with rfl | hj
    · exact (hb he).elim
    · exact .inr (.inr ⟨j,hj,he,ha'⟩)

private lemma batch_fresh (hz : ∀ i w, ¬ F.Adj (z i) w)
    (hi : Function.Injective z) (hp : ∀ i j, p i ≠ z j) (hq : ∀ i j, q i ≠ z j)
    {i : I} (h : (finishingGraph F p q z cut s).Adj (z i) b) : b = p i ∨ b = q i := by
  rcases h.2 with h | ⟨j,_,hj,hb⟩ | ⟨j,_,_,hj⟩
  · exact (hz i b h.1).elim
  · rwa [hi hj]
  · exact (hj.elim (Ne.symm (hp j i)) (Ne.symm (hq j i))).elim

private lemma batch_edges {i : I} (hi : i ∈ s)
    (hp : p i ≠ z i) (hq : q i ≠ z i) :
    (finishingGraph F p q z cut s).Adj (z i) (p i) ∧
    (finishingGraph F p q z cut s).Adj (z i) (q i) :=
  ⟨⟨hp.symm,.inr (.inl ⟨i,hi,rfl,.inl rfl⟩)⟩,
    ⟨hq.symm,.inr (.inl ⟨i,hi,rfl,.inr rfl⟩)⟩⟩

private lemma batch_unchanged (ha : ∀ i, a ≠ p i) (ha' : ∀ i, a ≠ q i)
    (ha'' : ∀ i, a ≠ z i) :
    (finishingGraph F p q z cut s).Adj a b ↔ F.Adj a b := by
  constructor
  · rintro ⟨_,hab | ⟨i,_,he,_⟩ | ⟨i,_,_,he⟩⟩
    · exact hab.1
    · exact (ha'' i he).elim
    · exact (he.elim (ha i) (ha' i)).elim
  · intro h
    exact ⟨h.ne, .inl ⟨h,fun _ i _ he => (ha i he).elim,fun _ i _ _ => ha' i⟩⟩

private lemma batch_divide [Finite V]
    (hF : IsPlanar F) (h : ∀ i, F.Adj (p i) (q i))
    (hz : ∀ i w, ¬ F.Adj (z i) w) (hi : Function.Injective z)
    (hp : ∀ i j, p i ≠ z j) (hq : ∀ i j, q i ≠ z j)
    (hinj : Function.Injective p)
    (hdiff : ∀ i j, p i = q j → q i = p j → False)
    (s : Finset I) : IsPlanar (finishingGraph F p q z True s) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact batch_start p q z True hF
  | @insert i s hiS ih =>
    have old : (finishingGraph F p q z True s).Adj (p i) (q i) :=
      ⟨(h i).ne,.inl ⟨h i,
        fun _ j hj h₁ _ => hiS ((hinj h₁).symm ▸ hj),
        fun _ j _ h₁ h₂ => hdiff i j h₂ h₁⟩⟩
    refine subdivide ih old (hp i i) (hq i i) (fun hab ha hb => batch_only hab ha hb)
      (fun hnew => batch_fresh hz hi hp hq hnew) ?_
    rintro ⟨_,h' | ⟨j,_,he,_⟩ | ⟨j,_,he,_⟩⟩
    · exact h'.2.1 trivial i (Finset.mem_insert_self i s) rfl rfl
    · exact hp i j he
    · exact hq i j he

end Batch

/-- First insert the remaining transitions at ordinary degree-three
vertices, then the two-exit replies at their previously drawn hubs. -/
theorem finish_batch [Finite I] [Finite V] (F : SimpleGraph V)
    (x P Q hub d r : I → V) (reply : I → Prop) (hF : IsPlanar F)
    (hD : ∀ i, F.Adj (x i) (Q i)) (hX : ∀ i, F.Adj (hub i) (x i))
    (hP : ∀ i, F.Adj (hub i) (P i)) (hxp : ∀ i, x i ≠ P i)
    (hbound : ∀ i z, F.Adj (hub i) z → z = x i ∨ z = P i ∨ z = Q i)
    (_hhi : Function.Injective hub) (hhx : ∀ i j, hub i ≠ x j)
    (hhp : ∀ i j, hub i ≠ P j) (hhq : ∀ i j, hub i ≠ Q j)
    (hd : ∀ i z, ¬ F.Adj (d i) z) (hr : ∀ i z, ¬ F.Adj (r i) z)
    (hdi : Function.Injective d) (hri : Function.Injective r)
    (hdr : ∀ i j, d i ≠ r j) (hxi : Function.Injective x)
    (hdiff : ∀ i j, x i = Q j → Q i = x j → False) :
    ∃ F' : SimpleGraph V, IsPlanar F' ∧
      (∀ a b, F.Adj a b → (∀ i, a = x i → b ≠ Q i) →
        (∀ i, b = x i → a ≠ Q i) → F'.Adj a b) ∧
      (∀ i, F'.Adj (d i) (x i) ∧ F'.Adj (d i) (Q i)) ∧
      (∀ i, reply i → F'.Adj (r i) (x i) ∧ F'.Adj (r i) (P i)) := by
  classical
  let _ := Fintype.ofFinite I
  have hxd (i j : I) : x i ≠ d j := fun h => hd j _ (h ▸ hD i)
  have hqd (i j : I) : Q i ≠ d j := fun h => hd j _ (h ▸ (hD i).symm)
  have hhd (i j : I) : hub i ≠ d j := fun h => hd j _ (h ▸ hX i)
  have hxr (i j : I) : x i ≠ r j := fun h => hr j _ (h ▸ hD i)
  have hpr (i j : I) : P i ≠ r j := fun h => hr j _ (h ▸ (hP i).symm)
  have hqr (i j : I) : Q i ≠ r j := fun h => hr j _ (h ▸ (hD i).symm)
  have hhr (i j : I) : hub i ≠ r j := fun h => hr j _ (h ▸ hX i)
  let M := finishingGraph F x Q d True Finset.univ
  have pm : IsPlanar M := batch_divide hF hD hd hdi hxd hqd hxi hdiff _
  have hm (i : I) (z : V) : M.Adj (hub i) z ↔ F.Adj (hub i) z :=
    batch_unchanged (hhx i) (hhq i) (hhd i)
  have hr' (i : I) (z : V) : ¬ M.Adj (r i) z := fun h =>
    hr i z ((batch_unchanged (fun j => (hxr j i).symm)
      (fun j => (hqr j i).symm) (fun j => (hdr j i).symm)).mp h)
  let W := finishingGraph M x P r False
  have hw (s : Finset I) (i : I) (z : V) : (W s).Adj (hub i) z ↔ F.Adj (hub i) z :=
    (batch_unchanged (hhx i) (hhp i) (hhr i)).trans (hm i z)
  have pw (s : Finset I) : IsPlanar (W s) := by
    induction s using Finset.induction_on with
    | empty => exact batch_start x P r False pm
    | @insert i s _ ih =>
      refine wedge ih ((hw s i _).mpr (hX i)) ((hw s i _).mpr (hP i)) (hxp i)
        (hhr i i) (hxr i i) (hpr i i) ?_ (fun hab ha hb => batch_only hab ha hb)
        (fun hnew => .inr (batch_fresh hr' hri hxr hpr hnew))
      intro a b ha hb ha₁ ha₂ hb₁ hb₂
      have onlyQ (z : V) (hz : (W s).Adj (hub i) z) (hna : z ≠ x i) (hnb : z ≠ P i) :
          z = Q i :=
        ((hbound i z ((hw s i z).mp hz)).resolve_left hna).resolve_left hnb
      exact (onlyQ a ha ha₁ ha₂).trans (onlyQ b hb hb₁ hb₂).symm
  let s := Finset.univ.filter reply
  have keep {a b} (h : M.Adj a b) : (W s).Adj a b :=
    ⟨h.ne,.inl ⟨h,False.elim,False.elim⟩⟩
  refine ⟨W s,pw s,?_,?_,?_⟩
  · intro a b h h₁ h₂
    exact keep ⟨h.ne,.inl ⟨h,fun _ i _ => h₁ i,fun _ i _ => h₂ i⟩⟩
  · intro i
    have he : M.Adj (d i) (x i) ∧ M.Adj (d i) (Q i) :=
      batch_edges (Finset.mem_univ i) (hxd i i) (hqd i i)
    exact ⟨keep he.1, keep he.2⟩
  · intro i hi
    exact batch_edges (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩) (hxr i i) (hpr i i)

end Lax366914Proofs.Geo
