import Lax366914Proofs.SG
import Lax366914Proofs.Core
import Lax366914.History
import Lax366914.Paths

namespace Lax366914Proofs.Cut

open Lax366914 Lax366914.Geography Lax366914.Construction Lax366914.History
open scoped Classical

variable {G : Input} {c : Fin G.n → Bool} {a : Arc G} {i : Path G}
variable {k l : Fin 68} {t : Option (Arc G)}

private theorem adj_action (hp : inUse G c (.inr (i,k))) (ht : inUse G c (.inl t)) :
    (network G c a).Adj (.inr (i,k)) (.inl t) ↔ attached G i t := by
  cases t <;> simp [network, SimpleGraph.fromRel, link, hp, ht]

private theorem nonadj {j : Path G} (hne : j ≠ i) :
    ¬ (network G c a).Adj (.inr (i,k)) (.inr (j,l)) := by
  simp [network, SimpleGraph.fromRel, link, hne, Ne.symm hne]

private theorem adj_path (hk : inUse G c (.inr (i,k))) (hl : inUse G c (.inr (i,l))) :
    (network G c a).Adj (.inr (i,k)) (.inr (i,l)) ↔ k.val + 1 = l.val ∨ l.val + 1 = k.val := by
  simp [network, SimpleGraph.fromRel, link, hk, hl]
  omega

private noncomputable def strip (G : Input) (S : Finset (Vertex G)) (i : Path G) :=
  S.filter fun x => match x with
    | .inl _ => False
    | .inr (j,_) => j = i

private theorem length_le (w : ℕ) : lengthOf w ≤ 68 := by
  unfold lengthOf
  split <;> decide

private theorem Q_weight (G : Input) (c : Fin G.n → Bool) (i : Path G) :
    Paths.Q (lengthOf (weight G c i)) = Finset.range (weight G c i) := by
  have h : weight G c i = 4 ∨ weight G c i = 8 := by
    rcases i with ⟨_,_⟩ | _ | ⟨_,_⟩ | _ <;> simp only [weight, label] <;> split <;> simp
  rcases h with h | h
  · rw [h]
    exact Paths.path13.1
  · rw [h]
    exact Paths.path68.1

open Lax366914.NodeKayles

private theorem move_split {S : Finset (Vertex G)} (hs : S ⊆ live G c)
    (hk : .inr (i,k) ∈ S) :
    move (network G c a) S (.inr (i,k)) =
      Core.cut G S i ∪ move (network G c a) (strip G S i) (.inr (i,k)) := by
  have hp := (Finset.mem_filter.mp (hs hk)).2
  ext x
  by_cases hx : x ∈ S
  · have h := (Finset.mem_filter.mp (hs hx)).2
    rcases x with t | ⟨j,l⟩
    · simp [move, Core.cut, strip, hx, adj_action hp h]
    · by_cases hj : j = i
      · subst j
        simp [move, Core.cut, strip]
      · simp [move, Core.cut, strip, hx, hj, nonadj hj]
  · simp [move, Core.cut, strip, hx]

private theorem separated {S : Finset (Vertex G)} {x y : Vertex G}
    (hx : x ∈ Core.cut G S i) (hy : y ∈ strip G S i) :
    x ≠ y ∧ ¬ (network G c a).Adj x y := by
  rcases y with t | ⟨j,l⟩
  · simp [strip] at hy
  · have hj : j = i := (Finset.mem_filter.mp hy).2
    subst j
    have hz := (Finset.mem_filter.mp hx).2
    rcases x with t | ⟨m,r⟩
    · change ¬attached G i t at hz
      cases t <;> simp [network, SimpleGraph.fromRel, link, hz]
    · change m ≠ i at hz
      exact ⟨by simp [hz], fun h => nonadj hz h.symm⟩

private theorem path_injective {n : ℕ} (h : n ≤ 68) (i : Path G) (j k : Fin n)
    (he : (Sum.inr (i,j.castLE h) : Vertex G) = .inr (i,k.castLE h)) :
    j = k := by
  simpa using he

private theorem strip_mem {S : Finset (Vertex G)} (hi : i ∈ intact G c S)
    (j : Fin (lengthOf (weight G c i))) :
    Sum.inr (i, j.castLE (length_le _)) ∈ strip G S i :=
  Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2.2 _ j.isLt, rfl⟩

private theorem strip_surj {S : Finset (Vertex G)} (hs : S ⊆ live G c)
    (x : Vertex G) (hx : x ∈ strip G S i) :
    ∃ j : Fin (lengthOf (weight G c i)), Sum.inr (i,j.castLE (length_le _)) = x := by
  rcases x with t | ⟨m,k⟩
  · simp [strip] at hx
  · obtain ⟨h, he⟩ := Finset.mem_filter.mp hx
    change m = i at he
    subst m
    have hlt : k.val < lengthOf (weight G c i) := (Finset.mem_filter.mp (hs h)).2.2
    exact ⟨⟨k.val,hlt⟩,rfl⟩

private theorem value_split {S : Finset (Vertex G)} (hs : S ⊆ live G c)
    (hk : .inr (i,k) ∈ S) :
    value (network G c a) (move (network G c a) S (.inr (i,k))) =
      value (network G c a) (Core.cut G S i) ^^^
        value (network G c a) (move (network G c a) (strip G S i) (.inr (i,k))) := by
  rw [move_split hs hk]
  apply SG.value_union
  · exact Finset.disjoint_left.mpr fun _ hx hy =>
      (separated (c := c) (a := a) hx (SG.move_sub _ _ _ hy)).1 rfl
  · exact fun _ hx _ hy => (separated hx (SG.move_sub _ _ _ hy)).2

private theorem strip_options {S : Finset (Vertex G)} (hs : S ⊆ live G c)
    (hi : i ∈ intact G c S) :
    NodeKayles.options (network G c a) (strip G S i) = Finset.range (weight G c i) := by
  rw [← Q_weight G c i]
  symm
  let n := lengthOf (weight G c i)
  let f : Fin n → Vertex G := fun j => .inr (i, j.castLE (length_le _))
  have huse (j : Fin n) : inUse G c (f j) :=
    (Finset.mem_filter.mp (hs (Finset.mem_filter.mp (strip_mem hi j)).1)).2
  refine SG.options_iso (SimpleGraph.pathGraph n) _ _ _ f
    (fun j _ => strip_mem hi j)
    (fun j _ k _ => path_injective (length_le _) i j k) ?_ ?_
  · intro x hx
    obtain ⟨j,hj⟩ := strip_surj hs x hx
    exact ⟨j, Finset.mem_univ _, hj⟩
  · intro x _ y _
    rw [SimpleGraph.pathGraph_adj]
    exact (adj_path (huse x) (huse y)).symm

/-- A cut in an intact path leaves the new core plus detached fragments.
For a fixed path the fragments realize exactly the values below its weight. -/
theorem options (G : Input) (c : Fin G.n → Bool) (a : Arc G) (H : List (Vertex G))
    (i : Path G) (hi : i ∈ intact G c (K G c a H)) :
    (∀ k : Fin 68, k.val < lengthOf (weight G c i) →
      ∃ q < weight G c i,
        value (network G c a) (move (network G c a) (K G c a H) (.inr (i,k))) =
          value (network G c a) (K G c a (H ++ [.inr (i,k)])) ^^^ q) ∧
    (∀ q < weight G c i, ∃ k : Fin 68, k.val < lengthOf (weight G c i) ∧
      value (network G c a) (move (network G c a) (K G c a H) (.inr (i,k))) =
        value (network G c a) (K G c a (H ++ [.inr (i,k)])) ^^^ q) := by
  have hs := Core.K_sub_live G c a H
  have ho := strip_options (a := a) hs hi
  constructor
  · intro k hlt
    have hk := (Core.mem_path G c a H i k).mpr ⟨hi,hlt⟩
    rw [Core.K_inr hk, value_split hs hk]
    refine ⟨_, ?_, rfl⟩
    apply Finset.mem_range.mp
    rw [← ho]
    exact Finset.mem_image.mpr ⟨.inr (i,k), Finset.mem_filter.mpr ⟨hk,rfl⟩, rfl⟩
  · intro q hq
    obtain ⟨x,hx,he⟩ := Finset.mem_image.mp (ho.symm ▸ Finset.mem_range.mpr hq :
      q ∈ NodeKayles.options (network G c a) (strip G (K G c a H) i))
    obtain ⟨j,rfl⟩ := strip_surj hs x hx
    have hk := (Finset.mem_filter.mp hx).1
    refine ⟨j.castLE (length_le _), j.isLt, ?_⟩
    rw [Core.K_inr hk, value_split hs hk, ← he]

end Lax366914Proofs.Cut
