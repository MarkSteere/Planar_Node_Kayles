import Lax366914Proofs.Degeneracy

/-! Degree bounds by the two possible lengths of incident paths. -/

namespace Lax366914Proofs.Degree

open Lax366914 Geography Construction
open scoped Classical

variable (G : Input) (c : Fin G.n → Bool) (a : Arc G)

/-- A uniform bound for all possible path vertices in one weight class.
The index set may also include tags whose paths are absent. -/
private noncomputable def block (A : Finset (Path G)) (b : Bool) : Finset (Vertex G) :=
  (A ×ˢ Finset.range (lengthOf (label b))).image fun p =>
    Sum.inr (p.1, ⟨min p.2 67, by omega⟩)

private lemma block_card (A : Finset (Path G)) (b : Bool) :
    (block G A b).card ≤ A.card * lengthOf (label b) := by
  unfold block
  apply Finset.card_image_le.trans
  simp only [Finset.card_product, Finset.card_range, le_refl]

private lemma in_block {A : Finset (Path G)} {i : Path G} {k : Fin 68} {b : Bool}
    (hi : i ∈ A) (hk : k.val < lengthOf (label b)) :
    Sum.inr (i,k) ∈ block G A b := by
  refine Finset.mem_image.mpr ⟨(i,k.val), Finset.mem_product.mpr
    ⟨hi, Finset.mem_range.mpr hk⟩, ?_⟩
  exact congrArg (fun n : Fin 68 => (Sum.inr (i,n) : Vertex G))
    (Fin.ext (show min k.val 67 = k.val by omega))

private def priv (e : Arc G) (b : Bool) : Path G := .inr (.inr (.inl (e,b)))
private def reply (v : Fin G.n) : Path G := .inr (.inl v)
private def bal (b : Bool) : Path G := .inr (.inr (.inr b))

/-- Transitions at the tail and a possible private path. -/
private noncomputable def tailTags (e : Arc G) : Finset (Path G) :=
  insert (priv G e (c e.1))
    ((Finset.univ.filter fun x => G.arc x e.1).image fun x => .inl ((x,e.1),e))

/-- Transitions at the head, a possible reply at the tail and a possible
private path of the complementary weight. -/
private noncomputable def headTags (e : Arc G) : Finset (Path G) :=
  insert (priv G e (!(c e.1))) (insert (reply G e.1)
    ((Finset.univ.filter fun x => G.arc e.2 x).image fun x => .inl (e,(e.2,x))))

private lemma tail_card (e : Arc G) :
    (tailTags G c e).card ≤ indegree G e.1 + 1 := by
  unfold tailTags
  exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)

private lemma head_card (e : Arc G) :
    (headTags G c e).card ≤ outdegree G e.2 + 2 := by
  unfold headTags
  exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
    ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)) 1)

private lemma incident (hcol : Bipartition G c) (e : Arc G) (he : G.arc e.1 e.2)
    (i : Path G) (hp : present G c i) (ha : attached G i (some e)) :
    (i ∈ tailTags G c e ∧ weight G c i = label (c e.1)) ∨
    (i ∈ headTags G c e ∧ weight G c i = label (!(c e.1))) := by
  rcases i with ⟨x,y⟩|v|⟨x,b⟩|b
  · change G.arc x.1 x.2 ∧ G.arc y.1 y.2 ∧ x.2 = y.1 at hp
    rcases ha with hx | hy
    · subst x
      refine Or.inr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_), ?_⟩
      · refine Finset.mem_image.mpr ⟨y.2,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
        · rw [hp.2.2]
          exact hp.2.1
        · rw [hp.2.2]
      · exact congrArg label (Bool.eq_not_of_ne (hcol _ _ he).symm)
    · subst y
      refine Or.inl ⟨Finset.mem_insert_of_mem ?_, ?_⟩
      · refine Finset.mem_image.mpr ⟨x.1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
        · rw [← hp.2.2]
          exact hp.1
        · rw [← hp.2.2]
      · exact congrArg (fun v => label (c v)) hp.2.2
  · change e.1 = v at ha
    subst v
    exact Or.inr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), rfl⟩
  · change e = x at ha
    subst x
    by_cases hb : b = c e.1
    · rw [hb]
      exact Or.inl ⟨Finset.mem_insert_self _ _, rfl⟩
    · rw [Bool.eq_not_of_ne hb]
      exact Or.inr ⟨Finset.mem_insert_self _ _, rfl⟩
  · contradiction

private lemma edge_data {x y : Vertex G} (h : (network G c a).Adj x y) :
    x ≠ y ∧ inUse G c y ∧ (link G a x y ∨ link G a y x) := by
  obtain ⟨hne, hxy | hyx⟩ := (SimpleGraph.fromRel_adj _ _ _).mp h
  · exact ⟨hne, hxy.2.1, .inl hxy.2.2⟩
  · exact ⟨hne, hyx.1, .inr hyx.2.2⟩

private def allowance (i j : ℕ) : ℕ :=
  if i = 2 ∧ j = 2 then 0 else 3

private lemma capacity (i j : ℕ) (b : Bool) (hi : i ≤ 2) (hj : j ≤ 2) :
    (i + 1) * lengthOf (label b) + (j + 2) * lengthOf (label (!b)) + allowance i j ≤ 311 := by
  cases b
  · change (i + 1) * 13 + (j + 2) * 68 + allowance i j ≤ 311
    unfold allowance
    split <;> omega
  · change (i + 1) * 68 + (j + 2) * 13 + allowance i j ≤ 311
    unfold allowance
    split <;> omega

/-- In the tight case both source endpoints have already spent two
incidences on transitions. This rules out every conflict and the extra
vertex. Otherwise three additional neighbors suffice. -/
private lemma off_path (hG : Valid G) (hs : StartArc G a) (e : Arc G) (he : G.arc e.1 e.2) :
    ∃ S : Finset (Vertex G), S.card ≤ allowance (indegree G e.1) (outdegree G e.2) ∧
      ∀ t, (network G c a).Adj (.inl (some e)) (.inl t) → Sum.inl t ∈ S := by
  unfold allowance
  split
  · rename_i h
    refine ⟨∅,by simp,?_⟩
    intro t hadj
    obtain ⟨hne, hu, hl⟩ := edge_data G c a hadj
    exfalso
    rcases t with _|f
    · have ha : e = a := by simpa only [link, false_or] using hl
      have hov := h.1
      rw [ha,hs.2,hG.2.2.2.1] at hov
      contradiction
    · change G.arc f.1 f.2 at hu
      have hdeg := hG.1.2.2
      have ho : outdegree G e.1 ≤ 1 := by have := hdeg e.1; omega
      have hi : indegree G e.2 ≤ 1 := by have := hdeg e.2; omega
      have hc : e.1 = f.1 ∨ e.2 = f.2 :=
        hl.elim id (Or.imp Eq.symm Eq.symm)
      apply hne
      apply congrArg (fun x : Arc G => (Sum.inl (some x) : Vertex G))
      rcases hc with htail|hhead
      · rw [← htail] at hu
        exact Prod.ext htail (Finset.card_le_one_iff.mp ho
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩))
      · rw [← hhead] at hu
        exact Prod.ext (Finset.card_le_one_iff.mp hi
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩)) hhead
  · obtain ⟨U, hU, hmem⟩ := Degeneracy.conflict_targets G hG e he
    refine ⟨insert (.inl none) U, (Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right hU 1), ?_⟩
    rintro (_ | f) hadj
    · exact Finset.mem_insert_self _ _
    · obtain ⟨hne,hu,hl⟩ := edge_data G c a hadj
      refine Finset.mem_insert_of_mem (hmem f hu (fun h => hne (by rw [h])) ?_)
      exact hl.elim id (Or.imp Eq.symm Eq.symm)

private lemma action_neighbors (hG : Valid G) (hcol : Bipartition G c)
    (hs : StartArc G a) (e : Arc G) (he : G.arc e.1 e.2) :
    ∃ U : Finset (Vertex G), U.card ≤ 311 ∧
      ∀ y : Vertex G, (network G c a).Adj (.inl (some e)) y → y ∈ U := by
  obtain ⟨S,hS,hmem⟩ := off_path G c a hG hs e he
  let b := c e.1
  let A := block G (tailTags G c e) b
  let D := block G (headTags G c e) (!b)
  refine ⟨A ∪ D ∪ S, ?_, ?_⟩
  · have hA : A.card ≤ (indegree G e.1 + 1) * lengthOf (label b) :=
      (block_card G _ _).trans (Nat.mul_le_mul_right _ (tail_card G c e))
    have hD : D.card ≤ (outdegree G e.2 + 2) * lengthOf (label (!b)) :=
      (block_card G _ _).trans (Nat.mul_le_mul_right _ (head_card G c e))
    exact (Finset.card_union_le _ _).trans
      ((Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add hA hD)) hS).trans
        (capacity _ _ b (hG.2.2.1 e.1).1 (hG.2.2.1 e.2).2))
  · rintro (t|⟨i,k⟩) hadj
    · exact Finset.mem_union_right _ (hmem _ hadj)
    · obtain ⟨_,hu,hl⟩ := edge_data G c a hadj
      change present G c i ∧ k.val < lengthOf (weight G c i) at hu
      obtain ⟨hp,hk⟩ := hu
      have ha : attached G i (some e) := by simpa only [link, false_or] using hl
      refine Finset.mem_union_left _ ?_
      rcases incident G c hcol e he i hp ha with ⟨hi,hw⟩|⟨hi,hw⟩
      · rw [hw] at hk
        exact Finset.mem_union_left _ (in_block G hi hk)
      · rw [hw] at hk
        exact Finset.mem_union_right _ (in_block G hi hk)

private lemma extra_neighbors :
    ∃ U : Finset (Vertex G), U.card ≤ 82 ∧
      ∀ y : Vertex G, (network G c a).Adj (.inl none) y → y ∈ U := by
  let A := block G {bal G false} false
  let D := block G {bal G true} true
  refine ⟨insert (.inl (some a)) (A ∪ D), ?_, ?_⟩
  · have hA : A.card ≤ 13 := by
      apply (block_card G _ _).trans
      rw [Finset.card_singleton]
      decide
    have hD : D.card ≤ 68 := by
      apply (block_card G _ _).trans
      rw [Finset.card_singleton]
      decide
    exact (Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right ((Finset.card_union_le _ _).trans (Nat.add_le_add hA hD)) 1)
  · intro y hadj
    obtain ⟨hne,hu,hl⟩ := edge_data G c a hadj
    rcases y with (_|e)|⟨i,k⟩
    · exact (hne rfl).elim
    · have h : e = a := by simpa only [link, or_false] using hl
      rw [h]
      exact Finset.mem_insert_self _ _
    · change present G c i ∧ k.val < lengthOf (weight G c i) at hu
      have ha : attached G i none := by simpa only [link, false_or] using hl
      apply Finset.mem_insert_of_mem
      rcases i with ⟨x,y⟩|v|⟨x,b⟩|b <;> try contradiction
      cases b
      · exact Finset.mem_union_left _ (in_block G (Finset.mem_singleton_self _) hu.2)
      · exact Finset.mem_union_right _ (in_block G (Finset.mem_singleton_self _) hu.2)

private lemma path_neighbors (hG : Valid G) (i : Path G) (k : Fin 68) :
    ∃ U : Finset (Vertex G), U.card ≤ 4 ∧
      ∀ y : Vertex G, (network G c a).Adj (.inr (i,k)) y → y ∈ U := by
  obtain ⟨U,hU,hmem⟩ := Degeneracy.attachment_targets G c hG i
  let prev : Fin 68 := ⟨k.val - 1, by omega⟩
  let next : Fin 68 := ⟨min (k.val + 1) 67, by omega⟩
  refine ⟨insert (.inr (i,prev)) (insert (.inr (i,next)) U), ?_, ?_⟩
  · exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
      ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right hU 1)) 1)
  · intro y hadj
    obtain ⟨_,hu,hl⟩ := edge_data G c a hadj
    rcases y with t|⟨j,l⟩
    · refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hmem t hu ?_))
      cases t <;> simpa only [link, or_false] using hl
    · simp only [link] at hl
      rcases hl with ⟨rfl,he⟩|⟨rfl,he⟩
      · have h : l = next := Fin.ext (show l.val = min (k.val + 1) 67 by omega)
        rw [h]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · have h : l = prev := Fin.ext (show l.val = k.val - 1 by omega)
        rw [h]
        exact Finset.mem_insert_self _ _

/--
---
conclusion: Lax366914.Structure.maximumDegree
---
A path vertex has at most four neighbors. The extra vertex has at most
82. An action sees at most three paths with its tail label and four
with its head label. The maximal contribution of 311 requires two
entrances at the tail and two exits at the head. In that case no
conflict or edge to the extra vertex can add another neighbor.
-/
theorem maximumDegree : Valid G → Bipartition G c → StartArc G a →
    Target.DegreeAtMost (inducedNetwork G c a) 311 := by
  intro hG hcol hs x
  have cover (v : Vertex G) (hv : inUse G c v) :
      ∃ U : Finset (Vertex G), U.card ≤ 311 ∧
        ∀ y : Vertex G, (network G c a).Adj v y → y ∈ U := by
    rcases v with (_|e)|⟨i,k⟩
    · obtain ⟨U,hU,h⟩ := extra_neighbors G c a
      exact ⟨U,hU.trans (by decide),h⟩
    · exact action_neighbors G c a hG hcol hs e hv
    · obtain ⟨U,hU,h⟩ := path_neighbors G c a hG i k
      exact ⟨U,hU.trans (by decide),h⟩
  obtain ⟨U,hU,h⟩ := cover x.val (Finset.mem_filter.mp x.property).2
  refine le_trans ?_ hU
  refine Finset.card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
  intro y hy
  exact h y.val (Finset.mem_filter.mp hy).2

end Lax366914Proofs.Degree
