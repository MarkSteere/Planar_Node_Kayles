import Lax366914.Structure

namespace Lax366914Proofs.Degeneracy

open Lax366914 Geography Construction
open scoped Classical

/-- Rank finite objects by stage and break ties with an arbitrary enumeration. -/
private theorem rank_by_stage {X : Type} [Fintype X] (stage : X → ℕ) :
    ∃ r : X → ℕ, Function.Injective r ∧ ∀ x y, r x < r y → stage x ≤ stage y := by
  let e := Fintype.equivFin X
  let r (x : X) := stage x * Fintype.card X + (e x).val
  have hlt (x y : X) (h : stage x < stage y) : r x < r y := by
    have hmul := Nat.mul_le_mul_right (Fintype.card X) (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at hmul
    have he := (e x).isLt
    unfold r
    omega
  refine ⟨r, ?_, ?_⟩
  · intro x y hr
    have hs : stage x = stage y := by
      rcases lt_trichotomy (stage x) (stage y) with h | h | h
      · exact False.elim ((hlt _ _ h).ne hr)
      · exact h
      · exact False.elim ((hlt _ _ h).ne hr.symm)
    unfold r at hr
    rw [hs] at hr
    exact e.injective (Fin.ext (Nat.add_left_cancel hr))
  · intro x y h
    exact Nat.le_of_not_gt fun h' => h.not_ge (hlt _ _ h').le

variable (G : Input)

/-- Each step strips the next vertex from the same end of every path.
The extra vertex precedes the actions. -/
private def stage : Vertex G → ℕ
  | .inr (_, k) => k.val
  | .inl none => 68
  | .inl (some _) => 69

private abbrev act (e : Arc G) : Vertex G := .inl (some e)

private noncomputable def outs (u : Fin G.n) : Finset (Fin G.n) :=
  Finset.univ.filter fun v => G.arc u v

private noncomputable def ins (v : Fin G.n) : Finset (Fin G.n) :=
  Finset.univ.filter fun u => G.arc u v

private theorem mem_outs (u v : Fin G.n) :
    v ∈ outs G u ↔ G.arc u v := by simp [outs]

private theorem mem_ins (v u : Fin G.n) :
    u ∈ ins G v ↔ G.arc u v := by simp [ins]

/-- List the possible endpoints off a fixed path. For a reply path
the degree bound on the source limits the number of exits. -/
theorem attachment_targets (c : Fin G.n → Bool) (hG : Valid G) (i : Path G) :
    ∃ U : Finset (Vertex G), U.card ≤ 2 ∧
      ∀ t : Option (Arc G), inUse G c (.inl t) → attached G i t → Sum.inl t ∈ U := by
  rcases i with ⟨e, f⟩ | v | ⟨e, b⟩ | b
  · refine ⟨{act G e, act G f}, ?_, ?_⟩
    · exact (Finset.card_insert_le _ _).trans (by simp)
    · rintro (_ | x) hu ha
      · cases ha
      · rcases ha with rfl | rfl <;> simp [act]
  · refine ⟨(outs G v).image (fun w => act G (v, w)), ?_, ?_⟩
    · exact Finset.card_image_le.trans (hG.2.2.1 v).2
    · rintro (_ | ⟨u, w⟩) hu ha
      · cases ha
      · change u = v at ha
        subst u
        exact Finset.mem_image.mpr ⟨w, (mem_outs G v w).mpr hu, rfl⟩
  · refine ⟨{act G e}, by simp, ?_⟩
    rintro (_ | x) hu ha
    · cases ha
    · change x = e at ha
      exact Finset.mem_singleton.mpr (congrArg (act G) ha)
  · refine ⟨{Sum.inl none}, by simp, ?_⟩
    rintro (_ | x) hu ha
    · exact Finset.mem_singleton_self _
    · cases ha

/-- At most one other exit has the same tail and at most one other
entrance has the same head. -/
theorem conflict_targets (hG : Valid G) (e : Arc G) (he : G.arc e.1 e.2) :
    ∃ U : Finset (Vertex G), U.card ≤ 2 ∧
      ∀ f : Arc G, G.arc f.1 f.2 → e ≠ f → (e.1 = f.1 ∨ e.2 = f.2) → act G f ∈ U := by
  obtain ⟨u, v⟩ := e
  let A := (outs G u).erase v
  let B := (ins G v).erase u
  have hA : A.card ≤ 1 := by
    have h : (outs G u).card ≤ 2 := (hG.2.2.1 u).2
    unfold A
    rw [Finset.card_erase_of_mem ((mem_outs G u v).mpr he)]
    omega
  have hB : B.card ≤ 1 := by
    have h : (ins G v).card ≤ 2 := (hG.2.2.1 v).1
    unfold B
    rw [Finset.card_erase_of_mem ((mem_ins G v u).mpr he)]
    omega
  refine ⟨A.image (fun w => act G (u, w)) ∪ B.image (fun w => act G (w, v)), ?_, ?_⟩
  · exact (Finset.card_union_le _ _).trans (Nat.add_le_add
      (Finset.card_image_le.trans hA) (Finset.card_image_le.trans hB))
  · rintro ⟨x, y⟩ hf hne (hx | hy)
    · change u = x at hx
      subst x
      refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨y, ?_, rfl⟩)
      exact Finset.mem_erase.mpr ⟨fun h => hne (by rw [h]), (mem_outs G u y).mpr hf⟩
    · change v = y at hy
      subst y
      refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, ?_, rfl⟩)
      exact Finset.mem_erase.mpr ⟨fun h => hne (by rw [h]), (mem_ins G v x).mpr hf⟩

variable (c : Fin G.n → Bool) (a : Arc G)

private theorem edge_data {x y : Vertex G} (h : (network G c a).Adj x y) :
    x ≠ y ∧ inUse G c y ∧ (link G a x y ∨ link G a y x) := by
  obtain ⟨hne, hxy | hyx⟩ := (SimpleGraph.fromRel_adj _ _ _).mp h
  · exact ⟨hne, hxy.2.1, .inl hxy.2.2⟩
  · exact ⟨hne, hyx.1, .inr hyx.2.2⟩

private theorem later_targets (hG : Valid G) (x : Vertex G) (hx : inUse G c x) :
    ∃ U : Finset (Vertex G), U.card ≤ 3 ∧
      ∀ y : Vertex G, (network G c a).Adj x y → stage G x ≤ stage G y → y ∈ U := by
  rcases x with (_ | e) | ⟨i, k⟩
  · refine ⟨{act G a}, by simp, ?_⟩
    intro y hadj hst
    obtain ⟨hne, _, hlink⟩ := edge_data G c a hadj
    rcases y with (_ | f) | ⟨j, l⟩
    · exact False.elim (hne rfl)
    · have hf : f = a := by simpa only [link, or_false] using hlink
      exact Finset.mem_singleton.mpr (congrArg (act G) hf)
    · change 68 ≤ l.val at hst
      exact False.elim (l.isLt.not_ge hst)
  · obtain ⟨U, hU, hs⟩ := conflict_targets G hG e hx
    refine ⟨U, hU.trans (by decide), ?_⟩
    intro y hadj hst
    obtain ⟨hne, hu, hlink⟩ := edge_data G c a hadj
    rcases y with (_ | f) | ⟨j, l⟩
    · change 69 ≤ 68 at hst
      exact False.elim (by omega)
    · refine hs f hu (fun he => hne (congrArg (act G) he)) ?_
      rcases hlink with h | h
      · exact h
      · exact Or.imp Eq.symm Eq.symm h
    · change 69 ≤ l.val at hst
      exact False.elim (by omega)
  · obtain ⟨U, hU, hs⟩ := attachment_targets G c hG i
    let next : Fin 68 := ⟨min (k.val + 1) 67, by omega⟩
    refine ⟨insert (.inr (i, next)) U, (Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right hU _), ?_⟩
    intro y hadj hst
    obtain ⟨_, hu, hlink⟩ := edge_data G c a hadj
    rcases y with t | ⟨j, l⟩
    · apply Finset.mem_insert_of_mem
      apply hs t hu
      cases t <;> simpa only [link, or_false] using hlink
    · change k.val ≤ l.val at hst
      simp only [link] at hlink
      rcases hlink with ⟨rfl, he⟩ | ⟨_, he⟩
      · have hl : l = next := Fin.ext (by change l.val = min (k.val + 1) 67; omega)
        rw [hl]
        exact Finset.mem_insert_self _ _
      · exact False.elim (by omega)

/--
---
conclusion: Lax366914.Structure.degeneracy
---
Delete the vertices at index zero on all paths, then index one, and
so on. A vertex on a path has at most one later path neighbor and
two attachments. Once all paths are gone, delete the extra vertex
if present. Each remaining action has at most two conflicts.
-/
theorem degeneracy : Valid G → Bipartition G c → StartArc G a →
    Target.ThreeDegenerate (inducedNetwork G c a) := by
  intro hG _ _
  obtain ⟨rank, hinj, hstage⟩ := rank_by_stage
    (fun x : {v : Vertex G // v ∈ live G c} => stage G x.val)
  refine ⟨rank, hinj, ?_⟩
  intro x
  obtain ⟨U, hU, hs⟩ := later_targets G c a hG x.val (Finset.mem_filter.mp x.property).2
  apply le_trans _ hU
  refine Finset.card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
  intro y hy
  obtain ⟨hadj, hlt⟩ := (Finset.mem_filter.mp hy).2
  exact hs y.val hadj (hstage x y hlt)

end Lax366914Proofs.Degeneracy
