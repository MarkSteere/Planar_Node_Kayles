import Lax366914Proofs.SG
import Lax366914Proofs.Core
import Lax366914.Charge
import Lax366914.Restriction

namespace Lax366914Proofs.Restrict

open Lax366914 Geography Construction History Restricted Lax783278.Grundy
open scoped Classical

variable (G : Input) (c : Fin G.n → Bool) (a : Arc G)

private lemma branch_congr {n : ℕ} {M N : Finset (Edge n)} {f h : Edge n → Tree n}
    (he : M = N) (hchild : ∀ e ∈ M, f e = h e) :
    Tree.branch M f = Tree.branch N h := by
  subst N
  unfold Tree.branch
  split
  · rfl
  · exact congrArg (Tree.node M) (funext fun e => funext fun hm => hchild e hm)

lemma value_branch {n : ℕ} (M : Finset (Edge n)) (f : Edge n → Tree n) :
    Tree.value (Tree.branch M f) = mex (M.image fun e => Tree.value (f e)) := by
  unfold Tree.branch
  split
  next he =>
    subst M
    rw [Finset.image_empty]
    change 0 = sInf {m : ℕ | m ∉ (∅ : Finset ℕ)}
    symm
    apply Nat.eq_zero_of_le_zero
    apply Nat.sInf_le
    exact Finset.notMem_empty 0
  next =>
    change mex (M.attach.image fun e => Tree.value (f e.val)) = _
    congr 1
    ext x
    simp only [Finset.mem_image, Finset.mem_attach, true_and]
    exact ⟨fun ⟨e, h⟩ => ⟨e.val, e.property, h⟩, fun ⟨e, he, h⟩ => ⟨⟨e, he⟩, h⟩⟩

private lemma choice_mem {S : Finset (Vertex G)} {e : Arc G}
    (he : e ∈ choices G c S) : Sum.inl (some e) ∈ S :=
  (Finset.mem_filter.mp he).2.1

private lemma choice_lt {S : Finset (Vertex G)} {e : Arc G}
    (he : e ∈ choices G c S) :
    (NodeKayles.move (network G c a) S (.inl (some e))).card < S.card := by
  exact SG.move_lt _ _ _ (choice_mem G c he)

private lemma branches_stable (i j : ℕ) (S : Finset (Vertex G))
    (hi : S.card ≤ i) (hj : S.card ≤ j) :
    branches G c a i S = branches G c a j S := by
  have empty (T : Finset (Vertex G)) (hT : T.card ≤ 0) (k : ℕ) :
      branches G c a k T = .leaf := by
    have he : choices G c T = ∅ := by
      rw [Finset.card_eq_zero.mp (by omega : T.card = 0)]
      simp [choices]
    cases k with
    | zero => rfl
    | succ k => rw [branches, he]; simp [Tree.branch]
  induction i generalizing j S with
  | zero => exact (empty S hi 0).trans (empty S hi j).symm
  | succ i ih =>
    cases j with
    | zero => exact (empty S hj (i+1)).trans (empty S hj 0).symm
    | succ j =>
      rw [branches, branches]
      apply branch_congr rfl
      intro e he
      have lt := choice_lt G c a he
      exact ih j _ (by omega) (by omega)

private lemma game_eq_branch (S : Finset (Vertex G)) :
    game G c a S = Tree.branch (choices G c S) (fun e =>
      game G c a (NodeKayles.move (network G c a) S (.inl (some e)))) := by
  unfold game
  rw [branches_stable G c a S.card (S.card+1) S le_rfl (Nat.le_succ _), branches]
  apply branch_congr rfl
  intro e he
  exact branches_stable G c a _ _ _ (choice_lt G c a he).le le_rfl

lemma g_eq_mex (S : Finset (Vertex G)) :
    g G c a S = mex ((choices G c S).image fun e =>
      g G c a (NodeKayles.move (network G c a) S (.inl (some e)))) := by
  unfold g
  rw [game_eq_branch, value_branch]

lemma admissible_nil : Admissible G c a [] := by
  intro e f he hf
  have h₁ := he.2
  have h₂ := hf.2
  simp [Entered, record] at h₁ h₂
  exact h₁.trans h₂.symm

private lemma xor_labels (b d : Bool) (hne : b ≠ d) (P Q : Prop) [Decidable P] [Decidable Q] :
    ((if P then 0 else label b) ^^^ (if Q then label d else 0) = 0) ↔ P ∧ ¬ Q := by
  cases b <;> cases d <;> by_cases hp : P <;> by_cases hq : Q <;> simp_all [label]

private lemma mem_choice (valid : Valid G) (color : Bipartition G c) (start : StartArc G a)
    {H : List (Vertex G)} (hl : Legal G c a H) (e : Arc G) :
    e ∈ choices G c (K G c a H) ↔
    Supported G (K G c a H) (record G H) e ∧ ¬ Departed G (record G H) e.2 := by
  simp only [choices, Finset.mem_filter, Finset.mem_univ, true_and, Supported]
  by_cases hm : Sum.inl (some e) ∈ K G c a H
  · rw [Charge.formula G c a valid color start H hl e hm,
        xor_labels _ _ (color e.1 e.2 (Core.arc_of_mem hm))]
    simp only [and_assoc]
  · simp [hm]

/--
---
conclusion: Lax366914.Restriction.preserves
---
A legal action of charge zero was supported at the unique old tail. Its
tail conflict clears that tail, so any new support must be at its head.
-/
theorem preserves : Valid G → Bipartition G c → StartArc G a →
    ∀ H : List (Vertex G), Legal G c a H → Admissible G c a H →
    ∀ e ∈ choices G c (K G c a H),
      Legal G c a (H ++ [Sum.inl (some e)]) ∧
      Admissible G c a (H ++ [Sum.inl (some e)]) := by
  intro valid color start H hl had e he
  have se := ((mem_choice G c a valid color start hl e).mp he).1
  refine ⟨Core.legal_snoc hl se.1, ?_⟩
  have tail (f : Arc G) (hs : Supported G (K G c a (H ++ [.inl (some e)]))
      (record G (H ++ [.inl (some e)])) f) : f.1 = e.2 := by
    obtain ⟨hnew, hsup⟩ := hs
    obtain ⟨hf, hne, _⟩ := (Core.mem_action se.1 f).mp hnew
    have hns : ¬ Entered G (record G H) f.1 := fun ht => hne (had f e ⟨hf, ht⟩ se)
    rw [Core.record_some] at hsup
    rcases hsup with h | ⟨x,hx,h⟩
    · exact (hns (.inl h)).elim
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact h.symm
    · exact (hns (.inr ⟨x, hx, h⟩)).elim
  exact fun f g hf hg => (tail f hf).trans (tail g hg).symm

/--
---
conclusion: Lax366914.Restriction.bound
---
The heads of the allowed actions inject into the out-neighbors of a
single vertex. The mex is at most the number of distinct options.
-/
theorem bound : Valid G → Bipartition G c → StartArc G a →
    ∀ H : List (Vertex G), Legal G c a H → Admissible G c a H →
      g G c a (K G c a H) ≤ 2 := by
  intro valid color start H hl had
  rw [g_eq_mex]
  refine (SG.mex_le_card _).trans (Finset.card_image_le.trans ?_)
  by_cases hempty : choices G c (K G c a H) = ∅
  · simp [hempty]
  obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
  have hs (f) (hf : f ∈ choices G c (K G c a H)) :=
    ((mem_choice G c a valid color start hl f).mp hf).1
  refine le_trans ?_ (valid.2.2.1 e.1).2
  unfold outdegree
  apply Finset.card_le_card_of_injOn Prod.snd
  · intro f hf
    have ha : G.arc f.1 f.2 := Core.arc_of_mem (hs f hf).1
    rw [had f e (hs f hf) (hs e he)] at ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
  · intro f hf z hz eq
    exact Prod.ext (had f z (hs f hf) (hs z hz)) eq

/-- Along a Geography route, the token is the only visited vertex that
has not been departed. Actions from already departed tails and actions
into visited heads have been deleted. -/
private structure Route (H : List (Vertex G)) (v : Fin G.n) (seen : Finset (Fin G.n)) : Prop where
  legal : Legal G c a H
  current : v ∈ seen
  entered : ∀ u, Entered G (record G H) u ↔ u ∈ seen
  departed : ∀ u, Departed G (record G H) u ↔ u ∈ seen ∧ u ≠ v
  acts : ∀ e : Arc G, Sum.inl (some e) ∈ K G c a H ↔
      G.arc e.1 e.2 ∧ (e.1 ∉ seen ∨ e.1 = v) ∧ e.2 ∉ seen

private lemma route_nil (valid : Valid G) : Route G c a [] G.start {G.start} := by
  refine ⟨by simp [Legal, LegalFrom], Finset.mem_singleton_self _, ?_, ?_, ?_⟩
  · intro u
    simp [Entered, record]
  · intro u
    simp [Departed, record]
  · intro e
    have hi := valid.2.2.2.1
    unfold indegree at hi
    have hem := Finset.card_eq_zero.mp hi
    have no_head (ha : G.arc e.1 e.2) : e.2 ≠ G.start := by
      intro eq
      rw [eq] at ha
      have hm : e.1 ∈ (Finset.univ.filter fun u => G.arc u G.start) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
      rw [hem] at hm
      exact Finset.notMem_empty _ hm
    rw [Core.K_nil]
    simp only [live, Finset.mem_filter, Finset.mem_univ, true_and, inUse, Finset.mem_singleton]
    exact ⟨fun h => ⟨h, or_iff_not_imp_left.mpr not_not.mp, no_head h⟩, fun h => h.1⟩

private lemma route_choices (valid : Valid G) (color : Bipartition G c) (start : StartArc G a)
    {H : List (Vertex G)} {v : Fin G.n} {seen : Finset (Fin G.n)}
    (r : Route G c a H v seen) :
    choices G c (K G c a H) = moves G v seen := by
  ext e
  rw [mem_choice G c a valid color start r.legal, Supported, r.acts, r.entered, r.departed]
  simp only [moves, Finset.mem_filter, Finset.mem_univ, true_and]
  have hv := r.current
  grind only

private lemma route_step {H : List (Vertex G)} {v : Fin G.n} {seen : Finset (Fin G.n)}
    (r : Route G c a H v seen) (e : Arc G) (hm : e ∈ moves G v seen) :
    Route G c a (H ++ [.inl (some e)]) e.2 (insert e.2 seen) := by
  obtain ⟨ht, ha, hnew⟩ := (Finset.mem_filter.mp hm).2
  have he := (r.acts e).mpr ⟨ha, .inr ht, hnew⟩
  have hv := r.current
  refine ⟨Core.legal_snoc r.legal he, Finset.mem_insert_self _ _, ?_, ?_, ?_⟩
  · intro u
    rw [Core.record_some, Finset.mem_insert, ← r.entered]
    simp only [Entered, Finset.mem_insert, or_and_right, exists_or, exists_eq_left]
    grind only
  · intro u
    rw [Core.record_some, Finset.mem_insert]
    have dep := r.departed u
    simp only [Departed, Finset.mem_insert, or_and_right, exists_or, exists_eq_left] at dep ⊢
    grind only
  · intro f
    rw [Core.mem_action he, r.acts, Finset.mem_insert, Finset.mem_insert]
    grind only

private lemma route_tree (valid : Valid G) (color : Bipartition G c) (start : StartArc G a)
    (rounds : ℕ) {H : List (Vertex G)} {v : Fin G.n} {seen : Finset (Fin G.n)}
    (r : Route G c a H v seen) (enough : G.n ≤ seen.card + rounds) :
    game G c a (K G c a H) = treeAfter G rounds v seen := by
  induction rounds generalizing H v seen with
  | zero =>
    have empty : moves G v seen = ∅ := by
      by_contra hn
      obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hn
      have fresh := (Finset.mem_filter.mp he).2.2.2
      have upper := Finset.card_le_univ (insert e.2 seen)
      rw [Fintype.card_fin, Finset.card_insert_of_notMem fresh] at upper
      omega
    rw [game_eq_branch, route_choices G c a valid color start r, empty]
    simp [Tree.branch, treeAfter]
  | succ rounds ih =>
    rw [game_eq_branch, treeAfter]
    have eq := route_choices G c a valid color start r
    apply branch_congr eq
    intro e he
    have hmem := choice_mem G c he
    rw [eq] at he
    have fresh := (Finset.mem_filter.mp he).2.2.2
    rw [← Core.K_inl hmem]
    apply ih (route_step G c a r e he)
    rw [Finset.card_insert_of_notMem fresh]
    omega

/--
---
conclusion: Lax366914.Restriction.game_tree
---
Induction on the remaining number of turns matches all the available
arc labels at every node. Each child continues the same Geography route.
-/
theorem game_tree : Valid G → Bipartition G c → StartArc G a →
    game G c a (live G c) = Geography.tree G := by
  intro valid color start
  rw [← Core.K_nil G c a, Geography.tree]
  exact route_tree G c a valid color start G.n (route_nil G c a valid) (by omega)

end Lax366914Proofs.Restrict
