import Lax366914.History

namespace Lax366914Proofs.Core

open Lax366914 Lax366914.Geography Lax366914.Construction Lax366914.History
open scoped Classical

variable {G : Input} {c : Fin G.n → Bool} {a : Arc G}
    {H : List (Vertex G)} {x y : Vertex G} {t : Option (Arc G)}
    {i : Path G} {k : Fin 68} {e f : Arc G} {S : Finset (Vertex G)}

lemma mem_record : e ∈ record G H ↔ Sum.inl (some e) ∈ H := by simp [record]

lemma record_some (G : Input) (H : List (Vertex G)) (e : Arc G) :
    record G (H ++ [.inl (some e)]) = insert e (record G H) := by
  ext f
  simp [record, or_comm]

lemma record_none (G : Input) (H : List (Vertex G)) :
    record G (H ++ [.inl none]) = record G H := by
  ext f
  simp [record]

lemma record_inr (G : Input) (H : List (Vertex G)) (i : Path G) (k : Fin 68) :
    record G (H ++ [.inr (i,k)]) = record G H := by
  ext f
  simp [record]

lemma remaining_snoc (G : Input) (c : Fin G.n → Bool) (a : Arc G)
    (H : List (Vertex G)) (x : Vertex G) :
    remaining G c a (H ++ [x]) = NodeKayles.move (network G c a) (remaining G c a H) x := by
  simp [remaining]

lemma mem_remaining : x ∈ remaining G c a H ↔
    inUse G c x ∧ ∀ y ∈ H, x ≠ y ∧ ¬ (network G c a).Adj y x := by
  induction H using List.reverseRecOn with
  | nil => simp [remaining, live]
  | append_singleton L v ih =>
    simp only [remaining_snoc, NodeKayles.move, Finset.mem_filter, ih]
    simp only [List.mem_append, List.mem_singleton]
    exact ⟨fun ⟨⟨h,hl⟩,hv⟩ => ⟨h, fun y hy => hy.elim (hl y) (fun eq => eq.symm ▸ hv)⟩,
      fun ⟨h,hv⟩ => ⟨⟨h,fun y hy => hv y (.inl hy)⟩,hv v (.inr rfl)⟩⟩

lemma K_sub_remaining (G : Input) (c : Fin G.n → Bool) (a : Arc G) (H : List (Vertex G)) :
    K G c a H ⊆ remaining G c a H := Finset.filter_subset _ _

lemma inUse_of_mem (hx : x ∈ K G c a H) : inUse G c x :=
  (mem_remaining.mp (K_sub_remaining G c a H hx)).1

lemma K_sub_live (G : Input) (c : Fin G.n → Bool) (a : Arc G) (H : List (Vertex G)) :
    K G c a H ⊆ live G c := by
  intro x hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, inUse_of_mem hx⟩

lemma arc_of_mem (he : Sum.inl (some e) ∈ K G c a H) : G.arc e.1 e.2 :=
  inUse_of_mem he

lemma legal_append_iff : LegalFrom G c a S (H ++ [x]) ↔
    LegalFrom G c a S H ∧ x ∈ H.foldl (NodeKayles.move (network G c a)) S := by
  induction H generalizing S with
  | nil => simp [LegalFrom]
  | cons y L ih => simp only [List.cons_append, LegalFrom, ih, List.foldl_cons, and_assoc]

lemma legal_snoc (hl : Legal G c a H) (hx : x ∈ K G c a H) :
    Legal G c a (H ++ [x]) :=
  legal_append_iff.mpr ⟨hl,K_sub_remaining G c a H hx⟩

lemma inUse_of_played (hl : Legal G c a H) (hx : x ∈ H) : inUse G c x := by
  induction H using List.reverseRecOn with
  | nil => simp at hx
  | append_singleton L v ih =>
    obtain ⟨hL,hv⟩ := legal_append_iff.mp hl
    rcases List.mem_append.mp hx with h|h
    · exact ih hL h
    · obtain rfl := List.mem_singleton.mp h
      exact (mem_remaining.mp (show x ∈ remaining G c a L from hv)).1

lemma arc_of_record (hl : Legal G c a H) (hf : f ∈ record G H) : G.arc f.1 f.2 :=
  inUse_of_played hl (mem_record.mp hf)

lemma mem_inl : Sum.inl t ∈ K G c a H ↔ Sum.inl t ∈ remaining G c a H := by
  simp [K,core]

lemma mem_intact : i ∈ intact G c S ↔ present G c i ∧
    ∀ k : Fin 68, k.val < lengthOf (weight G c i) → Sum.inr (i,k) ∈ S := by
  simp [intact]

lemma intact_core (G : Input) (c : Fin G.n → Bool) (S : Finset (Vertex G)) :
    intact G c (core G c S) = intact G c S := by
  ext i
  rw [mem_intact]
  constructor
  · rintro ⟨hp,h⟩
    exact mem_intact.mpr ⟨hp,fun k hk => (Finset.mem_filter.mp (h k hk)).1⟩
  · intro hi
    obtain ⟨hp,h⟩ := mem_intact.mp hi
    exact ⟨hp, fun k hk => Finset.mem_filter.mpr ⟨h k hk, hi⟩⟩

lemma mem_path (G : Input) (c : Fin G.n → Bool) (a : Arc G) (H : List (Vertex G))
    (i : Path G) (k : Fin 68) :
    Sum.inr (i,k) ∈ K G c a H ↔
      i ∈ intact G c (K G c a H) ∧ k.val < lengthOf (weight G c i) := by
  constructor
  · intro h
    have hu := inUse_of_mem h
    rw [inUse] at hu
    refine ⟨?_,hu.2⟩
    rw [K,intact_core]
    exact (Finset.mem_filter.mp h).2
  · rintro ⟨hi,hk⟩
    exact (mem_intact.mp hi).2 k hk

lemma intact_live (G : Input) (c : Fin G.n → Bool) :
    intact G c (live G c) = Finset.univ.filter (present G c) := by
  ext i
  simp [mem_intact,live,inUse]
  tauto

lemma K_nil (G : Input) (c : Fin G.n → Bool) (a : Arc G) :
    K G c a [] = live G c := by
  apply Finset.Subset.antisymm (K_sub_live G c a [])
  intro x hx
  apply Finset.mem_filter.mpr
  refine ⟨hx, ?_⟩
  rcases x with t|⟨i,k⟩
  · trivial
  · change i ∈ intact G c (live G c)
    rw [intact_live]
    simp [live,inUse] at hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx.1⟩


noncomputable def cut (G : Input) (S : Finset (Vertex G)) (i : Path G) :=
  S.filter fun x => match x with
    | .inl t => ¬ attached G i t
    | .inr (j,_) => j ≠ i

lemma avoid (hx : inUse G c x) (hy : inUse G c y) :
    (x ≠ y ∧ ¬(network G c a).Adj y x) ↔
      x ≠ y ∧ ¬link G a x y ∧ ¬link G a y x := by
  simp only [network, SimpleGraph.fromRel_adj, hx, hy, true_and, ne_eq]
  constructor
  · rintro ⟨h,n⟩
    exact ⟨h,fun b => n ⟨Ne.symm h, Or.inr b⟩,fun b => n ⟨Ne.symm h, Or.inl b⟩⟩
  · rintro ⟨h,n,m⟩
    exact ⟨h,fun a => a.2.elim m n⟩

lemma actions_avoid (he : G.arc e.1 e.2) (hf : G.arc f.1 f.2) :
    (Sum.inl (some f) ≠ (Sum.inl (some e) : Vertex G) ∧
      ¬(network G c a).Adj (.inl (some e)) (.inl (some f))) ↔
      f.1 ≠ e.1 ∧ f.2 ≠ e.2 := by
  rw [avoid (G:=G) (c:=c) (x:=.inl (some f)) (y:=.inl (some e)) hf he]
  simp only [link, ne_eq, Sum.inl.injEq, Option.some.injEq]
  constructor
  · exact fun h => ⟨fun b => h.2.1 (.inl b),fun b => h.2.1 (.inr b)⟩
  · rintro ⟨h,g⟩
    exact ⟨fun b => h (congrArg Prod.fst b), fun a => a.elim h g,
      fun a => a.elim (Ne.symm h) (Ne.symm g)⟩

lemma survival (hl : Legal G c a H) (he : Sum.inl (some e) ∈ K G c a H) :
    (¬ Departed G (record G H) e.1) ∧ (¬ ∃ f ∈ record G H, f.2 = e.2) := by
  have hu := mem_remaining.mp (mem_inl.mp he)
  have h (f) (hf : f ∈ record G H) : e.1 ≠ f.1 ∧ e.2 ≠ f.2 :=
    (actions_avoid (arc_of_record hl hf) (arc_of_mem he)).mp (hu.2 _ (mem_record.mp hf))
  exact ⟨fun ⟨f,hf,b⟩ => (h f hf).1 b.symm,fun ⟨f,hf,b⟩ => (h f hf).2 b.symm⟩

lemma mem_action (he : Sum.inl (some e) ∈ K G c a H) (f : Arc G) :
    Sum.inl (some f) ∈ K G c a (H ++ [.inl (some e)]) ↔
    Sum.inl (some f) ∈ K G c a H ∧ f.1 ≠ e.1 ∧ f.2 ≠ e.2 := by
  rw [mem_inl,remaining_snoc]
  simp only [NodeKayles.move, Finset.mem_filter, ← mem_inl]
  exact and_congr_right (fun hf => actions_avoid (arc_of_mem he) (arc_of_mem hf))

private lemma independent (hl : Legal G c a H)
    (he : e ∈ record G H) (hf : f ∈ record G H) :
    e = f ∨ e.1 ≠ f.1 ∧ e.2 ≠ f.2 := by
  induction H using List.reverseRecOn with
  | nil => simp [record] at he
  | append_singleton L v ih =>
    obtain ⟨hL,hv⟩ := legal_append_iff.mp hl
    have hL' : Legal G c a L := hL
    have hs : v ∈ remaining G c a L := hv
    simp only [mem_record,List.mem_append,List.mem_singleton] at he hf
    rcases he with h|rfl
    · rcases hf with g|rfl
      · exact ih hL (mem_record.mpr h) (mem_record.mpr g)
      · have b := (actions_avoid (arc_of_record hL' (mem_record.mpr h))
          (arc_of_mem (mem_inl.mpr hs))).mp ((mem_remaining.mp hs).2 _ h)
        exact Or.inr ⟨Ne.symm b.1, Ne.symm b.2⟩
    rcases hf with g|g
    · exact Or.inr ((actions_avoid (arc_of_record hL' (mem_record.mpr g))
        (arc_of_mem (mem_inl.mpr hs))).mp ((mem_remaining.mp hs).2 _ g))
    · exact Or.inl (Option.some.inj (Sum.inl.inj g.symm))

lemma head_inj (hl : Legal G c a H) {e f : Arc G}
    (he : e ∈ record G H) (hf : f ∈ record G H) (h : e.2 = f.2) : e = f :=
  (independent hl he hf).resolve_right fun b => b.2 h

lemma tail_inj (hl : Legal G c a H) {e f : Arc G}
    (he : e ∈ record G H) (hf : f ∈ record G H) (h : e.1 = f.1) : e = f :=
  (independent hl he hf).resolve_right fun b => b.1 h

lemma intact_iff (hl : Legal G c a H) (ht : Sum.inl t ∈ K G c a H)
    (hp : present G c i) (ha : attached G i t) :
    i ∈ intact G c (K G c a H) ↔ ∀ u, Sum.inl u ∈ H → ¬ attached G i u := by
  rw [K,intact_core,mem_intact]
  constructor
  · intro h u hu
    have hk : (0 : Fin 68).val < lengthOf (weight G c i) := by
      unfold lengthOf
      split <;> decide
    have hz := mem_remaining.mp (h.2 0 hk)
    exact ((avoid hz.1 (inUse_of_played hl hu)).mp (hz.2 _ hu)).2.1
  · intro h
    refine ⟨hp, ?_⟩
    intro k hk
    have hz : inUse G c (.inr (i,k)) := ⟨hp,hk⟩
    apply mem_remaining.mpr
    refine ⟨hz, ?_⟩
    intro y hy
    apply (avoid hz (inUse_of_played hl hy)).mpr
    rcases y with u|⟨j,l⟩
    · refine ⟨by simp, h u hy, ?_⟩
      cases u <;> simp [link]
    · have hs := mem_remaining.mp (mem_inl.mp ht)
      have hn : ¬ attached G j t :=
        ((avoid hs.1 (inUse_of_played hl hy)).mp (hs.2 _ hy)).2.2
      have ne : i ≠ j := fun h => hn (h ▸ ha)
      simp [link,ne,Ne.symm ne]


lemma mem_inl_snoc : Sum.inl t ∈ K G c a (H ++ [x]) ↔
    Sum.inl t ∈ K G c a H ∧ Sum.inl t ≠ x ∧ ¬ (network G c a).Adj x (.inl t) := by
  simp only [mem_inl, remaining_snoc, NodeKayles.move, Finset.mem_filter]

private lemma intact_snoc :
    i ∈ intact G c (K G c a (H ++ [x])) ↔
    i ∈ intact G c (K G c a H) ∧ ∀ l : Fin 68, l.val < lengthOf (weight G c i) →
      Sum.inr (i,l) ≠ x ∧ ¬ (network G c a).Adj x (.inr (i,l)) := by
  simp only [K, intact_core, remaining_snoc, mem_intact, NodeKayles.move, Finset.mem_filter]
  exact ⟨fun ⟨hp,h⟩ => ⟨⟨hp,fun l hl => (h l hl).1⟩,fun l hl => (h l hl).2⟩,
    fun ⟨⟨hp,h⟩,g⟩ => ⟨hp, fun l hl => ⟨h l hl,g l hl⟩⟩⟩

private lemma path_avoid_action (hx : inUse G c (.inr (i,k))) (hy : inUse G c (.inl t)) :
    (Sum.inr (i,k) ≠ (Sum.inl t : Vertex G) ∧
      ¬ (network G c a).Adj (.inl t) (.inr (i,k))) ↔ ¬ attached G i t := by
  rw [avoid hx hy]
  cases t <;> simp [link]

lemma intact_inl (hx : Sum.inl t ∈ K G c a H) :
    intact G c (K G c a (H ++ [.inl t])) =
    (intact G c (K G c a H)).filter (fun i => ¬ attached G i t) := by
  ext i
  rw [intact_snoc, Finset.mem_filter]
  apply and_congr_right
  intro hi
  have h (l : Fin 68) (hl : l.val < lengthOf (weight G c i)) :=
    path_avoid_action (a:=a) (inUse_of_mem ((mem_intact.mp hi).2 l hl)) (inUse_of_mem hx)
  have h0 : (0 : Fin 68).val < lengthOf (weight G c i) := by
    unfold lengthOf
    split <;> decide
  exact ⟨fun b => (h 0 h0).mp (b 0 h0),fun b l hl => (h l hl).mpr b⟩

lemma K_inl (hx : Sum.inl t ∈ K G c a H) :
    K G c a (H ++ [.inl t]) =
    NodeKayles.move (network G c a) (K G c a H) (.inl t) := by
  ext v
  rcases v with u|⟨i,l⟩
  · simp only [mem_inl_snoc, NodeKayles.move, Finset.mem_filter]
  · simp only [NodeKayles.move, Finset.mem_filter]
    have eq : Sum.inr (i,l) ∈ K G c a (H ++ [.inl t]) ↔
        Sum.inr (i,l) ∈ K G c a H ∧ ¬ attached G i t := by
      simp only [mem_path, intact_inl hx, Finset.mem_filter]
      rw [and_right_comm]
    rw [eq]
    exact and_congr_right (fun h =>
      (path_avoid_action (inUse_of_mem h) (inUse_of_mem hx)).symm)

lemma intact_inr (hx : Sum.inr (i,k) ∈ K G c a H) :
    intact G c (K G c a (H ++ [.inr (i,k)])) = (intact G c (K G c a H)).erase i := by
  ext j
  rw [intact_snoc, Finset.mem_erase, and_comm (a:=j ≠ i)]
  apply and_congr_right
  intro hj
  constructor
  · intro h he
    subst j
    exact (h k ((mem_path G c a H i k).mp hx).2).1 rfl
  · intro h l hl
    rw [avoid (inUse_of_mem ((mem_intact.mp hj).2 l hl)) (inUse_of_mem hx)]
    simp [link,h,Ne.symm h]

lemma K_inr (hx : Sum.inr (i,k) ∈ K G c a H) :
    K G c a (H ++ [.inr (i,k)]) = cut G (K G c a H) i := by
  ext v
  rcases v with t|⟨j,l⟩
  · simp only [mem_inl_snoc, cut, Finset.mem_filter]
    apply and_congr_right
    intro ht
    rw [avoid (inUse_of_mem ht) (inUse_of_mem hx)]
    cases t <;> simp [link]
  · simp only [cut, Finset.mem_filter, mem_path, intact_inr hx, Finset.mem_erase]
    rw [and_assoc, and_comm]

end Lax366914Proofs.Core
