import Lax366914Proofs.SG
import Lax366914Proofs.Bits
import Lax366914Proofs.Core
import Lax366914Proofs.Totals
import Lax366914.Charge

namespace Lax366914Proofs.Support

open Lax366914 Geography Construction History Restricted Core
open scoped Classical
variable {G : Input} {c : Fin G.n → Bool} {a : Arc G} {H : List (Vertex G)}
  {e : Arc G} {i : Path G}

/-- Some intact path carries the bit at which the smaller target
first differs from the total, counting from the most significant bit. -/
lemma select_path (G : Input) (c : Fin G.n → Bool) (S : Finset (Vertex G))
    (z : ℕ) (hz : z < B G c S) :
    ∃ i ∈ intact G c S, Bits.leading (B G c S) z (weight G c i) := by
  let T := intact G c S
  have h4 (h : B G c S = 4 ∨ B G c S = 12) : ∃ i ∈ T, weight G c i = 4 := by
    have hp : 0 < (T.filter fun i => weight G c i = 4).card := by
      unfold B total at h
      unfold T
      omega
    obtain ⟨j,hj⟩ := Finset.card_pos.mp hp
    exact ⟨j, Finset.mem_filter.mp hj⟩
  have h8 (h : B G c S = 8 ∨ B G c S = 12) : ∃ i ∈ T, weight G c i = 8 := by
    have hp : 0 < (T.filter fun i => weight G c i = 8).card := by
      unfold B total at h
      unfold T
      omega
    obtain ⟨j,hj⟩ := Finset.card_pos.mp hp
    exact ⟨j, Finset.mem_filter.mp hj⟩
  have hb : Bits.high (B G c S) := Charge.total_cases G c _
  rcases hb with b | b | b | b
  · omega
  · obtain ⟨i,hi,hw⟩ := h4 (.inl b)
    exact ⟨i,hi,.inl ⟨b,hw⟩⟩
  · obtain ⟨i,hi,hw⟩ := h8 (.inl b)
    exact ⟨i,hi,.inr (.inl ⟨b,hw⟩)⟩
  · by_cases h : z < 8
    · obtain ⟨i,hi,hw⟩ := h8 (.inr b)
      exact ⟨i,hi,.inr (.inr (.inl ⟨b,h,hw⟩))⟩
    · obtain ⟨i,hi,hw⟩ := h4 (.inr b)
      exact ⟨i,hi,.inr (.inr (.inr ⟨b,Nat.le_of_not_lt h,hw⟩))⟩

private lemma previous (he : Sum.inl (some e) ∈ K G c a H) (f : Arc G)
    (hf : Supported G (K G c a (H ++ [.inl (some e)]))
      (record G (H ++ [.inl (some e)])) f) (hne : f.1 ≠ e.2) :
    Supported G (K G c a H) (record G H) f := by
  refine ⟨((mem_action he f).mp hf.1).1, ?_⟩
  have h := hf.2
  rw [record_some] at h
  rcases h with hs | ⟨d,hd,hd'⟩
  · exact .inl hs
  rcases Finset.mem_insert.mp hd with rfl | hd
  · exact (hne hd'.symm).elim
  exact .inr ⟨d,hd,hd'⟩

/-- An inadmissible child must have an exit at the new head. The old
tail could not have been supported, since all its exits are gone. -/
private lemma bad_exit (had : Admissible G c a H) (he : Sum.inl (some e) ∈ K G c a H)
    (bad : ¬ Admissible G c a (H ++ [.inl (some e)])) :
    (¬ Entered G (record G H) e.1) ∧
    ∃ f : Arc G, Sum.inl (some f) ∈ K G c a (H ++ [.inl (some e)]) ∧ f.1 = e.2 := by
  constructor
  · intro hent
    have all (f : Arc G) (hf : Supported G (K G c a (H ++ [.inl (some e)]))
        (record G (H ++ [.inl (some e)])) f) : f.1 = e.2 := by
      by_contra hne
      exact ((mem_action he f).mp hf.1).2.1
        (had f e (previous he f hf hne) ⟨he,hent⟩)
    exact bad fun f t hf ht => (all f hf).trans (all t ht).symm
  · by_contra hn
    apply bad
    intro f t hf ht
    exact had f t (previous he f hf (fun h => hn ⟨f,hf.1,h⟩))
      (previous he t ht (fun h => hn ⟨t,ht.1,h⟩))

/-- The surviving exit witnesses the intact reply path. Its weight
equals the charge just removed by the premature action. -/
lemma bad_path (hv : Valid G) (hc : Bipartition G c) (ha : StartArc G a)
    (hl : Legal G c a H) (had : Admissible G c a H)
    (he : Sum.inl (some e) ∈ K G c a H)
    (bad : ¬ Admissible G c a (H ++ [.inl (some e)])) :
    Sum.inr (Sum.inl e.2) ∈ intact G c (K G c a (H ++ [.inl (some e)])) ∧
    charge G c (K G c a H) e = weight G c (.inr (.inl e.2)) := by
  obtain ⟨hn,f,hf,ht⟩ := bad_exit had he bad
  have hL := legal_snoc hl he
  have hex := arc_of_mem hf
  have hdep : ¬ Departed G (record G (H ++ [.inl (some e)])) e.2 := by
    rw [← ht]
    exact (survival hL hf).1
  have harc := arc_of_mem he
  constructor
  · have hp : present G c (.inr (.inl e.2)) := by
      exact ⟨⟨e.1, harc⟩, ⟨f.2, ht ▸ hex⟩⟩
    apply (intact_iff hL hf hp (by exact ht)).mpr
    rintro (_|u) hu ha'
    · exact ha'
    · exact hdep ⟨u,mem_record.mpr hu,ha'⟩
  · have hd : ¬ Departed G (record G H) e.2 := by
      rintro ⟨d,hd,hh⟩
      rw [record_some] at hdep
      exact hdep ⟨d,Finset.mem_insert_of_mem hd,hh⟩
    rw [Lax366914.Charge.formula G c a hv hc ha H hl e he, if_neg hn, if_neg hd, Nat.xor_zero]
    have diff := hc _ _ harc
    change label (c e.1) = label (!(c e.2))
    cases h1 : c e.1 <;> cases h2 : c e.2 <;> simp_all only [Bool.not_false,
      Bool.not_true, ne_eq, not_true_eq_false]

/-- A move that erases pieces but records no new action cannot create
a second supported tail. -/
private lemma shrink {J : List (Vertex G)} (had : Admissible G c a H)
    (hs : K G c a J ⊆ K G c a H) (hr : record G J = record G H) :
    Admissible G c a J := by
  intro e f he hf
  rw [hr] at he hf
  exact had e f ⟨hs he.1, he.2⟩ ⟨hs hf.1, hf.2⟩

lemma adm_none (had : Admissible G c a H) (hd : Sum.inl none ∈ K G c a H) :
    Admissible G c a (H ++ [.inl none]) := by
  apply shrink had _ (record_none G H)
  rw [K_inl hd]
  exact SG.move_sub _ _ _

lemma adm_cut {k : Fin 68} (had : Admissible G c a H)
    (hk : Sum.inr (i,k) ∈ K G c a H) : Admissible G c a (H ++ [.inr (i,k)]) := by
  apply shrink had _ (record_inr G H i k)
  rw [K_inr hk]
  exact Finset.filter_subset _ _

lemma reply_cut {k : Fin 68} (had : Admissible G c a H)
    (he : Sum.inl (some e) ∈ K G c a H)
    (hk : Sum.inr (Sum.inr (Sum.inl e.2), k) ∈ K G c a (H ++ [.inl (some e)])) :
    Admissible G c a ((H ++ [.inl (some e)]) ++ [.inr (.inr (.inl e.2), k)]) := by
  intro f t hf ht
  rw [K_inr hk,record_inr] at hf ht
  exact had f t
    (previous he f ⟨(Finset.mem_filter.mp hf.1).1,hf.2⟩ (Finset.mem_filter.mp hf.1).2)
    (previous he t ⟨(Finset.mem_filter.mp ht.1).1,ht.2⟩ (Finset.mem_filter.mp ht.1).2)

lemma cut_lt {k : Fin 68} (hk : Sum.inr (i,k) ∈ K G c a H) :
    (K G c a (H ++ [.inr (i,k)])).card < (K G c a H).card := by
  rw [K_inr hk]
  apply Finset.card_lt_card
  refine ⟨Finset.filter_subset _ _, fun h => ?_⟩
  exact ((Finset.mem_filter.mp (h hk)).2 : i ≠ i) rfl

lemma action_B (he : Sum.inl (some e) ∈ K G c a H) :
    B G c (K G c a (H ++ [.inl (some e)])) =
      B G c (K G c a H) ^^^ charge G c (K G c a H) e := by
  unfold B charge
  rw [intact_inl he]
  exact Charge.total_filter G c _ (fun j => attached G j (some e))

lemma cut_B {k : Fin 68} (hk : Sum.inr (i,k) ∈ K G c a H) :
    B G c (K G c a (H ++ [.inr (i,k)])) =
      B G c (K G c a H) ^^^ weight G c i := by
  unfold B
  rw [intact_inr hk]
  exact Charge.total_erase G c _ i ((mem_path G c a H i k).mp hk).1

end Lax366914Proofs.Support
