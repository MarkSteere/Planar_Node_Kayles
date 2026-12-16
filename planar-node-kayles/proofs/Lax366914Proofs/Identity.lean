import Lax366914.Identity
import Lax366914.Restriction
import Lax366914Proofs.Support
import Lax366914Proofs.Cut
import Lax366914Proofs.Charge
import Lax366914Proofs.Restriction

namespace Lax366914Proofs.Value

open Lax366914 Geography Construction History Restricted Core Support
open scoped Classical

variable {G : Input} {c : Fin G.n → Bool} {a : Arc G}
  {H : List (Vertex G)} {i : Path G} {e : Arc G}

private def Formula (G : Input) (c : Fin G.n → Bool) (a : Arc G) (H : List (Vertex G)) :=
  NodeKayles.value (network G c a) (K G c a H) =
    B G c (K G c a H) ^^^ g G c a (K G c a H)

private def Below (G : Input) (c : Fin G.n → Bool) (a : Arc G) (n : ℕ) :=
  ∀ J : List (Vertex G), (K G c a J).card < n →
    Legal G c a J → Admissible G c a J → Formula G c a J

private noncomputable def after (G : Input) (c : Fin G.n → Bool) (a : Arc G)
    (H : List (Vertex G)) (x : Vertex G) :=
  NodeKayles.value (network G c a) (NodeKayles.move (network G c a) (K G c a H) x)

variable (hv : Valid G) (hc : Bipartition G c) (ha : StartArc G a)

/- A single smaller core suffices for all sites of the chosen path.
This also applies when the history before the cut is inadmissible. -/
include hv hc ha in
private lemma path_options {n : ℕ} (ih : Below G c a n)
    (hs : (K G c a H).card ≤ n) (hl : Legal G c a H)
    (hi : i ∈ intact G c (K G c a H))
    (had : ∀ k : Fin 68, Sum.inr (i,k) ∈ K G c a H →
      Admissible G c a (H ++ [.inr (i,k)])) :
    ∃ u ≤ 2,
    (∀ k : Fin 68, k.val < lengthOf (weight G c i) →
      ∃ q < weight G c i, after G c a H (.inr (i,k)) =
        ((B G c (K G c a H) ^^^ weight G c i) ^^^ u) ^^^ q) ∧
    (∀ q < weight G c i, ∃ k : Fin 68, k.val < lengthOf (weight G c i) ∧
      after G c a H (.inr (i,k)) = ((B G c (K G c a H) ^^^ weight G c i) ^^^ u) ^^^ q) := by
  have hz : Sum.inr (i,(0 : Fin 68)) ∈ K G c a H :=
    (mem_path G c a H i 0).mpr ⟨hi, by unfold lengthOf; split <;> decide⟩
  have hL := legal_snoc hl hz
  have hA := had 0 hz
  have hv0 := ih _ (lt_of_lt_of_le (cut_lt hz) hs) hL hA
  unfold Formula at hv0
  rw [cut_B hz] at hv0
  refine ⟨_,Restriction.bound G c a hv hc ha _ hL hA, ?_, ?_⟩
  · intro k hk
    obtain ⟨q,hq,he⟩ := (Cut.options G c a H i hi).1 k hk
    have hx := (mem_path G c a H i k).mpr ⟨hi,hk⟩
    rw [K_inr hx, ← K_inr hz, hv0] at he
    exact ⟨q,hq,he⟩
  · intro q hq
    obtain ⟨k,hk,he⟩ := (Cut.options G c a H i hi).2 q hq
    have hx := (mem_path G c a H i k).mpr ⟨hi,hk⟩
    rw [K_inr hx, ← K_inr hz, hv0] at he
    exact ⟨k,hk,he⟩

private lemma inl_lt {t : Option (Arc G)} (ht : Sum.inl t ∈ K G c a H) :
    (K G c a (H ++ [.inl t])).card < (K G c a H).card := by
  rw [K_inl ht]
  exact SG.move_lt _ _ _ ht

/- With two supported tails the induction hypothesis is unavailable
until a reply on the new tail removes all its remaining exits. -/
include hv hc ha in
private lemma premature (ih : Below G c a (K G c a H).card)
    (hl : Legal G c a H) (had : Admissible G c a H)
    (he : Sum.inl (some e) ∈ K G c a H)
    (bad : ¬ Admissible G c a (H ++ [.inl (some e)])) :
    after G c a H (.inl (some e)) ≠ B G c (K G c a H) ^^^ g G c a (K G c a H) := by
  obtain ⟨hi,hw⟩ := bad_path hv hc ha hl had he bad
  obtain ⟨u,hu,_,reach⟩ := path_options hv hc ha ih (inl_lt he).le
      (legal_snoc hl he) hi (fun _ hk => reply_cut had he hk)
  obtain ⟨hq,heq⟩ := Bits.reply (b := B G c (K G c a H))
    (Charge.weight_cases G c (.inr (.inl e.2))) (Restriction.bound G c a hv hc ha H hl had) hu
  obtain ⟨k,hk,hval⟩ := reach _ hq
  rw [action_B he, hw, Nat.xor_assoc (B G c (K G c a H)), Nat.xor_self,
    Nat.xor_zero, heq] at hval
  have hx := (mem_path G c a _ _ k).mpr ⟨hi,hk⟩
  intro eq
  unfold after at eq
  rw [← K_inl he] at eq
  exact SG.value_ne (network G c a) _ _ hx (hval.trans eq.symm)

private lemma regular (ih : Below G c a (K G c a H).card)
    (hl : Legal G c a H) (he : Sum.inl (some e) ∈ K G c a H)
    (had : Admissible G c a (H ++ [.inl (some e)])) :
    after G c a H (.inl (some e)) =
      (B G c (K G c a H) ^^^ charge G c (K G c a H) e) ^^^
      g G c a (NodeKayles.move (network G c a) (K G c a H) (.inl (some e))) := by
  have h := ih _ (inl_lt he) (legal_snoc hl he) had
  unfold Formula at h
  rw [action_B he, K_inl he] at h
  exact h

include hv hc ha in
private lemma exclude (ih : Below G c a (K G c a H).card)
    (hl : Legal G c a H) (had : Admissible G c a H) (x : Vertex G)
    (hx : x ∈ K G c a H) :
    after G c a H x ≠ B G c (K G c a H) ^^^ g G c a (K G c a H) := by
  have hg := Restriction.bound G c a hv hc ha H hl had
  rcases x with (_|e)|⟨i,k⟩
  · -- The extra vertex removes the nonzero initial imbalance.
    have ne : imbalance G c ≠ 0 := inUse_of_mem hx
    have hL := legal_snoc hl hx
    have hA := adm_none had hx
    have hb : B G c (K G c a (H ++ [.inl none])) =
        B G c (K G c a H) ^^^ imbalance G c := by
      unfold B
      rw [intact_inl hx,Charge.total_filter G c _ (fun j => attached G j none),
        Charge.balance_K G c a H hl hx]
    have val := ih _ (inl_lt hx) hL hA
    unfold Formula at val
    unfold after
    rw [← K_inl hx, val, hb]
    exact Bits.changes (Charge.total_cases G c _) ne
      (Restriction.bound G c a hv hc ha _ hL hA) hg
  · -- For an action first separate the child with two supported tails.
    by_cases had' : Admissible G c a (H ++ [.inl (some e)])
    · rw [regular ih hl hx had']
      by_cases hzero : charge G c (K G c a H) e = 0
      · rw [hzero,Nat.xor_zero]
        intro h
        have he : e ∈ choices G c (K G c a H) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx,hzero⟩
        have heq := Bits.cancel h
        rw [Restrict.g_eq_mex G c a (K G c a H)] at heq
        exact SG.mex_not_mem ((choices G c (K G c a H)).image fun f =>
          g G c a (NodeKayles.move (network G c a) (K G c a H) (.inl (some f))))
          (Finset.mem_image.mpr ⟨e,he,heq⟩)
      · have hg' := Restriction.bound G c a hv hc ha _ (legal_snoc hl hx) had'
        rw [K_inl hx] at hg'
        exact Bits.changes (Charge.total_cases G c _) hzero hg' hg
    · exact premature hv hc ha ih hl had hx had'
  · -- A cut changes the path's high bit. The fragments cannot restore it.
    obtain ⟨hi,hk⟩ := (mem_path G c a H i k).mp hx
    obtain ⟨u,hu,opts,_⟩ := path_options hv hc ha ih le_rfl hl hi
      (fun _ h => adm_cut had h)
    obtain ⟨q,hq,eq⟩ := opts k hk
    rw [eq]
    exact Bits.cut_changes (Charge.weight_cases G c i) hu hg hq

include hv hc ha in
private lemma supply (ih : Below G c a (K G c a H).card)
    (hl : Legal G c a H) (had : Admissible G c a H) (z : ℕ)
    (hz : z < B G c (K G c a H) ^^^ g G c a (K G c a H)) :
    ∃ x ∈ K G c a H, after G c a H x = z := by
  by_cases lo : z < B G c (K G c a H)
  · obtain ⟨i,hi,hbit⟩ := select_path G c _ z lo
    obtain ⟨u,hu,_,reach⟩ := path_options hv hc ha ih le_rfl hl hi
      (fun _ h => adm_cut had h)
    obtain ⟨q,hq,eq⟩ := Bits.lower hbit lo hu
    obtain ⟨k,hk,hv'⟩ := reach q hq
    exact ⟨_,(mem_path G c a H i k).mpr ⟨hi,hk⟩,hv'.trans eq⟩
  · have hg := Restriction.bound G c a hv hc ha H hl had
    have hb : Bits.high (B G c (K G c a H)) := Charge.total_cases G c _
    rw [Bits.add_low hb hg] at hz
    have lt : z - B G c (K G c a H) < g G c a (K G c a H) := by omega
    have small : z - B G c (K G c a H) ≤ 2 := by omega
    rw [Restrict.g_eq_mex] at lt
    obtain ⟨e,he,eq⟩ := Finset.mem_image.mp (SG.mem_of_lt_mex lt)
    obtain ⟨hx,hzero⟩ := (Finset.mem_filter.mp he).2
    have hA := (Restriction.preserves G c a hv hc ha H hl had e he).2
    refine ⟨_, hx, ?_⟩
    rw [regular ih hl hx hA,hzero,Nat.xor_zero,eq,Bits.add_low hb small]
    omega

/--
---
conclusion: Lax366914.Identity.core_value
---
Use strong induction on the number of vertices in the current core.
The four cases exclude the predicted XOR from all option values.
The intact paths supply the values below the path total. Charge-zero
actions supply the remaining smaller values. In the inadmissible case
induction is applied only after a reply has restored admissibility.
-/
theorem core_value (G : Input) (c : Fin G.n → Bool) (a : Arc G) :
    Valid G → Bipartition G c → StartArc G a →
    ∀ H : List (Vertex G), Legal G c a H → Admissible G c a H →
      NodeKayles.value (network G c a) (K G c a H) =
        B G c (K G c a H) ^^^ g G c a (K G c a H) := by
  intro hv hc ha H
  change Legal G c a H → Admissible G c a H → Formula G c a H
  induction H using (measure (fun J => (K G c a J).card)).wf.induction with
  | h H ih =>
    intro hl had
    have lower : Below G c a (K G c a H).card := ih
    unfold Formula
    rw [SG.value_eq_mex]
    apply SG.mex_eq
    · intro h
      obtain ⟨x,hx,eq⟩ := Finset.mem_image.mp h
      exact exclude hv hc ha lower hl had x hx eq
    · intro z hz
      exact Finset.mem_image.mpr (supply hv hc ha lower hl had z hz)

end Lax366914Proofs.Value
