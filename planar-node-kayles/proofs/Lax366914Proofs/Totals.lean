import Lax366914.Charge

/-! Path weights are recorded by two parity bits. The following lemmas
justify splitting the total over disjoint sets, then verify both rounds
of corrections in the initial position. -/

namespace Lax366914Proofs.Charge
open Lax366914 Geography Construction History
open scoped Classical

variable (G : Input) (c : Fin G.n → Bool)

lemma total_cases (S : Finset (Path G)) :
    total G c S = 0 ∨ total G c S = 4 ∨ total G c S = 8 ∨ total G c S = 12 := by
  unfold total
  omega

private lemma parity_add (a b x y : ℕ) :
    4 * ((a + x) % 2) + 8 * ((b + y) % 2) =
    (4 * (a % 2) + 8 * (b % 2)) ^^^ (4 * (x % 2) + 8 * (y % 2)) := by
  rw [Nat.add_mod a x, Nat.add_mod b y]
  have hp (n : ℕ) : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hp a with h|h <;> rw [h] <;>
    rcases hp b with j|j <;> rw [j] <;>
    rcases hp x with k|k <;> rw [k] <;>
    rcases hp y with l|l <;> rw [l] <;> decide

lemma total_union (S T : Finset (Path G)) (hd : Disjoint S T) :
    total G c (S ∪ T) = total G c S ^^^ total G c T := by
  have hu (z : ℕ) :
      ((S ∪ T).filter fun i => weight G c i = z).card =
      (S.filter fun i => weight G c i = z).card + (T.filter fun i => weight G c i = z).card := by
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (hd.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  unfold total
  rw [hu, hu]
  apply parity_add

lemma total_filter (S : Finset (Path G)) (p : Path G → Prop) [DecidablePred p] :
    total G c (S.filter fun i => ¬ p i) = total G c S ^^^ total G c (S.filter p) := by
  have h := total_union G c _ _ (Finset.disjoint_filter_filter_not S S p)
  rw [Finset.filter_union_filter_not_eq] at h
  rw [h, Nat.xor_right_comm, Nat.xor_self, Nat.zero_xor]

lemma weight_cases (i : Path G) : weight G c i = 4 ∨ weight G c i = 8 := by
  have h (b : Bool) : label b = 4 ∨ label b = 8 := by cases b <;> decide
  rcases i with ⟨e,f⟩|v|⟨e,b⟩|b <;> apply h

lemma total_singleton (i : Path G) : total G c {i} = weight G c i := by
  rcases weight_cases G c i with h|h <;> simp [total, Finset.filter_singleton, h]

lemma total_erase (S : Finset (Path G)) (i : Path G) (hi : i ∈ S) :
    total G c (S.erase i) = total G c S ^^^ weight G c i := by
  have h := total_union G c {i} (S.erase i)
    (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase _ _))
  rw [Finset.singleton_union, Finset.insert_erase hi, total_singleton] at h
  rw [h, Nat.xor_right_comm, Nat.xor_self, Nat.zero_xor]

private noncomputable def bitPaths (tag : Bool → Path G) (z : ℕ) : Finset (Path G) :=
  (if hasBit z false then {tag false} else ∅) ∪
  (if hasBit z true then {tag true} else ∅)

private lemma mem_bitPaths (tag : Bool → Path G) (z : ℕ) (i : Path G) :
    i ∈ bitPaths G tag z ↔ ∃ b, i = tag b ∧ hasBit z b := by
  unfold bitPaths
  split <;> split <;> simp_all [Bool.exists_bool]

private lemma total_bits (tag : Bool → Path G) (z : ℕ)
    (hw : ∀ b, weight G c (tag b) = label b)
    (hz : z = 0 ∨ z = 4 ∨ z = 8 ∨ z = 12) :
    total G c (bitPaths G tag z) = z := by
  have hne : tag false ≠ tag true := by
    intro he
    have h := congrArg (weight G c) he
    rw [hw, hw] at h
    contradiction
  have hd : Disjoint (if hasBit z false then ({tag false} : Finset (Path G)) else ∅)
      (if hasBit z true then ({tag true} : Finset (Path G)) else ∅) := by
    split <;> split <;> simp [hne]
  unfold bitPaths
  rw [total_union _ _ _ _ hd]
  have he : total G c ∅ = 0 := by simp [total]
  rcases hz with rfl|rfl|rfl|rfl <;>
    simp +decide [hasBit, he, total_singleton, hw, label]

private lemma intact_live_eq :
    intact G c (live G c) = Finset.univ.filter (present G c) := by
  ext i
  simp [intact, live, inUse]
  grind

private lemma balance_paths :
    (intact G c (live G c)).filter (fun i => attached G i none) =
      bitPaths G (fun b => .inr (.inr (.inr b))) (imbalance G c) := by
  rw [intact_live_eq]
  ext i
  rw [mem_bitPaths, Finset.mem_filter, Finset.mem_filter]
  rcases i with ⟨e,f⟩|v|⟨e,b⟩|b <;> simp [present, attached]

lemma balance :
    total G c ((intact G c (live G c)).filter fun i => attached G i none) = imbalance G c := by
  rw [balance_paths]
  apply total_bits _ _ _ _ (fun b => rfl)
  apply total_cases

lemma B_live : B G c (live G c) = 0 := by
  have h : (intact G c (live G c)).filter (fun i => ¬ attached G i none) =
      Finset.univ.filter (beforeBalance G c) := by
    rw [intact_live_eq]
    ext i
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    rcases i with ⟨e,f⟩|v|⟨e,b⟩|b <;> simp [present, beforeBalance, attached, basic]
  have ht := total_filter G c (intact G c (live G c)) (fun i => attached G i none)
  rw [h, balance] at ht
  change imbalance G c = B G c (live G c) ^^^ imbalance G c at ht
  have eq := congrArg (fun z => z ^^^ imbalance G c) ht
  simpa [Nat.xor_assoc] using eq.symm

private lemma correction_cases (e : Arc G) :
    correction G c e = 0 ∨ correction G c e = 4 ∨
    correction G c e = 8 ∨ correction G c e = 12 := by
  unfold correction desired
  rcases total_cases G c (Finset.univ.filter (fun i => basic G i ∧ attached G i (some e)))
    with h|h|h|h <;> rw [h] <;> split <;> cases c e.1 <;> decide

lemma charge_live (e : Arc G) (he : G.arc e.1 e.2) :
    charge G c (live G c) e = desired G c e := by
  let A := Finset.univ.filter (fun i => basic G i ∧ attached G i (some e))
  let tag : Bool → Path G := fun b => .inr (.inr (.inl (e, b)))
  let D := bitPaths G tag (correction G c e)
  have hd : Disjoint A D := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hD
    obtain ⟨b,rfl,_⟩ := (mem_bitPaths G tag (correction G c e) i).mp hD
    exact (Finset.mem_filter.mp hi).2.1
  have hs : (intact G c (live G c)).filter (fun i => attached G i (some e)) = A ∪ D := by
    rw [intact_live_eq]
    ext i
    unfold D A
    rw [Finset.mem_union, mem_bitPaths, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    rcases i with ⟨x,y⟩|v|⟨x,b⟩|b <;>
      simp [present, attached, tag, basic, beforeBalance]
    by_cases hx : x = e
    · subst x
      cases b <;> simp [he]
    · simp [hx, Ne.symm hx]
  unfold charge
  rw [hs, total_union _ _ _ _ hd,
      total_bits G c tag (correction G c e) (fun b => rfl) (correction_cases G c e)]
  change total G c A ^^^ (total G c A ^^^ desired G c e) = _
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

end Lax366914Proofs.Charge
