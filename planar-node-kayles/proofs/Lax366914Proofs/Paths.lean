import Lax366914.Paths
import Lax366914Proofs.SG

namespace Lax366914Proofs.Paths

open Lax366914.NodeKayles Lax366914.Paths SimpleGraph

/-- A contiguous interval of the path, with upper endpoint excluded. -/
private def segment (n a b : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun x => a ≤ x.val ∧ x.val < b

private theorem segment_value {n a b : ℕ} (hb : b ≤ n) :
    value (pathGraph n) (segment n a b) = p (b - a) := by
  let f : Fin (b - a) → Fin n := fun x => ⟨a + x.val, by omega⟩
  symm
  refine SG.value_iso (pathGraph (b - a)) (pathGraph n) Finset.univ
    (segment n a b) f ?_ ?_ ?_ ?_
  · intro x _
    simp only [segment, Finset.mem_filter, Finset.mem_univ, true_and, f]
    omega
  · intro x _ y _ h
    simp only [f, Fin.mk.injEq] at h
    omega
  · intro y hy
    simp only [segment, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨⟨y.val - a, by omega⟩, Finset.mem_univ _, ?_⟩
    apply Fin.ext
    simp only [f]
    omega
  · intro x _ y _
    simp only [pathGraph_adj, f]
    omega

/--
---
conclusion: Lax366914.Paths.recurrence
---
Removing the chosen vertex and both neighbors leaves the two disjoint
intervals below. Translation identifies each interval with a full path.
-/
theorem recurrence (n : ℕ) :
    (∀ i : Fin n,
      value (pathGraph n) (move (pathGraph n) Finset.univ i) =
        p (i.val - 1) ^^^ p (n - i.val - 2)) ∧
    p n = Lax783278.Grundy.mex (Q n) := by
  refine ⟨?_, SG.value_eq_mex (pathGraph n) Finset.univ⟩
  intro i
  let S := segment n 0 (i.val - 1)
  let T := segment n (i.val + 2) n
  have split : move (pathGraph n) Finset.univ i = S ∪ T := by
    ext j
    simp only [move, Finset.mem_filter, Finset.mem_univ, true_and, pathGraph_adj,
      Finset.mem_union, S, T, segment]
    omega
  have hd : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    simp only [segment, S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    omega
  have ha : ∀ x ∈ S, ∀ y ∈ T, ¬ (pathGraph n).Adj x y := by
    intro x hx y hy
    simp only [segment, S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    rw [pathGraph_adj]
    omega
  rw [split, SG.value_union (pathGraph n) S T hd ha]
  dsimp only [S, T]
  rw [segment_value (show i.val - 1 ≤ n by omega), segment_value (le_refl n),
    Nat.sub_zero, Nat.sub_sub]

/-- The digits of the table in Lemma 3, including an implicit leading zero. -/
private def entry (n : ℕ) : ℕ :=
  (112031103_3224052233_0113021104_5274011203_1103322445_5233011302_110453748 / 10 ^ (68 - n)) % 10

private def optionDigit (n i : ℕ) : ℕ :=
  entry (i - 1) ^^^ entry (n - i - 2)

/- Directly check that each candidate is absent and every smaller number
occurs. The bounds are finite, and the Lean kernel checks the computation. -/
private theorem verify :
    ∀ n : Fin 69,
      (∀ i : Fin n.val, optionDigit n i ≠ entry n) ∧
      (∀ z : Fin (entry n), ∃ i : Fin n.val, optionDigit n i = z.val) := by
  decide +kernel

private theorem option_mem {n z : ℕ} (ih : ∀ k < n, p k = entry k) :
    z ∈ Q n ↔ ∃ i : Fin n, optionDigit n i = z := by
  have hk (i : Fin n) :
      value (pathGraph n) (move (pathGraph n) Finset.univ i) = optionDigit n i := by
    rw [(recurrence n).1 i, ih (i.val - 1) (by omega), ih (n - i.val - 2) (by omega)]
    rfl
  simp only [Q, options, Finset.mem_image, Finset.mem_univ, true_and, hk]

/-- Every digit is forced by the preceding digits via the mex rule. -/
private theorem entry_correct (n : ℕ) (hn : n ≤ 68) : p n = entry n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hm : ∀ z, z ∈ Q n ↔ ∃ i : Fin n, optionDigit n i = z :=
      fun _ => option_mem fun k hk => ih k hk (by omega)
    obtain ⟨missing, smaller⟩ := verify ⟨n, by omega⟩
    rw [(recurrence n).2]
    apply SG.mex_eq
    · intro hmem
      obtain ⟨i, hi⟩ := (hm _).mp hmem
      exact missing i hi
    · intro k hk
      exact (hm _).mpr (smaller ⟨k, hk⟩)

private theorem exact_range (n w : ℕ) (hn : n ≤ 68) (hw : entry n = w)
    (upper : ∀ i : Fin n, optionDigit n i < w) : Q n = Finset.range w ∧ p n = w := by
  have hp := (entry_correct n hn).trans hw
  refine ⟨?_, hp⟩
  ext z
  rw [Finset.mem_range]
  constructor
  · intro hz
    obtain ⟨i, hi⟩ := (option_mem (n := n) (z := z)
      (fun k hk => entry_correct k (by omega))).mp hz
    exact hi ▸ upper i
  · intro hz
    apply SG.mem_of_lt_mex
    rwa [← (recurrence n).2, hp]

/--
---
conclusion: Lax366914.Paths.path13
---
The verified digit at 13 is 4. All thirteen moves give values below 4.
-/
theorem path13 : Q 13 = Finset.range 4 ∧ p 13 = 4 :=
  exact_range 13 4 (by decide) (by decide) (by decide +kernel)

/--
---
conclusion: Lax366914.Paths.path68
---
The verified digit at 68 is 8. All sixty-eight moves give values below 8.
-/
theorem path68 : Q 68 = Finset.range 8 ∧ p 68 = 8 :=
  exact_range 68 8 (by decide) (by decide) (by decide +kernel)

end Lax366914Proofs.Paths
