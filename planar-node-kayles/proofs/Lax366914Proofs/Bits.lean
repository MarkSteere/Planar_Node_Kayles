import Lax366914.Identity
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Nat.Bitwise

namespace Lax366914Proofs.Bits

def high (b : ℕ) : Prop := b = 0 ∨ b = 4 ∨ b = 8 ∨ b = 12

theorem add_low {b r : ℕ} (hb : high b) (hr : r ≤ 2) :
    b ^^^ r = b + r := by
  rcases hb with rfl | rfl | rfl | rfl <;> interval_cases r <;> rfl

theorem cancel {b u v : ℕ} (h : b ^^^ u = b ^^^ v) : u = v := by
  have h' := congrArg (fun t => b ^^^ t) h
  simpa only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] using h'

theorem changes {b d u v : ℕ} (hd : high d) (hne : d ≠ 0) (hu : u ≤ 2) (hv : v ≤ 2) :
    (b ^^^ d) ^^^ u ≠ b ^^^ v := by
  rw [Nat.xor_assoc]
  intro h
  have h' := cancel h
  rw [add_low hd hu] at h'
  unfold high at hd
  omega

theorem cut_changes {b w u v q : ℕ} (hw : w = 4 ∨ w = 8)
    (hu : u ≤ 2) (hv : v ≤ 2) (hq : q < w) :
    ((b ^^^ w) ^^^ u) ^^^ q ≠ b ^^^ v := by
  rw [Nat.xor_assoc b w u, Nat.xor_assoc b]
  intro h
  have h' := cancel h
  have he : w ^^^ u = v ^^^ q := by
    rw [← h', Nat.xor_assoc _ q q, Nat.xor_self, Nat.xor_zero]
  rw [add_low (by unfold high; omega) hu] at he
  have hsmall : v ^^^ q < w := by
    rcases hw with rfl | rfl <;> interval_cases v <;> interval_cases q <;> decide
  omega

theorem reply {b u v w : ℕ} (hw : w = 4 ∨ w = 8) (hu : u ≤ 2) (hv : v ≤ 2) :
    u ^^^ v < w ∧ (b ^^^ v) ^^^ (u ^^^ v) = b ^^^ u := by
  constructor
  · have : u ^^^ v < 4 := by interval_cases u <;> interval_cases v <;> decide
    omega
  · rw [Nat.xor_comm u v, Nat.xor_assoc, ← Nat.xor_assoc v, Nat.xor_self, Nat.zero_xor]

/-- The chosen weight is the leading bit where the smaller value differs
from the total. The lower bits can be supplied by a path option. -/
def leading (b z w : ℕ) : Prop :=
  (b = 4 ∧ w = 4) ∨ (b = 8 ∧ w = 8) ∨ (b = 12 ∧ z < 8 ∧ w = 8) ∨
  (b = 12 ∧ 8 ≤ z ∧ w = 4)

theorem lower {b z w u : ℕ} (hl : leading b z w) (hz : z < b) (hu : u ≤ 2) :
    ∃ q < w, ((b ^^^ w) ^^^ u) ^^^ q = z := by
  refine ⟨((b ^^^ w) ^^^ u) ^^^ z, ?_, ?_⟩
  · rcases hl with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,_,rfl⟩ | ⟨rfl,_,rfl⟩ <;>
      interval_cases u <;> interval_cases z <;> decide
  · rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

end Lax366914Proofs.Bits
