import Lax366914Proofs.Home

/-! All intermediate labels belong to one finite type. Extra labels are used only
at original source positions that have no designated action or transition. -/

namespace Lax366914Proofs.Build

open Lax366914 Geography Construction Lax366914Proofs.Homes
open scoped Classical

abbrev Slot (G : Input) := Vertex G ⊕ Fin G.n
variable {G : Input}

def A (e : Arc G) : Slot G := .inl (.inl (some e))
def T (i o : Arc G) : Slot G := .inl (.inr (.inl (i,o),0))
def R (v : Fin G.n) : Slot G := .inl (.inr (.inr (.inl v),0))

def Through (G : Input) (v : Fin G.n) (p : Arc G × Arc G) : Prop :=
  p.1 ∈ incoming G v ∧ p.2 ∈ outgoing G v ∧ p.1 ≠ p.2.swap

noncomputable def X (h : Home G) (v : Fin G.n) : Slot G :=
  if Conflict G v then A (G := G) (h.home v)
  else if hp : ∃ p, Through G v p then T (G := G) hp.choose.1 hp.choose.2
  else .inr v

theorem X_conflict (h : Home G) {v} (hv : Conflict G v) :
    X h v = A (G := G) (h.home v) := by simp [X,hv]

theorem X_action (h : Home G) {v e} :
    X h v = A (G := G) e ↔ Conflict G v ∧ h.home v = e := by
  by_cases hv : Conflict G v
  · simp [X,hv,A]
  · unfold X
    rw [if_neg hv]
    split <;> simp [T,A,hv]

theorem X_transition (h : Home G) {v i o} (he : X h v = T (G := G) i o) :
    ¬ Conflict G v ∧ Through G v (i,o) := by
  unfold X at he
  split at he
  · cases he
  next hv =>
    split at he
    next hp =>
      simp only [T, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at he
      obtain ⟨⟨rfl,rfl⟩,_⟩ := he
      exact ⟨hv,hp.choose_spec⟩
    next => cases he

theorem X_ordinary (hG : Valid G) (h : Home G) {v i o} (hn : ¬ Conflict G v)
    (hi : i ∈ incoming G v) (ho : o ∈ outgoing G v) (hne : i ≠ o.swap) :
    X h v = T (G := G) i o := by
  have hp : ∃ p, Through G v p := ⟨(i,o),hi,ho,hne⟩
  obtain ⟨hb,hc⟩ := hG.2.2.1 v
  have hn0 := hn
  unfold Conflict at hn0
  have hu : (incoming G v).card ≤ 1 := by rw [card_incoming]; omega
  have hw : (outgoing G v).card ≤ 1 := by rw [card_outgoing]; omega
  have hu' := Finset.card_le_one.mp hu _ hp.choose_spec.1 _ hi
  have hw' := Finset.card_le_one.mp hw _ hp.choose_spec.2.1 _ ho
  rw [X,if_neg hn,dif_pos hp,hu',hw']

theorem X_injective (_hG : Valid G) (h : Home G) : Function.Injective (X h) := by
  intro u v he
  by_cases hc : Conflict G v
  · rw [X_conflict h hc] at he
    obtain ⟨hu,he'⟩ := (X_action h).mp he
    exact h.inj hu hc he'
  by_cases hp : ∃ p, Through G v p
  · have hv : X h v = T (G := G) hp.choose.1 hp.choose.2 := by
      rw [X,if_neg hc,dif_pos hp]
    exact (mem_incoming.mp (X_transition h (he.trans hv)).2.1).2.symm.trans
      (mem_incoming.mp hp.choose_spec.1).2
  have hv : X h v = .inr v := by rw [X,if_neg hc,dif_neg hp]
  have h' := he.trans hv
  unfold X at h'
  split at h'
  · cases h'
  split at h'
  · cases h'
  exact Sum.inr.inj h'

end Lax366914Proofs.Build
