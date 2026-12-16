import Lax366914Proofs.Home
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max

/-! Maximizing the number of selected actions belonging to opposite pairs. -/
namespace Lax366914Proofs.Homes

open Lax366914 Geography Construction
open scoped Classical
variable {G : Input} {u v : Fin G.n} {e f : Arc G}

/-- If one conflict arc has a reverse, no other conflict arc there can have one.
Both reverses would consume two places in the other direction. -/
theorem unique_paired_choice (hG : Valid G) (hv : Conflict G v)
    (he : e ∈ choices G v) (hf : f ∈ choices G v)
    (re : G.arc e.2 e.1) (rf : G.arc f.2 f.1) : e = f := by
  have ht := hG.1.2.2 v
  unfold choices at he hf
  split at he
  · rename_i hv'
    rw [if_pos hv'] at hf
    have hle : (incoming G v).card ≤ 1 := by rw [card_incoming]; omega
    have h : e.swap = f.swap := Finset.card_le_one_iff.mp hle
      (mem_incoming.mpr ⟨re,(mem_outgoing.mp he).2⟩)
      (mem_incoming.mpr ⟨rf,(mem_outgoing.mp hf).2⟩)
    exact congrArg Prod.swap h
  · rename_i hv'
    rw [if_neg hv'] at hf
    have hi := hv.resolve_right hv'
    have hle : (outgoing G v).card ≤ 1 := by rw [card_outgoing]; omega
    have h : e.swap = f.swap := Finset.card_le_one_iff.mp hle
      (mem_outgoing.mpr ⟨re,(mem_incoming.mp he).2⟩)
      (mem_outgoing.mpr ⟨rf,(mem_incoming.mp hf).2⟩)
    exact congrArg Prod.swap h

/-- For k conflict vertices, count two incidences per vertex and at most
two per arc. Thus the union contains at least k arcs. -/
private theorem hall (S : Finset {v // Conflict G v}) :
    S.card ≤ (S.biUnion fun v => choices G v.val).card := by
  let U := S.biUnion fun v => choices G v.val
  let r := fun (v : {v // Conflict G v}) (x : Arc G) => x ∈ choices G v.val
  have left : ∀ v ∈ S, 2 ≤ (U.bipartiteAbove r v).card := by
    intro v hv
    rw [← card_choices v.property]
    apply Finset.card_le_card
    intro a ha
    exact (Finset.mem_bipartiteAbove r).mpr ⟨Finset.mem_biUnion.mpr ⟨v,hv,ha⟩,ha⟩
  have right : ∀ a ∈ U, (S.bipartiteBelow r a).card ≤ 2 := by
    intro a _
    apply le_trans _ (show ({a.1,a.2} : Finset (Fin G.n)).card ≤ 2 from Finset.card_le_two)
    refine Finset.card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
    intro v hv
    have hmem := (Finset.mem_bipartiteBelow r).mp hv
    have hends := (mem_incident.mp (choices_subset G v.val hmem.2)).2
    change v.val ∈ ({a.1,a.2} : Finset (Fin G.n))
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact hends.imp Eq.symm Eq.symm
  have h := Finset.card_mul_le_card_mul r left right
  change S.card ≤ U.card
  omega

private abbrev Candidate (G : Input) := {v // Conflict G v} → Arc G

private def Good (m : Candidate G) : Prop :=
  Function.Injective m ∧ ∀ v, m v ∈ choices G v.val

private noncomputable def scoreSet (m : Candidate G) : Finset {v // Conflict G v} :=
  Finset.univ.filter fun v => G.arc (m v).2 (m v).1

private theorem optimal (hG : Valid G) :
    ∃ m : Candidate G, Good m ∧ ∀ (v : {v // Conflict G v}) (e : Arc G), e ∈ choices G v.val → G.arc e.2 e.1 →
      ∃ w, m w = e := by
  let pool := Finset.univ.filter (Good (G := G))
  have hp : pool.Nonempty := by
    obtain ⟨f,hf,hf'⟩ :=
      (Finset.all_card_le_biUnion_card_iff_exists_injective
        (fun v : {v // Conflict G v} => choices G v.val)).mp hall
    exact ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf,hf'⟩⟩
  obtain ⟨m,hm,maximizes⟩ := pool.exists_max_image (fun m => (scoreSet m).card) hp
  have valid := (Finset.mem_filter.mp hm).2
  refine ⟨m,valid,?_⟩
  intro v e he re
  by_contra unused
  have off : ∀ w, m w ≠ e := fun w h => unused ⟨w,h⟩
  have hnot : ¬ G.arc (m v).2 (m v).1 :=
    fun h => off v (unique_paired_choice hG v.property (valid.2 v) he h re)
  let m' : Candidate G := fun w => if w = v then e else m w
  have hm' : Good m' := by
    constructor
    · intro x y h
      by_cases hx : x = v
      · by_cases hy : y = v
        · exact hx.trans hy.symm
        · exact (off y (by simpa [m',hx,hy] using h.symm)).elim
      · by_cases hy : y = v
        · exact (off x (by simpa [m',hx,hy] using h)).elim
        · exact valid.1 (by simpa [m',hx,hy] using h)
    · intro w
      by_cases hw : w = v
      · simpa [m',hw] using he
      · simpa [m',hw] using valid.2 w
  apply (not_lt_of_ge (maximizes m' (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm'⟩)))
  apply Finset.card_lt_card
  constructor
  · intro w hw
    have hwv : w ≠ v := by
      intro h
      subst w
      exact hnot (Finset.mem_filter.mp hw).2
    simpa [scoreSet,m',hwv] using hw
  · intro h
    have hv : v ∈ scoreSet m' := by simp [scoreSet,m',re]
    exact hnot (Finset.mem_filter.mp (h hv)).2

theorem exists_home (hG : Valid G) : Nonempty (Home G) := by
  obtain ⟨m,good,paired⟩ := optimal hG
  let f : Fin G.n → Arc G := fun v => if hv : Conflict G v then m ⟨v,hv⟩ else (v,v)
  have eqn : ∀ v (hv : Conflict G v), f v = m ⟨v,hv⟩ := fun _ hv => dif_pos hv
  refine ⟨⟨f,?_,?_,?_⟩⟩
  · intro v hv
    rw [eqn v hv]
    exact good.2 _
  · intro u v hu hv h
    rw [eqn u hu, eqn v hv] at h
    exact congrArg Subtype.val (good.1 h)
  · intro v e hv he re
    obtain ⟨w,hw⟩ := paired ⟨v,hv⟩ e he re
    exact ⟨w.val,w.property,(eqn _ w.property).trans hw⟩

end Lax366914Proofs.Homes
