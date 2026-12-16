import Lax366914.SourceProblem
import Lax366914.Reduction
import Lax366914.Structure
import Lax366914.Planarity
import Lax366914Proofs.Extend
import Lax366914Proofs.SG
import Lax434930Proofs.PolynomialComposition
import Lax783278Proofs.GraphEncoding

namespace Lax366914Proofs.Hardness

open Lax366914 Lax366914.Geography Lax366914.Construction
open Lax434930.PolynomialTime Lax783278.Encoding
open scoped Classical

private theorem eligible_iso {V W : Type} [Fintype V] [Fintype W]
    {J : SimpleGraph V} {H : SimpleGraph W} (e : J.Iso H) (ok : Target.Eligible J) :
    Target.Eligible H := by
  obtain ⟨hc,hp,hd,r,hr,hb⟩ := ok
  refine ⟨e.connected_iff.mp hc, Geo.pull hp e.symm e.symm.injective
    (fun h => e.symm.map_adj_iff.mpr h), ?_, r ∘ e.symm, hr.comp e.symm.injective, ?_⟩
  · intro v
    refine le_trans ?_ (hd (e.symm v))
    apply Finset.card_le_card_of_injOn e.symm
    · intro u hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        e.symm.map_adj_iff.mpr (Finset.mem_filter.mp hu).2⟩
    · exact e.symm.injective.injOn
  · intro v
    refine le_trans ?_ (hb (e.symm v))
    apply Finset.card_le_card_of_injOn e.symm
    · intro u hu
      obtain ⟨_,had,hlt⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,e.symm.map_adj_iff.mpr had,hlt⟩
    · exact e.symm.injective.injOn

private theorem on_live {I : Input} {b : Fin I.n → Bool} {a : Arc I}
    {H : Graph} (e : (inducedNetwork I b a).Iso H.graph) :
    NodeKayles.Winning H.graph Finset.univ ↔
      NodeKayles.Winning (network I b a) (live I b) := by
  rw [NodeKayles.winning_iff,NodeKayles.winning_iff]
  have h := SG.value_iso H.graph (network I b a) Finset.univ (live I b)
    (fun x => (e.symm x).val) (fun x _ => (e.symm x).property)
    (fun _ _ _ _ eq => e.symm.injective (Subtype.ext eq))
    (fun y hy => ⟨e ⟨y,hy⟩,Finset.mem_univ _,congrArg Subtype.val (e.symm_apply_apply _)⟩)
    (fun _ _ _ _ => e.symm.map_adj_iff.symm)
  rw [h]

/--
---
conclusion: Lax366914.Reduction.restrictedHardness
---
Compose the one-exit reduction with the network encoder. Transport all
four graph properties and the legal moves along the relabeling. Injectivity
of the graph encoding identifies any other witness for the same word.
-/
theorem restrictedHardness : ∀ A : Language, A ∈ Lax434930.PolynomialSpace.PSPACE →
    ∃ f, Reduction.Reduces A f := by
  intro A hA
  obtain ⟨f,⟨tf⟩,hf⟩ := SourceProblem.oneExit A hA
  obtain ⟨g,⟨tg⟩,hg⟩ := Reduction.polynomialReduction
  refine ⟨g ∘ f,Lax434930Proofs.PolynomialComposition.comp tf tg,?_⟩
  intro w
  obtain ⟨I,hi,⟨hv,_⟩,hw⟩ := hf w
  obtain ⟨b,a,H,hb,ha,he,⟨iso⟩⟩ := hg I hv
  have ok : Target.Eligible H.graph := eligible_iso iso
    ⟨Structure.connected I b a hv hb ha, Planarity.planar I b a hv hb ha,
      Structure.maximumDegree I b a hv hb ha, Structure.degeneracy I b a hv hb ha⟩
  have win := (on_live iso).trans (Reduction.sameWinner I b a hv hb ha)
  rw [Function.comp_apply, ← hi, ← he]
  refine ⟨⟨H,rfl,ok⟩,hw.trans ?_⟩
  constructor
  · intro h
    exact ⟨H,rfl,ok,win.mpr h⟩
  · rintro ⟨J,hj,_,hjw⟩
    obtain rfl := Lax783278Proofs.graphWord_injective hj
    exact win.mp hjw

end Lax366914Proofs.Hardness
