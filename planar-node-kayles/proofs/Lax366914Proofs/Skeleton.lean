import Lax366914Proofs.SkeletonBase
import Lax366914Proofs.Insert

/-! The stage 1 drawing needs only subdivisions and relabeling. -/

namespace Lax366914Proofs.Build

open Lax366914 Lax366914.Geography Lax366914.Construction Lax366914Proofs.Homes
open Lax68.Planar
open scoped Classical

variable {G : Input}

private theorem partialSkeleton_planar (hG : Valid G) (h : Home G) (s : Finset (Arc G))
    (hs : ∀ e ∈ s, Middle h e) : IsPlanar (partialSkeleton h s) := by
  have hin := X_injective hG h
  induction s using Finset.induction_on with
  | empty =>
    apply Geo.extend hG.1.1 (X h) hin
    intro a b hab
    rcases hab.2 with ⟨u,v,huv,_,_,ha,hb⟩ | ⟨f,hf,_,_⟩ | ⟨f,hf,_,_⟩
    · exact ⟨u,v,huv,ha.symm,hb.symm⟩
    · exact (Finset.notMem_empty f hf).elim
    · exact (Finset.notMem_empty f hf).elim
  | @insert e s hnew ih =>
    have hs' : ∀ f ∈ s, Middle h f := fun f hf => hs f (Finset.mem_insert_of_mem hf)
    have hm := hs e (Finset.mem_insert_self ..)
    have hrev : e.swap ∉ s := fun he => hm.no_swap hG (hs' e.swap he)
    have hne : e.1 ≠ e.2 := by
      obtain ⟨c,hc⟩ := hG.1.2.1
      exact fun eq => hc _ _ hm.1 (congrArg c eq)
    have hbase : (partialSkeleton h s).Adj (X h e.1) (X h e.2) :=
      ⟨hin.ne hne,.inl ⟨e.1,e.2,⟨hne,.inl hm.1⟩,hnew,hrev,rfl,rfl⟩⟩
    apply Geo.subdivide (ih hs') hbase (hm.disjoint e.1) (hm.disjoint e.2)
    · intro a b hab ha hb
      refine ⟨hab.ne,?_⟩
      rcases hab.2 with ⟨u,v,huv,h1,h2,hu,hv⟩ | ⟨f,hf,haf,ho⟩ | ⟨f,hf,hbf,ho⟩
      · exact .inl ⟨u,v,huv,fun hk => h1 (Finset.mem_insert_of_mem hk),
          fun hk => h2 (Finset.mem_insert_of_mem hk),hu,hv⟩
      · rcases Finset.mem_insert.mp hf with rfl | hf
        · exact (ha haf).elim
        · exact .inr (.inl ⟨f,hf,haf,ho⟩)
      · rcases Finset.mem_insert.mp hf with rfl | hf
        · exact (hb hbf).elim
        · exact .inr (.inr ⟨f,hf,hbf,ho⟩)
    · intro b hb
      rcases hb.2 with ⟨u,v,_,_,_,hu,_⟩ | ⟨f,_,hf,ho⟩ | ⟨f,_,_,h1 | h2⟩
      · exact (hm.disjoint u hu.symm).elim
      · have heq : e = f := by simpa [A] using hf
        subst f
        exact ho
      · exact (hm.disjoint _ h1.symm).elim
      · exact (hm.disjoint _ h2.symm).elim
    · intro bad
      rcases bad.2 with ⟨u,v,_,hmiss,_,hu,hv⟩ | ⟨f,hf,he,_⟩ | ⟨f,hf,he,_⟩
      · have heq : (u,v) = e := Prod.ext (hin hu).symm (hin hv).symm
        exact hmiss (by rw [heq]; exact Finset.mem_insert_self e s)
      · exact (hs f hf).disjoint _ he
      · exact (hs f hf).disjoint _ he

theorem skeleton_planar (hG : Valid G) (h : Home G) : IsPlanar (skeleton h) :=
  partialSkeleton_planar hG h _ fun _ he => (Finset.mem_filter.mp he).2

end Lax366914Proofs.Build
