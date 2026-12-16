import Lax366914Proofs.Totals
import Lax366914Proofs.Core

/-! Tracking the transition paths incident with a surviving action. -/

namespace Lax366914Proofs.Charge
open Lax366914 Geography Construction History
open scoped Classical

variable {G : Input} {c : Fin G.n → Bool} {a : Arc G} {H : List (Vertex G)}
         {e : Arc G} {i : Path G}

/-- Select transition tags by either the heads or the tails of recorded arcs. -/
private noncomputable def transitions (G : Input) (R : Finset (Arc G))
    (side : Arc G → Fin G.n) (v : Fin G.n) (tag : Arc G → Path G) : Finset (Path G) :=
  Finset.univ.filter (fun i => ∃ f ∈ R, side f = v ∧ i = tag f)

private lemma mem_transitions {R : Finset (Arc G)} {side : Arc G → Fin G.n}
    {v : Fin G.n} {tag : Arc G → Path G} :
    i ∈ transitions G R side v tag ↔ ∃ f ∈ R, side f = v ∧ i = tag f := by
  simp [transitions]

private lemma total_transitions (G : Input) (c : Fin G.n → Bool) (R : Finset (Arc G))
    (side : Arc G → Fin G.n) (v : Fin G.n) (tag : Arc G → Path G)
    (hinj : ∀ {f g}, f ∈ R → g ∈ R → side f = side g → f = g)
    (hw : ∀ f, side f = v → weight G c (tag f) = label (c v)) :
    total G c (transitions G R side v tag) =
      if ∃ f ∈ R, side f = v then label (c v) else 0 := by
  split
  · rename_i h
    obtain ⟨f,hf,hv⟩ := h
    have hs : transitions G R side v tag = {tag f} := by
      ext i
      rw [mem_transitions, Finset.mem_singleton]
      constructor
      · rintro ⟨g,hg,hgv,rfl⟩
        exact congrArg tag (hinj hg hf (hgv.trans hv.symm))
      · intro hi
        exact ⟨f,hf,hv,hi⟩
    rw [hs, total_singleton, hw f hv]
  · rename_i h
    have hs : transitions G R side v tag = ∅ := by
      ext i
      rw [mem_transitions]
      refine ⟨?_,fun he => (Finset.notMem_empty _ he).elim⟩
      rintro ⟨f,hf,hv,_⟩
      exact (h ⟨f,hf,hv⟩).elim
    simp [hs,total]

private noncomputable def arrivals (G : Input) (H : List (Vertex G)) (e : Arc G) :=
  transitions G (record G H) Prod.snd e.1 (fun f => .inl (f,e))

private noncomputable def departures (G : Input) (H : List (Vertex G)) (e : Arc G) :=
  transitions G (record G H) Prod.fst e.2 (fun f => .inl (e,f))

private lemma no_played {t : Option (Arc G)} (ht : Sum.inl t ∈ K G c a H) :
    Sum.inl t ∉ H := by
  intro hm
  exact (Core.mem_remaining.mp (Core.mem_inl.mp ht)).2 _ hm |>.1 rfl

private lemma separate (he : Sum.inl (some e) ∈ K G c a H) :
    Disjoint (arrivals G H e) (departures G H e) := by
  refine Finset.disjoint_left.mpr ?_
  intro i hi hj
  obtain ⟨f,hf,_,rfl⟩ := mem_transitions.mp hi
  obtain ⟨g,_,_,hfg⟩ := mem_transitions.mp hj
  have hfe : f = e := congrArg Prod.fst (Sum.inl.inj hfg)
  exact no_played he (Core.mem_record.mp (show e ∈ record G H from hfe ▸ hf))

/-- A played attachment can only have removed a transition. A reply
would have required a departure with the same tail. A private path
would have required playing the surviving action itself. -/
private lemma missing_of_play {t : Option (Arc G)}
    (he : Sum.inl (some e) ∈ K G c a H)
    (hs : ¬ Departed G (record G H) e.1)
    (hp : present G c i) (ha : attached G i (some e))
    (ht : Sum.inl t ∈ H) (hb : attached G i t) :
    i ∈ arrivals G H e ∪ departures G H e := by
  cases t with
  | none =>
    rcases i with ⟨x,y⟩|v|⟨x,b⟩|b <;> contradiction
  | some f =>
    have hf := Core.mem_record.mpr ht
    have hne : f ≠ e := by rintro rfl; exact no_played he ht
    rcases i with ⟨x,y⟩|v|⟨x,b⟩|b
    · change basic G (.inl (x,y)) at hp
      have hxy : x.2 = y.1 := hp.2.2
      change e = x ∨ e = y at ha
      change f = x ∨ f = y at hb
      rcases ha with rfl|rfl <;> rcases hb with h|h
      · exact (hne h).elim
      · subst y
        exact Finset.mem_union.mpr (.inr (mem_transitions.mpr ⟨f,hf,hxy.symm,rfl⟩))
      · subst x
        exact Finset.mem_union.mpr (.inl (mem_transitions.mpr ⟨f,hf,hxy,rfl⟩))
      · exact (hne h).elim
    · exact (hs ⟨f,hf,Eq.trans (show f.1 = v from hb) (show e.1 = v from ha).symm⟩).elim
    · exact (hne (Eq.trans (show f = x from hb) (show e = x from ha).symm)).elim
    · contradiction

private lemma play_of_missing (hl : Legal G c a H)
    (he : Sum.inl (some e) ∈ K G c a H)
    (h : i ∈ arrivals G H e ∪ departures G H e) :
    present G c i ∧ attached G i (some e) ∧ ∃ t, Sum.inl t ∈ H ∧ attached G i t := by
  rcases Finset.mem_union.mp h with h|h
  · obtain ⟨f,hf,hv,rfl⟩ := mem_transitions.mp h
    exact ⟨⟨Core.arc_of_record hl hf, Core.arc_of_mem he,hv⟩, Or.inr rfl,
      some f, Core.mem_record.mp hf, Or.inl rfl⟩
  · obtain ⟨f,hf,hv,rfl⟩ := mem_transitions.mp h
    exact ⟨⟨Core.arc_of_mem he, Core.arc_of_record hl hf,hv.symm⟩, Or.inl rfl,
      some f, Core.mem_record.mp hf, Or.inr rfl⟩

private lemma start_not_reached (valid : Valid G) (hl : Legal G c a H) :
    ¬ ∃ f ∈ record G H, f.2 = G.start := by
  rintro ⟨f,hf,hs⟩
  have h := Core.arc_of_record hl hf
  rw [hs] at h
  have hz := valid.2.2.2.1
  unfold indegree at hz
  exact (Finset.card_pos.mpr ⟨f.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩).ne' hz

private lemma tail_cancel (valid : Valid G) (hl : Legal G c a H) (e : Arc G) :
    desired G c e ^^^ (if ∃ f ∈ record G H, f.2 = e.1 then label (c e.1) else 0) =
    (if Entered G (record G H) e.1 then 0 else label (c e.1)) := by
  by_cases hs : e.1 = G.start
  · simp [desired, hs, start_not_reached valid hl, Entered]
  · by_cases h : ∃ f ∈ record G H, f.2 = e.1 <;> simp [desired, hs, h, Entered]

/-- The surviving paths attached to the action are precisely its original
paths with the two transition families removed. -/
private lemma charge_update (hl : Legal G c a H)
    (he : Sum.inl (some e) ∈ K G c a H) :
    charge G c (K G c a H) e =
      desired G c e ^^^ (total G c (arrivals G H e) ^^^ total G c (departures G H e)) := by
  let old := (intact G c (live G c)).filter (fun i => attached G i (some e))
  let lost := arrivals G H e ∪ departures G H e
  have initial (i : Path G) : i ∈ old ↔ present G c i ∧ attached G i (some e) := by
    simp [old, Core.intact_live]
  have eq : (intact G c (K G c a H)).filter (fun i => attached G i (some e)) =
      old.filter (fun i => i ∉ lost) := by
    ext i
    rw [Finset.mem_filter, Finset.mem_filter, initial]
    constructor
    · rintro ⟨hi,ha⟩
      have hp := (Core.mem_intact.mp hi).1
      refine ⟨⟨hp,ha⟩,?_⟩
      intro h
      obtain ⟨_,_,t,ht,hb⟩ := play_of_missing (c := c) hl he h
      exact (Core.intact_iff hl he hp ha).mp hi t ht hb
    · rintro ⟨⟨hp,ha⟩,hn⟩
      exact ⟨(Core.intact_iff hl he hp ha).mpr fun _ ht hb =>
        hn (missing_of_play he (Core.survival hl he).1 hp ha ht hb), ha⟩
  have all : old.filter (fun i => i ∈ lost) = lost := by
    ext i
    rw [Finset.mem_filter,initial]
    refine ⟨And.right, fun h => ?_⟩
    obtain ⟨hp,ha,_⟩ := play_of_missing (c := c) hl he h
    exact ⟨⟨hp,ha⟩,h⟩
  have h := total_filter G c old (fun i => i ∈ lost)
  rw [all] at h
  have h0 : total G c old = desired G c e := charge_live G c e (Core.arc_of_mem he)
  unfold charge
  rw [eq,h,h0,total_union _ _ _ _ (separate he)]

/-- The extra vertex has all its balancing paths for as long as it survives. -/
lemma balance_K (G : Input) (c : Fin G.n → Bool) (a : Arc G)
    (H : List (Vertex G)) (hl : Legal G c a H) (hd : Sum.inl none ∈ K G c a H) :
    total G c ((intact G c (K G c a H)).filter fun i => attached G i none) = imbalance G c := by
  have h : (intact G c (K G c a H)).filter (fun i => attached G i none) =
      (intact G c (live G c)).filter (fun i => attached G i none) := by
    ext i
    rw [Core.intact_live, Finset.mem_filter,Finset.mem_filter,Finset.mem_filter]
    constructor
    · rintro ⟨hi,ha⟩
      exact ⟨⟨Finset.mem_univ _,(Core.mem_intact.mp hi).1⟩,ha⟩
    · rintro ⟨⟨_,hp⟩,ha⟩
      refine ⟨(Core.intact_iff hl hd hp ha).mpr ?_,ha⟩
      intro u hu hb
      cases u with
      | none => exact no_played hd hu
      | some f => rcases i with ⟨x,y⟩|v|⟨x,b⟩|b <;> contradiction
  rw [h, balance]

/--
---
conclusion: Lax366914.Charge.formula
---
The private paths give the desired initial charge. The arrival and
departure each cancel at most one transition, even when the same
recorded arc witnesses both events.
-/
theorem formula (G : Input) (c : Fin G.n → Bool) (a : Arc G)
    (valid : Geography.Valid G) (_color : Bipartition G c) (_start : StartArc G a)
    (H : List (Vertex G)) (legal : Legal G c a H)
    (e : Arc G) (survives : Sum.inl (some e) ∈ K G c a H) :
    charge G c (K G c a H) e =
      (if Entered G (record G H) e.1 then 0 else label (c e.1)) ^^^
      (if Departed G (record G H) e.2 then label (c e.2) else 0) := by
  have h1 := total_transitions G c (record G H) Prod.snd e.1 (fun f => .inl (f,e))
    (Core.head_inj legal) (fun f hf => congrArg (fun u => label (c u)) hf)
  have h2 := total_transitions G c (record G H) Prod.fst e.2 (fun f => .inl (e,f))
    (Core.tail_inj legal) (fun _ _ => rfl)
  rw [charge_update legal survives, arrivals, departures, h1, h2, ← Nat.xor_assoc,
      tail_cancel valid legal]
  by_cases h : ∃ f ∈ record G H, f.1 = e.2 <;> simp [Departed, h]

end Lax366914Proofs.Charge
