import Lax366914.Planarity

/-! Stage 0 of the straight-line construction. Each vertex with a conflict places
one incident action at the original vertex. Hall's theorem supplies distinct actions.
An extremal choice additionally gives priority to pairs of opposite arcs. -/

namespace Lax366914Proofs.Homes

open Lax366914 Geography Construction
open scoped Classical

noncomputable def incoming (G : Input) (v : Fin G.n) : Finset (Arc G) :=
  (Finset.univ.filter fun u => G.arc u v).image fun u => (u,v)

noncomputable def outgoing (G : Input) (v : Fin G.n) : Finset (Arc G) :=
  (Finset.univ.filter fun u => G.arc v u).image fun u => (v,u)

noncomputable def incident (G : Input) (v : Fin G.n) : Finset (Arc G) :=
  incoming G v ∪ outgoing G v

def Conflict (G : Input) (v : Fin G.n) : Prop :=
  indegree G v = 2 ∨ outdegree G v = 2

noncomputable def choices (G : Input) (v : Fin G.n) : Finset (Arc G) :=
  if outdegree G v = 2 then outgoing G v else incoming G v

def Paired (G : Input) (e : Arc G) : Prop := G.arc e.1 e.2 ∧ G.arc e.2 e.1

/-- Only values at conflict vertices are used. The last field is property (H).
Membership of a chosen arc forces the owner to be one of its two ends. -/
structure Home (G : Input) where
  home : Fin G.n → Arc G
  mem : ∀ {v}, Conflict G v → home v ∈ choices G v
  inj : ∀ {u v}, Conflict G u → Conflict G v → home u = home v → u = v
  paired : ∀ {v e}, Conflict G v → e ∈ choices G v → G.arc e.2 e.1 →
    ∃ w, Conflict G w ∧ home w = e

variable {G : Input} {u v : Fin G.n} {e f : Arc G}

def Home.Used (h : Home G) (e : Arc G) : Prop := ∃ w, Conflict G w ∧ h.home w = e

@[simp] theorem mem_incoming : e ∈ incoming G v ↔ G.arc e.1 e.2 ∧ e.2 = v := by
  rcases e with ⟨x,y⟩
  simp only [incoming, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Prod.mk.injEq]
  constructor
  · rintro ⟨_,h,rfl,rfl⟩
    exact ⟨h,rfl⟩
  · rintro ⟨h,rfl⟩
    exact ⟨x,h,rfl,rfl⟩

@[simp] theorem mem_outgoing : e ∈ outgoing G v ↔ G.arc e.1 e.2 ∧ e.1 = v := by
  rcases e with ⟨x,y⟩
  simp only [outgoing, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Prod.mk.injEq]
  constructor
  · rintro ⟨_,h,rfl,rfl⟩
    exact ⟨h,rfl⟩
  · rintro ⟨h,rfl⟩
    exact ⟨y,h,rfl,rfl⟩

@[simp] theorem mem_incident :
    e ∈ incident G v ↔ G.arc e.1 e.2 ∧ (e.1 = v ∨ e.2 = v) := by
  rw [incident, Finset.mem_union, mem_incoming, mem_outgoing, or_comm, and_or_left]

@[simp] theorem card_incoming (G : Input) (v : Fin G.n) :
    (incoming G v).card = indegree G v :=
  Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)

@[simp] theorem card_outgoing (G : Input) (v : Fin G.n) :
    (outgoing G v).card = outdegree G v :=
  Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)

theorem ends_ne (hG : Valid G) (he : G.arc u v) : u ≠ v := by
  obtain ⟨c,hc⟩ := hG.1.2.1
  exact fun h => hc _ _ he (congrArg c h)

theorem card_incident (hG : Valid G) (v : Fin G.n) :
    (incident G v).card = indegree G v + outdegree G v := by
  have hd : Disjoint (incoming G v) (outgoing G v) := by
    refine Finset.disjoint_left.mpr ?_
    intro a hi ho
    obtain ⟨ha,ha'⟩ := mem_incoming.mp hi
    exact ends_ne hG ha ((mem_outgoing.mp ho).2.trans ha'.symm)
  rw [incident, Finset.card_union_of_disjoint hd, card_incoming, card_outgoing]

theorem card_choices (hv : Conflict G v) : (choices G v).card = 2 := by
  unfold choices
  split
  · exact (card_outgoing G v).trans ‹_›
  · exact (card_incoming G v).trans (hv.resolve_right ‹_›)

theorem choices_subset (G : Input) (v : Fin G.n) : choices G v ⊆ incident G v := by
  unfold choices incident
  split
  · exact Finset.subset_union_right
  · exact Finset.subset_union_left

theorem Home.incident (h : Home G) (hv : Conflict G v) :
    h.home v ∈ Homes.incident G v := choices_subset G v (h.mem hv)

theorem Home.arc (h : Home G) (hv : Conflict G v) :
    G.arc (h.home v).1 (h.home v).2 := (mem_incident.mp (h.incident hv)).1

theorem Home.endpoint (h : Home G) (hv : Conflict G v) :
    (h.home v).1 = v ∨ (h.home v).2 = v := (mem_incident.mp (h.incident hv)).2

theorem Home.used_iff (h : Home G) :
    h.Used e ↔ (Conflict G e.1 ∧ h.home e.1 = e) ∨
      (Conflict G e.2 ∧ h.home e.2 = e) := by
  constructor
  · rintro ⟨w,hw,he⟩
    have hends := h.endpoint hw
    rw [he] at hends
    rcases hends with rfl | rfl
    · exact .inl ⟨hw,he⟩
    · exact .inr ⟨hw,he⟩
  · rintro (h₁ | h₂)
    · exact ⟨_,h₁⟩
    · exact ⟨_,h₂⟩

theorem incoming_outgoing_singletons (hG : Valid G) (hv : ¬Conflict G v)
    (h₁ : G.arc u v) (h₂ : G.arc v u) :
    incoming G v = {(u,v)} ∧ outgoing G v = {(v,u)} := by
  have hdeg := hG.2.2.1 v
  unfold Conflict at hv
  have hi : (incoming G v).card ≤ 1 := by rw [card_incoming]; omega
  have ho : (outgoing G v).card ≤ 1 := by rw [card_outgoing]; omega
  have he : (u,v) ∈ incoming G v := mem_incoming.mpr ⟨h₁,rfl⟩
  have hf : (v,u) ∈ outgoing G v := mem_outgoing.mpr ⟨h₂,rfl⟩
  constructor
  · ext a
    rw [Finset.mem_singleton]
    exact ⟨fun h => Finset.card_le_one_iff.mp hi h he, by rintro rfl; exact he⟩
  · ext a
    rw [Finset.mem_singleton]
    exact ⟨fun h => Finset.card_le_one_iff.mp ho h hf, by rintro rfl; exact hf⟩

private theorem only_neighbor (hG : Valid G) (hv : ¬Conflict G v)
    (h₁ : G.arc u v) (h₂ : G.arc v u) {w : Fin G.n} (hw : (underlying G).Adj v w) :
    w = u := by
  obtain ⟨hi,ho⟩ := incoming_outgoing_singletons hG hv h₁ h₂
  rcases hw.2 with hx|hx
  · have h : (v,w) ∈ outgoing G v := mem_outgoing.mpr ⟨hx,rfl⟩
    exact congrArg Prod.snd (Finset.mem_singleton.mp (ho ▸ h : (v,w) ∈ ({(v,u)} : Finset (Arc G))))
  · have h : (w,v) ∈ incoming G v := mem_incoming.mpr ⟨hx,rfl⟩
    exact congrArg Prod.fst (Finset.mem_singleton.mp (hi ▸ h : (w,v) ∈ ({(u,v)} : Finset (Arc G))))

/-- An isolated opposite pair would be a component with no candidate for the
start. Connectivity and the absence of arcs into the start exclude it. -/
theorem pair_conflict (hG : Valid G) (he : Paired G e) :
    Conflict G e.1 ∨ Conflict G e.2 := by
  by_contra hn
  have hleft : ¬Conflict G e.1 := fun h => hn (.inl h)
  have hright : ¬Conflict G e.2 := fun h => hn (.inr h)
  have stays {x y : Fin G.n} (p : (underlying G).Walk x y) (hx : x = e.1 ∨ x = e.2) :
      y = e.1 ∨ y = e.2 := by
    induction p with
    | nil => exact hx
    | cons h _ ih =>
      apply ih
      rcases hx with rfl|rfl
      · exact .inr (only_neighbor hG hleft he.2 he.1 h)
      · exact .inl (only_neighbor hG hright he.1 he.2 h)
  obtain ⟨p⟩ := hG.2.1.preconnected e.1 G.start
  have hz : incoming G G.start = ∅ :=
    Finset.card_eq_zero.mp ((card_incoming G G.start).trans hG.2.2.2.1)
  rcases stays p (.inl rfl) with h|h
  · have hmem : e.swap ∈ incoming G G.start := mem_incoming.mpr ⟨he.2,h.symm⟩
    exact Finset.notMem_empty _ (hz ▸ hmem)
  · have hmem : e ∈ incoming G G.start := mem_incoming.mpr ⟨he.1,h.symm⟩
    exact Finset.notMem_empty _ (hz ▸ hmem)

theorem paired_some_home (hG : Valid G) (h : Home G) {e : Arc G} (he : Paired G e) :
    h.Used e ∨ h.Used e.swap := by
  rcases pair_conflict hG he with hl|hr
  · by_cases ho : outdegree G e.1 = 2
    · exact .inl (h.paired hl (by rw [choices,if_pos ho]; exact mem_outgoing.mpr ⟨he.1,rfl⟩) he.2)
    · exact .inr (h.paired hl (by rw [choices,if_neg ho]; exact mem_incoming.mpr ⟨he.2,rfl⟩) he.1)
  · by_cases ho : outdegree G e.2 = 2
    · exact .inr (h.paired hr (by rw [choices,if_pos ho]; exact mem_outgoing.mpr ⟨he.2,rfl⟩) he.1)
    · exact .inl (h.paired hr (by rw [choices,if_neg ho]; exact mem_incoming.mpr ⟨he.1,rfl⟩) he.2)

end Lax366914Proofs.Homes
