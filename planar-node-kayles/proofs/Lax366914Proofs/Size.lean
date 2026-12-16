import Lax366914.Structure

namespace Lax366914Proofs.Size

open Lax366914.Geography Lax366914.Construction Lax366914.Structure
open scoped Classical

variable {G : Input} {c : Fin G.n → Bool} {a : Arc G}

private theorem union_le {V : Type} [DecidableEq V] {S T : Finset V} {s t : ℕ}
    (hs : S.card ≤ s) (ht : T.card ≤ t) : (S ∪ T).card ≤ s + t :=
  (Finset.card_union_le S T).trans (Nat.add_le_add hs ht)

private noncomputable def arcs (G : Input) : Finset (Arc G) :=
  Finset.univ.filter fun e : Arc G => G.arc e.1 e.2

private noncomputable def out (G : Input) (v : Fin G.n) : Finset (Fin G.n) :=
  Finset.univ.filter fun w => G.arc v w

private noncomputable def inc (G : Input) (v : Fin G.n) : Finset (Fin G.n) :=
  Finset.univ.filter fun w => G.arc w v

private theorem out_le (h : Valid G) (v : Fin G.n) : (out G v).card ≤ 2 :=
  (h.2.2.1 v).2

private theorem inc_le (h : Valid G) (v : Fin G.n) : (inc G v).card ≤ 2 :=
  (h.2.2.1 v).1

/-- At most two transitions per incoming arc, one reply per source
vertex, two private paths per arc and two balancing paths. -/
private theorem path_bound (h : Valid G) :
    (Finset.univ.filter (present G c)).card ≤
      (arcs G).card * 2 + G.n + (arcs G).card * 2 + 2 := by
  let transitions (e : Arc G) : Finset (Path G) :=
    (out G e.2).image fun w => Sum.inl (e, (e.2, w))
  let replies : Finset (Path G) :=
    Finset.univ.image fun v : Fin G.n => Sum.inr (Sum.inl v)
  let privates : Finset (Path G) :=
    ((arcs G) ×ˢ (Finset.univ : Finset Bool)).image fun eb => Sum.inr (Sum.inr (Sum.inl eb))
  let balancing : Finset (Path G) :=
    Finset.univ.image fun b : Bool => Sum.inr (Sum.inr (Sum.inr b))
  have ht : ((arcs G).biUnion transitions).card ≤ (arcs G).card * 2 :=
    Finset.card_biUnion_le_card_mul _ _ _ fun e _ =>
      Finset.card_image_le.trans (out_le h e.2)
  have hr : replies.card ≤ G.n :=
    Finset.card_image_le.trans (Finset.card_fin _).le
  have hp : privates.card ≤ (arcs G).card * 2 := by
    apply Finset.card_image_le.trans
    simp
  have hb : balancing.card ≤ 2 := by
    apply Finset.card_image_le.trans
    simp
  apply le_trans _ (union_le (union_le (union_le ht hr) hp) hb)
  apply Finset.card_le_card
  intro i hi
  have hi' := (Finset.mem_filter.mp hi).2
  rcases i with ⟨e, f⟩ | v | ⟨e, b⟩ | b
  · change G.arc e.1 e.2 ∧ G.arc f.1 f.2 ∧ e.2 = f.1 at hi'
    obtain ⟨he, hf, heq⟩ := hi'
    apply Finset.mem_union_left
    apply Finset.mem_union_left
    apply Finset.mem_union_left
    refine Finset.mem_biUnion.mpr ⟨e, by simp [arcs, he], ?_⟩
    exact Finset.mem_image.mpr ⟨f.2, by simp [out, heq, hf], by simp [heq]⟩
  · apply Finset.mem_union_left
    apply Finset.mem_union_left
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩)
  · change G.arc e.1 e.2 ∧ hasBit (correction G c e) b at hi'
    apply Finset.mem_union_left
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(e,b), by simp [arcs, hi'.1], rfl⟩)
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩)

private theorem vertex_bound (h : Valid G) :
    (live G c).card ≤ 273 * inputSize G := by
  let controls : Finset (Vertex G) :=
    insert (Sum.inl none) ((arcs G).image fun e => Sum.inl (some e))
  let paths : Finset (Vertex G) :=
    ((Finset.univ.filter (present G c)) ×ˢ (Finset.univ : Finset (Fin 68))).image Sum.inr
  have hc : controls.card ≤ (arcs G).card + 1 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le _)
  have hp : paths.card ≤ ((arcs G).card * 2 + G.n + (arcs G).card * 2 + 2) * 68 := by
    apply Finset.card_image_le.trans
    rw [Finset.card_product, Finset.card_fin]
    exact Nat.mul_le_mul_right _ (path_bound h)
  have cover : live G c ⊆ controls ∪ paths := by
    intro v hv
    have hv' := (Finset.mem_filter.mp hv).2
    rcases v with (_ | e) | ⟨i, k⟩
    · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
    · change G.arc e.1 e.2 at hv'
      apply Finset.mem_union_left
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨e, by simp [arcs, hv'], rfl⟩)
    · change present G c i ∧ _ at hv'
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨(i,k), by simp [hv'.1], rfl⟩
  have hs := G.start.isLt
  change (live G c).card ≤ 273 * (G.n + (arcs G).card)
  exact (Finset.card_le_card cover).trans ((union_le hc hp).trans (by omega))

private noncomputable def exits (G : Input) (u : Fin G.n) : Finset (Vertex G) :=
  (out G u).image fun w => Sum.inl (some (u,w))

private theorem exits_le (h : Valid G) (u : Fin G.n) : (exits G u).card ≤ 2 :=
  Finset.card_image_le.trans (out_le h u)

private theorem exit_mem (e : Arc G) (he : G.arc e.1 e.2) {u : Fin G.n} (hu : e.1 = u) :
    Sum.inl (some e) ∈ exits G u := by
  subst u
  exact Finset.mem_image.mpr ⟨e.2, by simp [out, he], rfl⟩

/-- Each path meets at most two controls. The only attachment set
depending on the number of exits is the one for a reply path. -/
private theorem attachment_cover (h : Valid G) (i : Path G) :
    ∃ S : Finset (Vertex G), S.card ≤ 2 ∧
      ∀ t : Option (Arc G), inUse G c (Sum.inl t) → attached G i t → Sum.inl t ∈ S := by
  rcases i with ⟨e, f⟩ | u | ⟨e,b⟩ | b
  · refine ⟨{Sum.inl (some e), Sum.inl (some f)},
      (Finset.card_insert_le _ _).trans (by simp), ?_⟩
    intro t _ ht
    cases t <;> simp_all [attached]
  · refine ⟨exits G u, exits_le h _, ?_⟩
    rintro (_ | e) ht ha
    · exact False.elim ha
    · exact exit_mem e ht ha
  · refine ⟨{Sum.inl (some e)}, by simp, ?_⟩
    intro t _ ht
    cases t <;> simp_all [attached]
  · refine ⟨{Sum.inl none}, by simp, ?_⟩
    intro t _ ht
    cases t <;> simp_all [attached]

/-- An edge has at least one orientation in the construction's link
relation. An action points to conflicting actions, the optional extra
vertex points only to the chosen exit, and a path site points to its
attachments and at most one next site. -/
private theorem link_cover (h : Valid G) (x : Vertex G) :
    ∃ S : Finset (Vertex G), S.card ≤ 4 ∧
      ∀ y, y ∈ live G c → link G a x y → y ∈ S := by
  rcases x with (_ | e) | ⟨i, k⟩
  · refine ⟨{Sum.inl (some a)}, by simp, ?_⟩
    rintro ((_ | f) | ⟨i,k⟩) _ hf <;> simp_all [link]
  · let entries : Finset (Vertex G) := (inc G e.2).image fun u => Sum.inl (some (u,e.2))
    have he : entries.card ≤ 2 := Finset.card_image_le.trans (inc_le h _)
    refine ⟨exits G e.1 ∪ entries, union_le (exits_le h _) he, ?_⟩
    rintro ((_ | f) | ⟨i,k⟩) hy hf
    · exact False.elim hf
    · have hf' : G.arc f.1 f.2 := (Finset.mem_filter.mp hy).2
      change e.1 = f.1 ∨ e.2 = f.2 at hf
      rcases hf with ht | hh
      · exact Finset.mem_union_left _ (exit_mem f hf' ht.symm)
      · apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨f.1, by simp [inc, hh, hf'], by simp [hh]⟩
    · exact False.elim hf
  · obtain ⟨T, ht, cover⟩ := attachment_cover (c := c) h i
    let next : Fin 68 := ⟨(k.val + 1) % 68, by omega⟩
    refine ⟨insert (Sum.inr (i, next)) T,
      (Finset.card_insert_le _ _).trans (by omega), ?_⟩
    rintro (t | ⟨j,l⟩) hy hf
    · exact Finset.mem_insert_of_mem (cover t (Finset.mem_filter.mp hy).2 hf)
    · change i = j ∧ k.val + 1 = l.val at hf
      obtain ⟨rfl, hl⟩ := hf
      have he : next = l := Fin.ext (by dsimp [next]; omega)
      rw [he]
      exact Finset.mem_insert_self _ _

private theorem edge_bound (h : Valid G) :
    (inducedNetwork G c a).edgeFinset.card ≤ (live G c).card * 4 := by
  let V := {x : Vertex G // x ∈ live G c}
  let targets (x : V) := Finset.univ.filter (fun y : V => link G a x.val y.val)
  let group (x : V) : Finset (Sym2 V) := (targets x).image (Sym2.mk x)
  have hb (x : V) : (group x).card ≤ 4 := by
    obtain ⟨S, hs, cover⟩ := link_cover (c := c) (a := a) h x.val
    apply Finset.card_image_le.trans
    apply le_trans _ hs
    exact Finset.card_le_card_of_injOn Subtype.val
      (fun y hy => cover _ y.property (Finset.mem_filter.mp hy).2)
      (fun _ _ _ _ he => Subtype.ext he)
  have mem (x y : V) (hl : link G a x.val y.val) :
      s(x,y) ∈ Finset.univ.biUnion group := by
    refine Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, ?_⟩
    exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩, rfl⟩
  have hs : (inducedNetwork G c a).edgeFinset ⊆ Finset.univ.biUnion group := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro he
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, inducedNetwork,
        SimpleGraph.induce_adj, network, SimpleGraph.fromRel_adj] at he
      rcases he.2 with hl | hl
      · exact mem x y hl.2.2
      · rw [Sym2.eq_swap]
        exact mem y x hl.2.2
  apply (Finset.card_le_card hs).trans
  have hbound := Finset.card_biUnion_le_card_mul Finset.univ group 4 (fun x _ => hb x)
  simpa only [Finset.card_univ, V, Fintype.card_coe] using hbound

/--
---
conclusion: Lax366914.Structure.linearSize
---
Counting possible path tags and then at most 68 sites per tag gives
at most 273 vertices per unit of input size. Counting each link from
its source bounds the number of edges by four times the vertex count.
-/
theorem linearSize : ∃ C : ℕ, ∀ (I : Input) (b : Fin I.n → Bool) (e : Arc I),
    Valid I → Bipartition I b → StartArc I e →
    (live I b).card ≤ C * inputSize I ∧
    (inducedNetwork I b e).edgeFinset.card ≤ C * inputSize I := by
  refine ⟨1092, ?_⟩
  intro I b e h _ _
  have hv := vertex_bound (c := b) h
  have he := edge_bound (c := b) (a := e) h
  constructor <;> omega

end Lax366914Proofs.Size
