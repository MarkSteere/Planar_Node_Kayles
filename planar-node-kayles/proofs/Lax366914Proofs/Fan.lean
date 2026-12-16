import Lax366914Proofs.FanBase
import Lax366914Proofs.Degeneracy
import Lax366914Proofs.Insert

/-!
Stage 6. After dropping the auxiliary edges, each present path has
only its first vertex and its one or two attachments. A step along
a path uses the last vertex as base. The only possible neighbor of
that base other than an attachment is its immediate predecessor.
-/

namespace Lax366914Proofs.Build

open Lax366914 Geography Construction Lax68.Planar
open scoped Classical

namespace Fans

variable {G : Input} {c : Fin G.n → Bool} {a : Arc G} {i : Path G}

private def anchor (G : Input) (c : Fin G.n → Bool) (i : Path G) : Vertex G → Prop
  | .inl t => inUse G c (.inl t) ∧ attached G i t
  | .inr _ => False

private noncomputable def anchors (G : Input) (c : Fin G.n → Bool) (i : Path G) :
    Finset (Vertex G) := Finset.univ.filter (anchor G c i)

private theorem mem_anchors {z : Vertex G} :
    z ∈ anchors G c i ↔ anchor G c i z := by simp [anchors]

private theorem anchors_card (hG : Valid G) (hi : present G c i) :
    1 ≤ (anchors G c i).card ∧ (anchors G c i).card ≤ 2 := by
  constructor
  · apply Finset.card_pos.mpr
    rcases i with ⟨e,f⟩ | v | ⟨e,b⟩ | b
    · exact ⟨.inl (some e), mem_anchors.mpr ⟨hi.1, Or.inl rfl⟩⟩
    · obtain ⟨w,hw⟩ := hi.2
      exact ⟨.inl (some (v,w)), mem_anchors.mpr ⟨hw,rfl⟩⟩
    · exact ⟨.inl (some e), mem_anchors.mpr ⟨hi.1,rfl⟩⟩
    · refine ⟨.inl none, mem_anchors.mpr ⟨?_,trivial⟩⟩
      change imbalance G c ≠ 0
      change hasBit (imbalance G c) b at hi
      intro h
      simp [hasBit,h] at hi
  · obtain ⟨U, hU, hmem⟩ := Degeneracy.attachment_targets G c hG i
    refine (Finset.card_le_card ?_).trans hU
    rintro (t | p) hz
    · exact hmem t (mem_anchors.mp hz).1 (mem_anchors.mp hz).2
    · exact (show False from mem_anchors.mp hz).elim

private theorem to_anchor {t : Option (Arc G)} {k : Fin 68}
    (h : (network G c a).Adj (.inr (i,k)) (.inl t)) :
    Sum.inl t ∈ anchors G c i := by
  apply mem_anchors.mpr
  rcases (SimpleGraph.fromRel_adj _ _ _).mp h with ⟨_, h' | h'⟩
  · exact ⟨h'.2.1, h'.2.2⟩
  · cases t <;> cases h'.2.2

private theorem consecutive {k l : Fin 68} {j : Path G}
    (h : (network G c a).Adj (.inr (i,k)) (.inr (j,l))) :
    i = j ∧ (k.val + 1 = l.val ∨ l.val + 1 = k.val) := by
  rcases (SimpleGraph.fromRel_adj _ _ _).mp h with ⟨_, h' | h'⟩
  · exact ⟨h'.2.2.1, .inl h'.2.2.2⟩
  · exact ⟨h'.2.2.1.symm, .inr h'.2.2.2⟩

private theorem predecessor {k : Fin 68} {cut : Path G → ℕ}
    {z : Vertex G} (hk : k.val = cut i)
    (hz : (fanNetwork G c a cut).Adj (.inr (i,k)) z)
    (ha : z ∉ anchors G c i) :
    ∃ l : Fin 68, z = .inr (i,l) ∧ l.val + 1 = k.val := by
  rcases z with t | ⟨j,l⟩
  · exact (ha (to_anchor hz.1)).elim
  · obtain ⟨rfl, h⟩ := consecutive hz.1
    have hl : l.val ≤ cut i := hz.2.2
    exact ⟨l, rfl, by omega⟩

/-- One new fan vertex. Two attachments call for a wedge. One
attachment calls for a stack. -/
private theorem extend_tip {V : Type*} [Finite V] [DecidableEq V]
    {A B : SimpleGraph V} {x y : V} {S : Finset V}
    (p : IsPlanar A) (hxy : x ≠ y)
    (hsize : 1 ≤ S.card ∧ S.card ≤ 2)
    (hx : ∀ z ∈ S, A.Adj x z ∧ z ≠ y)
    (hthird : ∀ u v, A.Adj x u → A.Adj x v → u ∉ S → v ∉ S → u = v)
    (hold : ∀ {u v}, B.Adj u v → u ≠ y → v ≠ y → A.Adj u v)
    (hy : ∀ {z}, B.Adj y z → z = x ∨ z ∈ S) : IsPlanar B := by
  rcases (show S.card = 1 ∨ S.card = 2 by omega) with h | h
  · obtain ⟨u,rfl⟩ := Finset.card_eq_one.mp h
    obtain ⟨hu,huy⟩ := hx u (Finset.mem_singleton_self _)
    apply Geo.stack p hu hxy huy hold
    intro z hz
    simpa only [Finset.mem_singleton] using hy hz
  · obtain ⟨u,v,huv,rfl⟩ := Finset.card_eq_two.mp h
    obtain ⟨hu,huy⟩ := hx u (by simp)
    obtain ⟨hv,hvy⟩ := hx v (by simp)
    refine Geo.wedge p hu hv huv hxy huy hvy ?_ hold ?_
    · intro s t hs ht hsu hsv htu htv
      exact hthird s t hs ht (by simp [hsu,hsv]) (by simp [htu,htv])
    · intro z hz
      simpa only [Finset.mem_insert,Finset.mem_singleton] using hy hz

/-- Increase the allowed index of a single path by one. -/
private theorem advance {cut next : Path G → ℕ} (hG : Valid G)
    (hp : IsPlanar (fanNetwork G c a cut))
    (hi : present G c i)
    (hsucc : next i = cut i + 1)
    (hlen : next i < lengthOf (weight G c i))
    (hsame : ∀ j, j ≠ i → next j = cut j) :
    IsPlanar (fanNetwork G c a next) := by
  have bound : lengthOf (weight G c i) ≤ 68 := by unfold lengthOf; split <;> decide
  let k : Fin 68 := ⟨cut i, by omega⟩
  let l : Fin 68 := ⟨next i, by omega⟩
  have hk : k.val = cut i := rfl
  have hl : l.val = next i := rfl
  let x : Vertex G := .inr (i,k)
  let y : Vertex G := .inr (i,l)
  have hxy : x ≠ y := by
    intro h
    have : k = l := congrArg Prod.snd (Sum.inr.inj h)
    omega
  have old (v : Vertex G) (hv : v ≠ y) (h : fanSlot G next v) :
      fanSlot G cut v := by
    rcases v with t | ⟨j,m⟩
    · trivial
    change m.val ≤ next j at h
    change m.val ≤ cut j
    by_cases hji : j = i
    · subst j
      have hml : m ≠ l := fun he => hv (by rw [he])
      omega
    · rwa [hsame j hji] at h
  refine extend_tip hp hxy (anchors_card hG hi) ?_ ?_ ?_ ?_
  · rintro (t | q) hz
    · have ht : inUse G c (.inl t) ∧ attached G i t := mem_anchors.mp hz
      have hx : inUse G c x := ⟨hi, by omega⟩
      have hadj : (network G c a).Adj x (.inl t) :=
        ⟨by simp [x], .inl ⟨hx, ht.1, ht.2⟩⟩
      exact ⟨⟨hadj, hk.le, trivial⟩, by simp [y]⟩
    · exact (show False from mem_anchors.mp hz).elim
  · intro u v hu hv ha hb
    obtain ⟨m, rfl, hm⟩ := predecessor hk hu ha
    obtain ⟨n, rfl, hn⟩ := predecessor hk hv hb
    have he : m = n := by omega
    rw [he]
  · intro u v huv hu hv
    exact ⟨huv.1, old u hu huv.2.1, old v hv huv.2.2⟩
  · rintro (t | ⟨j,m⟩) hz
    · exact .inr (to_anchor hz.1)
    · obtain ⟨rfl,h⟩ := consecutive hz.1
      have hm : m.val ≤ next i := hz.2.2
      have he : m = k := by omega
      exact .inl (by rw [he])

/-- Extend one present path from its hub to any requested last index,
leaving every other allowable index fixed. -/
theorem grow {cut : Path G → ℕ} (hG : Valid G) (hi : present G c i)
    (hz : cut i = 0) (hp : IsPlanar (fanNetwork G c a cut))
    (n : ℕ) (hn : n < lengthOf (weight G c i)) :
    IsPlanar (fanNetwork G c a (Function.update cut i n)) := by
  induction n with
  | zero =>
    have h : Function.update cut i 0 = cut := by
      funext j
      by_cases hji : j = i
      · subst j
        simp [hz]
      · simp [hji]
    rwa [h]
  | succ n ih =>
    refine advance hG (ih (by omega)) hi ?_ ?_ ?_
    · simp
    · simpa using hn
    · intro j hji
      simp [hji]

private noncomputable def filled (G : Input) (c : Fin G.n → Bool) (S : Finset (Path G))
    (i : Path G) : ℕ := if i ∈ S then lengthOf (weight G c i) - 1 else 0

private theorem fill {S : Finset (Path G)} (hG : Valid G)
    (hp : IsPlanar (hubNetwork G c a))
    (hs : ∀ i ∈ S, present G c i) :
    IsPlanar (fanNetwork G c a (filled G c S)) := by
  induction S using Finset.induction_on with
  | empty =>
    have hz : filled G c ∅ = fun _ => 0 := by funext i; simp [filled]
    rw [hz]
    exact hp
  | @insert i S hi ih =>
    have hi' : present G c i := hs i (Finset.mem_insert_self _ _)
    have hlen : 0 < lengthOf (weight G c i) := by unfold lengthOf; split <;> decide
    have hcut : filled G c (insert i S) =
        Function.update (filled G c S) i (lengthOf (weight G c i) - 1) := by
      funext j
      by_cases hji : j = i
      · subst j
        simp [filled]
      · simp [filled,hji]
    rw [hcut]
    exact grow hG hi' (by simp [filled,hi]) (ih fun j hj =>
      hs j (Finset.mem_insert_of_mem hj)) _ (by omega)

/-- A live vertex is within the final cut on its path. -/
private theorem reached {z : Vertex G} (hz : inUse G c z) :
    fanSlot G (filled G c (Finset.univ.filter (present G c))) z := by
  rcases z with t | ⟨i,k⟩
  · trivial
  · change present G c i ∧ k.val < lengthOf (weight G c i) at hz
    change k.val ≤ filled G c _ i
    simp only [filled,Finset.mem_filter, Finset.mem_univ, true_and, if_pos hz.1]
    omega

/-- Pass to the frozen graph on live labels, deleting all unused slots. -/
theorem finish (hG : Valid G) (hp : IsPlanar (hubNetwork G c a)) :
    IsPlanar (inducedNetwork G c a) := by
  have h := fill (S := Finset.univ.filter (present G c)) hG hp
    (fun _ hx => (Finset.mem_filter.mp hx).2)
  refine Geo.pull h Subtype.val Subtype.val_injective ?_
  intro x y hxy
  exact ⟨hxy, reached (Finset.mem_filter.mp x.property).2,
    reached (Finset.mem_filter.mp y.property).2⟩

end Fans

/-- Grow every path at its specified length, then discard unused slots. -/
theorem fan {G : Input} {c : Fin G.n → Bool} {a : Arc G}
    (hG : Valid G) (hp : IsPlanar (hubNetwork G c a)) :
    IsPlanar (inducedNetwork G c a) :=
  Fans.finish hG hp

end Lax366914Proofs.Build
