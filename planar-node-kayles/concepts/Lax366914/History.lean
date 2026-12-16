import Lax366914.Construction
import Lax366914.NodeKayles

/-!
---
title: Histories, intact paths and the surviving core
type: definition
---
A history lists the vertices actually chosen, in order. Every choice must
be legal on the full board left by the preceding choices. This includes
moves on path fragments. The record $R$ contains exactly the actions
chosen as moves. Deleting an action as a neighbor does not record it.

An intact path still has every one of its original vertices, even if all
its attachments have disappeared. The core $K$ consists of the surviving
actions, the extra vertex if it survives, and all vertices of the intact
paths. The total $B$ is the XOR of the weights of these paths, counted once
each. The charge of an action counts just the intact paths attached to it.

A vertex is entered if it is the start or the head of a recorded arc.
A surviving action is supported if its tail is entered. A history is
admissible if all currently supported actions have the same tail, including
the case of no supported actions. Earlier positions may be inadmissible.
-/

namespace Lax366914.History

open Geography Construction
open scoped Classical

variable (G : Input) (c : Fin G.n → Bool) (a : Arc G)

/-- Legality is checked before each ordinary deletion. -/
def LegalFrom : Finset (Vertex G) → List (Vertex G) → Prop
  | _, [] => True
  | S, v :: rest =>
      v ∈ S ∧ LegalFrom (NodeKayles.move (network G c a) S v) rest

def Legal (H : List (Vertex G)) : Prop :=
  LegalFrom G c a (live G c) H

/-- The full position, with any surviving path fragments still present. -/
noncomputable def remaining (H : List (Vertex G)) : Finset (Vertex G) :=
  H.foldl (NodeKayles.move (network G c a)) (live G c)

noncomputable def record (H : List (Vertex G)) : Finset (Arc G) :=
  Finset.univ.filter fun e => Sum.inl (some e) ∈ H

def Entered (R : Finset (Arc G)) (u : Fin G.n) : Prop :=
  u = G.start ∨ ∃ e ∈ R, e.2 = u

def Departed (R : Finset (Arc G)) (u : Fin G.n) : Prop :=
  ∃ e ∈ R, e.1 = u

noncomputable def intact (S : Finset (Vertex G)) : Finset (Path G) :=
  Finset.univ.filter fun i =>
    present G c i ∧
    ∀ k : Fin 68, k.val < lengthOf (weight G c i) → Sum.inr (i, k) ∈ S

noncomputable def core (S : Finset (Vertex G)) : Finset (Vertex G) :=
  S.filter fun v =>
    match v with
    | .inl _ => True
    | .inr (i, _) => i ∈ intact G c S

noncomputable def K (H : List (Vertex G)) : Finset (Vertex G) :=
  core G c (remaining G c a H)

noncomputable def B (S : Finset (Vertex G)) : ℕ :=
  total G c (intact G c S)

noncomputable def charge (S : Finset (Vertex G)) (e : Arc G) : ℕ :=
  total G c ((intact G c S).filter fun i => attached G i (some e))

def Supported (S : Finset (Vertex G)) (R : Finset (Arc G)) (e : Arc G) : Prop :=
  Sum.inl (some e) ∈ S ∧ Entered G R e.1

def Admissible (H : List (Vertex G)) : Prop :=
  ∀ e f, Supported G (K G c a H) (record G H) e →
    Supported G (K G c a H) (record G H) f → e.1 = f.1

end Lax366914.History
