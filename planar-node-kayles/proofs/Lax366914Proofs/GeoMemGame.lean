import Lax366914Proofs.GeoMemParse
import Lax366914Proofs.DFSDefs

/-! The frame contains the current vertex followed by the set of visited
vertices. To test a destination, read its visited bit and the directed
matrix entry in the unique row marked by the current vertex. -/
namespace Lax366914Proofs.GeoMem

open Lax366914.Geography
open Lax783278Proofs Lax783278Proofs.DepthFirst Lax783278Proofs.MachineCode
open Lax434930.PolynomialTime
open Lax434930Proofs.InclusionAux.TimeHelpers.Streaming
open scoped Classical

abbrev Position (n : ℕ) := Fin n × Finset (Fin n)

def pack {n : ℕ} (s : Position n) : Word := clauseBits {s.1} ++ clauseBits s.2

theorem pack_length {n : ℕ} (s : Position n) : (pack s).length = n + n := by
  rw [pack, List.length_append, clauseBits_length, clauseBits_length]

theorem pack_current {n : ℕ} (s : Position n) (u : Fin n) (rest : Word) :
    bit (pack s ++ rest) u.val = decide (u = s.1) := by
  rw [pack, List.append_assoc, clauseBits_bit]
  simp

theorem pack_seen {n : ℕ} (s : Position n) (u : Fin n) (rest : Word) :
    bit (pack s ++ rest) (n + u.val) = decide (u ∈ s.2) := by
  rw [pack, List.append_assoc, bit_append_shift _ _ _ _ (clauseBits_length _),
    clauseBits_bit]

def game (G : Input) : DFS.Game G.n where
  Pos := Position G.n
  start := (G.start, {G.start})
  play s i := (i, insert i s.2)
  allow s i := i ∉ s.2 ∧ G.arc s.1 i
  wins k s := WinningAfter G k s.1 s.2
  zero s := by simp [WinningAfter]
  succ k s := by
    rw [WinningAfter]
    constructor
    · rintro ⟨e, he, hlose⟩
      obtain ⟨_, htail, hedge, hnew⟩ := Finset.mem_filter.mp he
      exact ⟨e.2, ⟨hnew, htail ▸ hedge⟩, hlose⟩
    · rintro ⟨i, ⟨hnew, hedge⟩, hlose⟩
      exact ⟨(s.1, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hedge, hnew⟩, hlose⟩
  board := pack

variable {I : Type}

def incomingTest (N J : Number I) (src bits : I) : Test I :=
  let n := N.rename some
  let j := J.rename some
  let u : Number (Option I) := .length none
  Test.exists N ((Test.input (some bits) u).and
    (Test.input (some src) ((n.add (.constant 1)).add (n.add ((u.mul n).add j)))))

def legalTest (N J : Number I) (src bits : I) : Test I :=
  (Test.input bits (N.add J)).not.and (incomingTest N J src bits)

theorem incomingTest_correct (N J : Number I) (src bits : I) (a : I → Word)
    (G : Input) (s : Position G.n) (j : Fin G.n) (rest : Word)
    (hn : N.value a = G.n) (hj : J.value a = j.val)
    (hw : a src = word G) (hb : a bits = pack s ++ rest) :
    (incomingTest N J src bits).value a = true ↔ G.arc s.1 j := by
  simp only [incomingTest, Test.exists_true, Test.and, Bool.and_eq_true,
    Test.input, Number.add, Number.mul, Number.constant, Number.rename, extend_some,
    Number.length, extend, Option.elim_none, Option.elim_some, List.length_replicate]
  change (∃ i, i < N.value a ∧ bit (a bits) i = true ∧
    bit (a src) (N.value a + 1 + (N.value a + (i * N.value a + J.value a))) = true) ↔ _
  rw [hw, hb, hn, hj]
  constructor
  · rintro ⟨i, hi, hu, he⟩
    have hu' : (⟨i,hi⟩ : Fin G.n) = s.1 := by
      rw [pack_current _ ⟨i,hi⟩, decide_eq_true_eq] at hu
      exact hu
    rw [arcBit G ⟨i,hi⟩ j, decide_eq_true_eq] at he
    exact hu' ▸ he
  · intro he
    refine ⟨s.1.val, s.1.isLt, ?_, ?_⟩
    · rw [pack_current, decide_eq_true_eq]
    · rw [arcBit, decide_eq_true_eq]
      exact he

theorem legalTest_correct (N J : Number I) (src bits : I) (a : I → Word)
    (G : Input) (s : Position G.n) (j : Fin G.n) (rest : Word)
    (hn : N.value a = G.n) (hj : J.value a = j.val)
    (hw : a src = word G) (hb : a bits = pack s ++ rest) :
    (legalTest N J src bits).value a = true ↔ j ∉ s.2 ∧ G.arc s.1 j := by
  change ((!bit (a bits) (N.value a + J.value a)) &&
    (incomingTest N J src bits).value a) = true ↔ _
  rw [Bool.and_eq_true, incomingTest_correct N J src bits a G s j rest hn hj hw hb,
    hb, hn, hj, pack_seen, Bool.not_eq_true', decide_eq_false_iff_not]

private theorem clauseLoop {n : ℕ} (N : Number I) (t : Test (Option I)) (a : I → Word)
    (S : Finset (Fin n)) (hn : N.value a = n)
    (ht : ∀ k : Fin n, t.value (extend a (List.replicate k.val true)) = true ↔ k ∈ S) :
    (Code.loop N t.code).eval a = clauseBits S := by
  rw [Code.eval_loop, hn, ← map_finRange_val]
  simp only [Test.correct, ← List.map_eq_flatMap, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro k _
  exact Bool.eq_iff_iff.mpr ((ht k).trans (Iff.of_eq decide_eq_true_eq).symm)

def childCode (N J : Number I) (_src bits : I) : Code I :=
  let dest := Test.eq (Number.length none) (J.rename some)
  let wasSeen := Test.input (some bits) ((N.rename some).add (.length none))
  .append (Code.loop N dest.code) (Code.loop N (dest.or wasSeen).code)

theorem childCode_correct (N J : Number I) (src bits : I) (a : I → Word)
    {n : ℕ} (s : Position n) (j : Fin n) (rest : Word)
    (hn : N.value a = n) (hj : J.value a = j.val) (hb : a bits = pack s ++ rest) :
    (childCode N J src bits).eval a = pack (j, insert j s.2) := by
  unfold childCode
  rw [eval_append, pack]
  apply congrArg₂ (· ++ ·)
  · apply clauseLoop _ _ _ _ hn
    intro k
    simp [Test.eq_value, Number.length, Number.rename, extend, hj, Fin.val_inj]
  · apply clauseLoop _ _ _ _ hn
    intro k
    simp only [Test.or, Bool.or_eq_true, Test.eq_value, decide_eq_true_eq,
      Test.input, Number.length, Number.rename, Number.add, extend_some,
      extend, Option.elim_none, Option.elim_some, List.length_replicate]
    change k.val = J.value a ∨ bit (a bits) (N.value a + k.val) = true ↔
      k ∈ insert j s.2
    rw [hn, hj, hb, pack_seen, decide_eq_true_eq, Fin.val_inj, Finset.mem_insert]

def program : DFS.Program where
  initial := initial
  width N := N.add N
  legal := legalTest
  child := childCode

theorem compiled (G : Input) : DFS.Compiled program (word G) (game G) where
  header := width_word G
  init := initial_ok _ G rfl
  bounded s := le_of_eq ((pack_length (n := G.n) s).trans (two_mul _).symm)
  width _ _ hn s := (congrArg₂ Nat.add hn hn).trans (pack_length (n := G.n) s).symm
  legal N J src bits a s j rest hn hj hw hb :=
    legalTest_correct N J src bits a G s j rest hn hj hw hb
  child N J src bits a s j rest hn hj _ hb _ :=
    childCode_correct N J src bits a s j rest hn hj hb

end Lax366914Proofs.GeoMem
