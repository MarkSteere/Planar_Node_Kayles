import Lax366914Proofs.GeoMemHeader

/-! A linear-size board has two blocks of n bits. The first identifies the
token. The second marks vertices already visited. A malformed input is
rejected before any game search begins. -/
namespace Lax366914Proofs.GeoMem

open Lax366914.Geography
open Lax783278Proofs Lax783278Proofs.DepthFirst Lax783278Proofs.MachineCode
open Lax434930.PolynomialTime
open Lax434930Proofs.InclusionAux.TimeHelpers.Streaming
open scoped Classical

def TailShape (n : ℕ) (b : Word) : Prop :=
  b.length = n + n * n ∧ ∃ i, i < n ∧ ∀ j, j < n → bit b j = decide (j = i)

def WellFormed (w : Word) : Prop :=
  inputVars w < w.length ∧ TailShape (inputVars w) (afterVars w)

theorem encoded (G : Input) : WellFormed (word G) := by
  rw [WellFormed, width_word, suffix_word, TailShape]
  refine ⟨?_, ?_, G.start.val, G.start.isLt, ?_⟩
  · rw [word_rows]; simp
  · rw [List.length_append, clauseBits_length, clausesBits_length, rows_length]
  · intro j hj
    rw [clauseBits_bit _ ⟨j, hj⟩]
    simp [Fin.ext_iff]

private def fromRows {n : ℕ} (s : Fin n) (cs : List (Finset (Fin n))) : Input :=
  ⟨n, fun u v => v ∈ matrixRow cs u, s⟩

private theorem fromRows_eq {n : ℕ} (s : Fin n) (cs : List (Finset (Fin n)))
    (hlen : cs.length = n) : rows (fromRows s cs) = cs := by
  unfold rows
  apply List.ext_getElem
  · simp [fromRows, hlen]
  intro i hi hi'
  rw [List.getElem_map, List.getElem_finRange]
  ext v
  rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
  let z : Fin n := v
  have he := congrArg (fun a : Option (Finset (Fin n)) => a.getD ∅)
    (List.getElem?_eq_getElem (l := cs) hi')
  exact Iff.of_eq (congrArg (fun B : Finset (Fin n) => z ∈ B) he)

private theorem read_marker {n : ℕ} {b : Word} (h : TailShape n b) :
    ∃ (s : Fin n) (m : Word), b = clauseBits {s} ++ m ∧ m.length = n * n := by
  obtain ⟨hlen, i, hi, htest⟩ := h
  obtain ⟨C, m, hm⟩ := readClause_total n b (by omega)
  have he : b = clauseBits C ++ m := readClause_sound hm
  have hc : C = {⟨i,hi⟩} := by
    ext j
    have hb := htest j.val j.isLt
    rw [he, clauseBits_bit] at hb
    simpa only [decide_eq_decide, Finset.mem_singleton, Fin.ext_iff] using hb
  refine ⟨⟨i,hi⟩, m, by rw [← hc]; exact he, ?_⟩
  have := readClause_length hm
  omega

theorem decode {w : Word} (h : WellFormed w) : ∃ G : Input, word G = w := by
  obtain ⟨n, b, hread⟩ := readUnary_total w h.1
  obtain ⟨hsize, hdrop, _⟩ := readUnary_leading hread
  have hn : inputVars w = n := hsize
  have hb : afterVars w = b := by rwa [afterVars, hn]
  have ht := h.2
  rw [hn, hb] at ht
  obtain ⟨s, m, hm, hml⟩ := read_marker ht
  obtain ⟨cs, rest, hcs⟩ := readClauses_total n n m (by omega)
  have hrest : rest = [] := by
    have := readClauses_length hcs
    exact List.length_eq_zero_iff.mp (by omega)
  obtain ⟨hlen, heq⟩ := readClauses_sound hcs
  rw [hrest, List.append_nil] at heq
  refine ⟨fromRows s cs, ?_⟩
  rw [word_rows, fromRows_eq _ _ hlen, readUnary_sound hread, hm, heq]
  rfl

def tailTest {I : Type} (n : Number I) (b : I) : Test I :=
  (Test.eq (.length b) (n.add (n.mul n))).and
    (Test.exists n (Test.forall (n.rename some)
      (Test.sameBit (Test.input (some (some b)) (.length none))
        (Test.eq (.length none) (.length (some none))))))

theorem tailTest_value {I : Type} (n : Number I) (b : I) (a : I → Word) :
    (tailTest n b).value a = true ↔ TailShape (n.value a) (a b) := by
  simp only [tailTest, Test.and, Bool.and_eq_true, Test.eq_value, decide_eq_true_eq,
    Test.exists_true, Test.forall_true, sameBit_value, Test.input, Number.add, Number.mul,
    Number.rename, Number.length, extend_some, extend, Option.elim_some, Option.elim_none,
    List.length_replicate, TailShape, bit]

def initial : Code Bool :=
  let n : Number (Option (Option Bool)) := .length (some none)
  let mark := boundedTakeCode n none
  graphHeaderCode false <|
    Code.when ((Test.lt n (.length (some (some false)))).and (tailTest n none))
      (.append (.literal [false, false]) (frameCode n n (.append mark mark)))
      (.literal [true, false])

theorem initial_eval (a : Bool → Word) :
    initial.eval a = if WellFormed (a false) then
        [false, false] ++ rawFrame (inputVars (a false)) (inputVars (a false))
          (((afterVars (a false)).take (inputVars (a false))) ++
            ((afterVars (a false)).take (inputVars (a false))))
      else [true, false] := by
  unfold initial graphHeaderCode
  simp only [eval_bind, Number.correct, dropCode_eval, Code.eval_when, Test.and,
    Bool.and_eq_true, Test.lt, decide_eq_true_eq, tailTest_value,
    eval_append, frameCode_eval, boundedTakeCode_eval, Number.length, Number.add,
    Number.constant, extend, Option.elim_none, Option.elim_some, List.length_replicate,
    leadingOnes_value]
  exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

theorem initial_ok (a : Bool → Word) (G : Input) (ha : a false = word G) :
    initial.eval a = [false, false] ++
      rawFrame G.n G.n (clauseBits {G.start} ++ clauseBits {G.start}) := by
  rw [initial_eval, ha, if_pos (encoded G), width_word, suffix_word]
  have ht := List.take_left (l₁ := clauseBits {G.start}) (l₂ := (rows G).flatMap clauseBits)
  rw [clauseBits_length] at ht
  rw [ht]

theorem initial_bad (a : Bool → Word) (h : ¬ ∃ G : Input, word G = a false) :
    initial.eval a = [true, false] := by
  rw [initial_eval, if_neg (fun hw => h (decode hw))]

end Lax366914Proofs.GeoMem
