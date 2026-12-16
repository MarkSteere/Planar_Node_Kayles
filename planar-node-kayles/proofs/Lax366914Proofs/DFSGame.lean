import Lax366914.Geography
import Mathlib.Logic.Relation

/-! A finite game with at most n choices per turn. A depth-first
evaluator never needs to inspect anything below its top stack frame.
We bound the length of its entire state, including saved candidates. -/
namespace Lax366914Proofs.DFS

open Lax434930.PolynomialTime

structure Game (n : ℕ) where
  Pos : Type
  start : Pos
  play : Pos → Fin n → Pos
  allow : Pos → Fin n → Prop
  wins : ℕ → Pos → Prop
  zero : ∀ s, ¬ wins 0 s
  succ : ∀ k s, wins (k+1) s ↔ ∃ i, allow s i ∧ ¬ wins k (play s i)
  board : Pos → Word

/-- Save the current position, its remaining rounds k and its j untried choices. -/
def stack (k j : ℕ) (board rest : Word) : Word :=
  (List.replicate k true ++ false :: (List.replicate j true ++ false :: board)) ++ rest

theorem stack_len (k j : ℕ) (board rest : Word) :
    (stack k j board rest).length = k + j + board.length + rest.length + 2 := by
  simp [stack]
  omega

variable {n : ℕ} {g : Game n} {f : Word → Word}

/-- A return is flagged by m. A child win b resumes the parent search.
A child loss ends that search immediately with a win for the parent. -/
structure Executes (f : Word → Word) {n : ℕ} (g : Game n) : Prop where
  bounded : ∀ s, (g.board s).length ≤ 2*n
  next : ∀ (m b : Bool) (k j : ℕ) (x : g.Pos) (rest : Word),
    ∃ (l : Bool) (y : Word),
      (∀ i : Fin n, j - 1 = i.val →
        (l = true ↔ g.allow x i) ∧ (g.allow x i → y = g.board (g.play x i))) ∧
      f ([m,b] ++ stack k j (g.board x) rest) =
        (let parent := stack k (j - 1) (g.board x) rest
         if m then
           if b then [false,false] ++ stack k j (g.board x) rest else [true,true] ++ rest
         else if k = 0 ∨ j = 0 then [true,false] ++ rest
         else if l then [false,false] ++ stack (k - 1) n y parent
         else [false,false] ++ parent)

/-- Only vertex indices strictly below j are still untried. -/
def partialWin (g : Game n) (k j : ℕ) (s : g.Pos) : Prop :=
  0 < k ∧ ∃ i : Fin n, i.val < j ∧ g.allow s i ∧ ¬ g.wins (k-1) (g.play s i)

theorem full (g : Game n) (k : ℕ) (s : g.Pos) :
    partialWin g k n s ↔ g.wins k s := by
  cases k with
  | zero => simp [partialWin, g.zero]
  | succ k => simp [partialWin, g.succ]

private theorem more (g : Game n) (k j : ℕ) (s : g.Pos) (hj : j < n) :
    partialWin g (k+1) (j+1) s ↔
      (g.allow s ⟨j,hj⟩ ∧ ¬ g.wins k (g.play s ⟨j,hj⟩)) ∨ partialWin g (k+1) j s := by
  simp only [partialWin, Nat.succ_pos, true_and, Nat.add_sub_cancel]
  constructor
  · rintro ⟨i,hi,hy⟩
    by_cases h : i.val = j
    · have e : i = (⟨j,hj⟩ : Fin n) := Fin.ext h
      exact .inl (e ▸ hy)
    · exact .inr ⟨i,by omega,hy⟩
  · rintro (hy | ⟨i,hi,hy⟩)
    · exact ⟨⟨j,hj⟩,Nat.lt_succ_self j,hy⟩
    · exact ⟨i,by omega,hy⟩

def event (f : Word → Word) (B : ℕ) (s t : Word) : Prop :=
  decide (s.length ≠ 2) = true ∧ f s = t ∧ s.length ≤ B ∧ t.length ≤ B

abbrev Trace (f : Word → Word) (B : ℕ) := Relation.ReflTransGen (event f B)

theorem frame_bound (h : Executes f g) (k j : ℕ) (s : g.Pos) (rest : Word)
    (hk : k ≤ n) (hj : j ≤ n) :
    (stack k j (g.board s) rest).length ≤ rest.length + (4*n+2) := by
  rw [stack_len]
  have := h.bounded s
  omega

private theorem emit {B : ℕ} (m r : Bool) {k j : ℕ} {board rest out : Word}
    (e : f ([m,r] ++ stack k j board rest) = out)
    (hi : 2 + (stack k j board rest).length ≤ B) (ho : out.length ≤ B) :
    Trace f B ([m,r] ++ stack k j board rest) out := by
  refine Relation.ReflTransGen.single ⟨?_,e,?_,ho⟩
  · simp [stack_len]
  · simpa only [List.length_append, List.length_cons, List.length_nil] using hi

private theorem resume (h : Executes f g) {B k j : ℕ} {s : g.Pos} {rest : Word}
    (b : Bool) (hi : 2 + (stack k j (g.board s) rest).length ≤ B) :
    Trace f B ([true,b] ++ stack k j (g.board s) rest)
      (if b then [false,false] ++ stack k j (g.board s) rest else [true,true] ++ rest) := by
  obtain ⟨_,_,_,he⟩ := h.next true b k j s rest
  apply emit true b (by simpa only [↓reduceIte] using he) hi
  rw [stack_len] at hi
  split <;> simp only [List.length_append, List.length_cons, List.length_nil, stack_len] <;> omega

/-- The suffix is preserved even when some moves are illegal. A frame
needs at most 4n + 2 bits and the two mode bits are shared by the stack. -/
theorem evaluate (h : Executes f g) (B k j : ℕ) (s : g.Pos) (rest : Word)
    (hk : k ≤ n) (hj : j ≤ n) (hb : 2 + rest.length + (k + 1) * (4*n+2) ≤ B) :
    ∃ b : Bool, Trace f B ([false,false] ++ stack k j (g.board s) rest) ([true,b] ++ rest) ∧
      (b = true ↔ partialWin g k j s) := by
  induction k generalizing s j rest with
  | zero =>
    obtain ⟨_,_,_,he⟩ := h.next false false 0 j s rest
    have hs := frame_bound h _ _ s rest hk hj
    simp only [Nat.zero_add, Nat.one_mul] at hb
    exact ⟨false, emit false false (by simpa using he) (by omega) (by simp; omega),
      by simp [partialWin]⟩
  | succ k ih =>
    induction j with
    | zero =>
      obtain ⟨_,_,_,he⟩ := h.next false false (k+1) 0 s rest
      have hs := frame_bound h _ _ s rest hk hj
      rw [Nat.succ_mul] at hb
      exact ⟨false, emit false false (by simpa using he) (by omega) (by simp; omega),
        by simp [partialWin]⟩
    | succ j ihj =>
      let i : Fin n := ⟨j,hj⟩
      let parent := stack (k+1) j (g.board s) rest
      have hpa : parent.length ≤ rest.length + (4*n+2) :=
        frame_bound h _ _ s rest hk (by omega)
      have hsa := frame_bound h _ _ s rest hk hj
      have ha : 2 + rest.length + ((k+1) * (4*n+2) + (4*n+2)) ≤ B := by
        rw [← Nat.succ_mul]
        exact hb
      have htop : 2 + (stack (k+1) (j+1) (g.board s) rest).length ≤ B := by omega
      have hpar : 2 + parent.length ≤ B := by omega
      obtain ⟨l,y,hl,he⟩ := h.next false false (k+1) (j+1) s rest
      obtain ⟨hok,hy⟩ := hl i (by simp [i])
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.succ_ne_zero, or_self, Nat.add_sub_cancel] at he
      cases l with
      | false =>
        have first : Trace f B ([false,false] ++ stack (k+1) (j+1) (g.board s) rest)
            ([false,false] ++ parent) := emit false false (by simpa using he) htop
              (by simpa only [List.length_append, List.length_cons, List.length_nil] using hpar)
        obtain ⟨b,hs,hw⟩ := ihj (by omega)
        have no : ¬ g.allow s ⟨j,hj⟩ := fun hp => Bool.false_ne_true (hok.mpr hp)
        exact ⟨b, first.trans hs, by rw [more g k j s hj]; simpa only [no, false_and, false_or] using hw⟩
      | true =>
        have yes := hok.mp rfl
        rw [hy yes] at he
        have hchild := frame_bound h k n (g.play s i) parent (by omega) (le_refl _)
        have hc : 2 + parent.length + (k+1) * (4*n+2) ≤ B := by omega
        have first : Trace f B ([false,false] ++ stack (k+1) (j+1) (g.board s) rest)
            ([false,false] ++ stack k n (g.board (g.play s i)) parent) :=
          emit false false (by simpa using he) htop (by
            simp only [List.length_append, List.length_cons, List.length_nil]
            rw [Nat.succ_mul] at hc
            omega)
        obtain ⟨b,hs,hw⟩ := ih n (g.play s i) parent (by omega) (le_refl _) hc
        rw [full] at hw
        have hr := resume h (k := k+1) (j := j) (s := s) (rest := rest) b hpar
        cases b with
        | false =>
          have no : ¬ g.wins k (g.play s i) := fun hp => Bool.false_ne_true (hw.mpr hp)
          refine ⟨true,(first.trans hs).trans hr,?_⟩
          rw [more g k j s hj]
          exact iff_of_true rfl (.inl ⟨yes,no⟩)
        | true =>
          obtain ⟨v,hv,hwv⟩ := ihj (by omega)
          have win : g.wins k (g.play s ⟨j,hj⟩) := hw.mp rfl
          refine ⟨v,((first.trans hs).trans hr).trans hv,?_⟩
          rw [more g k j s hj]
          simpa only [win, not_true_eq_false, and_false, false_or] using hwv

/-- All terminating computations from the same state give the same answer.
This permits existential definitions of languages without asking the game
to supply a separate proof that encodings are injective. -/
theorem answer_unique {B : ℕ} {s : Word} {a b : Bool}
    (ha : Trace f B s [true,a]) (hb : Trace f B s [true,b]) : a = b := by
  induction ha using Relation.ReflTransGen.head_induction_on with
  | refl =>
    rcases hb.cases_head with e | ⟨_,h,_⟩
    · simpa using e
    · have := h.1
      simp at this
  | @head s t hst _ ih =>
    rcases hb.cases_head with e | ⟨v,h,ht⟩
    · have := hst.1
      simp [e] at this
    · have he : v = t := h.2.1.symm.trans hst.2.1
      exact ih (he ▸ ht)

end Lax366914Proofs.DFS
