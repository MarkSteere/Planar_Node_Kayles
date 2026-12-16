import Lax366914Proofs.Insert

/-! The local drawing operations used at an opposite pair. Each new label is
reassigned while incidences away from that label are kept, except for the
edge replaced in a subdivision. -/
namespace Lax366914Proofs.Build.Patches

open Lax68.Planar
variable {V : Type*} [Finite V] {F H : SimpleGraph V} {a b x y z p q t r : V}

def fork (F : SimpleGraph V) (p x y : V) : Prop := F.Adj p x ∧ F.Adj p y

def onlyThree (F : SimpleGraph V) (x p q r : V) : Prop :=
  ∀ a, F.Adj x a → a = p ∨ a = q ∨ a = r

structure Step (F H : SimpleGraph V) (t : V) : Prop where
  planar : IsPlanar H
  keep : ∀ {a b}, F.Adj a b → a ≠ t → b ≠ t → H.Adj a b
  prev : ∀ {a b}, H.Adj a b → a ≠ t → b ≠ t → F.Adj a b

structure Divide (F H : SimpleGraph V) (x y t : V) : Prop where
  planar : IsPlanar H
  keep : ∀ {a b}, F.Adj a b → a ≠ t → b ≠ t → (a ≠ x ∨ b ≠ y) →
    (a ≠ y ∨ b ≠ x) → H.Adj a b
  prev : ∀ {a b}, H.Adj a b → a ≠ t → b ≠ t → F.Adj a b

def put (F : SimpleGraph V) (t : V) (nei : V → Prop) : SimpleGraph V where
  Adj a b := a ≠ b ∧
    ((F.Adj a b ∧ a ≠ t ∧ b ≠ t) ∨ (a = t ∧ nei b) ∨ (b = t ∧ nei a))
  symm := by
    constructor
    rintro a b ⟨h,h'⟩
    refine ⟨h.symm,?_⟩
    rcases h' with ⟨h₁,h₂,h₃⟩ | h₄ | h₅
    · exact .inl ⟨h₁.symm,h₃,h₂⟩
    · exact .inr (.inr h₄)
    · exact .inr (.inl h₅)
  loopless := ⟨fun _ h => h.1 rfl⟩

def erase (F : SimpleGraph V) (x y : V) : SimpleGraph V where
  Adj a b := F.Adj a b ∧ (a ≠ x ∨ b ≠ y) ∧ (a ≠ y ∨ b ≠ x)
  symm := by
    constructor
    rintro a b ⟨h,h₁,h₂⟩
    exact ⟨h.symm,h₂.symm,h₁.symm⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

variable {nei : V → Prop}

omit [Finite V] in
theorem put_old (had : (put F t nei).Adj a b) (ha : a ≠ t) (hb : b ≠ t) :
    F.Adj a b := by
  rcases had.2 with h | h | h
  · exact h.1
  · exact (ha h.1).elim
  · exact (hb h.1).elim

omit [Finite V] in
theorem put_new (had : (put F t nei).Adj t a) : nei a := by
  rcases had.2 with h | h | h
  · exact (h.2.1 rfl).elim
  · exact h.2
  · exact (had.ne h.1.symm).elim

omit [Finite V] in
theorem put_step (hp : IsPlanar (put F t nei)) : Step F (put F t nei) t where
  planar := hp
  keep h ha hb := ⟨h.ne,.inl ⟨h,ha,hb⟩⟩
  prev := put_old

omit [Finite V] in
theorem put_edge (h : nei a) (ha : a ≠ t) : (put F t nei).Adj t a :=
  ⟨ha.symm,.inr (.inl ⟨rfl,h⟩)⟩

theorem tri (h : IsPlanar F) (hy : F.Adj x y) (hz : F.Adj x z) (hx : onlyThree F x y z r)
    (hyz : y ≠ z) (hxt : x ≠ t) (hyt : y ≠ t) (hzt : z ≠ t) :
    ∃ H, Step F H t ∧ H.Adj t x ∧ fork H t y z ∧ onlyThree H t x y z := by
  refine ⟨put F t (fun a => a = x ∨ a = y ∨ a = z),put_step ?_,put_edge (.inl rfl) hxt,
    ⟨put_edge (.inr (.inl rfl)) hyt,put_edge (.inr (.inr rfl)) hzt⟩,fun _ => put_new⟩
  apply Geo.wedge h hy hz hyz hxt hyt hzt _ put_old (fun h => put_new (nei := fun a => a = x ∨ a = y ∨ a = z) h)
  intro a b ha hb hay haz hby hbz
  exact (((hx _ ha).resolve_left hay).resolve_left haz).trans
    (((hx _ hb).resolve_left hby).resolve_left hbz).symm

theorem two (h : IsPlanar F) (hy : F.Adj x y) (hz : F.Adj x z) (hx : onlyThree F x y z r)
    (hyz : y ≠ z) (hxt : x ≠ t) (hyt : y ≠ t) (hzt : z ≠ t) (flag : Prop) :
    ∃ H, Step F H t ∧ (flag → fork H t y z) ∧ (∀ a, H.Adj t a → a = y ∨ a = z) := by
  classical
  by_cases hf : flag
  · refine ⟨put F t (fun a => a = y ∨ a = z),put_step ?_,
      fun _ => ⟨put_edge (.inl rfl) hyt,put_edge (.inr rfl) hzt⟩,fun _ => put_new⟩
    apply Geo.wedge h hy hz hyz hxt hyt hzt _ put_old (fun h => .inr (put_new (nei := fun a => a = y ∨ a = z) h))
    intro a b ha hb hay haz hby hbz
    exact (((hx _ ha).resolve_left hay).resolve_left haz).trans
      (((hx _ hb).resolve_left hby).resolve_left hbz).symm
  · refine ⟨put F t (fun _ => False), put_step ?_,fun hf' => (hf hf').elim,
      fun _ h' => False.elim (put_new h')⟩
    apply Geo.mono h
    intro a b hab
    rcases hab.2 with ho | ho | ho
    · exact ho.1
    · exact ho.2.elim
    · exact ho.2.elim

theorem stack (h : IsPlanar F) (hy : F.Adj x y) (hxt : x ≠ t) (hyt : y ≠ t) :
    ∃ H, Step F H t ∧ fork H t x y ∧ onlyThree H t x y y := by
  refine ⟨put F t (fun a => a = x ∨ a = y),put_step ?_,
    ⟨put_edge (.inl rfl) hxt,put_edge (.inr rfl) hyt⟩,
    fun _ h => (put_new h).imp id (fun h => .inl h)⟩
  exact Geo.stack h hy hxt hyt put_old (fun h => put_new (nei := fun a => a = x ∨ a = y) h)

theorem divide (h : IsPlanar F) (hy : F.Adj x y) (hxt : x ≠ t) (hyt : y ≠ t) :
    ∃ H, Divide F H x y t ∧ fork H t x y ∧ onlyThree H t x y y := by
  refine ⟨put (erase F x y) t (fun a => a = x ∨ a = y),⟨?_,?_,?_⟩,
    ⟨put_edge (.inl rfl) hxt,put_edge (.inr rfl) hyt⟩,
    fun _ h => (put_new h).imp id (fun h => .inl h)⟩
  · apply Geo.subdivide (H := put (erase F x y) t (fun a => a = x ∨ a = y)) h hy hxt hyt
      (fun a b c => (put_old (F := erase F x y) a b c).1)
      (fun a => put_new (nei := fun a => a = x ∨ a = y) a)
    intro hbad
    exact (put_old hbad hxt hyt).2.1.elim (fun hn => hn rfl) (fun hn => hn rfl)
  · intro a b hab ha hb h₁ h₂
    exact ⟨hab.ne,.inl ⟨⟨hab,h₁,h₂⟩,ha,hb⟩⟩
  · intro a b hab ha hb
    exact (put_old hab ha hb).1

theorem double (h : IsPlanar F) (hy : F.Adj x y) (hxp : x ≠ p) (hyp : y ≠ p)
    (hxq : x ≠ q) (hyq : y ≠ q) (hpq : p ≠ q) :
    ∃ H, IsPlanar H ∧ fork H p x y ∧ fork H q x y ∧
      (∀ {a b}, F.Adj a b → a ≠ p → b ≠ p → a ≠ q → b ≠ q →
        (a ≠ x ∨ b ≠ y) → (a ≠ y ∨ b ≠ x) → H.Adj a b) ∧
      (∀ {a b}, H.Adj a b → a ≠ p → b ≠ p → a ≠ q → b ≠ q → F.Adj a b) ∧
      (∀ a, H.Adj p a → a = x ∨ a = y) ∧ (∀ a, H.Adj q a → a = x ∨ a = y) := by
  obtain ⟨G,hG,⟨ha,hb⟩,hc⟩ := divide h hy hxp hyp
  obtain ⟨H,hH,hq,limq⟩ := two hG.planar ha hb hc hy.ne hpq hxq hyq True
  refine ⟨H,hH.planar,⟨hH.keep ha hpq hxq,hH.keep hb hpq hyq⟩,hq trivial,
    fun h ha hb ha' hb' h₁ h₂ => hH.keep (hG.keep h ha hb h₁ h₂) ha' hb',
    fun h ha hb ha' hb' => hG.prev (hH.prev h ha' hb') ha hb,?_,limq⟩
  intro a hpa
  have han : a ≠ q := by
    intro he
    subst a
    exact (limq _ hpa.symm).elim (fun hp => hxp hp.symm) (fun hp => hyp hp.symm)
  exact (hc _ (hH.prev hpa hpq han)).imp id (fun h' => h'.elim id id)

end Lax366914Proofs.Build.Patches
