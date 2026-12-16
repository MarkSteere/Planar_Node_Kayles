import Lax366914Proofs.PairSteps

/-! Local insertion sequences for the three opposite-pair patterns. A side
contains the conflict with the third arc, the transition to it, and the
reply if the conflict is on exits. Two more transitions share the pair.

The opposite actions are x and y. The third actions are z and (when
present) w. The two transition hubs of the pair are p and q. The first
side receives its further transition t and optional reply r. On the other
side, these labels are u and s. In the proof, each gᵢ records which
edges persist in the new drawing Gᵢ. The neighbor checks justify
every application of a wedge. -/
namespace Lax366914Proofs.Build.Patches
open Lax68.Planar
variable {V : Type*} [Finite V]

def side (H : SimpleGraph V) (x y z t r : V) (flag : Prop) : Prop :=
  H.Adj x z ∧ fork H t y z ∧ (flag → fork H r x z)

def preserves (F H : SimpleGraph V) (vs : List V) : Prop :=
  ∀ ⦃a b⦄, F.Adj a b → a ∉ vs → b ∉ vs → H.Adj a b

def twin (H : SimpleGraph V) (x y p q : V) : Prop := fork H p x y ∧ fork H q x y

/-- P2. The unassigned pair action y is at the midpoint. Place the
transition t beside x. Subdivide x–y and draw the second transition on
the same two actions. If x and z are exits, place their reply beside t. -/
theorem p2 {F : SimpleGraph V} (h : IsPlanar F) (x y z p q t r : V) (U : Prop)
    (nd : [x, y, z, p, q, t, r].Nodup)
    (hxy : F.Adj x y) (hxz : F.Adj x z)
    (nx : onlyThree F x y z z) :
    ∃ H, IsPlanar H ∧ preserves F H [x, y, p, q, t, r] ∧ twin H x y p q ∧
      side H x y z t r U := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true,
    not_or, List.nodup_nil, and_true] at nd
  obtain ⟨⟨hxyn, hxzn, hxpn, hxqn, hxtn, hxrn⟩,
    ⟨hyzn, hypn, hyqn, hytn, hyrn⟩,
    ⟨hzpn, hzqn, hztn, hzrn⟩,
    ⟨hpqn, hptn, hprn⟩,
    ⟨hqtn, hqrn⟩,
    htrn⟩ := nd
  obtain ⟨G1, g1, htx, ⟨hty, htz⟩, nt⟩ :=
    tri h hxy hxz nx hyzn hxtn hytn hztn
  obtain ⟨G2, g2, ⟨hpx, hpy⟩, ⟨hqx, hqy⟩, keep2, prev2, limp, limq⟩ :=
    double g1.planar (g1.keep hxy hxtn hytn) hxpn hypn hxqn hyqn hpqn
  have n3 : onlyThree G2 t x z y := by
    intro a ha
    by_cases bax : a = x
    · exact .inl bax
    by_cases baz : a = z
    · exact .inr (.inl baz)
    by_cases bay : a = y
    · exact .inr (.inr bay)
    by_cases bap : a = p
    · subst a
      rcases limp _ ha.symm with hz|hz <;> grind
    by_cases baq : a = q
    · subst a
      rcases limq _ ha.symm with hz|hz <;> grind
    have prevh2 := prev2 ha (Ne.symm hptn) bap (Ne.symm hqtn) baq
    rcases nt _ prevh2 with hh|hh|hh <;> grind
  obtain ⟨G3, g3, fr, limr⟩ :=
    two g2 (keep2 htx (Ne.symm hptn) hxpn (Ne.symm hqtn) hxqn (.inl (Ne.symm hxtn))
        (.inl (Ne.symm hytn))) (keep2 htz (Ne.symm hptn) hzpn (Ne.symm hqtn) hzqn (.inl (Ne.symm hxtn))
        (.inl (Ne.symm hytn))) n3 hxzn htrn hxrn hzrn U
  refine ⟨G3, g3.planar, ?_, ?_, ?_⟩
  · intro a b hab ha hb
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ha hb
    obtain ⟨haxn, hayn, hapn, haqn, hatn, harn⟩ := ha
    obtain ⟨hbxn, hbyn, hbpn, hbqn, hbtn, hbrn⟩ := hb
    exact (g3.keep (keep2 (g1.keep hab hatn hbtn) hapn hbpn haqn hbqn (.inl haxn) (.inl hayn)) harn hbrn)
  · exact ⟨⟨(g3.keep hpx hprn hxrn), (g3.keep hpy hprn hyrn)⟩, ⟨(g3.keep hqx hqrn hxrn),
        (g3.keep hqy hqrn hyrn)⟩⟩
  · exact ⟨(g3.keep (keep2 (g1.keep hxz hxtn hztn) hxpn hzpn hxqn hzqn (.inr (Ne.symm hyzn))
        (.inl hxyn)) hxrn hzrn),
      ⟨(g3.keep (keep2 hty (Ne.symm hptn) hypn (Ne.symm hqtn) hyqn (.inl (Ne.symm hxtn))
        (.inl (Ne.symm hytn))) htrn hyrn), (g3.keep (keep2 htz (Ne.symm hptn) hzpn (Ne.symm hqtn) hzqn
        (.inl (Ne.symm hxtn)) (.inl (Ne.symm hytn))) htrn hzrn)⟩,
      fun hf => ⟨(fr hf).1, (fr hf).2⟩⟩

/-- P34. Both endpoints carry actions of the pair. Insert u before t.
When t is inserted, u is the one additional neighbor of x. -/
theorem p34 {F : SimpleGraph V} (h : IsPlanar F) (x y z w p q t r u s : V) (U W : Prop)
    (nd : [x, y, z, w, p, q, t, r, u, s].Nodup)
    (hxy : F.Adj x y) (hxz : F.Adj x z) (hyw : F.Adj y w)
    (nx : onlyThree F x y z z) (ny : onlyThree F y x w w) :
    ∃ H, IsPlanar H ∧ preserves F H [x, y, p, q, t, r, u, s] ∧ twin H x y p q ∧
      side H x y z t r U ∧ side H y x w u s W := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true,
    not_or, List.nodup_nil, and_true] at nd
  obtain ⟨⟨hxyn, hxzn, hxwn, hxpn, hxqn, hxtn, hxrn, hxun, hxsn⟩,
    ⟨hyzn, hywn, hypn, hyqn, hytn, hyrn, hyun, hysn⟩,
    ⟨hzwn, hzpn, hzqn, hztn, hzrn, hzun, hzsn⟩,
    ⟨hwpn, hwqn, hwtn, hwrn, hwun, hwsn⟩,
    ⟨hpqn, hptn, hprn, hpun, hpsn⟩,
    ⟨hqtn, hqrn, hqun, hqsn⟩,
    ⟨htrn, htun, htsn⟩,
    ⟨hrun, hrsn⟩,
    husn⟩ := nd
  obtain ⟨G1, g1, huy, ⟨hux, huw⟩, nu⟩ :=
    tri h hxy.symm hyw ny hxwn hyun hxun hwun
  have n2 : onlyThree G1 x y z u := by
    intro a ha
    by_cases h : a = u
    · exact .inr (.inr h)
    · have hh := g1.prev ha hxun h
      rcases nx _ hh with h₁ | h₁ | h₁
      · exact .inl h₁
      · exact .inr (.inl h₁)
      · exact .inr (.inl h₁)
  obtain ⟨G2, g2, htx, ⟨hty, htz⟩, nt⟩ :=
    tri g1.planar (g1.keep hxy hxun hyun) (g1.keep hxz hxun hzun) n2 hyzn hxtn hytn hztn
  obtain ⟨G3, g3, ⟨hpx, hpy⟩, ⟨hqx, hqy⟩, keep3, prev3, limp, limq⟩ :=
    double g2.planar (g2.keep (g1.keep hxy hxun hyun) hxtn hytn) hxpn hypn hxqn hyqn hpqn
  have n4 : onlyThree G3 t x z y := by
    intro a ha
    by_cases bax : a = x
    · exact .inl bax
    by_cases baz : a = z
    · exact .inr (.inl baz)
    by_cases bay : a = y
    · exact .inr (.inr bay)
    by_cases bap : a = p
    · subst a
      rcases limp _ ha.symm with hz|hz <;> grind
    by_cases baq : a = q
    · subst a
      rcases limq _ ha.symm with hz|hz <;> grind
    have prevh3 := prev3 ha (Ne.symm hptn) bap (Ne.symm hqtn) baq
    rcases nt _ prevh3 with hh|hh|hh <;> grind
  obtain ⟨G4, g4, fr, limr⟩ :=
    two g3 (keep3 htx (Ne.symm hptn) hxpn (Ne.symm hqtn) hxqn (.inl (Ne.symm hxtn))
        (.inl (Ne.symm hytn))) (keep3 htz (Ne.symm hptn) hzpn (Ne.symm hqtn) hzqn (.inl (Ne.symm hxtn))
        (.inl (Ne.symm hytn))) n4 hxzn htrn hxrn hzrn U
  have n5 : onlyThree G4 u y w x := by
    intro a ha
    by_cases bay : a = y
    · exact .inl bay
    by_cases baw : a = w
    · exact .inr (.inl baw)
    by_cases bax : a = x
    · exact .inr (.inr bax)
    by_cases bar : a = r
    · subst a
      rcases limr _ ha.symm with hz|hz <;> grind
    have prevh4 := g4.prev ha (Ne.symm hrun) bar
    by_cases bap : a = p
    · subst a
      rcases limp _ prevh4.symm with hz|hz <;> grind
    by_cases baq : a = q
    · subst a
      rcases limq _ prevh4.symm with hz|hz <;> grind
    have prevh3 := prev3 prevh4 (Ne.symm hpun) bap (Ne.symm hqun) baq
    by_cases bat : a = t
    · subst a
      rcases nt _ prevh3.symm with hz|hz|hz <;> grind
    have prevh2 := g2.prev prevh3 (Ne.symm htun) bat
    rcases nu _ prevh2 with hh|hh|hh <;> grind
  obtain ⟨G5, g5, fs, lims⟩ :=
    two g4.planar (g4.keep (keep3 (g2.keep huy (Ne.symm htun) hytn) (Ne.symm hpun) hypn (Ne.symm hqun) hyqn
        (.inl (Ne.symm hxun)) (.inl (Ne.symm hyun))) (Ne.symm hrun) hyrn) (g4.keep (keep3 (g2.keep huw
        (Ne.symm htun) hwtn) (Ne.symm hpun) hwpn (Ne.symm hqun) hwqn (.inl (Ne.symm hxun))
        (.inl (Ne.symm hyun))) (Ne.symm hrun) hwrn) n5 hywn husn hysn hwsn W
  refine ⟨G5, g5.planar, ?_, ?_, ?_⟩
  · intro a b hab ha hb
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ha hb
    obtain ⟨haxn, hayn, hapn, haqn, hatn, harn, haun, hasn⟩ := ha
    obtain ⟨hbxn, hbyn, hbpn, hbqn, hbtn, hbrn, hbun, hbsn⟩ := hb
    exact (g5.keep (g4.keep (keep3 (g2.keep (g1.keep hab haun hbun) hatn hbtn) hapn hbpn haqn hbqn
        (.inl haxn) (.inl hayn)) harn hbrn) hasn hbsn)
  · exact ⟨⟨(g5.keep (g4.keep hpx hprn hxrn) hpsn hxsn), (g5.keep (g4.keep hpy hprn hyrn) hpsn hysn)⟩,
        ⟨(g5.keep (g4.keep hqx hqrn hxrn) hqsn hxsn), (g5.keep (g4.keep hqy hqrn hyrn) hqsn hysn)⟩⟩
  · constructor
    · exact ⟨(g5.keep (g4.keep (keep3 (g2.keep (g1.keep hxz hxun hzun) hxtn hztn) hxpn hzpn hxqn hzqn
          (.inr (Ne.symm hyzn)) (.inl hxyn)) hxrn hzrn) hxsn hzsn),
        ⟨(g5.keep (g4.keep (keep3 hty (Ne.symm hptn) hypn (Ne.symm hqtn) hyqn (.inl (Ne.symm hxtn))
          (.inl (Ne.symm hytn))) htrn hyrn) htsn hysn),
          (g5.keep (g4.keep (keep3 htz (Ne.symm hptn) hzpn (Ne.symm hqtn) hzqn (.inl (Ne.symm hxtn))
          (.inl (Ne.symm hytn))) htrn hzrn) htsn hzsn)⟩,
        fun hf => ⟨(g5.keep (fr hf).1 hrsn hxsn), (g5.keep (fr hf).2 hrsn hzsn)⟩⟩
    · exact ⟨(g5.keep (g4.keep (keep3 (g2.keep (g1.keep hyw hyun hwun) hytn hwtn) hypn hwpn hyqn hwqn
          (.inl (Ne.symm hxyn)) (.inr (Ne.symm hxwn))) hyrn hwrn) hysn hwsn),
        ⟨(g5.keep (g4.keep (keep3 (g2.keep hux (Ne.symm htun) hxtn) (Ne.symm hpun) hxpn (Ne.symm hqun) hxqn
          (.inl (Ne.symm hxun)) (.inl (Ne.symm hyun))) (Ne.symm hrun) hxrn) husn hxsn),
          (g5.keep (g4.keep (keep3 (g2.keep huw (Ne.symm htun) hwtn) (Ne.symm hpun) hwpn (Ne.symm hqun) hwqn
          (.inl (Ne.symm hxun)) (.inl (Ne.symm hyun))) (Ne.symm hrun) hwrn) husn hwsn)⟩,
        fun hf => ⟨(fs hf).1, (fs hf).2⟩⟩

/-- P5. Both conflicts involve x. Place the missing action y beside x
along the conflict edge x–w. Put t beside x and, when required, s
beside y. Draw the two pair transitions, subdivide y–w, and insert the
remaining reply if required. -/
theorem p5 {F : SimpleGraph V} (h : IsPlanar F) (x y z w p q t r u s : V) (U W : Prop)
    (nd : [x, y, z, w, p, q, t, r, u, s].Nodup)
    (hxw : F.Adj x w) (hxz : F.Adj x z)
    (nx : onlyThree F x w z z) :
    ∃ H, IsPlanar H ∧ preserves F H [x, y, p, q, t, r, u, s] ∧ twin H x y p q ∧
      side H x y z t r U ∧ side H x y w u s W := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true,
    not_or, List.nodup_nil, and_true] at nd
  obtain ⟨⟨hxyn, hxzn, hxwn, hxpn, hxqn, hxtn, hxrn, hxun, hxsn⟩,
    ⟨hyzn, hywn, hypn, hyqn, hytn, hyrn, hyun, hysn⟩,
    ⟨hzwn, hzpn, hzqn, hztn, hzrn, hzun, hzsn⟩,
    ⟨hwpn, hwqn, hwtn, hwrn, hwun, hwsn⟩,
    ⟨hpqn, hptn, hprn, hpun, hpsn⟩,
    ⟨hqtn, hqrn, hqun, hqsn⟩,
    ⟨htrn, htun, htsn⟩,
    ⟨hrun, hrsn⟩,
    husn⟩ := nd
  obtain ⟨G1, g1, ⟨hyx, hyw⟩, ny⟩ :=
    stack h hxw hxyn (Ne.symm hywn)
  have n2 : onlyThree G1 x y z w := by
    intro a ha
    by_cases h : a = y
    · exact .inl h
    · have hh := g1.prev ha hxyn h
      rcases nx _ hh with h₁ | h₁ | h₁
      · exact .inr (.inr h₁)
      · exact .inr (.inl h₁)
      · exact .inr (.inl h₁)
  obtain ⟨G2, g2, htx, ⟨hty, htz⟩, nt⟩ :=
    tri g1.planar hyx.symm (g1.keep hxz hxyn (Ne.symm hyzn)) n2 hyzn hxtn hytn hztn
  have n3 : onlyThree G2 y x w t := by
    intro a ha
    by_cases bax : a = x
    · exact .inl bax
    by_cases baw : a = w
    · exact .inr (.inl baw)
    by_cases bat : a = t
    · exact .inr (.inr bat)
    have prevh2 := g2.prev ha hytn bat
    rcases ny _ prevh2 with hh|hh|hh <;> grind
  obtain ⟨G3, g3, fs, lims⟩ :=
    two g2.planar (g2.keep hyx hytn hxtn) (g2.keep hyw hytn hwtn) n3 hxwn hysn hxsn hwsn W
  obtain ⟨G4, g4, ⟨hpx, hpy⟩, ⟨hqx, hqy⟩, keep4, prev4, limp, limq⟩ :=
    double g3.planar (g3.keep (g2.keep hyx.symm hxtn hytn) hxsn hysn) hxpn hypn hxqn hyqn hpqn
  obtain ⟨G5, g5, ⟨huy, huw⟩, limu⟩ :=
    divide g4 (keep4 (g3.keep (g2.keep hyw hytn hwtn) hysn hwsn) hypn hwpn hyqn hwqn (.inl (Ne.symm hxyn))
        (.inr (Ne.symm hxwn))) hyun hwun
  have n6 : onlyThree G5 t x z y := by
    intro a ha
    by_cases bax : a = x
    · exact .inl bax
    by_cases baz : a = z
    · exact .inr (.inl baz)
    by_cases bay : a = y
    · exact .inr (.inr bay)
    by_cases bau : a = u
    · subst a
      rcases limu _ ha.symm with hz|hz|hz <;> grind
    have prevh5 := g5.prev ha htun bau
    by_cases bap : a = p
    · subst a
      rcases limp _ prevh5.symm with hz|hz <;> grind
    by_cases baq : a = q
    · subst a
      rcases limq _ prevh5.symm with hz|hz <;> grind
    have prevh4 := prev4 prevh5 (Ne.symm hptn) bap (Ne.symm hqtn) baq
    by_cases bas : a = s
    · subst a
      rcases lims _ prevh4.symm with hz|hz <;> grind
    have prevh3 := g3.prev prevh4 htsn bas
    rcases nt _ prevh3 with hh|hh|hh <;> grind
  obtain ⟨G6, g6, fr, limr⟩ :=
    two g5.planar (g5.keep (keep4 (g3.keep htx htsn hxsn) (Ne.symm hptn) hxpn (Ne.symm hqtn) hxqn
        (.inl (Ne.symm hxtn)) (.inl (Ne.symm hytn))) htun hxun (.inl (Ne.symm hytn))
        (.inl (Ne.symm hwtn))) (g5.keep (keep4 (g3.keep htz htsn hzsn) (Ne.symm hptn) hzpn
        (Ne.symm hqtn) hzqn (.inl (Ne.symm hxtn)) (.inl (Ne.symm hytn))) htun hzun (.inl (Ne.symm hytn))
        (.inl (Ne.symm hwtn))) n6 hxzn htrn hxrn hzrn U
  refine ⟨G6, g6.planar, ?_, ?_, ?_⟩
  · intro a b hab ha hb
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ha hb
    obtain ⟨haxn, hayn, hapn, haqn, hatn, harn, haun, hasn⟩ := ha
    obtain ⟨hbxn, hbyn, hbpn, hbqn, hbtn, hbrn, hbun, hbsn⟩ := hb
    exact (g6.keep (g5.keep (keep4 (g3.keep (g2.keep (g1.keep hab hayn hbyn) hatn hbtn) hasn hbsn) hapn hbpn
        haqn hbqn (.inl haxn) (.inl hayn)) haun hbun (.inl hayn) (.inr hbyn)) harn hbrn)
  · exact ⟨⟨(g6.keep (g5.keep hpx hpun hxun (.inl (Ne.symm hypn)) (.inl (Ne.symm hwpn))) hprn hxrn),
        (g6.keep (g5.keep hpy hpun hyun (.inl (Ne.symm hypn)) (.inl (Ne.symm hwpn))) hprn hyrn)⟩,
        ⟨(g6.keep (g5.keep hqx hqun hxun (.inl (Ne.symm hyqn)) (.inl (Ne.symm hwqn))) hqrn hxrn),
        (g6.keep (g5.keep hqy hqun hyun (.inl (Ne.symm hyqn)) (.inl (Ne.symm hwqn))) hqrn hyrn)⟩⟩
  · constructor
    · exact ⟨(g6.keep (g5.keep (keep4 (g3.keep (g2.keep (g1.keep hxz hxyn
          (Ne.symm hyzn)) hxtn hztn) hxsn hzsn) hxpn hzpn hxqn hzqn (.inr (Ne.symm hyzn))
          (.inl hxyn)) hxun hzun (.inl hxyn) (.inl hxwn)) hxrn hzrn),
        ⟨(g6.keep (g5.keep (keep4 (g3.keep hty htsn hysn) (Ne.symm hptn) hypn (Ne.symm hqtn) hyqn
          (.inl (Ne.symm hxtn)) (.inl (Ne.symm hytn))) htun hyun (.inl (Ne.symm hytn))
          (.inl (Ne.symm hwtn))) htrn hyrn),
          (g6.keep (g5.keep (keep4 (g3.keep htz htsn hzsn) (Ne.symm hptn) hzpn (Ne.symm hqtn) hzqn
          (.inl (Ne.symm hxtn)) (.inl (Ne.symm hytn))) htun hzun (.inl (Ne.symm hytn))
          (.inl (Ne.symm hwtn))) htrn hzrn)⟩,
        fun hf => ⟨(fr hf).1, (fr hf).2⟩⟩
    · exact ⟨(g6.keep (g5.keep (keep4 (g3.keep (g2.keep (g1.keep hxw hxyn
          (Ne.symm hywn)) hxtn hwtn) hxsn hwsn) hxpn hwpn hxqn hwqn (.inr (Ne.symm hywn))
          (.inl hxyn)) hxun hwun (.inl hxyn) (.inl hxwn)) hxrn hwrn),
        ⟨(g6.keep huy (Ne.symm hrun) hyrn), (g6.keep huw (Ne.symm hrun) hwrn)⟩,
        fun hf => ⟨(g6.keep (g5.keep (keep4 (fs hf).1 (Ne.symm hpsn) hxpn (Ne.symm hqsn) hxqn
            (.inl (Ne.symm hxsn)) (.inl (Ne.symm hysn))) (Ne.symm husn) hxun (.inl (Ne.symm hysn))
            (.inl (Ne.symm hwsn))) (Ne.symm hrsn) hxrn),
            (g6.keep (g5.keep (keep4 (fs hf).2 (Ne.symm hpsn) hwpn (Ne.symm hqsn) hwqn (.inl (Ne.symm hxsn))
            (.inl (Ne.symm hysn))) (Ne.symm husn) hwun (.inl (Ne.symm hysn))
            (.inl (Ne.symm hwsn))) (Ne.symm hrsn) hwrn)⟩⟩

end Lax366914Proofs.Build.Patches
