module

public import BookPrivateCavitySameMStaticTrueDegreeGateSpineGlobalOff
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

theorem degree_gate_strict_cone_visiting_ancestor (e : Edge) (M V : DegreeGateWord)
    (hV : DegreeGateSpineVisits e M V) (a : DegreeGateWordOffer)
    (ha : DegreeGateStrictCone a V) : DegreeGateStrictCone a M := by
  induction M generalizing e V a with
  | nil =>
    change V=[] at hV
    subst V
    obtain ⟨x,y,h⟩ := ha
    have hL := congrArg List.length h
    simp at hL
  | cons u M ih =>
    obtain ⟨t,r⟩ := u
    rcases hV with h|⟨y,_,h⟩|⟨L,h,hL⟩
    · subst V
      obtain ⟨x,y,h⟩ := ha
      have hL := congrArg List.length h
      simp at hL
    · subst V
      obtain ⟨x,Y,h⟩ := ha
      have hN := congrArg List.length h
      simp only [List.length_append,List.length_cons,List.length_nil,zero_add] at hN
      have hau : a.1=[] := List.length_eq_zero_iff.mp (by omega)
      have hYu : Y=[] := List.length_eq_zero_iff.mp (by omega)
      rw [hau,hYu,List.nil_append,List.append_nil] at h
      have hEq := congrArg Prod.fst (List.cons.inj h).1
      change a.2=t at hEq
      exact ⟨r,by rw [hau,hEq]; exact List.prefix_append _ _⟩
    · subst V
      obtain ⟨x,Y,h⟩ := ha
      obtain ⟨A,a⟩ := a
      cases A with
      | nil =>
        change (a,x)::Y=(t,r)::L at h
        have hEq := congrArg Prod.fst (List.cons.inj h).1
        change a=t at hEq
        exact ⟨r,by change List.IsPrefix [(a,r)] ((t,r)::M); rw [hEq]; exact List.prefix_append _ _⟩
      | cons a₀ A =>
        change a₀::((A++[(a,x)])++Y)=(t,r)::L at h
        obtain ⟨ha,hb⟩ := List.cons.inj h
        subst a₀
        obtain ⟨z,Z,hz⟩ := ih r L hL (A,a) ⟨x,Y,hb⟩
        exact ⟨z,Z,congrArg (List.cons (t,r)) hz⟩

theorem degree_gate_clock_cone_trans {a b c : DegreeGateWordOffer}
    (hab : DegreeGateClockCone a b) (hbc : DegreeGateClockCone b c) :
    DegreeGateClockCone a c := by
  rcases hab with h|⟨x,hx⟩
  · rwa [h]
  rcases hbc with h|⟨y,hy⟩
  · exact Or.inr ⟨x,h ▸ hx⟩
  exact Or.inr ⟨x,hx.trans ((List.prefix_append _ _).trans hy)⟩

def degreeGateMixedSelected (U : Finset DegreeGateWordOffer) (m n : DegreeGateWordOffer) :
    Finset DegreeGateWordOffer :=
  U.filter (fun q=>DegreeGateClockCone q m ∨ DegreeGateClockCone q n)

def degreeGateMixedOff (U : Finset DegreeGateWordOffer) (e : Edge) (m n : DegreeGateWordOffer) :
    Finset DegreeGateWordOffer :=
  U.filter (fun q=>(DegreeGateSpineVisits e m.1 q.1 ∨ DegreeGateSpineVisits e n.1 q.1) ∧
    ¬DegreeGateClockCone q m ∧ ¬DegreeGateClockCone q n)

theorem degree_gate_mixed_off_disjoint (U : Finset DegreeGateWordOffer) (e : Edge)
    (m n : DegreeGateWordOffer) :
    ∀ a∈degreeGateMixedOff U e m n,∀ b∈degreeGateMixedOff U e m n,a≠b→
      Disjoint ({z | DegreeGateClockCone a z}:Set DegreeGateWordOffer)
        {z | DegreeGateClockCone b z} := by
  intro a ha b hb hab
  apply Set.disjoint_left.mpr
  intro z hzA hzB
  obtain ⟨_,haVisit,haM,haN⟩ := mem_filter.mp ha
  obtain ⟨_,hbVisit,hbM,hbN⟩ := mem_filter.mp hb
  rcases degree_gate_cone_common a b z hzA hzB with he|hA|hB
  · exact hab he
  · rcases hbVisit with hM|hN
    · exact haM (Or.inr (degree_gate_strict_cone_visiting_ancestor e _ _ hM _ hA))
    · exact haN (Or.inr (degree_gate_strict_cone_visiting_ancestor e _ _ hN _ hA))
  · rcases haVisit with hM|hN
    · exact hbM (Or.inr (degree_gate_strict_cone_visiting_ancestor e _ _ hM _ hB))
    · exact hbN (Or.inr (degree_gate_strict_cone_visiting_ancestor e _ _ hN _ hB))

theorem degree_gate_mixed_off_avoid (U : Finset DegreeGateWordOffer) (e : Edge)
    (m n : DegreeGateWordOffer) :
    ∀ a∈degreeGateMixedOff U e m n,∀ b∈degreeGateMixedSelected U m n,
      ¬DegreeGateClockCone a b := by
  intro a ha b hb hab
  obtain ⟨_,_,haM,haN⟩ := mem_filter.mp ha
  rcases (mem_filter.mp hb).2 with hM|hN
  · exact haM (degree_gate_clock_cone_trans hab hM)
  · exact haN (degree_gate_clock_cone_trans hab hN)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
