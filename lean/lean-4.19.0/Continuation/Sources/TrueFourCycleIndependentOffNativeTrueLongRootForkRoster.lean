module

public import TrueFourCycleIndependentOffShortTrueRootForkReadback
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.BookJointSurvival
open scoped Classical BigOperators
noncomputable section

def offNativeTrueRootForkAnyLength
    (N d a b : ℕ) (G : Graph) (base : Offer) : Finset DegreeGateHostMarkedObject :=
  offShortTrueRootForkRoster N d (max a b) a b G base

def offNativeTrueLongRootForkRoster
    (N d L a b : ℕ) (G : Graph) (base : Offer) : Finset DegreeGateHostMarkedObject :=
  if L<a ∨ L<b then offNativeTrueRootForkAnyLength N d a b G base else ∅

/-- The complement is the rectangle complement, not a+b>L.
The common depth and both original ordered marked words stay fixed. -/
theorem off_native_true_root_fork_split
    (N d L a b : ℕ) (G : Graph) (base : Offer) :
    Disjoint (offShortTrueRootForkRoster N d L a b G base)
      (offNativeTrueLongRootForkRoster N d L a b G base) ∧
    offShortTrueRootForkRoster N d L a b G base ∪
      offNativeTrueLongRootForkRoster N d L a b G base=
        offNativeTrueRootForkAnyLength N d a b G base := by
  classical
  by_cases h : L<a ∨ L<b
  · have hEmpty : offShortTrueRootForkRoster N d L a b G base=∅ := by
      apply Finset.eq_empty_iff_forall_not_mem.mpr
      intro z hz
      obtain ⟨w,hw,_⟩ := mem_map.mp hz
      obtain ⟨ha,hb,_,_⟩ := (mem_filter.mp hw).2
      exact h.elim (fun h=>not_lt_of_ge ha h) (fun h=>not_lt_of_ge hb h)
    simp [h,hEmpty,offNativeTrueLongRootForkRoster]
  · have ha : a≤L := le_of_not_gt (fun hA=>h (Or.inl hA))
    have hb : b≤L := le_of_not_gt (fun hB=>h (Or.inr hB))
    have hEq :
        offShortTrueRootForkRoster N d L a b G base=offNativeTrueRootForkAnyLength N d a b G base := by
      unfold offNativeTrueRootForkAnyLength offShortTrueRootForkRoster
      simp only [ha,hb,le_max_left,le_max_right,true_and]
    simp [h,hEq,offNativeTrueLongRootForkRoster]

theorem off_native_true_long_root_fork_actual_wheel
    (N d L a b : ℕ) (G : Graph) (base : Offer) (hG : G.Sublist (physicalCompleteGraph N))
    (r : DegreeGateHostMarkedObject) (hr : r∈offNativeTrueLongRootForkRoster N d L a b G base) :
    let u := 1+a+b
    ∃ (x s y z : ℕ) (A B : List ℕ) (q : Fin (u+1)→Fin N),
      edge x s=r.1 ∧
      OffShortAliasRimTrace x s A r.2.1.1 ∧ OffShortAliasRimTrace x s B r.2.1.2 ∧
      A.length=a ∧ B.length=b ∧ (s::A).getLast?=some y ∧ (s::B).getLast?=some z ∧
      faceVerts r.2.2={x,y,z} ∧ q∈offShortAliasFixedLiveWheelBank N u false ∧
      List.ofFn (fun i=>(q i).val)=x::offShortRootForkRim s A B ∧
      offShortAliasFixedSeed N u false q⊆G.toFinset := by
  unfold offNativeTrueLongRootForkRoster at hr
  split at hr
  · exact off_short_true_root_fork_actual_readback N d (max a b) a b G base hG r hr
  · simp at hr

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
