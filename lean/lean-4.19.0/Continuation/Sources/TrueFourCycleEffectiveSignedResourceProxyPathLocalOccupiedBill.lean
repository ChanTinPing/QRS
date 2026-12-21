module

public import TrueFourCycleEffectiveSignedResourceProxyPathNativeTipRoster
public import TrueFourCycleEffectiveSignedResourceProxyPathNativeFiberRebaseFold
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset Matrix MeasureTheory
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical BigOperators
noncomputable section

/-- Fixed ordered pair in the actual induced physical fibre. The endpoint
is never integrated out; only the two eligible final steps use the true
triple-common-neighbour condition. -/
theorem effective_proxy_accepted_occupied_fibre_bill
    {n r i k : ℕ} {a : ℝ} {g : Graph}
    (hn : 12≤n) (hLate : JSP960.BookSingleSurvival.IntegerCut.actualCut (1/7) n ≤ i)
    (hg : degreeGateStrongPrefix n r a i g)
    (u : GraphVertex g) (x y : effectivePhysicalSpoke g u)
    (hSort : ∀ e∈g.toFinset,e.1<e.2)
    {C : ℝ} (hC : 0≤C) :
    let D := sharedBFLD n i
    let P := EffectiveProxyOccupiedWordFibre (D:=D) k u x y hSort
    ∀ m : P→ℝ, (∀ p,|m p|≤C*(D⁻¹)^(k+2)) →
      (∑ p : P,|m p|)≤C*(1+nativeDegreeMovingStripe n i)^k*((r:ℝ)/D^2) := by
  classical
  intro D P m hM
  have hh (p : P) (j : Fin (k+2)) :
      effectivePhysicalLink g u D (p.val j.castSucc) (p.val j.succ)=D⁻¹ := by
    have hNZ := p.property.2.2.1 j
    unfold effectivePhysicalLink at hNZ ⊢
    split_ifs at hNZ ⊢ <;> first | rfl | contradiction
  exact effective_proxy_accepted_tip_chart_roster hn hLate hg u x y
    (univ : Finset P) Subtype.val (fun _ _ _ _ h=>Subtype.ext h)
    (fun p _=>p.property.1) (fun p _=>p.property.2.1)
    (fun p _ j=>hh p j) hC m (fun p _=>hM p)

#print axioms effective_proxy_accepted_occupied_fibre_bill
end
end JSP960.TrueFourCycle
