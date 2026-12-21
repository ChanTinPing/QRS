module

public import TrueFourCycleEffectiveSignedResourceProxyPathLocalOccupiedBill
public import TrueFourCycleEffectiveSignedResourceProxyPathMixedPhysicalWordBill
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory Matrix
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical BigOperators
noncomputable section

/-- Absolute per-seed use of a rebased branch. Coefficients α,β at most
one suffice locally, unlike the global signed comparison where they must
be small on the Q scale. -/
theorem effective_proxy_local_rebased_seed_abs
    {P : Type*} [Fintype P] (Z e α β : ℝ) (A C J : P→ℝ)
    (he : 0≤e) (hα : α≤1) (hβ : β≤1)
    (hA : ∀ p,0≤A p) (hC : ∀ p,0≤C p) (hJ : ∀ p,|J p|≤A p+C p)
    (hRebase : |Z-e*(∑ p,J p)|≤∑ p,e*(α*A p+β*C p)) :
    |Z|≤2*e*(∑ p,(A p+C p)) := by
  have hJ' : |∑ p,J p|≤∑ p,(A p+C p) :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _=>hJ p)
  have hR : |Z-e*(∑ p,J p)|≤e*(∑ p,(A p+C p)) := by
    refine hRebase.trans ?_
    rw [mul_sum]
    exact sum_le_sum fun p _=>mul_le_mul_of_nonneg_left
      (add_le_add (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hα (hA p))
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hβ (hC p))) he
  have hP := (abs_add_le (e*(∑ p,J p)) (Z-e*(∑ p,J p))).trans
    (add_le_add (show |e*(∑ p,J p)|≤e*(∑ p,(A p+C p)) by
      rw [abs_mul,abs_of_nonneg he]
      exact mul_le_mul_of_nonneg_left hJ' he) hR)
  rw [show e*(∑ p,J p)+(Z-e*(∑ p,J p))=Z from by ring] at hP
  exact hP.trans_eq (by ring)

/-- Untrimmed positive cone bill at one actual occupied seed pair, rather
than the physical (D)-weighted sum over all seed pairs. -/
theorem effective_proxy_local_occupied_positive
    {n r i k : ℕ} {a : ℝ} {g : Graph}
    (hn : 12≤n) (hLate : JSP960.BookSingleSurvival.IntegerCut.actualCut (1/7) n ≤ i)
    (hg : degreeGateStrongPrefix n r a i g)
    (u : GraphVertex g) (x y : effectivePhysicalSpoke g u)
    (hSort : ∀ e∈g.toFinset,e.1<e.2)
    {U V κ : ℝ} (hU : 0≤U) (hV : 0≤V) (hκ : 1≤κ) (hK : κ^(2*(k+2)+1:ℕ)≤2) :
    let D := sharedBFLD n i
    1≤D→
    effectiveLinkPhysicalTime D U∈Icc (0:ℝ) 1→
    effectiveLinkPhysicalTime D V∈Icc (0:ℝ) 1→
    ∀ (law : CutEdge g→Measure ℝ) [∀ e,IsProbabilityMeasure (law e)],
      (∀ e t,t∈Icc (0:ℝ) 1 → offLifetimeTail (law e) t≤κ*effectiveProxySafeProfile D t) →
    let P := EffectiveProxyOccupiedWordFibre (D:=D) k u x y hSort
    let L := k+2
    let μ := fun _ : Fin L=>clockMeasure
    let ν (p : P) := effectiveLabelPathLifetimes p.val (fun e=>law e.val) (effectiveProxyFullRimLaw g u law)
    let F (p : P) := effectiveProxyPositiveMainBill μ (ν p) (effectiveLinkPhysicalTime D U) (effectiveLinkPhysicalTime D V)+
      effectiveProxyIndepOverlapBill μ (ν p) (effectiveLinkPhysicalTime D U) (effectiveLinkPhysicalTime D V)
    let C := (((L+1:ℕ):ℝ)*(2*(U+V+U*V))+(L:ℝ)*(2*min U V)+4*D⁻¹)
    (∑ p : P,|F p|)≤C*(1+nativeDegreeMovingStripe n i)^k*((r:ℝ)/D^2) := by
  classical
  intro D hD ht hs law hLI hQ P L μ ν F C
  letI : ∀ e,IsProbabilityMeasure (law e) := hLI
  have hC : 0≤C := by
    unfold C
    have hm : 0 ≤ min U V := le_min hU hV
    positivity
  exact effective_proxy_accepted_occupied_fibre_bill hn hLate hg u x y hSort hC F
    (fun p=>(effective_proxy_mixed_physical_word_bill u hD hU hV hκ L
      (by unfold L;omega) hK ht hs law hQ p.val).1)

#print axioms effective_proxy_local_rebased_seed_abs
#print axioms effective_proxy_local_occupied_positive
end
end JSP960.TrueFourCycle
