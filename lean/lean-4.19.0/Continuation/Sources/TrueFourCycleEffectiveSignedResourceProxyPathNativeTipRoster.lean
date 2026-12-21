module

public import TrueFourCycleEffectiveSignedResourceProxyPathNativeTipWord
public import TrueFourCycleEffectiveSignedResourceProxyPathWeightedTips
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset Matrix
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open scoped BigOperators Classical
noncomputable section

set_option maxHeartbeats 6200000 in
/-- The length-specific native positive mass can be injected into one
accepted section of the two-tip roster. In particular, conditional on
fixed physical seed edges, the true last two moves get the off-diagonal
triple-codegree budget; no new edge is planted after conditioning. -/
theorem effective_proxy_accepted_tip_chart_roster
    {n r i k : ℕ} {a : ℝ} {g : Graph} {X : Type*}
    (hn : 12≤n) (hLate : JSP960.BookSingleSurvival.IntegerCut.actualCut (1/7) n ≤ i)
    (hg : degreeGateStrongPrefix n r a i g)
    (center : GraphVertex g) (u v : effectivePhysicalSpoke g center)
    (roster : Finset X) (w : X→(Fin (k+3)↪effectivePhysicalSpoke g center))
    (hInj : Set.InjOn w ↑roster)
    (hBegin : ∀ x∈roster,w x 0=u)
    (hEnd : ∀ x∈roster,w x (Fin.last (k+2))=v)
    (hArc : ∀ x∈roster,∀ j : Fin (k+2),
      effectivePhysicalLink g center (sharedBFLD n i) (w x j.castSucc) (w x j.succ)=
        (sharedBFLD n i)⁻¹)
    {K : ℝ} (hK : 0≤K) (m : X→ℝ)
    (hM : ∀ x∈roster,|m x|≤K*((sharedBFLD n i)⁻¹)^(k+2)) :
    (∑ x∈roster,|m x|)≤K*(1+nativeDegreeMovingStripe n i)^k*((r:ℝ)/(sharedBFLD n i)^2) := by
  classical
  let I := effectivePhysicalSpoke g center
  let Y := (Fin k→I)×I
  let ch := fun x : X=>effectiveProxyTwoTipWord k (w x)
  let B : Finset Y := roster.image ch
  let m₀ := fun y : Y=>∑ x∈roster,if ch x=y then m x else 0
  let ok := fun (x : Fin k→I) (y : I)=> (x,y)∈B
  let D := sharedBFLD n i
  let A := effectivePhysicalLink g center D
  have hCh : Set.InjOn ch ↑roster := by
    intro x hx y hy H
    apply hInj hx hy
    apply Function.Embedding.ext
    intro j
    have H' := effective_proxy_two_tip_word_injective_on_boundary k (w x) (w y)
      ((hBegin x hx).trans (hBegin y hy).symm) ((hEnd x hx).trans (hEnd y hy).symm) H
    exact congrFun H' j
  have hm (x : X) (hx : x∈roster) : m₀ (ch x)=m x := by
    unfold m₀
    rw [sum_eq_single x]
    · simp
    · intro z hz hz'
      have hNe : ch z≠ch x := fun e=>hz' (hCh hz hx e)
      simp [hNe]
    · intro H
      exact False.elim (H hx)
  have hOk : ∀ xs y,ok xs y→effectiveWalkTarget u xs≠v := by
    intro xs y h
    obtain ⟨z,hz,e⟩:=mem_image.mp h
    have hz' := effective_proxy_simple_word_preterminal_ne k (w z)
    rw [hBegin z hz,hEnd z hz] at hz'
    have E : (fun j : Fin k=>w z ⟨j.val+1,by omega⟩)=xs := congrArg Prod.fst e
    exact E ▸ hz'
  have H := effective_proxy_accepted_weighted_roster (k:=k) hn hLate hg center u v ok hOk hK
  letI (a : Fin k→I) (b : I) : Decidable (ok a b) := Classical.propDecidable _
  refine (show (∑ x∈roster,|m x|)=(∑ y : Y,if ok y.1 y.2 then |m₀ y| else 0) from ?_).le.trans ?_
  · have E : (∑ y : Y,if ok y.1 y.2 then |m₀ y| else 0)=∑ y∈B,|m₀ y| := by
      rw [←Finset.sum_filter (p:=fun y : Y=>ok y.1 y.2)]
      congr 1
      ext y
      simp [ok]
    rw [E]
    unfold B
    rw [Finset.sum_image (fun x hx y hy e=>hCh hx hy e)]
    apply sum_congr rfl
    intro z hz
    rw [hm z hz]
  · apply H m₀
    intro y h
    change y ∈ roster.image ch at h
    obtain ⟨z,hz,rfl⟩:=mem_image.mp h
    rw [hm z hz]
    have HZ := effective_proxy_two_tip_edges k (w z) A D (hArc z hz)
    dsimp only at HZ
    rw [hBegin z hz,hEnd z hz] at HZ
    change _≤K*((∏ j : Fin k,effectiveWalkStep (fun _=>A) u (ch z).1 j 0)*
           A (effectiveWalkTarget u (ch z).1) (ch z).2*A (ch z).2 v)
    exact (hM z hz).trans_eq (congrArg (fun x=>K*x) HZ.symm)

#print axioms effective_proxy_accepted_tip_chart_roster
end
end JSP960.TrueFourCycle
