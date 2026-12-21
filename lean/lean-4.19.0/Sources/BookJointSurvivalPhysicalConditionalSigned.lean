module

public import BookJointSurvivalPhysicalBFLMaximum
public import BookPrivateCavityBFLStripeBootstrap
@[expose] public section

/-! Single remaining pre-closure hypothesis: the signed strip
first-exit probability before the already controlled physical
auxiliary guards. All transfer and endpoint estimates are internal. -/
namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.CodegreeMomentAssembly Filter
open scoped Topology
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P

def physicalBFLConditionalSignedFailure (M : ℕ) (γ a η ηD ηS e : ℝ) (n : ℕ) : ℝ :=
  trackingHit (physicalCompleteOffers n) ∅
    (fun z => sharedBFLH n ≤ z.index ∨
      sharedBFLAllAuxBad n M γ a η ηD ηS e z ∨ ¬physicalCompleteStateOK n z)
    (fun z => ¬sharedBFLStripe n M γ z) (sharedBFLH n) (physicalCompleteTrackingState n)

theorem physical_normalized_max_codegree_from_conditional_signed
    (M : ℕ) (hM : 3 ≤ M) (hMcut : 1/(M:ℝ) ≤ 1/10000000000)
    {γ γ' a η ηD ηS e : ℝ} (hΓ : γ' < γ) (ha : 0 < a) (haγ : a < γ)
    (haM : a+γ < 2/(M:ℝ)) (hη : 0 < η) (hηγ' : η < γ')
    (hηM : η < 1/(12*(M:ℝ))) (hηD : 0 < ηD) (hηD' : ηD < γ') (hηD4 : ηD < 1/4)
    (hηS : 0 < ηS) (hηS' : ηS < γ') (hηSM : ηS < 1/(2*(M:ℝ))) (he : 0 < e)
    (hSigned : ∀ᶠ n : ℕ in atTop,
       physicalBFLConditionalSignedFailure M γ a η ηD ηS e n ≤ (n:ℝ)^(-(1+1:ℝ))) :
    ∀ ε > (0:ℝ), Tendsto (fun n => prob (actualRankLaw (physicalCompleteOffers n)) (fun r =>
      decide (ε ≤ |(maximumCodegree (Finset.range n) (actualRankTerminal (physicalCompleteOffers n)
        (physicalCompleteGraph n) r):ℝ)/codegreeScale n-2|))) atTop (𝓝 0) := by
  have hTail := eventually_sharedBFL_stripe_failure_from_conditional M hM hMcut
    hΓ ha haγ haM hη hηγ' hηM hηD hηD' hηD4 hηS hηS' hηSM he 1 (by norm_num) hSigned
  exact physical_normalized_max_codegree_from_shared_BFL M hM hMcut (ha.trans haγ)
    (sharedBFL_stripe_tendsto_of_eventual_tail (show (0:ℝ)<1 by norm_num) hTail)

end
end JSP960.BookJointSurvival.Timeline
