module

public import BookPrivateCavityBFLSignedFamily
public import BookJointSurvivalPhysicalConditionalSigned
@[expose] public section

namespace JSP960.BookPrivateCavity
open Filter JSP960.RemovalTerminalLaw JSP960.BookJointSurvival.Timeline
open JSP960.CodegreeMomentAssembly JSP960.BookSingleSurvival
open scoped Topology

def canonicalBFLM : ℕ := 10000000000
noncomputable def canonicalBFLGamma : ℝ := 1/(24*(canonicalBFLM:ℝ))
noncomputable def canonicalBFLGamma' : ℝ := canonicalBFLGamma/2
noncomputable def canonicalBFLError : ℝ := canonicalBFLGamma/4
noncomputable def canonicalBFLPin : ℝ := 1/(6*(canonicalBFLM:ℝ))
noncomputable def canonicalBFLTilt : ℝ := 1/(6*(canonicalBFLM:ℝ))

abbrev canonicalBFLPhysicalDrift (n : ℕ) : Prop :=
  sharedBFLPhysicalDrift n canonicalBFLM canonicalBFLGamma
    canonicalBFLError canonicalBFLError canonicalBFLError canonicalBFLError canonicalBFLPin

set_option maxHeartbeats 1000000 in
theorem physical_normalized_max_codegree_of_canonical_drift
    (hPhys : ∀ᶠ n : ℕ in atTop, canonicalBFLPhysicalDrift n) :
    ∀ ε > (0:ℝ), Tendsto (fun n => prob (actualRankLaw (physicalCompleteOffers n)) (fun r =>
      decide (ε ≤ |(maximumCodegree (Finset.range n) (actualRankTerminal (physicalCompleteOffers n)
        (physicalCompleteGraph n) r):ℝ)/codegreeScale n-2|))) atTop (𝓝 0) := by
  have hM : 3≤canonicalBFLM := by norm_num [canonicalBFLM]
  have hMcut : 1/(canonicalBFLM:ℝ)≤1/10000000000 := by norm_num [canonicalBFLM]
  have hSign := eventually_sharedBFL_signed_family_of_physical canonicalBFLM hM hMcut
    (γ':=canonicalBFLGamma') (bPow:=canonicalBFLTilt)
    (by norm_num [canonicalBFLGamma,canonicalBFLM])
    (by norm_num [canonicalBFLGamma,canonicalBFLM])
    (by norm_num [canonicalBFLGamma',canonicalBFLGamma,canonicalBFLM])
    (by norm_num [canonicalBFLGamma',canonicalBFLGamma,canonicalBFLM])
    (by norm_num [canonicalBFLPin,canonicalBFLM])
    (by norm_num [canonicalBFLTilt,canonicalBFLM])
    (by norm_num [canonicalBFLTilt,canonicalBFLPin,canonicalBFLGamma,canonicalBFLM])
    2 (by norm_num) hPhys
  apply physical_normalized_max_codegree_from_conditional_signed canonicalBFLM hM hMcut
    (γ:=canonicalBFLGamma) (γ':=canonicalBFLGamma') (a:=canonicalBFLError) (η:=canonicalBFLError)
    (ηD:=canonicalBFLError) (ηS:=canonicalBFLError) (e:=canonicalBFLPin) (by norm_num [canonicalBFLGamma',canonicalBFLGamma,canonicalBFLM])
    (by norm_num [canonicalBFLError,canonicalBFLGamma,canonicalBFLM])
    (by norm_num [canonicalBFLError,canonicalBFLGamma,canonicalBFLM])
    (by norm_num [canonicalBFLError,canonicalBFLGamma,canonicalBFLM])
    (by norm_num [canonicalBFLError,canonicalBFLGamma,canonicalBFLM])
    (by norm_num [canonicalBFLError,canonicalBFLGamma',canonicalBFLGamma,canonicalBFLM])
    (by norm_num [canonicalBFLError,canonicalBFLGamma,canonicalBFLM])
    (by norm_num [canonicalBFLError,canonicalBFLGamma,canonicalBFLM])
    (by norm_num [canonicalBFLError,canonicalBFLGamma',canonicalBFLGamma,canonicalBFLM])
    (by norm_num [canonicalBFLError,canonicalBFLGamma,canonicalBFLM])
    (by norm_num [canonicalBFLError,canonicalBFLGamma,canonicalBFLM])
    (by norm_num [canonicalBFLError,canonicalBFLGamma',canonicalBFLGamma,canonicalBFLM])
    (by norm_num [canonicalBFLError,canonicalBFLGamma,canonicalBFLM])
    (by norm_num [canonicalBFLPin,canonicalBFLM])
  simpa only [physicalBFLConditionalSignedFailure,one_add_one_eq_two] using hSign

end JSP960.BookPrivateCavity

