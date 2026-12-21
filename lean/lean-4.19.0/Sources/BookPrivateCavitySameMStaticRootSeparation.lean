module

public import BookPrivateCavitySameMStaticRootL1
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Filter JSP960.CodegreeMomentAssembly
open scoped BigOperators Topology
variable {X R : ℕ→Type*} [∀ n,Fintype (X n)] [∀ n,DecidableEq (X n)] [∀ n,Fintype (R n)]

/-- Abstract terminal static coefficient transfer using two independent marginal
estimates on the common graphs. Separate actual laws need not be close to start with. -/
theorem tendsto_TV_one_of_two_marginal_root_errors
    (P Q : ∀ n,OutcomeLaw (X n)) (f : ∀ n,X n→ℝ) (a b η : ℝ)
    (hη : 0<η) (hsep : 2*η≤|a-b|)
    (hTrue : Tendsto (fun n=>prob (P n) (within (f n) a η)) atTop (𝓝 1))
    (e u v : ∀ n,R n→X n→ℝ)
    (hPoint : ∀ n x,|f n x-b|≤∑ r,|e n r x|)
    (hSplit : ∀ n r x,|e n r x|≤|u n r x|+|v n r x|)
    (hA : Tendsto (fun n=>∑ r,∑ x,fullWeight (P n) x*|u n r x|) atTop (𝓝 0))
    (hB : Tendsto (fun n=>∑ r,∑ x,fullWeight (Q n) x*|v n r x|) atTop (𝓝 0)) :
    Tendsto (fun n=>finiteTV (P n) (Q n)) atTop (𝓝 1) := by
  apply tendsto_TV_one_of_separated_centers P Q f a b η hsep hTrue
  have hLim := (hA.add hB).div_const η
  simp only [add_zero,zero_div] at hLim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLim
  · exact Eventually.of_forall fun n=>overlap_nonneg _ _ _
  · apply Eventually.of_forall
    intro n
    have h := overlap_bad_of_root_L1 (P n) (Q n) (f n) b η hη (e n) (hPoint n)
    have he := commonRootError_mixed (P n) (Q n) (e n) (u n) (v n) (hSplit n)
    exact h.trans (div_le_div_of_nonneg_right he hη.le)

end JSP960.BookPrivateCavity.SameM
