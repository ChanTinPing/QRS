module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostDriftL2
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- The denseness of the actual eligible-triangle roster converts a raw
signed generator into the one-step conditional drift, without a second loss
from the probability of a bad host. -/
theorem degree_gate_signed_absolute_divided_L2 (T : Finset Offer) (good : ℕ→Graph→Prop)
    (i : ℕ) (G₀ : Graph) (F : Graph→Edge→ℝ) (X : Graph→Finset Edge)
    (P Q L : ℝ)
    (hSigned : ∀ G,good i G→∀ e∈X G,|F G e|≤P)
    (hAbsolute : guardedHostMean T good (fun G=>∑ e∈X G,|F G e|) i 0 G₀≤Q)
    (hP : 0≤P) (hL : 0<L)
    (hFloor : ∀ G,good i G→L≤((liveProposals T G).card:ℝ)) :
    guardedHostMean T good
      (fun G=>∑ e∈X G,(F G e/((liveProposals T G).card:ℝ))^2) i 0 G₀≤P*Q/L^2 := by
  have hOrig := degree_gate_signed_and_absolute_guarded_L2 T good i G₀ F X P Q hSigned hAbsolute hP
  refine (degree_gate_guarded_mean_mono_terminal T good
    (fun G=>∑ e∈X G,(F G e/((liveProposals T G).card:ℝ))^2)
    (fun G=>(L^2)⁻¹*(∑ e∈X G,(F G e)^2)) i 0 G₀ (fun G hG=>?_)).trans ?_
  · have hGL := hFloor G (by simpa using hG)
    dsimp only
    rw [mul_sum]
    apply sum_le_sum
    intro e _
    rw [div_pow,show (L^2)⁻¹ * (F G e)^2=(F G e)^2/L^2 by ring]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hL)
      (pow_le_pow_left₀ hL.le hGL 2)
  · rw [guardedHostMean_mul]
    exact (mul_le_mul_of_nonneg_left hOrig (by positivity)).trans_eq (by ring)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
