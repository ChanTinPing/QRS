module

public import BookPrivateCavitySameMStaticTrueDegreeAuxMoments
public import BookPrivateCavitySameMStaticTrueDegreeAuxDomination
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open scoped BigOperators Classical
noncomputable section

theorem degree_aux_mean_center_sq (N H k : ℕ) (hk : k≤H) (hH : 3*H≤N.choose 2)
    (good : ℕ→Graph→Prop) (f : Graph→ℝ) (ν : ℝ) :
    let T := physicalCompleteOffers N
    let z : DegreeAuxState := ⟨physicalCompleteGraph N,false⟩
    degreeAuxMean T good (fun G=>(f G-ν)^2) k 0 z =
      degreeAuxMean T good (fun G=>f G^2) k 0 z -
        2*ν*degreeAuxMean T good f k 0 z +ν^2 := by
  intro T z
  have hF : (fun G=>(f G-ν)^2)=(fun G=>(f G^2+(-2*ν)*f G)+ν^2) := by funext G; ring
  rw [hF,degree_aux_mean_add,degree_aux_mean_add,degree_aux_mean_smul]
  have hh := degree_aux_mean_constant N H k 0 (by omega) hH good z (degreeAuxGeometry_start N) (ν^2)
  change degreeAuxMean T good (fun _=>ν^2) k 0 z=ν^2 at hh
  rw [hh]
  ring

set_option maxHeartbeats 600000 in
/-- For a true stopped prefix, only the positive two-template overlap
sum remains; the nominal centering is justified in the common auxiliary
chain before restricting to actual trajectories with a good prefix. -/
theorem degree_aux_true_template_L2 {ι : Type*} (A : Finset ι) (F : ι→Finset Edge)
    (N H k s : ℕ) (hk : k≤H) (hH : 3*H≤N.choose 2)
    (good : ℕ→Graph→Prop) (p ε B : ℝ) (hp : 0<p) (hε : 0≤ε) :
    let T := physicalCompleteOffers N
    let zz : DegreeAuxState := ⟨physicalCompleteGraph N,false⟩
    let ν := (A.card:ℝ)*p^(s:ℝ)
    (∀ j∈A, (1-ε)*p^(s:ℝ)≤degreeAuxMean T good (degreeAuxSeedPay (F j)) k 0 zz) →
    (∀ j∈A,∀ j'∈A,
      degreeAuxMean T good (degreeAuxSeedPay (F j∪F j')) k 0 zz
        ≤(1+2*ε)*p^((F j∪F j').card:ℝ)) →
    (∑ j∈A,∑ j'∈A,p^((F j∪F j').card:ℝ)) ≤ ν^2+B →
    guardedHostMean T good (fun G=>(degreeAuxTemplateCount A F G-ν)^2) k 0 (physicalCompleteGraph N)
      ≤4*ε*ν^2+(1+2*ε)*B := by
  intro T zz ν hF hFF hOverlap
  have hν : 0≤ν := by dsimp [ν]; positivity
  have hFirst : (1-ε)*ν≤degreeAuxMean T good (degreeAuxTemplateCount A F) k 0 zz := by
    rw [degree_aux_mean_template_first]
    calc
      _ = ∑ _j∈A,(1-ε)*p^(s:ℝ) := by dsimp [ν]; rw [sum_const,nsmul_eq_mul]; ring
      _ ≤ _ := sum_le_sum hF
  have hSecond : degreeAuxMean T good (fun G=>(degreeAuxTemplateCount A F G)^2) k 0 zz
      ≤(1+2*ε)*(ν^2+B) := by
    rw [degree_aux_mean_template_second]
    calc
      _ ≤ ∑ j∈A,∑ j'∈A,(1+2*ε)*p^((F j∪F j').card:ℝ) := by
        apply sum_le_sum
        intro j hj
        exact sum_le_sum (hFF j hj)
      _ = (1+2*ε)*∑ j∈A,∑ j'∈A,p^((F j∪F j').card:ℝ) := by simp only [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hOverlap (by linarith)
  have hD := degree_aux_dominates_actual_good T good (fun G=>(degreeAuxTemplateCount A F G-ν)^2)
    (fun _=>sq_nonneg _) k 0 (physicalCompleteGraph N)
  have hC := degree_aux_mean_center_sq N H k hk hH good (degreeAuxTemplateCount A F) ν
  change degreeAuxMean T good (fun G=>(degreeAuxTemplateCount A F G-ν)^2) k 0 zz = _ at hC
  change _ ≤ degreeAuxMean T good (fun G=>(degreeAuxTemplateCount A F G-ν)^2) k 0 zz at hD
  rw [hC] at hD
  have h1 := mul_le_mul_of_nonneg_left hFirst (show 0≤2*ν by positivity)
  linarith only [hD,hSecond,h1]
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
