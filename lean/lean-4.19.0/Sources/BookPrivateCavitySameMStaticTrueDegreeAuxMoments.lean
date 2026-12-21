module

public import BookPrivateCavitySameMStaticTrueDegreeAuxLogSize
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open scoped BigOperators Classical
noncomputable section

theorem degree_aux_mean_sum {ι : Type*} (A : Finset ι) (f : ι→Graph→ℝ)
    (T : Finset Offer) (good : ℕ→Graph→Prop) (k i : ℕ) (z : DegreeAuxState) :
    degreeAuxMean T good (fun G=>∑ j∈A,f j G) k i z =
      ∑ j∈A,degreeAuxMean T good (f j) k i z := by
  induction k generalizing i z with
  | zero => rfl
  | succ k ih =>
    simp only [degreeAuxMean,ih]
    rw [sum_comm, sum_div]

theorem degree_aux_mean_smul (c : ℝ) (f : Graph→ℝ)
    (T : Finset Offer) (good : ℕ→Graph→Prop) (k i : ℕ) (z : DegreeAuxState) :
    degreeAuxMean T good (fun G=>c*f G) k i z=c*degreeAuxMean T good f k i z := by
  induction k generalizing i z with
  | zero => rfl
  | succ k ih => simp only [degreeAuxMean,ih,←mul_sum,mul_div_assoc]

theorem degree_aux_mean_add (f g : Graph→ℝ)
    (T : Finset Offer) (good : ℕ→Graph→Prop) (k i : ℕ) (z : DegreeAuxState) :
    degreeAuxMean T good (fun G=>f G+g G) k i z =
      degreeAuxMean T good f k i z+degreeAuxMean T good g k i z := by
  induction k generalizing i z with
  | zero => rfl
  | succ k ih => simp only [degreeAuxMean,ih,sum_add_distrib,add_div]

theorem degree_aux_mean_constant (N H k i : ℕ) (hi : i+k≤H) (hH : 3*H≤N.choose 2)
    (good : ℕ→Graph→Prop) (z : DegreeAuxState) (hz : degreeAuxGeometry N i z) (c : ℝ) :
    degreeAuxMean (physicalCompleteOffers N) good (fun _=>c) k i z=c := by
  induction k generalizing i z with
  | zero => rfl
  | succ k ih =>
    let T := physicalCompleteOffers N
    let A := degreeAuxRoster T good i z
    change (∑ t∈A,degreeAuxMean T good (fun _=>c) k (i+1) (degreeAuxAdvance z t))/(A.card:ℝ)=c
    have hA : A.Nonempty := degreeAuxGeometry_roster_nonempty N i z hz (by omega) good
    have hSum : (∑ t∈A,degreeAuxMean T good (fun _=>c) k (i+1) (degreeAuxAdvance z t)) = ∑ _t∈A,c := by
      apply sum_congr rfl
      intro t ht
      exact ih (i+1) (by omega) (degreeAuxAdvance z t) (degreeAuxGeometry_next N i z hz good t ht)
    rw [hSum, sum_const,nsmul_eq_mul,mul_div_cancel_left₀]
    exact_mod_cast hA.card_pos.ne'

def degreeAuxTemplateCount {ι : Type*} (A : Finset ι) (F : ι→Finset Edge) (G : Graph) : ℝ :=
  ∑ j∈A,degreeAuxSeedPay (F j) G

theorem degreeAuxSeedPay_union (F F' : Finset Edge) (G : Graph) :
    degreeAuxSeedPay (F∪F') G=degreeAuxSeedPay F G*degreeAuxSeedPay F' G := by
  classical
  simp only [degreeAuxSeedPay,union_subset_iff]
  by_cases h : F⊆G.toFinset <;> by_cases h' : F'⊆G.toFinset <;> simp [h,h']

theorem degree_aux_mean_template_first {ι : Type*} (A : Finset ι) (F : ι→Finset Edge)
    (T : Finset Offer) (good : ℕ→Graph→Prop) (k i : ℕ) (z : DegreeAuxState) :
    degreeAuxMean T good (degreeAuxTemplateCount A F) k i z =
      ∑ j∈A,degreeAuxMean T good (degreeAuxSeedPay (F j)) k i z :=
  degree_aux_mean_sum A _ T good k i z

theorem degree_aux_mean_template_second {ι : Type*} (A : Finset ι) (F : ι→Finset Edge)
    (T : Finset Offer) (good : ℕ→Graph→Prop) (k i : ℕ) (z : DegreeAuxState) :
    degreeAuxMean T good (fun G=>(degreeAuxTemplateCount A F G)^2) k i z =
      ∑ j∈A,∑ j'∈A,degreeAuxMean T good (degreeAuxSeedPay (F j∪F j')) k i z := by
  have hf : (fun G=>(degreeAuxTemplateCount A F G)^2)
      = fun G=>∑ j∈A,∑ j'∈A,degreeAuxSeedPay (F j∪F j') G := by
    funext G
    simp only [degreeAuxTemplateCount,pow_two,sum_mul,mul_sum,degreeAuxSeedPay_union]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro j' _
    exact mul_comm _ _
  rw [hf,degree_aux_mean_sum]
  apply sum_congr rfl
  intro j _
  exact degree_aux_mean_sum A _ T good k i z
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
