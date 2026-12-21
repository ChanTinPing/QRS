module

public import SATMarkedResponse
public import SATSelectedNullTail
public import SATVariancePrice
@[expose] public section

/-! Recast the actual selected score tangent in the harmonic weight variables. -/

noncomputable section
namespace Response.SATSign
open MeasureTheory
open Response.SAT
open SAT.Reflection (penalty penalty_series costPair)
open Response.Observation (coeff)
open SATModel.Boundary (regular rate_pos second_pos)
local notation "P" => SATModel.Boundary.prior
local notation "d₀" => SATModel.Boundary.rate

def nullSquaredDefect (ν : ChannelLaw) (i : Index) : ℝ :=
  (mixed ν (i.1+2) i.2)^2-(lawMoment P (i.1+2+i.2))^2

def nullPenaltyTerm (ν : ChannelLaw) (i : Index) : ℝ :=
  coeff i.1*(nullSquaredDefect ν i)^2/
    nullPenaltyWeight (mixed ν (i.1+2) i.2) (lawMoment P (i.1+2+i.2))

private theorem mixed_unit (ν : ChannelLaw) (s t : ℕ) : mixed ν s t ∈ Set.Icc (0:ℝ) 1 := by
  have h₀ (p : Input) : 0 ≤ mono s t p :=
    mul_nonneg (pow_nonneg p.2.property.1 _) (pow_nonneg p.1.property.1 _)
  refine ⟨integral_nonneg h₀, ?_⟩
  refine (integral_mono (Shape.integrable ν s t) (integrable_const (1:ℝ)) (fun p=>?_)).trans_eq (by simp)
  exact (mul_le_of_le_one_right (pow_nonneg p.2.property.1 _) (pow_le_one₀ p.1.property.1 p.1.property.2)).trans
    (pow_le_one₀ p.2.property.1 p.2.property.2)

/-- The actual pair-moment defect belongs to the weighted square-summable
lattice. Both directions of the finite Gram gap pay for the same defect. -/
theorem selected_null_defects_summable {ν : ChannelLaw} (hcal : Calibrated P ν) :
    Summable (fun i : Index=>coeff i.1*(nullSquaredDefect ν i)^2) := by
  let μ := End.blind P
  have hμ : Calibrated P μ := End.blind_cal P
  have h := (((gram (hμ.interior regular) (hcal.interior regular) hμ hcal).add
    (gram (hcal.interior regular) (hμ.interior regular) hcal hμ)).mul_left 2).summable
  refine Summable.of_nonneg_of_le (fun i=>mul_nonneg (by unfold coeff; positivity) (sq_nonneg _)) ?_ h
  intro i
  let m := mixed ν (i.1+2) i.2
  let n := mixed μ (i.1+2) i.2
  have hn : n=lawMoment P (i.1+2+i.2) := End.diag_moment hμ (End.blind_eq P) _ _
  have hM := mixed_unit ν (i.1+2) i.2
  have hN := mixed_unit μ (i.1+2) i.2
  have hmn : (m+n)^2≤2*(m+n) := by
    have h₀ : 0≤m+n := add_nonneg hM.1 hN.1
    have h₁ : m+n≤2 := by linarith only [hM.2,hN.2]
    nlinarith only [mul_nonneg h₀ (sub_nonneg.mpr h₁)]
  unfold nullSquaredDefect
  rw [← hn]
  unfold coeff drift
  change (1/(((i.1:ℝ)+2)*(i.1+1)))*(m^2-n^2)^2 ≤
    2*(n*(m-n)^2/(((i.1:ℝ)+2)*(i.1+1))+m*(n-m)^2/(((i.1:ℝ)+2)*(i.1+1)))
  rw [one_div, inv_mul_eq_div, ← add_div, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith only [mul_le_mul_of_nonneg_right hmn (sq_nonneg (m-n))]

/-- The quadratic weight being bounded by the harmonic rows is the
same penalty appearing in the selected score comparison. -/
theorem selected_null_penalty_hasSum {ν : ChannelLaw} (hcal : Calibrated P ν) :
    HasSum (fun i : Index=>0.145981*nullPenaltyTerm ν i)
      (2*penalty 0.643873 (End.blind P) ν) := by
  have hb := End.blind_cal P
  refine ((penalty_series regular hb hcal 0.643873).mul_left 2).congr_fun fun i=>?_
  let m := mixed ν (i.1+2) i.2
  let n := lawMoment P (i.1+2+i.2)
  have he : mixed (End.blind P) (i.1+2) i.2 = n :=
    End.diag_moment hb (End.blind_eq P) _ _
  have hm : 0<m := paired_moment hcal second_pos _ _
  have hn : 0≤n := (SATModel.moment_mem P _).1
  have hnm : n≤m := calibrated_lower_power hcal (i.1+1) i.2
  have hsum : 0<m+n := add_pos_of_pos_of_nonneg hm hn
  have hD : 0 < (4/3-2*0.356127)*m+(2/3-2*0.356127)*n := by
    linarith only [hm, hnm]
  rw [he]
  unfold nullPenaltyTerm nullSquaredDefect
  symm
  change 2*(((0.643873-2/3)*n+(0.643873-1/3)*m)*(m-n)^2/
    (((i.1:ℝ)+2)*(i.1+1))) = (0.145981:ℝ)*(coeff i.1*(m^2-n^2)^2/nullPenaltyWeight m n)
  unfold coeff nullPenaltyWeight
  field_simp [hsum.ne', hD.ne']
  ring

/-- Every calibrated law other than the blind channel has a strictly
positive harmonic penalty. The count-two coordinate already detects it. -/
theorem selected_null_penalty_pos {ν : ChannelLaw} (hcal : Calibrated P ν)
    (hne : ν≠End.blind P) : 0 < ∑' i : Index, 0.145981*nullPenaltyTerm ν i := by
  have hWeight (i : Index) :
      0<nullPenaltyWeight (mixed ν (i.1+2) i.2) (lawMoment P (i.1+2+i.2)) :=
    nullWeight_pos (paired_moment hcal second_pos _ _) (SATModel.moment_mem P _).1
      (calibrated_lower_power hcal (i.1+1) i.2)
  have hNonneg (i : Index) : 0≤0.145981*nullPenaltyTerm ν i := by
    unfold nullPenaltyTerm
    exact mul_nonneg (by norm_num) (div_nonneg (mul_nonneg (by unfold coeff; positivity) (sq_nonneg _))
      (hWeight i).le)
  have h : lawMoment P 2≤mixed ν 2 0 := calibrated_lower_power hcal 1 0
  have hEq := calibrated_second_eq_blind hcal
  have hlt : lawMoment P 2<mixed ν 2 0 :=
    lt_of_le_of_ne h (fun he=>hne (hEq.mp he.symm))
  have h₀ : 0<0.145981*nullPenaltyTerm ν (0,0) := by
    unfold nullPenaltyTerm nullSquaredDefect
    refine mul_pos (by norm_num) (div_pos (mul_pos (by unfold coeff; positivity) (sq_pos_of_ne_zero ?_))
      (hWeight (0,0)))
    change (mixed ν 2 0)^2-(lawMoment P 2)^2≠0
    exact (sub_pos.mpr (pow_lt_pow_left₀ hlt (SATModel.moment_mem P 2).1 (by norm_num))).ne'
  exact h₀.trans_le ((selected_null_penalty_hasSum hcal).summable.le_tsum _ (fun i _=>hNonneg i))

/-- A bound on the actual marked response by the harmonic penalty would
close the stationary score test. This inequality exposes the quantities
to be estimated without changing either response or penalty. -/
theorem selected_null_score_series {ν : ChannelLaw} (hcal : Calibrated P ν)
    (hfix : ν = transform d₀ ν) :
    score d₀ ν+d₀*(∑' i : Index, 0.145981*nullPenaltyTerm ν i) ≤
      0.145981*(∑' i : Index, 2*d₀^2*markedMomentResponse (armPair d₀ (End.blind P))
        (Reflection.hit (End.blind P) (End.blind P)) (Reflection.hit ν ν) i) := by
  rw [(selected_null_penalty_hasSum hcal).tsum_eq, (selected_null_marked_response hcal).tsum_eq]
  have h := selected_null_score_tangent hcal hfix
  linarith only [h]

end Response.SATSign
