module

public import SATSelectedNullSpectrum
public import SATSelectedNullGrouped
@[expose] public section

/-! Sum the count comparisons on the actual pair-moment defect. -/

noncomputable section
namespace Response.SATSign
open Finset
open Response.SAT
open Response.Observation (coeff)
open SAT.Reflection (penalty costPair)
open SATModel.Boundary (rate rate_pos)
local notation "P" => SATModel.Boundary.prior

private abbrev countIndex (N t : ℕ) : Index := (N-t-2,t)

private def countCoordinates (ν : ChannelLaw) (N t : ℕ) : ℝ :=
  Real.sqrt (coeff (countIndex N t).1)*nullSquaredDefect ν (countIndex N t)

private def countProjection (ν : ChannelLaw) (N : ℕ) : ℝ :=
  ∑ t∈range (N-1), Real.sqrt (nullCountWeight N t)*countCoordinates ν N t

def nullCountEnergy (ν : ChannelLaw) (N : ℕ) : ℝ :=
  let L₂ := (nullL2Units N:ℝ)/nullVarianceScale
  let L₃ := (nullL3Units N:ℝ)/nullVarianceScale
  ((∑ t∈range (N-1), (countCoordinates ν N t)^2)-(countProjection ν N)^2)/L₃+
    (countProjection ν N)^2/L₂

def nullCountPenalty (ν : ChannelLaw) (N : ℕ) : ℝ :=
  ∑ t∈range (N-1), nullPenaltyTerm ν (countIndex N t)

private theorem countCoordinate_penalty (ν : ChannelLaw) {N t : ℕ}
    (ht : t∈range (N-1)) :
    (countCoordinates ν N t)^2/selectedNullWeight ν N t=nullPenaltyTerm ν (countIndex N t) := by
  have ht' := mem_range.mp ht
  have hs : N-t-2+2=N-t := by omega
  have hN : N-t+t=N := by omega
  unfold countCoordinates selectedNullWeight nullPenaltyTerm
  rw [mul_pow, Real.sq_sqrt (by unfold coeff; positivity)]
  change _ / nullPenaltyWeight (mixed ν (N-t) t) (lawMoment P N) =
    _ / nullPenaltyWeight (mixed ν (N-t-2+2) t) (lawMoment P (N-t-2+2+t))
  rw [hs,hN]

theorem nullCountEnergy_nonneg (ν : ChannelLaw) {N : ℕ} (hN : 2≤N) :
    0≤nullCountEnergy ν N := by
  let e (t : ℕ) := Real.sqrt (nullCountWeight N t)
  have he (t : ℕ) : (e t)^2=nullCountWeight N t :=
    Real.sq_sqrt (nullCountWeight_bounds hN t).1
  have hC := sum_mul_sq_le_sq_mul_sq (range (N-1)) e (countCoordinates ν N)
  simp_rw [he] at hC
  rw [nullCountWeight_total hN, one_mul] at hC
  have h₂ := (show (0:ℝ)≤0.014 by norm_num).trans (nullL2_floor N)
  have h₃ := (show (0:ℝ)≤0.069 by norm_num).trans (nullL3_floor N)
  exact add_nonneg (div_nonneg (sub_nonneg.mpr hC) h₃) (div_nonneg (sq_nonneg _) h₂)

theorem selected_null_count_energy_le {ν : ChannelLaw} (hcal : Calibrated P ν)
    (hfix : ν = transform rate ν) (hM : mixed ν 2 0≤0.315) {N : ℕ} (hN : 2≤N) :
    nullCountEnergy ν N≤nullCountPenalty ν N := by
  by_cases h : 3≤N
  · let L₂ := (nullL2Units N:ℝ)/nullVarianceScale
    let L₃ := (nullL3Units N:ℝ)/nullVarianceScale
    calc
      nullCountEnergy ν N =
        (∑ t∈range (N-1), (countCoordinates ν N t)^2)/L₃+
          (L₂⁻¹-L₃⁻¹)*(countProjection ν N)^2 := by
        unfold nullCountEnergy L₂ L₃
        ring
      _ ≤ ∑ t∈range (N-1), (countCoordinates ν N t)^2/selectedNullWeight ν N t :=
        selected_null_rank_one hcal hfix hM h (countCoordinates ν N)
      _ = nullCountPenalty ν N := sum_congr rfl fun _ ht => countCoordinate_penalty ν ht
  · have he : N=2 := by omega
    subst N
    have hq : nullCountWeight 2 0=1 := by simpa using nullCountWeight_total (show 2≤2 by decide)
    unfold nullCountEnergy nullCountPenalty countProjection
    simp only [show 2-1=1 by decide, sum_range_one, hq, Real.sqrt_one, one_mul, sub_self, zero_div, zero_add]
    rw [← countCoordinate_penalty ν (N:=2) (t:=0) (by decide)]
    exact selected_null_rank_one_two hcal hM (countCoordinates ν 2 0)

private def countEquiv : (Σ k : ℕ, Fin (k+1)) ≃ Index where
  toFun p := (p.1-p.2.val,p.2.val)
  invFun i := ⟨i.1+i.2,⟨i.2,by omega⟩⟩
  left_inv p := by
    obtain ⟨k,i⟩ := p
    have hi := i.isLt
    have h : k-i.val+i.val=k := by omega
    simp only
    exact Sigma.ext h ((Fin.heq_ext_iff (congrArg (·+1) h)).2 rfl)
  right_inv i := by
    cases i
    simp

theorem selected_null_count_penalty_hasSum {ν : ChannelLaw} (hcal : Calibrated P ν) :
    HasSum (fun k : ℕ=>0.145981*nullCountPenalty ν (k+2)) (2*penalty 0.643873 (End.blind P) ν) := by
  have hs := countEquiv.hasSum_iff.mpr (selected_null_penalty_hasSum hcal)
  apply hs.sigma
  intro k
  let f (t : ℕ) := 0.145981*nullPenaltyTerm ν (k-t,t)
  have hF := hasSum_fintype (fun t : Fin (k+1)=>f t.val)
  have he (t : ℕ) : k+2-t-2=k-t := by omega
  have hR : k+2-1=k+1 := by omega
  change HasSum (fun c : Fin (k+1) => f c.val) _
  rw [Fin.sum_univ_eq_sum_range f] at hF
  simpa only [nullCountPenalty, countIndex, hR, mul_sum, he, f] using hF

/-- The sum of the countwise energy forms is bounded by the true penalty
in the selected score tangent. -/
theorem selected_null_count_energy_total {ν : ChannelLaw} (hcal : Calibrated P ν)
    (hfix : ν = transform rate ν) (hM : mixed ν 2 0≤0.315) :
    Summable (fun k : ℕ=>0.145981*nullCountEnergy ν (k+2)) ∧
      (∑' k : ℕ, 0.145981*nullCountEnergy ν (k+2))≤2*penalty 0.643873 (End.blind P) ν := by
  have h := selected_null_count_penalty_hasSum hcal
  have h₀ (k : ℕ) : 0≤0.145981*nullCountEnergy ν (k+2) :=
    mul_nonneg (by norm_num) (nullCountEnergy_nonneg ν (by omega))
  have h₁ (k : ℕ) : 0.145981*nullCountEnergy ν (k+2)≤0.145981*nullCountPenalty ν (k+2) :=
    mul_le_mul_of_nonneg_left (selected_null_count_energy_le hcal hfix hM (by omega)) (by norm_num)
  have hs := Summable.of_nonneg_of_le h₀ h₁ h.summable
  refine ⟨hs,?_⟩
  rw [← h.tsum_eq]
  exact hs.tsum_le_tsum h₁ h.summable

/-- A strict bound on the true marked response by the count energy gives
strict negative score on every stationary nonblind law within the cap. -/
theorem selected_null_score_of_count_energy_bound {ν : ChannelLaw} (hcal : Calibrated P ν)
    (hfix : ν = transform rate ν) (hM : mixed ν 2 0≤0.315) (hne : ν≠End.blind P)
    {ρ : ℝ} (hρ : 0≤ρ) (hρ' : ρ<1)
    (hCost : costPair rate (End.blind P) ν ≤ rate*ρ*(∑' k : ℕ, nullCountEnergy ν (k+2))) :
    score rate ν<0 := by
  have hE : (0.145981:ℝ)*(∑' k : ℕ, nullCountEnergy ν (k+2))≤2*penalty 0.643873 (End.blind P) ν := by
    rw [← tsum_mul_left]
    exact (selected_null_count_energy_total hcal hfix hM).2
  have hp := selected_null_penalty_pos hcal hne
  rw [(selected_null_penalty_hasSum hcal).tsum_eq] at hp
  have hC : (0.145981:ℝ)*costPair rate (End.blind P) ν≤rate*(ρ*(2*penalty 0.643873 (End.blind P) ν)) := by
    calc
      _ ≤ 0.145981*(rate*ρ*(∑' k : ℕ, nullCountEnergy ν (k+2))) :=
        mul_le_mul_of_nonneg_left hCost (by norm_num)
      _ = (rate*ρ)*(0.145981*(∑' k : ℕ, nullCountEnergy ν (k+2))) := by ring
      _ ≤ (rate*ρ)*(2*penalty 0.643873 (End.blind P) ν) :=
        mul_le_mul_of_nonneg_left hE (mul_nonneg rate_pos.le hρ)
      _ = _ := by ring
  have hStrict := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hρ' hp) rate_pos
  have hT := selected_null_score_tangent hcal hfix
  linarith only [hC, hStrict, hT]

end Response.SATSign
