module

public import SATDotRayTangent
public import SATDotRayPositive
@[expose] public section
open Finset MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Response.SATSign.Middle.NorthFinite.Atom.Tangent
open Response.SAT Response.SAT.Reflection.Ray
open Response.SAT.Reflection hiding rate
open Response.SATModel.Boundary (prior rate regular rate_pos stationary)
open Markov.Schur (debit totalLoss old value rad)
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

theorem loss_limit {ν : ChannelLaw} (hv : Calibrated prior ν) :
    Tendsto (totalLoss ν) atTop (𝓝 (penalty rayR (End.blind prior) ν)) := by
  have ht := penalty_series regular (End.blind_cal prior) hv rayR
  have he : HasSum (debit ν) (penalty rayR (End.blind prior) ν) := by
    apply ht.congr_fun
    intro i
    rw [End.diag_moment (End.blind_cal prior) (End.blind_eq prior)]
    unfold debit value old loss rad weight
    rw [add_comm ((rayR-1/3)*_)]
    rfl
  exact he.comp square_top

theorem bump {ν : ChannelLaw} (hv : Calibrated prior ν) :
    penalty rayR (End.blind prior) ν ≤ penalty r (End.blind prior) ν := by
  have hn (μ : ChannelLaw) (s t : ℕ) : 0 ≤ mixed μ s t :=
    integral_nonneg fun p => mul_nonneg (pow_nonneg p.2.property.1 _) (pow_nonneg p.1.property.1 _)
  have hr : rayR ≤ r := by unfold rayR;linarith only [brack.1]
  refine hasSum_le ?_ (penalty_series regular (End.blind_cal prior) hv rayR)
    (penalty_series regular (End.blind_cal prior) hv r)
  intro i
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact add_le_add (mul_le_mul_of_nonneg_right (sub_le_sub_right hr _) (hn _ _ _))
    (mul_le_mul_of_nonneg_right (sub_le_sub_right hr _) (hn _ _ _))

theorem second_eq (d : ℝ) (M N A : ChannelLaw) :
    secondMark d M N A = 2*d*(d*Q M N A) := by
  unfold Q secondMark Reflection.rate
  ring

def atBlind := armPair rate (End.blind prior)

theorem q_nn {ν : ChannelLaw} (hv : Calibrated prior ν) : 0 ≤ Q Race.m0 (Race.m1 ν) atBlind := by
  have ha := SATModel.Field.alive_warning regular
  have hu := blind_live (ha.compound rate_pos.le)
  rw [←blind_batch,←blind_warning,batch_hit] at hu
  obtain ⟨_,hs,h,-⟩ := hu
  exact (range_Q regular (calibrated_hit (End.blind_cal prior) (End.blind_cal prior))
    (calibrated_hit hv hv) hs h).1

theorem majorant {ν : ChannelLaw} (hv : Calibrated prior ν) (ht : ν = transform rate ν) :
    SAT.score rate ν ≤ 2*rate*(scaleEta * Q Race.m0 (Race.m1 ν) atBlind -
      penalty rayR (End.blind prior) ν) := by
  have hr : r ∈ Set.Ioc (0:ℝ) 1 := by
    constructor <;> linarith only [brack.1,brack.2]
  have hh := stationary_compare rate_pos.le regular stationary
    (End.blind_cal prior) hv (End.blind_fixed regular stationary) ht hr centered
  rw [End.blind_zero,second_eq] at hh
  have hd : (∫ t in (0:ℝ)..1, line r k t) * rate ≤ scaleEta := by
    exact (mul_le_mul integral_range.2 truth_rate rate_pos.le (by norm_num)).trans
      (by norm_num [scaleEta])
  have hpos : 0 ≤ 2*rate := mul_nonneg (by norm_num) rate_pos.le
  have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd (q_nn hv)) hpos
  have h2 := mul_le_mul_of_nonneg_left (bump hv) hpos
  unfold Race.m0 Race.m1 atBlind at h1 ⊢
  linarith only [h1,h2,hh]

#print axioms majorant
end Response.SATSign.Middle.NorthFinite.Atom.Tangent
