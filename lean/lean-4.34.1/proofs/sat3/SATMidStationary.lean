module

public import SATMidWarnings
public import SATMidNodes
@[expose] public section

/-! Integrating the warning price: all twelve successive squares are
charged against the same actual survival pair. -/

noncomputable section
namespace Response.SATSign.MidCut
open Finset MeasureTheory
open Response.SAT
open SATModel.Boundary (rate)
local notation "P" => SATModel.Boundary.prior
set_option maxHeartbeats 2400000

def law (ν : ChannelLaw) : Measure Input := (pushPair avoid_cont ν ν).toMeasure

instance (ν : ChannelLaw) : IsProbabilityMeasure (law ν) := by unfold law; infer_instance

def component (j : ℕ) (u : Input) : ℝ :=
  u.2.val * (1-u.2.val)^j * row (1-u.1.val)

theorem component_cont (j : ℕ) : Continuous (component j) := by unfold component row; fun_prop

theorem charge_eq (ν : ChannelLaw) (j : ℕ) :
    (∫ u, component j u ∂law ν) = charge ν j := by
  let F (t : ℕ) (u : Input) := u.2.val * (1-u.2.val)^j * (1-u.1.val)^t
  have h (t : ℕ) : (∫ u, F t u ∂law ν) = highBlueMomentGap ν j t := by
    simpa only [F,highBlueR,law,highBlueMomentGap,one_mul] using highBlueR_mixed 1 ν j t
  have he (u : Input) : component j u = ∑ t ∈ range 4, weight t * F t u := by
    norm_num [component,row,weight,F,sum_range_succ]
    ring
  simp only [he]
  rw [integral_finsetSum _ (fun _ _=>compact_int (by unfold F; fun_prop))]
  simp only [integral_const_mul,h,charge]

def surcharge (u : Input) : ℝ :=
  (u.2.val*(1-u.2.val)) *
    (0.41 + 1.8*((1+tax (1-u.2.val))*row (1-u.1.val)-0.848))

theorem tax_cont : Continuous tax := by
  unfold tax
  fun_prop

theorem surcharge_cont : Continuous surcharge := by
  have := tax_cont
  unfold surcharge row
  fun_prop

def linear (ν : ChannelLaw) : ℝ :=
  charge ν 1 + 0.045 * charge ν 2 + ∑ j ∈ range 12, 2 * tip j * charge ν (j+2)

theorem surcharge_eq (ν : ChannelLaw) :
    (∫ u, surcharge u ∂law ν) =
      (0.41 - 1.8*0.848) * highBlueMomentGap ν 1 0 + 1.8 * linear ν := by
  let F (u : Input) := u.2.val * (1-u.2.val)
  have hF : (∫ u, F u ∂law ν) = highBlueMomentGap ν 1 0 := by
    simpa only [F,highBlueR,law,highBlueMomentGap,one_mul,pow_zero,mul_one,pow_one]
      using highBlueR_mixed 1 ν 1 0
  let Q (j : ℕ) (u : Input) := 2 * tip j * component (j+2) u
  have hQ (j : ℕ) : Integrable (Q j) (law ν) :=
    (compact_int (component_cont (j+2))).const_mul _
  have hS : Integrable (fun u => ∑ j ∈ range 12, Q j u) (law ν) :=
    integrable_finsetSum _ fun j _ => hQ j
  have hL : Integrable (fun u => component 1 u + 0.045 * component 2 u) (law ν) :=
    (compact_int (component_cont 1)).add ((compact_int (component_cont 2)).const_mul _)
  have hB : Integrable (fun u => component 1 u + 0.045 * component 2 u +
      ∑ j ∈ range 12, Q j u) (law ν) := hL.add hS
  have he (u : Input) : surcharge u = (0.41 - 1.8*0.848)*F u +
      1.8 * (component 1 u + 0.045 * component 2 u + ∑ j ∈ range 12, Q j u) := by
    have ht : ∑ j ∈ range 12, Q j u =
        F u * row (1-u.1.val) * (∑ j ∈ range 12, 2 * tip j * (1-u.2.val)^(j+1)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      unfold Q component F
      rw [show j+2=j+1+1 by omega,pow_succ _ (j+1)]
      ring
    rw [ht]
    unfold surcharge tax F component
    ring
  simp only [he]
  rw [integral_add ((compact_int (v:=F) (by unfold F; fun_prop)).const_mul _) (hB.const_mul _),
    integral_const_mul,integral_const_mul,hF,integral_add hL hS,integral_add
    (compact_int (component_cont 1)) ((compact_int (component_cont 2)).const_mul _),
    integral_const_mul,integral_finsetSum _ (fun j _ => hQ j)]
  simp only [Q,integral_const_mul,charge_eq,linear]

private theorem tips : (∑ j ∈ range 12, (1-2*0.4291990799)*(tip j)^2) ≤ 0.00449 := by
  norm_num [tip,sum_range_succ]

theorem surcharge_le {ν : ChannelLaw} (hcal : Calibrated P ν)
    (hfix : ν = transform rate ν) (hl : 0.405 ≤ mixed ν 2 0) (hu : mixed ν 2 0 ≤ 0.411) :
    (∫ u, surcharge u ∂law ν) ≤ 0.0292 := by
  have hs (j : ℕ) :
      2*tip j*charge ν (j+2) ≤ charge ν (j+2)^2 / (1-2*0.4291990799) +
        (1-2*0.4291990799)*(tip j)^2 := by
    rw [← sub_le_iff_le_add, le_div_iff₀ (by norm_num)]
    linarith only [sq_nonneg (charge ν (j+2)-(1-2*0.4291990799)*tip j)]
  have hq := sum_le_sum (s:=range 12) (fun j _ => hs j)
  rw [sum_add_distrib] at hq
  have hm := quadratic_cut hcal hfix hl hu
  have hμ := pow_le_pow_left₀ (by norm_num) selected_warning_mean_bounds.1 2
  have hM := pow_le_pow_left₀ (by norm_num) hl 2
  rw [surcharge_eq,highBlueMomentGap,highBlue_calibratedMean hcal]
  rw [show (1:ℕ)+1 = 2 by rfl]
  rw [show (2:ℝ)*0.408 = 816/1000 by norm_num] at hm
  unfold linear
  linarith only [hM,hm,hq,tips,hμ]

end Response.SATSign.MidCut
