module

public import CriticalQueryActualLateNativeReferenceForestRatio
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset SimpleGraph Predictable Poissonization Reference
open scoped Classical
noncomputable section

def referenceLongCycleLogVeto (x : ℝ) : ℝ :=
  -Real.log (1-x)/2-x/2-x^2/4-x^3/6

theorem reference_cycle_rate_total (x : ℝ) (hx : 0≤x) (hx1 : x<1) :
    HasSum (referenceCycleRate x) (-Real.log (1-x)/2) := by
  have h := (Real.hasSum_pow_div_log_of_abs_lt_one (show |x|<1 by rwa [abs_of_nonneg hx])).mul_left (1/2:ℝ)
  convert h using 1
  · funext m
    simp only [referenceCycleRate,Nat.cast_add,Nat.cast_one]
    field_simp
  · ring

theorem reference_cycle_rate_tail_total (x : ℝ) (hx : 0≤x) (hx1 : x<1) :
    HasSum (fun m : ℕ=>referenceCycleRate x (m+3)) (referenceLongCycleLogVeto x) := by
  have h := (hasSum_nat_add_iff' 3).2 (reference_cycle_rate_total x hx hx1)
  convert h using 1
  unfold referenceLongCycleLogVeto
  simp [sum_range_succ,referenceCycleRate]
  ring

theorem reference_cycle_rate_at_least_three_total (x : ℝ) (hx : 0≤x) (hx1 : x<1) :
    HasSum (fun m : ℕ=>referenceCycleRate x (m+2))
      (-Real.log (1-x)/2-x/2-x^2/4) := by
  have h := (hasSum_nat_add_iff' 2).2 (reference_cycle_rate_total x hx hx1)
  convert h using 1
  simp [sum_range_succ,referenceCycleRate]
  ring

theorem reference_three_cycle_intensity_mono {u v : ℝ} (hu : 0≤u) (huv : u≤v) (hv : v<1) :
    -Real.log (1-u)/2-u/2-u^2/4≤-Real.log (1-v)/2-v/2-v^2/4 := by
  have hU := reference_cycle_rate_at_least_three_total u hu (huv.trans_lt hv)
  have hV := reference_cycle_rate_at_least_three_total v (hu.trans huv) hv
  rw [←hU.tsum_eq,←hV.tsum_eq]
  apply Summable.tsum_le_tsum _ hU.summable hV.summable
  intro m
  unfold referenceCycleRate
  apply div_le_div_of_nonneg_right (pow_le_pow_left₀ hu huv _) (by positivity)

theorem reference_long_cycle_log_tail_bound {x : ℝ} (hx : 0≤x) (hx1 : x<1) (L : ℕ) :
    referenceLongCycleLogVeto x≤
      (∑ m∈range L,referenceCycleRate x (m+3))+x^(L+4)/(1-x) := by
  let f := fun m : ℕ=>referenceCycleRate x (m+3)
  have hS := reference_cycle_rate_tail_total x hx hx1
  change HasSum f (referenceLongCycleLogVeto x) at hS
  rw [←hS.tsum_eq,←hS.summable.sum_add_tsum_nat_add L]
  apply add_le_add_left
  have hg := hasSum_geometric_of_lt_one hx hx1
  have hg' := hg.mul_left (x^(L+4))
  have hT := (summable_nat_add_iff L).2 hS.summable
  refine (Summable.tsum_le_tsum ?_ hT hg'.summable).trans_eq ?_
  · intro m
    change referenceCycleRate x (m+L+3)≤x^(L+4)*x^m
    unfold referenceCycleRate
    have e : m+L+3+1=L+4+m := by omega
    rw [e,pow_add]
    apply (div_le_iff₀ (by positivity)).mpr
    have h : 1≤2*((((m+L+3:ℕ):ℝ))+1) := by linarith only [Nat.cast_nonneg (α:=ℝ) (m+L+3)]
    nlinarith only [mul_le_mul_of_nonneg_left h (show 0≤x^(L+4)*x^m by positivity)]
  · rw [hg'.tsum_eq]
    ring

theorem reference_forest_veto_ratio_against_censored_intensity
    (r k L : ℕ) (hr : 3≤r) (hk : 2≤k) (hkr : k≤r)
    (q : ℝ) (hq : 0<q) (h1 : q<1) (hc : (r:ℝ)*q<1) :
    let c := (r:ℝ)*q
    let e := 2/(k:ℝ)^2+(1/2+Real.exp (1/6))/(r:ℝ)+c^(L+4)/(1-c)
    Real.exp (-(∑ m∈range L,referenceCycleRate c (m+3))-e) ≤
      eventProb (bitField (E:=Finset (Fin k)) q hq.le h1.le)
        (fun x=>(referenceRosterGraph (univ : Finset (Fin k)) x).IsAcyclic) /
      eventProb (bitField (E:=Finset (Fin r)) q hq.le h1.le)
        (erTriangleFree (univ : Finset (Fin r))) := by
  intro c e
  let t := (k:ℝ)*q
  have htc : t≤c := mul_le_mul_of_nonneg_right (by exact_mod_cast hkr) hq.le
  have ht : t<1 := htc.trans_lt hc
  have ht0 : 0≤t := by unfold t; positivity
  have hc0 : 0≤c := ht0.trans htc
  refine (Real.exp_le_exp.mpr ?_).trans (reference_forest_veto_ratio_lower r k hr hk q hq h1 hc.le ht)
  have h := reference_three_cycle_intensity_mono ht0 htc hc
  have hS := reference_long_cycle_log_tail_bound hc0 hc L
  unfold referenceLongCycleLogVeto at hS
  change -(∑ m∈range L,referenceCycleRate c (m+3))-e ≤
    Real.log (1-t)/2+t/2+t^2/4+c^3/6-2/(k:ℝ)^2-(1/2+Real.exp (1/6))/(r:ℝ)
  unfold e
  linarith only [h,hS]

#print axioms reference_forest_veto_ratio_against_censored_intensity
end
end JSP960.CriticalQuery.FixedSample
