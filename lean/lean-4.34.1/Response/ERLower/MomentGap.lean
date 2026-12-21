module

public import Response.ERLower.MarginalMix
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
@[expose] public section

/-! The edge moment charge is a difference of squared norms, **at least**
the square of the difference, not equal to it. Calibration and Jensen
pay the cross term, with no common-colour-probability hypothesis. -/
open Finset Real Response.ER Response.ER.Probe
open scoped Classical BigOperators
noncomputable section
namespace Response.ERLower
variable {D X Y A : Type} [Fintype D] [Fintype X] [Fintype Y] [Fintype A]

def indexedMoment (μ : Probe.Law X) (f : X → A → ℝ) {j : ℕ} (e : Fin j → A) :=
  avg μ (fun x => ∏ i,f x (e i))

def powerDot (μ : Probe.Law X) (ν : Probe.Law Y) (f : X → A → ℝ) (g : Y → A → ℝ) (j : ℕ) :=
  avg μ (fun x => avg ν (fun y => (∑ a,f x a*g y a)^j))

theorem powerDot_expand (μ : Probe.Law X) (ν : Probe.Law Y) (f : X → A → ℝ) (g : Y → A → ℝ) (j : ℕ) :
    powerDot μ ν f g j = ∑ e : Fin j → A,indexedMoment μ f e*indexedMoment ν g e := by
  unfold powerDot indexedMoment
  simp_rw [Fintype.sum_pow,Finset.prod_mul_distrib,avg_finite_sum,Probe.scale,scale_right]

theorem Jensen_power_finite (μ : Probe.Law X) (f : X → ℝ) (hf : ∀ x,0≤f x) (j : ℕ) (hj : 1≤j) :
    (avg μ f)^j≤avg μ (fun x => (f x)^j) := by
  have hn : (1:ℝ)≤j := by exact_mod_cast hj
  have H := (convexOn_rpow hn).map_sum_le (t:=(univ : Finset X)) (w:=μ.w) (p:=f)
    (fun x _ => μ.nonneg x) μ.total (fun x _ => hf x)
  simpa only [avg,smul_eq_mul,Real.rpow_natCast] using H

theorem calibrated_cross_charge (u : Probe.Law D) (v : D → Probe.Law X)
    (f : X → A → ℝ) (q : D → A → ℝ)
    (hf : ∀ x a,0≤f x a) (hq : ∀ d a,0≤q d a)
    (hc : ∀ d a,avg (v d) (fun x => f x a)=q d a)
    (j : ℕ) (hj : 1≤j) :
    powerDot u u q q j≤powerDot u (mixedLaw u v) q f j := by
  unfold powerDot
  apply Probe.mono
  intro d
  rw [avg_mixed]
  apply Probe.mono
  intro e
  have H := Jensen_power_finite (v e) (fun x => ∑ a,q d a*f x a)
    (fun x => sum_nonneg (fun a _ => mul_nonneg (hq d a) (hf x a))) j hj
  rw [avg_finite_sum] at H
  simp_rw [Probe.scale,hc] at H
  exact H

theorem calibrated_edge_gap (u : Probe.Law D) (v : D → Probe.Law X)
    (f : X → A → ℝ) (q : D → A → ℝ)
    (hf : ∀ x a,0≤f x a) (hq : ∀ d a,0≤q d a)
    (hc : ∀ d a,avg (v d) (fun x => f x a)=q d a)
    (j : ℕ) (hj : 1≤j) :
    (∑ e : Fin j → A,(indexedMoment (mixedLaw u v) f e-indexedMoment u q e)^2) ≤
      powerDot (mixedLaw u v) (mixedLaw u v) f f j-powerDot u u q q j := by
  have H := calibrated_cross_charge u v f q hf hq hc j hj
  simp only [powerDot_expand] at H ⊢
  let F := fun e : Fin j → A => indexedMoment (mixedLaw u v) f e
  let G := fun e : Fin j → A => indexedMoment u q e
  have e : (∑ i,(F i-G i)^2) =
      (∑ i,F i*F i)-(∑ i,G i*G i) - 2*((∑ i,G i*F i)-(∑ i,G i*G i)) := by
    have h (i : Fin j → A) : (F i-G i)^2 = (F i*F i-G i*G i)-2*(G i*F i-G i*G i) := by ring
    simp_rw [h,sum_sub_distrib,← mul_sum]
    rw [sum_sub_distrib]
  change (∑ i,(F i-G i)^2)≤(∑ i,F i*F i)-(∑ i,G i*G i)
  rw [e]
  exact sub_le_self _ (mul_nonneg (by norm_num) (sub_nonneg.mpr H))

end Response.ERLower

#print axioms Response.ERLower.calibrated_edge_gap
