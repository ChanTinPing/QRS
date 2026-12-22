module

public import CriticalQueryReferenceResidual
@[expose] public section

/-!
# Quantitative absorption of nearly invisible residual conditioning
A fine transcript sees a conditional survival likelihood. Small average
deviation from a common probability implies small event-TV after conditioning.
Together with deferred iid coordinates this is the finite comparison needed
before invoking asymptotic triangle counts on the undiscovered remainder.
-/
namespace JSP960.CriticalQuery.Reference
open Finset
noncomputable section
variable {α : Type*} [Fintype α]

def meanAbs (p : FiniteLaw α) (w : α → ℝ) (c : ℝ) : ℝ :=
  mean p (fun x => |w x-c|)

theorem mean_sub_const_abs_le (p : FiniteLaw α) (w : α → ℝ) (c : ℝ) :
    |mean p w-c| ≤ meanAbs p w c := by
  have he : mean p w-c = ∑ x, p.mass x*(w x-c) := by
    simp only [mean,mul_sub,sum_sub_distrib,← sum_mul,p.total,one_mul]
  rw [he]
  have h := abs_sum_le_sum_abs (fun x => p.mass x*(w x-c)) (univ : Finset α)
  simpa only [meanAbs,mean,abs_mul,fun x => abs_of_nonneg (p.nonneg x)] using h

theorem partial_zero_sum_abs_le_half {d : α → ℝ} (h0 : ∑ x, d x = 0) (s : Finset α) :
    |∑ x ∈ s,d x| ≤ (∑ x, |d x|)/2 := by
  classical
  have hs := sum_add_sum_compl s d
  rw [h0] at hs
  have hc : (∑ x ∈ sᶜ,d x) = -(∑ x ∈ s,d x) := by linarith
  have hh := add_le_add (abs_sum_le_sum_abs d s) (abs_sum_le_sum_abs d sᶜ)
  rw [sum_add_sum_compl, hc,abs_neg] at hh
  linarith

theorem normalized_tilt_total_variation (p : FiniteLaw α) (w : α → ℝ) (c ε : ℝ)
    (he : meanAbs p w c ≤ ε) (hc : ε < c) :
    EventTVBound (tiltedMass p w) p.mass (ε / (c-ε)) := by
  let μ := mean p w
  have hnear : |μ-c| ≤ ε := (mean_sub_const_abs_le p w c).trans he
  have hμ : c-ε ≤ μ := by linarith [(abs_le.mp hnear).1]
  have hcd : 0 < c-ε := sub_pos.mpr hc
  have hμ0 : 0 < μ := hcd.trans_le hμ
  have hε : 0 ≤ ε := (abs_nonneg _).trans hnear
  let d := fun x => tiltedMass p w x-p.mass x
  have h0 : ∑ x, d x = 0 := by
    simp only [d,sum_sub_distrib,tiltedMass_sum p w hμ0.ne',p.total,sub_self]
  have hrep (x : α) : |d x| = p.mass x * |w x-μ| / μ := by
    have hh : d x = p.mass x*(w x-μ) / μ := by
      dsimp [d,tiltedMass,μ]
      field_simp [show mean p w ≠ 0 from hμ0.ne']

    rw [hh, abs_div,abs_mul,abs_of_nonneg (p.nonneg x),abs_of_pos hμ0]
  have habs : ∑ x, p.mass x * |w x-μ| ≤ 2*ε := by
    have hpoint (x : α) : p.mass x*|w x-μ| ≤ p.mass x*(|w x-c|+|μ-c|) := by
      apply mul_le_mul_of_nonneg_left _ (p.nonneg x)
      rw [show w x-μ = (w x-c)+(-(μ-c)) by ring]
      simpa only [abs_neg] using abs_add_le (w x-c) (-(μ-c))
    have hb := sum_le_sum (s := (univ : Finset α)) (fun x _ => hpoint x)
    simp only [mul_add,sum_add_distrib,← sum_mul,p.total,one_mul] at hb
    change _ ≤ meanAbs p w c + |μ-c| at hb
    linarith
  intro s
  rw [← sum_sub_distrib]
  change |∑ x ∈ s,d x| ≤ _
  calc
    _ ≤ (∑ x, |d x|)/2 := partial_zero_sum_abs_le_half h0 s
    _ ≤ (2*ε/μ)/2 := by
      simp only [hrep,← sum_div]
      exact div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right habs hμ0.le) (by norm_num)
    _ = ε/μ := by ring
    _ ≤ _ := div_le_div_of_nonneg_left hε hcd hμ


/-- Replacing the true conditioning event by a nearby one costs only their
averaged likelihood discrepancy, divided by the true acceptance probability.
For event indicators that discrepancy is at most the symmetric difference. -/
theorem nearby_conditioning_tv (p : FiniteLaw α) (u v : α → ℝ) (ε : ℝ)
    (hu : 0 < mean p u) (hv : 0 < mean p v) (hvn : ∀ x, 0 ≤ v x)
    (he : mean p (fun x => |u x-v x|) ≤ ε) :
    EventTVBound (tiltedMass p u) (tiltedMass p v) (ε / mean p u) := by
  let μ := mean p u
  let ν := mean p v
  let d := fun x => tiltedMass p u x - tiltedMass p v x
  have h0 : ∑ x, d x = 0 := by
    simp only [d,sum_sub_distrib,tiltedMass_sum p u hu.ne',tiltedMass_sum p v hv.ne',sub_self]
  have hm : |ν-μ| ≤ ε := by
    have hh : ν-μ = ∑ x, p.mass x*(v x-u x) := by
      simp only [μ,ν,mean,mul_sub,sum_sub_distrib]
    rw [hh]
    apply (abs_sum_le_sum_abs (fun x => p.mass x*(v x-u x)) univ).trans
    have hAbs : (∑ x, |p.mass x*(v x-u x)|) = mean p (fun x => |u x-v x|) := by
      apply sum_congr rfl
      intro x _
      rw [abs_mul,abs_of_nonneg (p.nonneg x),abs_sub_comm]
    rwa [hAbs]
  have hb (x : α) : |d x| ≤
        p.mass x * |u x-v x|/μ + p.mass x*v x*|ν-μ|/(μ*ν) := by
    have hde : d x =
        p.mass x*(u x-v x)/μ + p.mass x*v x*(ν-μ)/(μ*ν) := by
      dsimp [d,tiltedMass,μ,ν]
      field_simp [hu.ne',hv.ne']
      ring
    rw [hde]
    have h := abs_add_le (p.mass x*(u x-v x)/μ) (p.mass x*v x*(ν-μ)/(μ*ν))
    have hμ : 0 < μ := hu
    have hν : 0 < ν := hv
    simpa only [abs_div,abs_mul,abs_of_nonneg (p.nonneg x),abs_of_nonneg (hvn x),
      abs_of_pos hμ,abs_of_pos hν] using h
  have ht : ∑ x, |d x| ≤ 2*ε/μ := by
    calc
      _ ≤ ∑ x, (p.mass x * |u x-v x|/μ + p.mass x*v x*|ν-μ|/(μ*ν)) :=
        sum_le_sum fun x _ => hb x
      _ = mean p (fun x => |u x-v x|)/μ + |ν-μ|/μ := by
        rw [sum_add_distrib,← sum_div,← sum_div,← sum_mul]
        change _ / μ + ν*|ν-μ|/(μ*ν) = _
        unfold mean
        field_simp [show μ ≠ 0 from hu.ne',show ν ≠ 0 from hv.ne']

      _ ≤ 2*ε/μ := by
        rw [← add_div, two_mul]
        exact div_le_div_of_nonneg_right (add_le_add he hm) hu.le
  intro s
  rw [← sum_sub_distrib]
  change |∑ x ∈ s,d x| ≤ _
  calc
    _ ≤ (∑ x,|d x|)/2 := partial_zero_sum_abs_le_half h0 s
    _ ≤ (2*ε/μ)/2 := div_le_div_of_nonneg_right ht (by norm_num)
    _ = _ := by ring

/-- The finite no-triangle conditioning bridge: first replace all-triangles
avoidance by avoidance inside the untouched remainder, then absorb the
remainder event as soon as its conditional likelihood is essentially constant. -/
theorem combine_residual_conditioning (p : FiniteLaw α) (actual residual : α → ℝ)
    (c ε η : ℝ) (hactual : 0 < mean p actual) (hn : ∀ x, 0 ≤ residual x)
    (hmiss : mean p (fun x => |actual x-residual x|) ≤ η)
    (hflat : meanAbs p residual c ≤ ε) (hc : ε < c) :
    EventTVBound (tiltedMass p actual) p.mass (η / mean p actual + ε/(c-ε)) := by
  have hm := (mean_sub_const_abs_le p residual c).trans hflat
  have hpos : 0 < mean p residual := by linarith [(abs_le.mp hm).1]
  exact eventTVBound_triangle
    (nearby_conditioning_tv p actual residual η hactual hpos hn hmiss)
    (normalized_tilt_total_variation p residual c ε hflat hc)

#print axioms combine_residual_conditioning

#print axioms normalized_tilt_total_variation
end
end JSP960.CriticalQuery.Reference

