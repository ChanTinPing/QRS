module

public import SATNullHarmonicTail
public import SATSelectedNullMoments
@[expose] public section

/-! The selected low-end channel satisfies the harmonic tail at every count above 1200. -/

noncomputable section
namespace Response.SATSign
open Finset MeasureTheory
open Response.ER (UnitInterval Law)
open Response.SAT
open SATModel.Boundary (rate regular in_box second_pos)
local notation "P" => SATModel.Boundary.prior

theorem calibrated_lower_power {ρ : Law} {ν : ChannelLaw} (hcal : Calibrated ρ ν) (s t : ℕ) :
    lawMoment ρ (s+1+t) ≤ mixed ν (s+1) t := by
  let F (u : Input) := u.1.val^(s+1+t)
  let g (x : UnitInterval) := ((s:ℝ)+1)*x.val^(s+t)
  let Y (u : Input) := u.2.val*g u.1
  let X (u : Input) := u.1.val*g u.1
  have hg : Continuous g := by unfold g; fun_prop
  have hF : Integrable F ν.toMeasure := compact_int (by unfold F; fun_prop)
  have hY : Integrable Y ν.toMeasure := compact_int (by unfold Y; fun_prop)
  have hX : Integrable X ν.toMeasure := compact_int (by unfold X; fun_prop)
  have hA := integral_mono (hF.add (hY.sub hX)) (Shape.integrable ν (s+1) t) (fun u => by
    have h := mul_le_mul_of_nonneg_right (posteriorPower_tangent s u.1.property.1 u.2.property.1)
      (pow_nonneg u.1.property.1 t)
    change F u+(Y u-X u) ≤ mono (s+1) t u
    unfold F Y X g mono
    rw [pow_add u.1.val (s+1) t, pow_add u.1.val s t]
    linarith only [h])
  simp only [Pi.add_apply, Pi.sub_apply] at hA
  have hsum := integral_add hF (hY.sub hX)
  simp only [Pi.sub_apply] at hsum
  rw [hsum, integral_sub hY hX] at hA
  have hY' : (∫ u, Y u ∂ν.toMeasure) = ∫ x, x.val*g x ∂ρ.toMeasure := (hcal g hg).2
  have hX' : (∫ u, X u ∂ν.toMeasure) = ∫ x, x.val*g x ∂ρ.toMeasure :=
    (hcal (fun x => x.val*g x) (by fun_prop)).1
  have hF' : (∫ u, F u ∂ν.toMeasure) = lawMoment ρ (s+1+t) :=
    (hcal (fun x => x.val^(s+1+t)) (by fun_prop)).1
  rwa [hF', hY', hX', sub_self, add_zero] at hA

private def countNumerator (N t : ℕ) : ℝ := ((N-t:ℕ):ℝ)*((N-t-1:ℕ):ℝ)
private def countDenominator (N : ℕ) : ℝ := (N:ℝ)*((N:ℝ)-1)*((N:ℝ)+1)/3

def nullCountWeight (N t : ℕ) : ℝ := countNumerator N t/countDenominator N

private theorem countDenominator_pos {N : ℕ} (hN : 2 ≤ N) : 0 < countDenominator N := by
  have h : (2:ℝ) ≤ N := by exact_mod_cast hN
  unfold countDenominator
  exact div_pos (mul_pos (mul_pos (by linarith only [h]) (by linarith only [h]))
    (by linarith only [h])) (by norm_num)

private theorem countNumerator_total (N : ℕ) (hN : 1 ≤ N) :
    (∑ t∈range (N-1), countNumerator N t) = countDenominator N := by
  induction N with
  | zero => omega
  | succ N ih =>
    by_cases h : N=0
    · subst N
      norm_num [countDenominator]
    have hN' : 1 ≤ N := by omega
    have he (t : ℕ) : countNumerator (N+1) (t+1) = countNumerator N t := by
      unfold countNumerator
      rw [Nat.add_sub_add_right]
    change (∑ t∈range (N+1-1), countNumerator (N+1) t) = countDenominator (N+1)
    rw [show N+1-1=(N-1)+1 by omega, sum_range_succ']
    simp only [he]
    rw [ih hN']
    unfold countNumerator countDenominator
    simp only [Nat.sub_zero, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    ring

theorem nullCountWeight_total {N : ℕ} (hN : 2 ≤ N) :
    ∑ t∈range (N-1), nullCountWeight N t = 1 := by
  unfold nullCountWeight
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [countNumerator_total N (by omega)]
  exact mul_inv_cancel₀ (countDenominator_pos hN).ne'

theorem nullCountWeight_bounds {N : ℕ} (hN : 2 ≤ N) (t : ℕ) :
    0 ≤ nullCountWeight N t ∧ nullCountWeight N t ≤ 3/(N:ℝ) := by
  have hD := countDenominator_pos hN
  have hNr : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hN₀ : 0 < (N:ℝ) := by linarith only [hNr]
  have hA : 0 ≤ countNumerator N t := by unfold countNumerator; positivity
  have hB : countNumerator N t ≤ (N:ℝ)*((N:ℝ)-1) := by
    unfold countNumerator
    have hc : ((N-1:ℕ):ℝ) = (N:ℝ)-1 := by
      have he : ((N-1:ℕ):ℝ) = (N:ℝ)-((1:ℕ):ℝ) := Nat.cast_sub (by omega : 1≤N)
      simpa only [Nat.cast_one] using he
    rw [← hc]
    exact_mod_cast Nat.mul_le_mul (Nat.sub_le N t) (Nat.sub_le_sub_right (Nat.sub_le N t) 1)
  constructor
  · exact div_nonneg hA hD.le
  · unfold nullCountWeight
    apply (div_le_div_iff₀ hD hN₀).mpr
    have hB' := mul_le_mul_of_nonneg_right hB hN₀.le
    unfold countDenominator
    nlinarith only [hB', mul_nonneg hN₀.le (sub_nonneg.mpr (show (1:ℝ) ≤ N by linarith only [hNr]))]

private theorem selected_large_moment {N : ℕ} (hN : 1200 < N) : lawMoment P N ≤ 0.0001 := by
  have h := (SATModel.Field.endpoints in_box (r:=(1114,936662,965272)) (by decide +kernel)).2
  change 10000000000*lawMoment P 1114 ≤ (965272:ℝ) at h
  have hA := moment_antitone P (show 1114 ≤ N by omega)
  change lawMoment P N ≤ lawMoment P 1114 at hA
  linarith only [h, hA]

private theorem selected_prior_sum (N : ℕ) :
    (∑ t∈range (N-1), if t < 2 then 0 else lawMoment P (t+1)) ≤ 4 := by
  have h := SATModel.power_budget.mpr in_box.2 ((N-1)+1)
  rw [sum_range_succ', moment_zero] at h
  have hL : (∑ t∈range (N-1), if t < 2 then 0 else lawMoment P (t+1)) ≤
      ∑ t∈range (N-1), SATModel.moment P (t+1) := by
    refine sum_le_sum fun t _=>?_
    split_ifs
    · exact (SATModel.moment_mem P _).1
    · rfl
  linarith only [h, hL]

def selectedNullWeight (ν : ChannelLaw) (N t : ℕ) : ℝ :=
  nullPenaltyWeight (mixed ν (N-t) t) (lawMoment P N)

/-- Compute the true tail row for the selected stationary posterior. The
only restrictions on the two comparison sequences are their constant floors. -/
theorem selected_null_harmonic_tail_full {ν : ChannelLaw} (hcal : Calibrated P ν)
    (hfix : ν = transform rate ν) (hM : mixed ν 2 0 ≤ 0.315) {N : ℕ} (hN : 1200 < N)
    {L₂ L₃ : ℝ} (h₂ : 0.014 ≤ L₂) (h₃ : 0.069 ≤ L₃) :
    (∀ t∈range (N-1), selectedNullWeight ν N t < L₃) ∧
    (∑ t∈range (N-1), nullCountWeight N t*(selectedNullWeight ν N t-L₂)/(L₃-selectedNullWeight ν N t)) < 0 := by
  have h0 (t : ℕ) : 0 < mixed ν (N-t) t := paired_moment hcal second_pos _ _
  have hprior : 0 ≤ lawMoment P N := (SATModel.moment_mem P N).1
  have hL (t : ℕ) (ht : t∈range (N-1)) : lawMoment P N ≤ mixed ν (N-t) t := by
    have ht' := mem_range.mp ht
    have H := calibrated_lower_power hcal (N-t-1) t
    rwa [show N-t-1+1=N-t by omega, Nat.sub_add_cancel (by omega : t≤N)] at H
  have hAll (t : ℕ) (ht : t∈range (N-1)) :
      selectedNullWeight ν N t ≤ 0.236*mixed ν (N-t) t+0.000079 := by
    have H := nullWeight_tail_point (h0 t) hprior (hL t ht)
    exact H.trans (by linarith only [selected_large_moment hN])
  have hCap (t : ℕ) (ht : t∈range (N-1)) : mixed ν (N-t) t ≤ lawMoment P (t+1) := by
    have ht' := mem_range.mp ht
    exact (Shape.mixed_anti ν t (by omega : 1≤N-t)).trans_eq (Shape.mean hcal _)
  have hU (t : ℕ) (ht : t∈range (N-1)) :
      selectedNullWeight ν N t ≤ if t<2 then 0.0635 else 0.0455 := by
    have h := hAll t ht
    have h₄ := Frame.four_box in_box
    split_ifs with hT
    · interval_cases t
      · have hb := selected_null_posterior_moments hcal hfix hM (k:=10) (by omega)
        norm_num at hb
        have hcap : mixed ν N 0 ≤ 0.2516 :=
          (Shape.mixed_anti ν 0 (by omega : 10≤N)).trans (by linarith only [hb])
        simp only [Nat.sub_zero] at h
        linarith only [h, hcap]
      · have hu := (SATModel.Field.Mesh.anchors in_box 1).2
        change 10^10*lawMoment P 2 ≤ (2672628638:ℝ) at hu
        linarith only [h, hCap 1 ht, hu]
    · have hcap := moment_antitone P (show 3≤t+1 by omega)
      change lawMoment P (t+1) ≤ Shape.prior P 3 at hcap
      linarith only [h, hCap t ht, hcap, h₄.third]
  refine ⟨fun t ht => ?_, nullHarmonic_tail_row hN (nullCountWeight N) (selectedNullWeight ν N)
    (fun t=>lawMoment P (t+1)) h₂ h₃ (fun t _=>(nullCountWeight_bounds (by omega) t).1)
    (fun t _=>(nullCountWeight_bounds (by omega) t).2) (nullCountWeight_total (by omega))
    (fun t _ _=>(SATModel.moment_mem P _).1) (selected_prior_sum N)
    (fun t ht=>(nullWeight_pos (h0 t) hprior (hL t ht)).le) hU
    (fun t ht _ => (hAll t ht).trans (by linarith only [hCap t ht]))⟩
  have h := hU t ht
  split_ifs at h <;> linarith only [h,h₃]

theorem selected_null_harmonic_tail {ν : ChannelLaw} (hcal : Calibrated P ν)
    (hfix : ν = transform rate ν) (hM : mixed ν 2 0 ≤ 0.315) {N : ℕ} (hN : 1200 < N)
    {L₂ L₃ : ℝ} (h₂ : 0.014 ≤ L₂) (h₃ : 0.069 ≤ L₃) :
    (∑ t∈range (N-1), nullCountWeight N t*(selectedNullWeight ν N t-L₂)/(L₃-selectedNullWeight ν N t)) < 0 :=
  (selected_null_harmonic_tail_full hcal hfix hM hN h₂ h₃).2

/-- The first null count needs only the sharper second-moment cap. -/
theorem selected_null_count_two {ν : ChannelLaw} (hcal : Calibrated P ν)
    (hM : mixed ν 2 0 ≤ 0.315) : selectedNullWeight ν 2 0 < 0.2712007 := by
  have hu := (SATModel.Field.Mesh.anchors in_box 1).2
  change 10^10*lawMoment P 2 ≤ (2672628638:ℝ) at hu
  have hU : lawMoment P 2 ≤ 0.2672628638 := by linarith only [hu]
  unfold selectedNullWeight
  simp only [Nat.sub_zero]
  refine (nullWeight_endpoints (paired_moment hcal second_pos 2 0) (SATModel.moment_mem P 2).1
    (calibrated_lower_power hcal 1 0) hU hM (by norm_num)
    (by norm_num)).trans_lt ?_
  norm_num [nullPenaltyWeight, max_lt_iff]

end Response.SATSign
