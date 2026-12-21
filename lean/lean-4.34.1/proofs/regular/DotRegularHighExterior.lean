module

public import DotRegularHigh
public import Response.Regular.Quantitative
public import Response.Regular.Endpoint
public import Mathlib.Algebra.Order.Floor.Semiring
@[expose] public section

/-! The high-degree exterior does not use a cross-degree regular coupling:
one negative scaled test, followed by checked occupancy persistence. -/

open Filter Real
open scoped Topology
noncomputable section
namespace Response.Regular.DotOuter

def upperAnchor (k : ℕ) := ⌈(2*(k:ℝ)-1)*log k-11/20⌉₊

theorem upperAnchor_le {k d : ℕ} (h : deficit k d ≤ 11/20) : upperAnchor k ≤ d := by
  unfold upperAnchor
  apply Nat.ceil_le.mpr
  unfold deficit at h
  linarith

theorem upperAnchor_window :
    ∀ᶠ k : ℕ in atTop, 3 ≤ upperAnchor k ∧ deficit k (upperAnchor k) ≤ 11/20 ∧
      |((upperAnchor k:ℕ):ℝ)-2*k*log k| ≤ 7*log k := by
  have L : Tendsto (fun k : ℕ => log (k:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [L.eventually
      (eventually_ge_atTop (1:ℝ)), eventually_ge_atTop (3:ℕ)] with k hl hk
  have hkR : (3:ℝ)≤k := by exact_mod_cast hk
  let A := (2*(k:ℝ)-1)*log k-11/20
  have lo : A ≤ (upperAnchor k:ℝ) := Nat.le_ceil A
  have hmul : 5*log k ≤ (2*(k:ℝ)-1)*log k :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have Apos : 0 ≤ A := by unfold A; linarith
  have hi : (upperAnchor k:ℝ) < A+1 := Nat.ceil_lt_add_one Apos
  have dmin : (3:ℝ) ≤ upperAnchor k := by unfold A at lo; linarith
  refine ⟨by exact_mod_cast dmin,?_,?_⟩
  · unfold deficit
    unfold A at lo
    linarith
  · apply abs_le.mpr
    unfold A at lo hi
    constructor <;> nlinarith only [lo,hi,hl]

theorem upperAnchor_scaled :
    Tendsto (fun k : ℕ => ((upperAnchor k:ℕ):ℝ)/(k:ℝ)-2*log k) atTop (𝓝 0) := by
  have H := (log_ratio (r:=fun k : ℕ => k) tendsto_id).const_mul 7
  rw [mul_zero] at H
  have Hn := H.neg
  rw [neg_zero] at Hn
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' Hn H
  · filter_upwards [upperAnchor_window,eventually_ge_atTop (2:ℕ)] with k hw hk
    have hkr : (2:ℝ) ≤ k := by exact_mod_cast hk
    have hp : (0:ℝ) < k := by linarith
    have E := (abs_le.mp hw.2.2).1
    have ex : (-(7*log k))/k ≤ ((upperAnchor k:ℝ)-2*k*log k)/k :=
      div_le_div_of_nonneg_right E hp.le
    have eq : ((upperAnchor k:ℝ)-2*k*log k)/k = (upperAnchor k:ℝ)/k-2*log k := by
      field_simp
    rw [eq,neg_div] at ex
    simpa only [mul_div_assoc] using ex
  · filter_upwards [upperAnchor_window,eventually_ge_atTop (2:ℕ)] with k hw hk
    have hkr : (2:ℝ) ≤ k := by exact_mod_cast hk
    have hp : (0:ℝ) < k := by linarith
    have E := (abs_le.mp hw.2.2).2
    have ex : ((upperAnchor k:ℝ)-2*k*log k)/k ≤ (7*log k)/k :=
      div_le_div_of_nonneg_right E hp.le
    have eq : ((upperAnchor k:ℝ)-2*k*log k)/k = (upperAnchor k:ℝ)/k-2*log k := by
      field_simp
    rw [eq] at ex
    simpa only [mul_div_assoc] using ex

theorem upper_anchor_term_bound :
    ∀ᶠ k : ℕ in atTop, 5*term₂ (endpoint k (1/2)) k (upperAnchor k) ≤
       term₁ (endpoint k (1/2)) k (upperAnchor k) := by
  obtain ⟨A,B,_⟩ := scaled_terms (r:=fun k : ℕ => k) (j:=upperAnchor) tendsto_id upperAnchor_scaled (1/2)
  filter_upwards [A.eventually (lt_mem_nhds (by norm_num : (1/2:ℝ)<1)),
    B.eventually (gt_mem_nhds (by norm_num : (1/2:ℝ)<1)),eventually_ge_atTop (10:ℕ)] with k ha hb hk
  have hkR : (10:ℝ) ≤ k := by exact_mod_cast hk
  have hkr : (0:ℝ) < k := by linarith
  have L := mul_le_mul_of_nonneg_left ha.le hkr.le
  apply le_of_mul_le_mul_left _ (pow_pos hkr 2)
  nlinarith only [L,hkR,hb]

theorem regular_high_exterior :
    ∀ᶠ k : ℕ in atTop, ∀ d : ℕ, deficit k d ≤ 11/20 →
      Tendsto (cdf d k) (admissible d) (𝓝 0) := by
  have E := (log_ratio (r:=fun k : ℕ => k) tendsto_id).const_mul 850
  rw [mul_zero] at E
  filter_upwards [upperAnchor_window,upper_anchor_term_bound,uniform_rate 7 (by norm_num),
    E.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/10)),eventually_ge_atTop (3:ℕ)] with k hw ht U err hk
  change 850*(log k/(k:ℝ)) < 1/10 at err
  let p := endpoint k (1/2)
  have hr : (3:ℝ) ≤ k := by exact_mod_cast hk
  have kr : (0:ℝ) < k := by linarith
  have k1 : (0:ℝ) < (k:ℝ)-1 := by linarith
  have hp : 0 < p := by
    unfold p endpoint
    apply div_pos _ kr
    rw [sub_pos]
    exact (div_lt_iff₀ k1).mpr (by linarith)
  have cap : (k:ℝ)*p < 1 := by
    unfold p endpoint
    rw [mul_comm,div_mul_cancel₀ _ kr.ne']
    linarith [div_pos (by norm_num : (0:ℝ)<1/2) k1]
  have band : p ∈ Set.Icc (endpoint k (3/5)) (endpoint k (2/5)) := by
    unfold p endpoint
    constructor
    · apply div_le_div_of_nonneg_right _ kr.le
      exact sub_le_sub_left (div_le_div_of_nonneg_right (by norm_num) k1.le) _
    · apply div_le_div_of_nonneg_right _ kr.le
      exact sub_le_sub_left (div_le_div_of_nonneg_right (by norm_num) k1.le) _
  have sign : warningRate k (upperAnchor k) p < 0 := by
    have H := (abs_le.mp (U _ p hw.2.2 band)).2
    have hn : (k:ℝ)*warningRate k (upperAnchor k) p < 0 := by
      norm_num at H
      linarith [hw.2.1]
    by_contra! pos
    exact (not_lt_of_ge (mul_nonneg kr.le pos)) hn
  intro d h
  have hd := hw.1
  exact regular_negative_all_above hk (by omega) hp cap ht sign d (upperAnchor_le h)

#print axioms regular_high_exterior
end Response.Regular.DotOuter

