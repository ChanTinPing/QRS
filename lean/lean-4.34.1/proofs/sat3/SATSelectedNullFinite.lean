module

public import SATNullFiniteRows
public import SATNullFiniteCheckedSmall
@[expose] public section

/-! Interpret the checked finite harmonic rows on the actual selected channel. -/

noncomputable section
namespace Response.SATSign
open Finset
open Response.SAT
open SATModel.Boundary (rate second_pos)
local notation "P" => SATModel.Boundary.prior

theorem selected_null_weight_pos {ν : ChannelLaw} (hcal : Calibrated P ν) {N t : ℕ}
    (ht : t∈range (N-1)) : 0 < selectedNullWeight ν N t := by
  have ht' := mem_range.mp ht
  apply nullWeight_pos (paired_moment hcal second_pos _ _) (SATModel.moment_mem P _).1
  have h := calibrated_lower_power hcal (N-t-1) t
  rwa [show N-t-1+1=N-t by omega, Nat.sub_add_cancel (by omega : t≤N)] at h

theorem selected_null_finite_weight_of_mixedCap {ν : ChannelLaw} (hcal : Calibrated P ν)
    {N t k : ℕ} (hN₀ : 3≤N) (hN₁ : N≤1200) (ht : t∈range (N-1))
    (hCap : mixed ν (N-t) t≤(nullMixedCapUnits N k:ℝ)/nullVarianceScale) :
    selectedNullWeight ν N t ≤ (nullFiniteWeight N k:ℝ)/nullVarianceScale := by
  let a := nullPriorCapUnits N
  let b := max a (nullMixedCapUnits N k)
  let A := (a:ℝ)/nullVarianceScale
  let B := (b:ℝ)/nullVarianceScale
  have hS : 0<(nullVarianceScale:ℝ) := by norm_num [nullVarianceScale]
  have ht' := mem_range.mp ht
  have hNpos : 0<lawMoment P N := by
    have h := paired_moment hcal second_pos 1 (N-1)
    rw [Shape.mean hcal, Nat.sub_add_cancel (by omega : 1≤N)] at h
    exact h
  have hA : lawMoment P N≤A := nullPriorCapUnits_sound hN₁
  have hA₀ : 0<A := hNpos.trans_le hA
  have ha : 0<a := by
    have h : (0:ℝ)<(a:ℝ) := (div_pos_iff_of_pos_right hS).mp hA₀
    exact_mod_cast h
  have hab : a≤b := le_max_left _ _
  have hab' : (a:ℝ)≤(b:ℝ) := by exact_mod_cast hab
  have hB : mixed ν (N-t) t≤B := hCap.trans
    (div_le_div_of_nonneg_right (by exact_mod_cast le_max_right a (nullMixedCapUnits N k)) hS.le)
  have hn : lawMoment P N ≤ mixed ν (N-t) t := by
    have h := calibrated_lower_power hcal (N-t-1) t
    rwa [show N-t-1+1=N-t by omega, Nat.sub_add_cancel (by omega : t≤N)] at h
  refine (nullWeight_endpoints (paired_moment hcal second_pos _ _) (SATModel.moment_mem P _).1 hn
     hA hB hA₀ (div_le_div_of_nonneg_right hab' hS.le)).trans ?_
  have hscale : (nullVarianceScale:ℝ)=10^10 := by norm_num [nullVarianceScale]
  dsimp only [A, B]
  rw [hscale]
  apply max_le
  · refine (nullWeightUnits_sound ha le_rfl).trans (div_le_div_of_nonneg_right ?_ (by norm_num))
    exact_mod_cast le_max_left (nullWeightUnits a a) (nullWeightUnits b a)
  · refine (nullWeightUnits_sound (ha.trans_le hab) hab).trans (div_le_div_of_nonneg_right ?_ (by norm_num))
    exact_mod_cast le_max_right (nullWeightUnits a a) (nullWeightUnits b a)

theorem selected_null_finite_weight {ν : ChannelLaw} (hcal : Calibrated P ν)
    (hfix : ν = transform rate ν) (hM : mixed ν 2 0≤0.315) {N t : ℕ}
    (hN₀ : 3≤N) (hN₁ : N≤1200) (ht : t∈range (N-1)) :
    selectedNullWeight ν N t ≤ (nullFiniteWeight N t:ℝ)/nullVarianceScale :=
  selected_null_finite_weight_of_mixedCap hcal hN₀ hN₁ ht
    (nullMixedCapUnits_sound hcal hfix hM hN₀ hN₁ ht)

/-- The actual selected posterior pays the harmonic bill at every count
in the checked interval, with the rounded spectral floors. -/
theorem selected_null_finite_harmonic {ν : ChannelLaw} (hcal : Calibrated P ν)
    (hfix : ν = transform rate ν) (hM : mixed ν 2 0≤0.315) {N : ℕ}
    (hN₀ : 3≤N) (hN₁ : N≤1200) (hRow : nullFiniteRowOK N = true) :
    let L₂ := (nullL2Units N:ℝ)/nullVarianceScale
    let L₃ := (nullL3Units N:ℝ)/nullVarianceScale
    (∀ t∈range (N-1), selectedNullWeight ν N t<L₃) ∧
      (∑ t∈range (N-1), nullCountWeight N t*(selectedNullWeight ν N t-L₂)/(L₃-selectedNullWeight ν N t)) < 0 := by
  let S := range (N-1)
  let L₂ := (nullL2Units N:ℝ)/nullVarianceScale
  let L₃ := (nullL3Units N:ℝ)/nullVarianceScale
  let W := selectedNullWeight ν N
  let V (t : ℕ) := (nullFiniteWeight N t:ℝ)/nullVarianceScale
  let η := nullCountWeight N
  have hS : 0<(nullVarianceScale:ℝ) := by norm_num [nullVarianceScale]
  obtain ⟨hl, hm⟩ := nullFiniteRow_sound hRow
  have hV (t : ℕ) (ht : t∈S) : V t < L₃ := div_lt_div_of_pos_right (by exact_mod_cast hl t ht) hS
  have hW (t : ℕ) (ht : t∈S) : W t≤V t := selected_null_finite_weight hcal hfix hM hN₀ hN₁ ht
  refine ⟨fun t ht=>(hW t ht).trans_lt (hV t ht), ?_⟩
  by_cases hL : L₂≤L₃
  · have hRC (t : ℕ) (ht : t∈S) : (W t-L₂)/(L₃-W t) ≤ (V t-L₂)/(L₃-V t) := by
      apply (div_le_div_iff₀ (sub_pos.mpr ((hW t ht).trans_lt (hV t ht))) (sub_pos.mpr (hV t ht))).mpr
      nlinarith only [mul_nonneg (sub_nonneg.mpr (hW t ht)) (sub_nonneg.mpr hL)]
    have hRat (t : ℕ) (ht : t∈S) : (V t-L₂)/(L₃-V t) ≤ (nullRatioUnits N t:ℝ)/nullVarianceScale := by
      have h := div_le_ceil ((nullFiniteWeight N t-nullL2Units N)*nullVarianceScale)
        (sub_pos.mpr (hl t ht))
      change _ ≤ (nullRatioUnits N t:ℝ) at h
      apply (le_div_iff₀ hS).mpr
      unfold V L₂ L₃
      push_cast at h
      convert h using 1
      field_simp [hS.ne', sub_ne_zero.mpr (show (nullL3Units N:ℝ) ≠ (nullFiniteWeight N t:ℝ) by
        exact ne_of_gt (show (nullFiniteWeight N t:ℝ)<(nullL3Units N:ℝ) by exact_mod_cast hl t ht))]
    have hTerm (t : ℕ) (ht : t∈S) : η t*(W t-L₂)/(L₃-W t) ≤
        η t*((nullRatioUnits N t:ℝ)/nullVarianceScale) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left ((hRC t ht).trans (hRat t ht)) (nullCountWeight_bounds (by omega) t).1
    have hN : (3:ℝ)≤N := by exact_mod_cast hN₀
    let D : ℝ := (N:ℝ)*((N:ℝ)-1)*((N:ℝ)+1)/3
    have hD : 0<D := by
      unfold D
      exact div_pos (mul_pos (mul_pos (by linarith only [hN]) (by linarith only [hN]))
        (by linarith only [hN])) (by norm_num)
    have hFold : (∑ t∈S, η t*((nullRatioUnits N t:ℝ)/nullVarianceScale)) =
        (nullFiniteBill N:ℝ)/(D*nullVarianceScale) := by
      unfold nullFiniteBill
      push_cast
      simp only [div_eq_mul_inv, sum_mul]
      apply sum_congr rfl
      intro t _
      change ((N-t:ℕ):ℝ)*((N-t-1:ℕ):ℝ)/D*((nullRatioUnits N t:ℝ)*(nullVarianceScale:ℝ)⁻¹) = _
      field_simp [hD.ne', hS.ne']
    have hneg : (nullFiniteBill N:ℝ)<0 := by exact_mod_cast hm
    exact (sum_le_sum hTerm).trans_lt (by rw [hFold]; exact div_neg_of_neg_of_pos hneg (mul_pos hD hS))
  · have hLt (t : ℕ) (ht : t∈S) : W t<L₂ := ((hW t ht).trans_lt (hV t ht)).trans (lt_of_not_ge hL)
    have hAll (t : ℕ) (ht : t∈S) : η t*(W t-L₂)/(L₃-W t) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (nullCountWeight_bounds (by omega) t).1
        (sub_nonpos.mpr (hLt t ht).le)) (sub_nonneg.mpr ((hW t ht).trans_lt (hV t ht)).le)
    have h0 : 0∈S := mem_range.mpr (by omega)
    have hN : (3:ℝ)≤N := by exact_mod_cast hN₀
    have hη : 0<η 0 := by
      change 0<((N-0:ℕ):ℝ)*((N-0-1:ℕ):ℝ)/((N:ℝ)*((N:ℝ)-1)*((N:ℝ)+1)/3)
      have hNa : (0:ℝ)<N := by linarith only [hN]
      have hNb : 0<((N-1:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
      have hNr : 0<(N:ℝ)-1 := by linarith only [hN]
      simpa only [Nat.sub_zero] using div_pos (mul_pos hNa hNb)
        (div_pos (mul_pos (mul_pos hNa hNr) (by linarith only [hN])) (by norm_num))
    have hsum := sum_lt_sum hAll ⟨0,h0,div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg hη (sub_neg.mpr (hLt 0 h0)))
      (sub_pos.mpr ((hW 0 h0).trans_lt (hV 0 h0)))⟩
    simpa only [sum_const_zero] using hsum

/-- The first block is checked entirely in the kernel for the actual selected channel. -/
theorem selected_null_harmonic_small {ν : ChannelLaw} (hcal : Calibrated P ν)
    (hfix : ν = transform rate ν) (hM : mixed ν 2 0≤0.315) {N : ℕ}
    (hN₀ : 3≤N) (hN₁ : N≤64) :
    let L₂ := (nullL2Units N:ℝ)/nullVarianceScale
    let L₃ := (nullL3Units N:ℝ)/nullVarianceScale
    (∀ t∈range (N-1), selectedNullWeight ν N t<L₃) ∧
      (∑ t∈range (N-1), nullCountWeight N t*(selectedNullWeight ν N t-L₂)/(L₃-selectedNullWeight ν N t)) < 0 :=
  selected_null_finite_harmonic hcal hfix hM hN₀ (by omega) (nullRowsSmall_checked hN₀ hN₁)

end Response.SATSign
