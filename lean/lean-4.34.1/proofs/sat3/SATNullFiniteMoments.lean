module

public import SATSelectedNullTail
public import SATSelectedVariance
@[expose] public section

/-! Outward integer moments for the finite null-end harmonic rows. -/

noncomputable section
namespace Response.SATSign
open Finset
open Response.SAT
open SATModel.Boundary (in_box rate)
open SATModel.Field.Mesh (anchors chord order right)
local notation "P" => SATModel.Boundary.prior

def nullPriorCapUnits (j : ℕ) : ℤ :=
  if j=0 then nullVarianceScale else
    let k := Frame.nextCap (j-1)
    ceilDiv (Frame.capNum (j-1)) ((order k-order (k-1):ℕ):ℤ)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem nullPrior_positions : ∀ i : Fin 1200,
    order (Frame.nextCap i.val-1) ≤ i.val+1 ∧ i.val+1 ≤ order (Frame.nextCap i.val) ∧
    order (Frame.nextCap i.val-1) < order (Frame.nextCap i.val) := by
  decide +kernel

theorem nullPriorCapUnits_sound {j : ℕ} (hj : j≤1200) :
    lawMoment P j ≤ (nullPriorCapUnits j:ℝ)/nullVarianceScale := by
  by_cases h : j=0
  · subst j
    simp [nullPriorCapUnits, nullVarianceScale, lawMoment]
  let i := j-1
  have hi : i < 1200 := by unfold i; omega
  have he : i+1=j := by unfold i; omega
  let k := Frame.nextCap i
  let B := order k-order (k-1)
  obtain ⟨hl,hu,hB⟩ := nullPrior_positions ⟨i,hi⟩
  change order (k-1) ≤ i+1 at hl
  change i+1 ≤ order k at hu
  have hB₀ : 0<B := Nat.sub_pos_of_lt hB
  have hB₁ : 0<(B:ℝ) := Nat.cast_pos.mpr hB₀
  have hS : 0<(nullVarianceScale:ℝ) := by norm_num [nullVarianceScale]
  have h₀ := mul_le_mul_of_nonneg_left (chord P hl hu) hS.le
  have h₁ := mul_le_mul_of_nonneg_left (anchors in_box (k-1)).2 (Nat.cast_nonneg (order k-(i+1)))
  have h₂ := mul_le_mul_of_nonneg_left (anchors in_box k).2 (Nat.cast_nonneg (i+1-order (k-1)))
  have hC : (nullVarianceScale:ℝ)*lawMoment P j*(B:ℝ) ≤ (Frame.capNum i:ℝ) := by
    change _ ≤ (((order k-(i+1))*right (k-1)+(i+1-order (k-1))*right k:ℕ):ℝ)
    simp only [Nat.cast_add, Nat.cast_mul]
    change (nullVarianceScale:ℝ)*((B:ℝ)*lawMoment P (i+1)) ≤ (nullVarianceScale:ℝ)*
      (((order k-(i+1):ℕ):ℝ)*lawMoment P (order (k-1))+
        ((i+1-order (k-1):ℕ):ℝ)*lawMoment P (order k)) at h₀
    change ((order k-(i+1):ℕ):ℝ)*(10^10*lawMoment P (order (k-1))) ≤ _ at h₁
    change ((i+1-order (k-1):ℕ):ℝ)*(10^10*lawMoment P (order k)) ≤ _ at h₂
    rw [he] at h₀ h₁ h₂ ⊢
    have hScale : (nullVarianceScale:ℝ)=10^10 := by norm_num [nullVarianceScale]
    rw [hScale] at h₀ ⊢
    linarith only [h₀, h₁, h₂]
  apply (le_div_iff₀ hS).mpr
  have hQ : lawMoment P j*(nullVarianceScale:ℝ) ≤ (Frame.capNum i:ℝ)/B :=
    (le_div_iff₀ hB₁).mpr (by linarith only [hC])
  have hCe := div_le_ceil (Frame.capNum i:ℤ) (show (0:ℤ)<(B:ℤ) by exact_mod_cast hB₀)
  simp only [Int.cast_natCast] at hCe
  unfold nullPriorCapUnits
  rw [ite_eq_right h]
  exact hQ.trans hCe

def nullGapSumUnits (a b : ℤ) : ℕ → ℤ
  | 0 => 0
  | j+1 => a+nullGapSumUnits a b j*a/b

theorem nullGapSumUnits_sound {a b : ℤ} (ha : 0≤a) (hb : 0<b) (n : ℕ) :
    (nullGapSumUnits a b n:ℝ)/nullVarianceScale ≤
      ∑ j∈range n, ((a:ℝ)/nullVarianceScale)^(j+1)/((b:ℝ)/nullVarianceScale)^j := by
  have hS : 0<(nullVarianceScale:ℝ) := by norm_num [nullVarianceScale]
  have hBr : 0<(b:ℝ) := by exact_mod_cast hb
  have hAr : 0≤(a:ℝ) := by exact_mod_cast ha
  induction n with
  | zero => simp [nullGapSumUnits]
  | succ n ih =>
    rw [sum_range_succ']
    simp only [pow_zero, div_one, nullGapSumUnits, Int.cast_add]
    have hQ := floor_le_div (nullGapSumUnits a b n*a) hb
    push_cast at hQ
    have hR := mul_le_mul_of_nonneg_right ih (div_nonneg hAr hBr.le)
    have he (j : ℕ) : ((a:ℝ)/nullVarianceScale)^(j+1+1)/((b:ℝ)/nullVarianceScale)^(j+1) =
        ((a:ℝ)/nullVarianceScale)^(j+1)/((b:ℝ)/nullVarianceScale)^j*((a:ℝ)/b) := by
      rw [pow_succ ((a:ℝ)/nullVarianceScale) (j+1), pow_succ ((b:ℝ)/nullVarianceScale) j]
      field_simp [hS.ne', hBr.ne']
    simp_rw [he]
    rw [← sum_mul, add_div]
    have hQ' := div_le_div_of_nonneg_right hQ hS.le
    have hz : ((nullGapSumUnits a b n:ℝ)*(a:ℝ)/(b:ℝ))/(nullVarianceScale:ℝ) =
        (nullGapSumUnits a b n:ℝ)/nullVarianceScale*((a:ℝ)/b) := by ring
    rw [hz] at hQ'
    linarith only [hQ', hR]

def nullRevealTailUnits (s : ℕ) : ℤ :=
  let k := min s 32
  2515000000+ceilDiv (4972000000*3576^k) (10000^k)

private theorem nullRevealTailUnits_sound (s : ℕ) :
    0.2515+0.4972*(0.3576:ℝ)^s ≤ (nullRevealTailUnits s:ℝ)/nullVarianceScale := by
  have hS : 0<(nullVarianceScale:ℝ) := by norm_num [nullVarianceScale]
  let k := min s 32
  have h := div_le_ceil (4972000000*3576^k) (show (0:ℤ)<10000^k by positivity)
  push_cast at h
  have hclip := pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤0.3576)
    (by norm_num : (0.3576:ℝ)≤1) (show k≤s from min_le_left _ _)
  refine (add_le_add_right (mul_le_mul_of_nonneg_left hclip (by norm_num : (0:ℝ)≤0.4972)) 0.2515).trans ?_
  apply (le_div_iff₀ hS).mpr
  unfold nullRevealTailUnits
  change _ ≤ ((2515000000+ceilDiv (4972000000*3576^k) (10000^k):ℤ):ℝ)
  push_cast
  rw [show (0.3576:ℝ)=3576/10000 by norm_num, div_pow]
  rw [mul_div_assoc] at h
  norm_num [nullVarianceScale] at h ⊢
  linarith only [h]

def nullMixedCapUnits (N t : ℕ) : ℤ :=
  if t=0 then nullRevealTailUnits N else
    if h : t<11 then
      let u : Fin 11 := ⟨t,h⟩
      nullPriorCapUnits (t+1)-nullGapSumUnits (nullVarianceGapUnits u) (nullVarianceMassUnits u) (min (N-t-1) 16)
    else nullPriorCapUnits (t+1)

private theorem nullGap_nonneg (t : Fin 11) : 0≤nullVarianceGapUnits t := by
  fin_cases t <;> decide +kernel

private theorem nullMass_pos (t : Fin 11) : 0<nullVarianceMassUnits t := by
  fin_cases t <;> decide +kernel

theorem nullMixedCapUnits_sound {ν : ChannelLaw} (hcal : Calibrated P ν)
    (hfix : ν = transform rate ν) (hM : mixed ν 2 0≤0.315) {N t : ℕ}
    (hN₀ : 3≤N) (hN₁ : N≤1200) (ht : t∈range (N-1)) :
    mixed ν (N-t) t ≤ (nullMixedCapUnits N t:ℝ)/nullVarianceScale := by
  have ht' := mem_range.mp ht
  unfold nullMixedCapUnits
  by_cases hz : t=0
  · subst t
    rw [ite_eq_left rfl, Nat.sub_zero]
    exact (selected_null_posterior_moments hcal hfix hM hN₀).trans (nullRevealTailUnits_sound N)
  rw [ite_eq_right hz]
  split
  · rename_i h
    have hE := selected_null_mixed_moments hcal hM (⟨t,h⟩ : Fin 11) (N-t-1)
    have hG := nullGap_nonneg ⟨t,h⟩
    have hB := nullMass_pos ⟨t,h⟩
    have hD := nullGapSumUnits_sound hG hB (min (N-t-1) 16)
    have hR : (∑ j∈range (min (N-t-1) 16), ((nullVarianceGapUnits ⟨t,h⟩:ℝ)/nullVarianceScale)^(j+1)/
        ((nullVarianceMassUnits ⟨t,h⟩:ℝ)/nullVarianceScale)^j) ≤
        ∑ j∈range (N-t-1), ((nullVarianceGapUnits ⟨t,h⟩:ℝ)/nullVarianceScale)^(j+1)/
        ((nullVarianceMassUnits ⟨t,h⟩:ℝ)/nullVarianceScale)^j := by
      apply sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (min_le_left _ _))
      intro j _ _
      have hS : 0≤(nullVarianceScale:ℝ) := by norm_num [nullVarianceScale]
      exact div_nonneg (pow_nonneg (div_nonneg (by exact_mod_cast hG) hS) _)
        (pow_nonneg (div_nonneg (by exact_mod_cast hB.le) hS) _)
    have hP := nullPriorCapUnits_sound (j:=t+1) (by omega)
    change mixed ν (N-t-1+1) t ≤ _ at hE
    rw [show N-t-1+1=N-t by omega] at hE
    exact hE.trans (by push_cast; rw [sub_div]; exact sub_le_sub hP (hD.trans hR))
  · exact ((Shape.mixed_anti ν t (by omega : 1≤N-t)).trans_eq (Shape.mean hcal _)).trans
      (nullPriorCapUnits_sound (by omega))

end Response.SATSign
