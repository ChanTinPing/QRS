module

public import BookPrivateCavitySameMReservoirFarAngles
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.Reservoir
open scoped BigOperators Topology Interval
open Filter Set
variable {E K : Type*} [DecidableEq E]

theorem logActivity_conj (L : Finset E) (A : Finset K) (C : K→Finset E) (a : ℝ) (w : ℂ) :
    logActivityPartition L A C (a:ℂ) ((starRingEnd ℂ) w)=
       (starRingEnd ℂ) (logActivityPartition L A C (a:ℂ) w) := by
  unfold logActivityPartition partition
  rw [map_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  by_cases hC : Compatible A C I <;>
    simp only [hC,if_true,if_false,map_zero,map_prod,map_mul,Complex.conj_ofReal,Complex.exp_conj]

theorem reservoir_centered_characteristic_conj (L : Finset E) (A : Finset K) (C : K→Finset E)
    (a μ s : ℝ) :
    centeredCharacteristic (logActivityPartition L A C (a:ℂ)) μ (-s)=
      (starRingEnd ℂ) (centeredCharacteristic (logActivityPartition L A C (a:ℂ)) μ s) := by
  unfold centeredCharacteristic
  have hI : (starRingEnd ℂ) (Complex.I*(s:ℂ))=Complex.I*((-s:ℝ):ℂ) := by simp
  have hE : (starRingEnd ℂ) (-(μ:ℂ)*Complex.I*(s:ℂ))=-(μ:ℂ)*Complex.I*((-s:ℝ):ℂ) := by simp
  simp only [map_mul,map_div₀,←Complex.exp_conj,hE,←logActivity_conj,hI,map_zero]

theorem characteristic_norm_to_abs {F : ℝ→ℂ} (hSym : ∀ x,F (-x)=(starRingEnd ℂ) (F x))
    (x : ℝ) : ‖F x‖=‖F |x|‖ := by
  by_cases hx : 0≤x
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos (le_of_not_ge hx),hSym,Complex.norm_conj]

theorem characteristic_error_to_abs {F : ℝ→ℂ} (hSym : ∀ x,F (-x)=(starRingEnd ℂ) (F x))
    (x : ℝ) (g : ℝ) : ‖F x-(g:ℂ)‖=‖F |x|-(g:ℂ)‖ := by
  by_cases hx : 0≤x
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos (le_of_not_ge hx),hSym]
    have h := Complex.norm_conj (F x-(g:ℂ))
    simpa only [map_sub,Complex.conj_ofReal] using h.symm

theorem gaussian_rescaled_point_limits
    (F : ℕ→ℝ→ℂ) (b : ℕ→ℝ) (C δ : ℝ) (hδ : 0<δ)
    (hb : ∀ n,0<b n) (hInf : Tendsto b atTop atTop)
    (hSym : ∀ n x,F n (-x)=(starRingEnd ℂ) (F n x))
    (hFactor : ∀ n s, 0≤s → s≤δ → ∃ r : ℂ, ‖r‖≤(C*(b n)^2)*s^3 ∧
      F n s=(gaussianChar ((b n)^2) s:ℂ)*Complex.exp r)
    (x : ℝ) : Tendsto (fun n => F n (x/b n)) atTop (𝓝 (gaussMain x)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hsmallR : Tendsto (fun n => (2*C*|x|^3*Real.exp (-x^2/2))/b n) atTop (𝓝 0) :=
    hInf.const_div_atTop _
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsmallR
  · exact Eventually.of_forall fun n => norm_nonneg _
  · filter_upwards [hInf.eventually_ge_atTop (|x|/δ),hInf.eventually_ge_atTop (C*|x|^3)] with n h₁ h₂
    let s := |x|/b n
    have hs : 0≤s := div_nonneg (abs_nonneg _) (hb n).le
    have hs' : s≤δ := by
      have h := (div_le_iff₀ hδ).mp h₁
      exact (div_le_iff₀ (hb n)).mpr (by simpa [mul_comm] using h)
    obtain ⟨r,hr,hFr⟩ := hFactor n s hs hs'
    have hE : (C*(b n)^2)*s^3 = C*|x|^3/b n := by
      unfold s
      field_simp [(hb n).ne']
      ring
    have hSafe : (C*(b n)^2)*s^3≤1 := by
      rw [hE]
      exact (div_le_iff₀ (hb n)).mpr (by simpa using h₂)
    have hG : gaussianChar ((b n)^2) s=Real.exp (-x^2/2) := by
      unfold gaussianChar s
      congr 1
      rw [div_pow,sq_abs]
      field_simp [(hb n).ne']
      ring
    change ‖F n (x/b n)-(Real.exp (-x^2/2):ℂ)‖≤_
    rw [characteristic_error_to_abs (hSym n),abs_div,abs_of_nonneg (hb n).le]
    change ‖F n s-(Real.exp (-x^2/2):ℂ)‖≤_
    rw [hFr,←hG]
    have h := gaussianFactor_distance ((b n)^2) s (C*(b n)^2) r hr hSafe
    apply h.trans
    apply le_of_eq
    calc
      _ = 2*((C*(b n)^2)*s^3)*gaussianChar ((b n)^2) s := by ring
      _ = _ := by rw [hE]; ring

end JSP960.BookPrivateCavity.SameM.Reservoir
