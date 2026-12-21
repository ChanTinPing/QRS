module

public import SATMidGeo
public import SATSelectedReveal
@[expose] public section

/-! The weighted posterior variance prevents a loss in the first prior column. -/

noncomputable section
namespace Response.SAT.Shape.Mid
open MeasureTheory Set Observation
open SATModel.Boundary (rate rate_pos in_box regular stationary)
local notation "P" => SATModel.Boundary.prior

theorem mid_crossing {D : ℕ → ℝ} (hd : Monotone D) (hs : Secants D) (h₀ : D 0 ≤ 0.2665)
    (h : ∃ n, 0.6225 ≤ D n) :
    ∃ p ∈ Ico (0.7335:ℝ) 1, ∀ n : ℕ, gain (1-p^(n+1)) ≤ gain (D n) := by
  classical
  let m := Nat.find h
  have hm : 0.6225 ≤ D m := Nat.find_spec h
  have he : 0.7335^(m+1) ≤ 1-D m := by
    have hh := hs 0.7335 (by norm_num) (Nat.zero_le m)
    have hpos : 0 ≤ ((1-D 0)/0.7335^((0:ℕ)+1)-1)/((↑(0:ℕ):ℝ)+1) := by
      norm_num
      linarith
    have hle := hpos.trans hh
    have ht := (le_div_iff₀ (by positivity : 0 < (0.7335:ℝ)^(m+1))).mp
      (sub_nonneg.mp ((by simpa using (le_div_iff₀ (by positivity : 0 < (m:ℝ)+1)).mp hle)))
    simpa using ht
  obtain ⟨p,hp,hpe⟩ := intermediate_value_Icc (show (0.7335:ℝ) ≤ 1 by norm_num)
    (show ContinuousOn (fun p : ℝ => p^(m+1)) _ by fun_prop)
    (show 1-D m ∈ Icc ((0.7335:ℝ)^(m+1)) (1^(m+1)) from ⟨he,by rw [one_pow]; linarith⟩)
  change p^(m+1) = 1-D m at hpe
  have hp₀ : 0 < p := by linarith [hp.1]
  have hp₁ : p < 1 := hp.2.lt_of_ne (by intro ht; rw [ht,one_pow] at hpe; linarith)
  refine ⟨p,⟨hp.1,hp₁⟩,fun n => ?_⟩
  have hz : ((1-D m)/p^(m+1)-1)/((m:ℝ)+1) = 0 := by
    rw [← hpe,div_self (by positivity),sub_self,zero_div]
  rcases lt_or_ge n m with hn|hn
  · have hh := hs p hp₀ hn.le
    simp only [hz] at hh
    have ht := (div_le_iff₀ (by positivity : 0 < p^(n+1))).mp
      (sub_nonpos.mp ((by simpa using (div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)).mp hh)))
    have hu : D n < 0.6225 := lt_of_not_ge (Nat.find_min h hn)
    exact up (show 1-p^(n+1) ≤ 0.6225 by linarith) hu.le (by linarith)
  have hh := hs p hp₀ hn
  simp only [hz] at hh
  have ht := (le_div_iff₀ (by positivity : 0 < p^(n+1))).mp
    (sub_nonneg.mp ((by simpa using (le_div_iff₀ (by positivity : 0 < (n:ℝ)+1)).mp hh)))
  have hu := hm.trans (hd hn)
  exact down hu (show 0.6225 ≤ 1-p^(n+1) by linarith) (by linarith)

theorem mid_shape {D : ℕ → ℝ} (hd : Monotone D) (hs : Secants D) (h₀ : D 0 ≤ 0.2665)
    (hn : ∀ i, 0 ≤ D i) {s : ℝ}
    (ht : HasSum (fun i => coeff i * gain (D i)) s) : 0 ≤ s := by
  by_cases h : ∃ n, 0.6225 ≤ D n
  · obtain ⟨p,hp,he⟩ := mid_crossing hd hs h₀ h
    exact (total_ge_zero hp).trans (hasSum_le (fun n =>
      mul_le_mul_of_nonneg_left (he n) (by unfold coeff; positivity))
      (series ⟨by linarith [hp.1],hp.2.le⟩) ht)
  refine hasSum_le (f := fun _ : ℕ => (0:ℝ)) ?_ hasSum_zero ht
  intro i
  have hh : D i < 0.6225 := lt_of_not_ge (fun h' => h ⟨i,h'⟩)
  exact mul_nonneg (by unfold coeff; positivity)
    (mul_nonneg (pow_nonneg (hn i) _) (sub_nonneg.mpr (by linarith)))

theorem first_column {ρ : ER.Law} {ν : ChannelLaw} (hcal : Calibrated ρ ν) :
    prior ρ 3 + 0.15*(mixed ν 2 0 - prior ρ 2) -
        0.0064*(1-2*prior ρ 1+prior ρ 2) ≤ mixed ν 2 1 := by
  let f (x : ER.UnitInterval) := x.val^3-0.15*x.val^2-0.0064*(1-2*x.val+x.val^2)
  let g (x : ER.UnitInterval) :=
    min (x.val-0.15) 0 * (1-2*x.val)+2*x.val*(x.val-0.15)
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have hm : ∀ z : Input,
      f z.1-z.1.val*g z.1 + z.2.val*g z.1 ≤ mono 2 1 z - 0.15 * mono 2 0 z := by
    intro z
    let x := z.1.val
    let p := z.2.val
    have hu : x ≤ 1 := z.1.property.2
    have hq : 0 ≤ p*(1-p) := mul_nonneg z.2.property.1 (sub_nonneg.mpr z.2.property.2)
    unfold f g mono
    change x^3-0.15*x^2-0.0064*(1-2*x+x^2)-x*(min (x-0.15) 0 * (1-2*x)+2*x*(x-0.15))+
        p*(min (x-0.15) 0 * (1-2*x)+2*x*(x-0.15)) ≤ p^2*x^1-0.15*(p^2*x^0)
    rcases le_total x 0.15 with h|h
    · rw [min_eq_left (sub_nonpos.mpr h)]
      have he : 0 ≤ x^2-0.1564*x+0.0064 := by linarith only [sq_nonneg (x-0.0782)]
      linarith only [mul_nonneg (sub_nonneg.mpr hu) he, mul_nonneg (sub_nonneg.mpr h) hq]
    rw [min_eq_right (sub_nonneg.mpr h)]
    linarith only [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (p-x)),sq_nonneg (1-x)]
  have im := integral_mono
    (μ := ν.toMeasure)
    (f := fun z : Input => f z.1-z.1.val*g z.1 + z.2.val*g z.1)
    (g := fun z : Input => mono 2 1 z - 0.15 * mono 2 0 z)
    (compact_int (by fun_prop)) ((integrable ν _ _).sub ((integrable ν _ _).const_mul _)) hm
  rw [integral_add (compact_int (by fun_prop)) (compact_int (by fun_prop)),
    (hcal g hg).2, (hcal (fun x => f x - x.val * g x) (by fun_prop)).1,
    integral_sub (compact_int hf) (compact_int (by fun_prop)),sub_add_cancel,
    integral_sub (integrable ν _ _) ((integrable ν _ _).const_mul _), integral_const_mul] at im
  have h (x : ℕ) := (show Continuous (fun z : ER.UnitInterval => z.val^x) by fun_prop)
  have hi (x : ℕ) : Integrable (fun z : ER.UnitInterval => z.val^x) ρ.toMeasure :=
    compact_int (h x)
  unfold f at im
  rw [integral_sub (compact_int (by fun_prop)) (compact_int (by fun_prop)),
    integral_sub (hi _) ((hi _).const_mul _), integral_const_mul, integral_const_mul,
    integral_add (compact_int (by fun_prop)) (hi _),
    integral_sub (integrable_const _) (compact_int (by fun_prop)),integral_const_mul] at im
  simp only [integral_const,probReal_univ,one_smul] at im
  unfold prior mixed
  simp only [pow_one]
  linarith only [im]

end Response.SAT.Shape.Mid
