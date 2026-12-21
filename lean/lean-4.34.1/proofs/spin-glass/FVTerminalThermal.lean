module

public import FVTerminalScalar
public import FVTerminalSpec
@[expose] public section

/-!
# Binary odds for every edge of the finite power-law model
-/

namespace FVTerminal
noncomputable section
open MeasureTheory Real SpinChain FiniteField

variable {L : ℕ} {p : Spin L → ℝ} {β σ : ℝ} {per : Bool}

abbrev Draw (L : ℕ) := Edge L → ℝ

abbrev iid (ν : Measure ℝ) (I : Type) [Fintype I] : Measure (I → ℝ) :=
  Measure.pi (fun _ => ν)

def gibbs (per : Bool) (β σ : ℝ) (p : Spin L → ℝ) (g : Draw L) : Spin L → ℝ :=
  Covariance.law p (energy per σ g) β

def corr (per : Bool) (β σ : ℝ) (p : Spin L → ℝ) (e : Edge L) (g : Draw L) : ℝ :=
  Covariance.mean (gibbs per β σ p g) (fun x => bond x e)

theorem gibbs_nonneg (hp : ∀ x, 0 ≤ p x) (g : Draw L) (x : Spin L) :
    0 ≤ gibbs per β σ p g x := by
  unfold gibbs Covariance.law Covariance.norm Covariance.ray
  exact div_nonneg (mul_nonneg (hp _) (exp_pos _).le)
    (Finset.sum_nonneg fun _ _ => mul_nonneg (hp _) (exp_pos _).le)

theorem gibbs_total (hp : ∀ x, 0 ≤ p x) (hn : ∑ x, p x ≠ 0) (g : Draw L) :
    ∑ x, gibbs per β σ p g x = 1 :=
  Covariance.law_total hp hn _ _

theorem measurable_gibbs (per : Bool) (β σ : ℝ) (p : Spin L → ℝ) (x : Spin L) :
    Measurable (fun g => gibbs per β σ p g x) := by
  unfold gibbs Covariance.law Covariance.norm Covariance.ray energy
  fun_prop

theorem measurable_corr (per : Bool) (β σ : ℝ) (p : Spin L → ℝ) (e : Edge L) :
    Measurable (corr per β σ p e) := by
  unfold corr Covariance.mean
  exact Finset.measurable_fun_sum _ fun x _ => (measurable_gibbs per β σ p x).mul_const _

theorem bond_abs (x : Spin L) (e : Edge L) : |bond x e| = 1 := by
  rw [bond, abs_mul, abs_sign, abs_sign, one_mul]

theorem corr_le (hp : ∀ x, 0 ≤ p x) (hn : ∑ x, p x ≠ 0) (e : Edge L) (g : Draw L) :
    |corr per β σ p e g| ≤ 1 := by
  unfold corr Covariance.mean
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul, bond_abs, abs_of_nonneg (gibbs_nonneg hp _ _), mul_one,
    gibbs_total hp hn, le_refl]

private theorem delta_energy (per : Bool) (β σ : ℝ) (g : Draw L) (e : Edge L)
    (he : e.1 < e.2) (x y : ℝ) (s : Spin L) :
    β * energy per σ (Function.update g e y) s =
      β * energy per σ (Function.update g e x) s +
        amplitude per β σ e * (y-x) * bond s e := by
  let T := Finset.univ.filter (fun j : Edge L => j.1 < j.2)
  have h : e ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩
  have H (u : ℝ) : energy per σ (Function.update g e u) s =
      (∑ a ∈ T.erase e, (dist per a : ℝ)^(-σ) * g a * bond s a) +
        (dist per e : ℝ)^(-σ) * u * bond s e := by
    unfold energy
    rw [← Finset.sum_erase_add _ _ h, Function.update_self]
    congr 1
    · refine Finset.sum_congr rfl fun a ha => ?_
      rw [Function.update_of_ne (Finset.mem_erase.mp ha).1, bond]
      ring
    · unfold bond; ring
  rw [H x, H y, amplitude, ite_eq_left he]
  ring

theorem edge_odds (hp : ∀ x, 0 ≤ p x) (hn : ∑ x, p x ≠ 0) (per : Bool) (β σ : ℝ)
    (g : Draw L) (e : Edge L) (he : e.1 < e.2) :
    Odds (fun u => corr per β σ p e (Function.update g e u)) (amplitude per β σ e) := by
  intro x y
  let E := fun u => energy per σ (Function.update g e u)
  let m := fun u => corr per β σ p e (Function.update g e u)
  let Z := fun u => Covariance.norm p (E u) β
  let r := amplitude per β σ e * (y-x)
  have hz (u : ℝ) : 0 < Z u := Covariance.norm_pos hp hn _ _
  have H (u a : ℝ) : (1 + a * m u) * Z u =
      ∑ s, Covariance.ray p (E u) β s * (1 + a * bond s e) := by
    have hm : m u = Covariance.mean (Covariance.ray p (E u) β) (fun s => bond s e) / Z u :=
      Covariance.mean_law p _ _ _
    rw [hm, add_mul, mul_assoc a, div_mul_cancel₀ _ (hz u).ne', one_mul]
    unfold Z Covariance.norm Covariance.mean
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have G (a : ℝ) (ha : a = 1 ∨ a = -1) :
      (1 + a * m y) * Z y = exp (a * r) * ((1 + a * m x) * Z x) := by
    rw [H, H, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hh : β * E y s = β * E x s + r * bond s e := delta_energy per β σ g e he x y s
    rw [Covariance.ray, Covariance.ray, hh, exp_add]
    have hb : bond s e = 1 ∨ bond s e = -1 := (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp (bond_abs _ _)
    rcases ha with rfl | rfl <;> rcases hb with hb | hb <;> rw [hb] <;> simp <;> ring
  have hp' := G 1 (Or.inl rfl)
  have hn' := G (-1) (Or.inr rfl)
  simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at hp' hn'
  change (1+m y)*(1-m x) = exp (2 * amplitude per β σ e * (y-x)) * ((1-m y)*(1+m x))
  rw [show 2 * amplitude per β σ e * (y-x) = r+r by unfold r; ring, exp_add]
  apply mul_right_cancel₀ (show Z y * Z x ≠ 0 from mul_ne_zero (hz y).ne' (hz x).ne')
  have hex : exp r * exp (-r) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  calc
    _ = (1+m y)*Z y*((1-m x)*Z x) := by ring
    _ = exp r * ((1+m x)*Z x) * ((1-m x)*Z x) := by rw [hp']
    _ = exp r * exp r * (exp (-r) * ((1-m x)*Z x)) * ((1+m x)*Z x) := by
      linear_combination -exp r * ((1+m x)*Z x) * ((1-m x)*Z x) * hex
    _ = _ := by rw [← hn']; ring

end
end FVTerminal
