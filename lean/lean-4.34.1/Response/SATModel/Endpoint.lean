module

public import Response.SATModel.CubicBox
@[expose] public section

noncomputable section
namespace Response.SATModel.Field.Mesh
open MeasureTheory Real Finset Pack
open ER (Law UnitInterval)
open SAT (Input independent fullValue W update)
open scoped RealInnerProductSpace Topology

theorem scaled_root {d : ℝ} (hd : d ∈ Rates) :
    rootPrice (adjusted d) = √(fraction d)^3 * rootPrice trial := by
  apply (root_sum (adjusted_alive d)).unique
  have hu := (root_sum trial_alive).mul_left (√(fraction d)^3)
  apply hu.congr_fun
  intro i
  simp only [rad,ramp_spectrum hd,coord_smul,Real.sqrt_mul (fraction_std hd).1.le,mul_pow]
  ring

def gradient (d : ℝ) := 4*central/3 * √(fraction d)

theorem price_break {d : ℝ} (hd : d ∈ Rates) :
    flatScore d (adjusted d) = ledger central trial - gradient d*rootPrice trial := by
  rw [flatScore,scaled_root hd,ledger,ledger,fullField,fullField,arm_adjust hd]
  congr 1
  rw [pow_succ,sq_sqrt (fraction_std hd).1.le]
  have hu : d * fraction d = central := mul_div_cancel₀ _ (pad_pos (rates_band hd)).ne'
  unfold gradient
  linear_combination 4/3*√(fraction d)*rootPrice trial*hu

theorem gradient_sq {d : ℝ} (hd : d ∈ Rates) :
    gradient d ^ 2 = (4*central/3)^2 * (central/d) := by
  rw [gradient,mul_pow,Real.sq_sqrt (fraction_std hd).1.le,fraction]

abbrev LedgerBox : Prop :=
  ledger central trial ∈ Set.Icc (0.7897000156386521:ℝ) 0.7897000156386522

theorem grid (he : Accurate) (hl : LedgerBox) : GridCertificate adjusted := by
  have h₁ : lo ∈ Rates := ⟨le_rfl,ordered.le⟩
  have h₂ : hi ∈ Rates := ⟨ordered.le,le_rfl⟩
  refine ⟨fun _ hd => seed he hd,fun _ hd => screened he interior hd,
    ⟨ramp_price h₁,?_⟩,⟨ramp_price h₂,?_⟩⟩
  · have hg : 8.53356858801865 ≤ gradient lo := by
      apply le_of_sq_le_sq
      · rw [gradient_sq h₁]
        norm_num [central,hi,lo,lower,upper]
      · have hd := (fraction_std h₁).1
        have he₀ := pad_pos (rates_band central_rates)
        unfold gradient; positivity
    rw [price_break h₁]
    have hp := mul_le_mul hg cubic_box.1
      (by norm_num [cubicLower,cubicInteger]) ((by norm_num : (0:ℝ) ≤ 8.53356858801865).trans hg)
    unfold cubicLower cubicInteger at hp
    linarith only [hp,hl.2]
  · have hg : gradient hi ≤ 8.53356858795795001 := by
      apply le_of_sq_le_sq _ (by norm_num)
      rw [gradient_sq h₂]
      norm_num [central,hi,lo,lower,upper]
    have hn : 0 ≤ rootPrice trial :=
      le_trans (by norm_num [cubicLower,cubicInteger]) cubic_box.1
    rw [price_break h₂]
    have hp := mul_le_mul hg cubic_box.2 hn (by norm_num)
    unfold cubicLower cubicInteger at hp
    linarith only [hp,hl.1]

#print axioms grid
end Response.SATModel.Field.Mesh
