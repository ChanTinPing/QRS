module

public import Response.SAT.GArc
@[expose] public section
open MeasureTheory
noncomputable section
namespace Response.SAT.Frame
open ER (Law)
open Observation

theorem shape_mem (i : ℕ × ℕ) {z : Node} (h : z.2 ∈ Set.Ioc (0:ℝ) 1) :
    shape i z ∈ Green.unit := by
  have hh {a b : ℝ} (ha : a ∈ Green.unit) (hb : b ∈ Green.unit) :
      a*b ∈ Green.unit :=
    ⟨mul_nonneg ha.1 hb.1,(mul_le_of_le_one_left hb.1 ha.2).trans hb.2⟩
  have hp {x : ℝ} (hx : x ∈ Green.unit) (n : ℕ) : x^n ∈ Green.unit :=
    ⟨pow_nonneg hx.1 _,pow_le_one₀ hx.1 hx.2⟩
  exact hh (hh (mass_mem h) (hp (Green.flip_unit (Set.Ioc_subset_Icc_self h)) _))
    (hp z.1.1.property _)

theorem shape_int (i : ℕ × ℕ) (ν : ChannelLaw) : Integrable (shape i) (cloud ν) := by
  apply Integrable.of_bound (show Continuous (shape i) by
    unfold shape mass Green.kernel; fun_prop).aestronglyMeasurable 1
  have h : ∀ᵐ z ∂cloud ν, z.2 ∈ Set.Ioc (0:ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [h] with z hz
  rw [Real.norm_of_nonneg (shape_mem i hz).1]
  exact (shape_mem i hz).2

theorem shape_mean (i : ℕ × ℕ) (ν : ChannelLaw) :
    (∫ z, shape i z ∂cloud ν) =
      (mixed ν 1 i.2 - mixed ν (i.1+2) i.2) / size i.1 := by
  have hi (n : ℕ) := (show Continuous (mono n i.2) by
    unfold mono; fun_prop).integrable_of_hasCompactSupport
      (μ := ν.toMeasure) (HasCompactSupport.of_compactSpace _)
  rw [cloud,integral_prod _ (shape_int i ν),mixed,mixed,← integral_sub (hi _) (hi _),
    ← integral_div]
  apply integral_congr_ae
  filter_upwards with p
  simp only [shape,mass,line,integral_mul_const,arc i.1 (Green.flip_unit p.2.property),
    Green.loss,sub_sub_cancel,mono,pow_one]
  ring

variable {ρ : Law} {ν : ChannelLaw}
def packet (ρ : Law) (i : ℕ × ℕ) (z : Node × Node) :=
  rowWt ρ i * (shape i z.1 * shape i z.2)

theorem packet_int (i : ℕ × ℕ) (ρ : Law) (ν : ChannelLaw) :
    Integrable (packet ρ i) ((cloud ν).prod (cloud ν)) :=
  ((shape_int i ν).mul_prod (shape_int i ν)).const_mul _

theorem packet_mean (hn : Calibrated ρ ν) (i : ℕ × ℕ) :
    (∫ z, packet ρ i z ∂(cloud ν).prod (cloud ν)) = drift (End.full ρ) ν i := by
  unfold packet
  rw [integral_const_mul,integral_prod_mul,shape_mean]
  unfold rowWt Green.coeffs drift
  rw [End.full_reveals ρ,Shape.mean hn,Shape.mean (End.full_cal ρ)]
  have hs : 0 < size i.1 := by unfold size; positivity
  change size i.1 * _ * _ = _ / size i.1
  field_simp
  ring

end Response.SAT.Frame