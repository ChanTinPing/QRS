module

public import MetastateSitesPair
@[expose] public section

namespace FVGibbs.Metastate.Sites
open MeasureTheory ProbabilityTheory Filter FVExterior BoundaryGap Real SpinReweight
open InfiniteExterior (Ω)
open scoped Topology ENNReal
noncomputable section

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {β σ : ℝ} {j : Selection}
    {u : ℕ → ℕ} {ρ : JointLaw}

/-!
# Nonzero site means in asymmetric states

Simultaneously for all sites, conditional almost every state is
asymmetric exactly when its mean at the site is nonzero. Under symmetric
disorder, for each site the positive and negative probabilities each
equal half of the conditional *asymmetric* mass, with no claim that it equals one.
-/

private theorem propagate {p : State}
    (hp : ∀ a b w, code p w = 0 → code p (a :: b :: w) = 0)
    {i : ℤ} (hi : code p [i] = 0) (w : List ℤ) : (-1:ℝ)^w.length = 1 ∨ code p w = 0 := by
  induction w using List.twoStepInduction with
  | nil => simp
  | singleton x =>
    have hc (s : Config) : FVGibbs.word s [x,i,i] = FVGibbs.word s [x] := by
      change spin s x * (spin s i * (spin s i * FVGibbs.word s [])) =
        spin s x * FVGibbs.word s []
      unfold spin
      split_ifs <;> ring
    right
    simpa only [code,hc] using hp x i [i] hi
  | cons_cons a b w ih _ =>
    rcases ih with h|h
    · left
      simp only [List.length_cons,pow_succ,h]
      norm_num
    · exact Or.inr (hp a b w h)

theorem all_sites (hi : Integrable id ν) (hm : (∫ x, x ∂ν) = 0)
    (hv : 0 < ∫ x, x^2 ∂ν) (hs : 1/2 < σ) (hb : 0 < β) (hj : Middle j)
    (hu : StrictMono u) (ht : Tendsto (fun n => joint ν β σ j (u n)) atTop (𝓝 ρ)) :
    ∀ᵐ ω ∂μ ν, ∀ᵐ p ∂conditional ρ ω, ∀ i : ℤ, code p [i] ≠ 0 ↔ reverse p ≠ p := by
  have hp : ∀ᵐ z ∂(ρ : Measure (Ω × State)), ∀ a b w,
      code z.2 w = 0 → code z.2 (a :: b :: w) = 0 :=
    ae_all_iff.mpr fun a => ae_all_iff.mpr fun b => ae_all_iff.mpr fun w =>
      pair_transfer hi hm hv hs hb hj hu ht a b w
  have hd : (ρ : Measure (Ω × State)) = μ ν ⊗ₘ conditional ρ := by
    rw [← first_marginal ht]
    exact (Measure.disintegrate _ _).symm
  rw [hd] at hp
  filter_upwards [Measure.ae_ae_of_ae_compProd hp] with ω hω
  filter_upwards [hω] with p h
  intro i
  apply not_congr
  constructor
  · intro hz
    apply code_injective
    funext w
    rw [code_reverse]
    rcases propagate (p := p) h hz w with he|he
    · rw [he,one_mul]
    · rw [he,mul_zero]
  · intro hr
    have he := code_reverse p [i]
    rw [hr] at he
    simp only [List.length_cons,List.length_nil,zero_add,pow_one,neg_one_mul] at he
    linarith only [he]

private theorem halves {m : Measure State} {a : ℝ≥0∞} (i : ℤ)
    (he : m {p | code p [i] ≠ 0} = a) (hr : m.map reverse = m) :
    m {p | 0 < code p [i]} = a/2 ∧ m {p | code p [i] < 0} = a/2 := by
  let A := {p | 0 < code p [i]}
  let B := {p | code p [i] < 0}
  have hm : Measurable (fun p => code p [i]) :=
    ((continuous_apply [i]).comp continuous_code).measurable
  have hb : MeasurableSet B := measurableSet_lt hm measurable_const
  have hd : Disjoint A B := Set.disjoint_left.mpr fun p h h' =>
    lt_asymm (show 0 < code p [i] from h) (show code p [i] < 0 from h')
  have hs : {p | code p [i] ≠ 0} = A ∪ B := by
    ext p
    simp only [A,B,Set.mem_union,Set.mem_ofPred]
    exact (ne_iff_lt_or_gt.trans or_comm)
  have ht : reverse ⁻¹' B = A := by
    ext p
    simp [A,B,code_reverse]
  have hh : m A = m B := by
    calc
      m A = (m.map reverse) B := by rw [Measure.map_apply continuous_reverse.measurable hb,ht]
      _ = m B := by rw [hr]
  rw [hs,measure_union hd hb,hh,← two_mul] at he
  change m A = a/2 ∧ m B = a/2
  rw [hh,and_self]
  exact (ENNReal.eq_div_iff (by norm_num) (by norm_num)).mpr he

/-- The same mass and the same null set of disorder work at every site.
Both probabilities in the symmetric case are unconditional under κ. -/
theorem statistics (hi : Integrable id ν) (hm : (∫ x, x ∂ν) = 0)
    (hv : 0 < ∫ x, x^2 ∂ν) (hs : 1/2 < σ) (hb : 0 < β)
    (w : Witness ν σ β j) (hu : StrictMono u)
    (ht : Tendsto (fun n => joint ν β σ j (u n)) atTop (𝓝 ρ)) :
    ∃ a : ℝ≥0∞, 1/2 ≤ a ∧ ∀ᵐ ω ∂μ ν,
      conditional ρ ω Asym = a ∧
      (∀ᵐ p ∂conditional ρ ω, Gibbs β σ ω p ∧
        ∀ i : ℤ, code p [i] ≠ 0 ↔ reverse p ≠ p) ∧
      ∀ i : ℤ, conditional ρ ω {p | code p [i] ≠ 0} = a ∧
        (FVChaos.Symmetric ν →
          conditional ρ ω {p | 0 < code p [i]} = a/2 ∧
          conditional ρ ω {p | code p [i] < 0} = a/2) := by
  obtain ⟨a,ha,he⟩ := (properties hi hm hv hs hb w hu ht).sample
  refine ⟨a,ha,?_⟩
  filter_upwards [he,all_sites hi hm hv hs hb w.middle hu ht] with ω hω hp
  obtain ⟨hm,_,hg,hr⟩ := hω
  refine ⟨hm,?_,?_⟩
  · filter_upwards [hg,hp] with p h₁ h₂
    exact ⟨h₁.2,h₂⟩
  intro i
  have he : conditional ρ ω {p | code p [i] ≠ 0} = a := by
    refine Eq.trans (measure_congr ?_) hm
    filter_upwards [hp] with p h
    exact h i
  exact ⟨he,fun hy => halves i he (hr hy)⟩

/-- A low-temperature entry point with a deterministic exhaustion and
deterministic joint subsequence. No witness or convergence assumption is
needed as an input. -/
theorem threshold (hi : Integrable id ν) (hm : (∫ x, x ∂ν) = 0)
    (hv : 0 < ∫ x, x^2 ∂ν) (hs : 1/2 < σ) (hu : σ < 1) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ β ≥ B, ∃ (j : Selection) (u : ℕ → ℕ) (ρ : JointLaw),
      Witness ν σ β j ∧ StrictMono u ∧
      Tendsto (fun n => joint ν β σ j (u n)) atTop (𝓝 ρ) ∧
      Result ν β σ j u ρ ∧
      ∃ a : ℝ≥0∞, 1/2 ≤ a ∧ ∀ᵐ ω ∂μ ν,
        conditional ρ ω Asym = a ∧
        (∀ᵐ p ∂conditional ρ ω, Gibbs β σ ω p ∧
          ∀ i : ℤ, code p [i] ≠ 0 ↔ reverse p ≠ p) ∧
        ∀ i : ℤ, conditional ρ ω {p | code p [i] ≠ 0} = a ∧
          (FVChaos.Symmetric ν →
            conditional ρ ω {p | 0 < code p [i]} = a/2 ∧
            conditional ρ ω {p | code p [i] < 0} = a/2) := by
  obtain ⟨B,hB,h⟩ := Metastate.threshold hi hm hv hs hu
  refine ⟨B,hB,?_⟩
  intro β hβ
  obtain ⟨j,w,_,u,ρ,hu,ht,hr⟩ := h β hβ
  exact ⟨j,u,ρ,w,hu,ht,hr,statistics hi hm hv hs (zero_lt_one.trans_le (hB.trans hβ)) w hu ht⟩

end
end FVGibbs.Metastate.Sites
