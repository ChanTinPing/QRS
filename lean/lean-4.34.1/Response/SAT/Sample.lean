module

public import Response.SATModel.Convolution
public import Response.SAT.Cross
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
@[expose] public section
open Filter Finset Real MeasureTheory
open scoped Topology
noncomputable section
namespace Response.SAT.Reflection

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {K : X → X → ℝ} {P : X → Prop}

/-- Truncating only the diagonal tests avoids imposing diagonal integrability. -/
theorem sample_nonneg (hp : ∀ᵐ u ∂μ, P u)
    (hK : ∀ u v, K u v = K v u)
    (hm : Measurable (fun p : X × X => K p.1 p.2))
    (hi : Integrable (fun p : X × X => K p.1 p.2) (μ.prod μ))
    (ht : ∀ (n : ℕ) (x : Fin n → X), (∀ i, P (x i)) →
      ∀ a : Fin n → ℝ, (∀ i, 0 ≤ a i) → 0 ≤ ∑ i, ∑ j, a i*a j*K (x i) (x j)) :
    0 ≤ ∫ p : X × X, K p.1 p.2 ∂(μ.prod μ) := by
  let w := fun (n : ℕ) x => if K x x ≤ n then (1:ℝ) else 0
  have hw (n : ℕ) : Measurable (w n) := by
    have hh : Measurable (fun x => K x x) := hm.comp (measurable_id.prodMk measurable_id)
    exact Measurable.ite (measurableSet_le hh measurable_const) measurable_const measurable_const
  let L := fun n x y => w n x * w n y * K x y
  have hl (n : ℕ) : Measurable (fun p : X × X => L n p.1 p.2) :=
    (((hw n).comp measurable_fst).mul ((hw n).comp measurable_snd)).mul hm
  have hb (n : ℕ) (x y : X) : ‖L n x y‖ ≤ ‖K x y‖ := by
    unfold L w
    split_ifs <;> simp
  have bound (n : ℕ) : ∀ᵐ p : X × X ∂μ.prod μ, ‖L n p.1 p.2‖ ≤ ‖K p.1 p.2‖ :=
    Eventually.of_forall (fun _ => hb n _ _)
  have he (n : ℕ) : 0 ≤ ∫ p : X × X, L n p.1 p.2 ∂μ.prod μ := by
    have h := hi.mono (hl n).aestronglyMeasurable (bound n)
    rw [integral_prod _ h]
    refine SATModel.Field.empirical_nonneg (hp.and hi.prod_right_ae) ?_ h ?_
      (integrable_const (n:ℝ)) ?_ ?_
    · intro u v
      unfold L
      rw [hK u v,mul_comm (w n u)]
    · intro u hu
      exact hu.2.mono ((hl n).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (Eventually.of_forall (hb n u))
    · intro u _
      unfold L w
      split <;> simp_all only [one_mul,zero_mul,Nat.cast_nonneg]
    · intro m x hx
      refine ht m x (fun i => (hx i).1) (fun i => w n (x i)) ?_
      intro i
      unfold w
      split <;> simp
  refine ge_of_tendsto (tendsto_integral_of_dominated_convergence
    (F := fun n (p : X × X) => L n p.1 p.2) _ (fun n => (hl n).aestronglyMeasurable)
    hi.norm bound ?_) (Eventually.of_forall he)
  apply Eventually.of_forall
  intro p
  apply tendsto_const_nhds.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (K p.1 p.1)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (K p.2 p.2))] with n hn hn'
  simp [L,w,hn,hn']

theorem sample (hp : ∀ᵐ u ∂μ, P u)
    (hK : ∀ u v, K u v = K v u)
    (hm : Measurable (fun p : X × X => K p.1 p.2))
    (hi : Integrable (fun p : X × X => K p.1 p.2) (μ.prod μ))
    (ht : ∀ (n : ℕ) (x : Fin n → X), (∀ i, P (x i)) → Disk.Positive (fun i j => K (x i) (x j))) :
    0 ≤ ∫ p : X × X, K p.1 p.2 ∂(μ.prod μ) :=
  sample_nonneg hp hK hm hi fun n x hx a _ => ht n x hx a
end Response.SAT.Reflection
#print axioms Response.SAT.Reflection.sample
