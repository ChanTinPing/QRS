module

public import Response.SATModel.Blend
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
@[expose] public section

/-!
# Two-arm derivatives on polynomials

At a marked site we add the laws of the two orientations. Hence the
single-mark intensity is d, not 2d. The affine segment is one of
warning laws, not of generating priors before the two inputs are paired.
-/

noncomputable section
namespace Response.SATModel.Field
open MeasureTheory Real Finset Filter
open ER (Law UnitInterval)
open SAT (Input independent)
open SATSign (invValue invValue_meas invValue_nonneg)
open scoped Topology

def marked (P : Law) (μ : Measure Input) :=
  (P.toMeasure.prod μ).map (Function.uncurry left) +
  (P.toMeasure.prod μ).map (Function.uncurry right)

instance (P : Law) (μ : Measure Input) [IsFiniteMeasure μ] : IsFiniteMeasure (marked P μ) := by
  unfold marked
  infer_instance

theorem left_meas : Measurable (Function.uncurry left) := by
  unfold Function.uncurry left SAT.mult
  fun_prop

theorem right_meas : Measurable (Function.uncurry right) := by
  unfold Function.uncurry right SAT.mult
  fun_prop

variable {μ : Measure Input} {P Q M : Law} {t d : ℝ}

theorem mark_formula (P : Law) {f : Input → ℝ} (hf : Measurable f)
    (hi : Integrable f (marked P μ)) :
    (∫ u, f u ∂marked P μ) =
      (∫ u, f (left u.1 u.2) ∂P.toMeasure.prod μ) +
      (∫ u, f (right u.1 u.2) ∂P.toMeasure.prod μ) := by
  rw [marked, integrable_add_measure] at hi
  rw [marked, integral_add_measure hi.1 hi.2,
    integral_map left_meas.aemeasurable hf.aestronglyMeasurable,
    integral_map right_meas.aemeasurable hf.aestronglyMeasurable]
  rfl

def armMono (j k : ℕ) (u : Input) := u.1.val^j * u.2.val^k

theorem mono_marked (P : Law) (μ : Measure Input) [IsFiniteMeasure μ] (j k : ℕ) :
    (∫ u, armMono j k u ∂marked P μ) =
    (moment P j + moment P k) * ∫ u, armMono j k u ∂μ := by
  have hc : Continuous (armMono j k) := by unfold armMono; fun_prop
  rw [mark_formula P hc.measurable (SAT.compact_int hc)]
  have a (p : UnitInterval × Input) :
      armMono j k (left p.1 p.2) = p.1.val^j * armMono j k p.2 := by
    simp [armMono,left,SAT.mult,mul_pow,mul_assoc]
  have b (p : UnitInterval × Input) :
      armMono j k (right p.1 p.2) = p.1.val^k * armMono j k p.2 := by
    simp only [armMono,right,SAT.mult,mul_pow]
    ring
  simp_rw [a,b]
  rw [integral_prod_mul (fun s : UnitInterval => s.val^j) (armMono j k),
    integral_prod_mul (fun s : UnitInterval => s.val^k) (armMono j k),add_mul]
  rfl

def path (d : ℝ) (P Q : Law) (t : ℝ) := fullField d (blend P Q t)

instance (d t : ℝ) (P Q : Law) : IsProbabilityMeasure (path d P Q t) := by
  unfold path fullField independent
  infer_instance

def price (d : ℝ) (P Q : Law) (f : Input → ℝ) (t : ℝ) :=
  ∫ u,f u ∂path d P Q t

def variation (d : ℝ) (P Q : Law) (f : Input → ℝ) (t : ℝ) :=
  d * ((∫ u,f u ∂marked Q (path d P Q t)) - ∫ u,f u ∂marked P (path d P Q t))

def Segment (d : ℝ) (P Q : Law) (f : Input → ℝ) : Prop :=
  ContinuousOn (price d P Q f) (Set.Icc 0 1) ∧
    ∀ t ∈ Set.Ioo (0:ℝ) 1, HasDerivAt (price d P Q f) (variation d P Q f t) t

theorem price_mono (hd : 0 ≤ d) (P Q : Law) (j k : ℕ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    price d P Q (armMono j k) t = exp (d * ((1-t)*(moment P j + moment P k) +
       t*(moment Q j + moment Q k) - 2)) := by
  unfold price path fullField independent armMono
  rw [integral_prod_mul (fun s : UnitInterval => s.val^j) (fun s : UnitInterval => s.val^k)]
  change moment (arm d (blend P Q t)) j * moment (arm d (blend P Q t)) k = _
  rw [arm_moment hd,arm_moment hd,moment_blend ht,moment_blend ht,← exp_add]
  congr 1
  ring

theorem Segment.mono (hd : 0 ≤ d) (P Q : Law) (j k : ℕ) : Segment d P Q (armMono j k) := by
  let a := moment P j + moment P k
  let b := moment Q j + moment Q k
  let g := fun r : ℝ => exp (d * ((1-r)*a + r*b - 2))
  have he : Set.EqOn (price d P Q (armMono j k)) g (Set.Icc 0 1) :=
    fun _ ht => price_mono hd P Q j k ht
  refine ⟨ContinuousOn.congr (f := g) (by unfold g; fun_prop) he,?_⟩
  intro t ht
  have hdv := (((((hasDerivAt_id' t).const_sub (1:ℝ)).mul_const a).add
    ((hasDerivAt_id' t).mul_const b)).sub_const 2).const_mul d
  have h : HasDerivAt g (g t * (d * (-1 * a + 1 * b))) t := hdv.exp
  have heq : price d P Q (armMono j k) =ᶠ[𝓝 t] g :=
    Filter.eventuallyEq_of_mem (Icc_mem_nhds ht.1 ht.2) he
  have huv := h.congr_of_eventuallyEq heq
  apply huv.congr_deriv
  rw [variation,mono_marked,mono_marked,← he (Set.Ioo_subset_Icc_self ht)]
  unfold price a b
  ring

inductive Term : (Input → ℝ) → Prop
  | mono (j k : ℕ) : Term (armMono j k)
  | add {f g : Input → ℝ} (hf : Term f) (hg : Term g) : Term (fun u => f u + g u)
  | scale (z : ℝ) {f : Input → ℝ} (hf : Term f) : Term (fun u => z * f u)

namespace Term
variable {f g : Input → ℝ}

theorem continuous (hf : Term f) : Continuous f := by
  induction hf with
  | mono j k => unfold armMono; fun_prop
  | add _ _ hf hg => exact hf.add hg
  | scale _ _ hf => exact continuous_const.mul hf

theorem one : Term (fun _ => 1) := by
  convert mono 0 0 using 1
  funext u; simp [armMono]

theorem const (r : ℝ) : Term (fun _ => r) := by simpa using scale r one

theorem first : Term (fun u => u.1.val) := by
  convert mono 1 0 using 1
  funext u; simp [armMono]
theorem second : Term (fun u => u.2.val) := by
  convert mono 0 1 using 1
  funext u; simp [armMono]

theorem sub (hf : Term f) (hg : Term g) : Term (fun u => f u - g u) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add (hg.scale (-1))

theorem mul (hf : Term f) (hg : Term g) : Term (fun u => f u * g u) := by
  induction hf with
  | mono j k =>
    induction hg with
    | mono l m =>
      convert mono (j+l) (k+m) using 1
      funext u
      simp only [armMono,pow_add]
      ring
    | add _ _ a b => simp_rw [mul_add]; exact a.add b
    | scale z _ h =>
      simp_rw [mul_left_comm (armMono j k _) z]
      exact h.scale z
  | add _ _ a b => simp_rw [add_mul]; exact a.add b
  | scale z _ h => simp_rw [mul_assoc]; exact h.scale z

theorem pow (hf : Term f) (k : ℕ) : Term (fun u => f u ^ k) := by
  induction k with
  | zero => simpa using one
  | succ k ih => simp_rw [pow_succ]; exact ih.mul hf

theorem sum {ι : Type} (s : Finset ι) {G : ι → Input → ℝ} (h : ∀ i, Term (G i)) :
    Term (fun u => ∑ i ∈ s, G i u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | @insert i s hi ih => simp_rw [sum_insert hi]; exact (h i).add ih

theorem segment (hf : Term f) (hd : 0 ≤ d) (P Q : Law) : Segment d P Q f := by
  induction hf with
  | mono j k => exact Segment.mono hd P Q j k
  | @add f g hf hg a b =>
    have ha (ν : Measure Input) [IsFiniteMeasure ν] : (∫ u, f u + g u ∂ν) =
        (∫ u, f u ∂ν) + ∫ u,g u ∂ν :=
      integral_add (SAT.compact_int hf.continuous) (SAT.compact_int hg.continuous)
    have he : price d P Q (fun u => f u + g u) =
        fun t => price d P Q f t + price d P Q g t := funext fun t => ha _
    unfold Segment
    rw [he]
    refine ⟨a.1.add b.1, ?_⟩
    intro r hr
    apply ((a.2 _ hr).add (b.2 _ hr)).congr_deriv
    unfold variation
    rw [ha,ha]
    ring
  | @scale z f _ h =>
    have he : price d P Q (fun u => z * f u) =
        fun t => z * price d P Q f t := funext fun t => integral_const_mul _ _
    unfold Segment
    rw [he]
    refine ⟨continuousOn_const.mul h.1, ?_⟩
    intro r hr
    apply ((h.2 _ hr).const_mul z).congr_deriv
    unfold variation
    rw [integral_const_mul,integral_const_mul]
    ring

end Term

#print axioms Term.segment
end Response.SATModel.Field
