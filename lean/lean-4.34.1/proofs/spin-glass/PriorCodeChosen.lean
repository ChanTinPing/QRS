module

public import PriorCodeWords
public import FVTerminalThermal
@[expose] public section

/-!
# A spin whose expected energy is linear in volume

The planted edge signs are read from their own Gaussian coordinates.
Every other edge has zero contribution by single-coordinate resampling.
This avoids any comparison of Gaussian maxima.
-/

namespace PriorCode
noncomputable section
open SpinChain Real MeasureTheory ProbabilityTheory FiniteField GaussianMeasure GaussianFloor

variable {m L : ℕ}

def gain := ∫ x : ℝ, |x| ∂gaussianReal 0 1

theorem gain_pos : 0 < gain := by
  have hi : Integrable (fun x : ℝ => x) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable (by simp)
  apply (integral_pos_iff_support_of_nonneg (fun x => abs_nonneg x) hi.abs).mpr
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have he : Function.support (fun x : ℝ => |x|) = ({0} : Set ℝ)ᶜ := by ext x; simp
  change 0 < gaussianReal 0 1 (Function.support (fun x : ℝ => |x|))
  rw [he,prob_compl_eq_one_sub (measurableSet_singleton _)]
  simp

def alpha (per : Bool) (σ : ℝ) (e : Edge L) : ℝ := amplitude per 1 σ e

theorem energy_expand (per : Bool) (σ : ℝ) (g : Edge L → ℝ) (s : Spin L) :
    energy per σ g s = ∑ e, alpha per σ e * g e * bond s e := by
  rw [energy,Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold alpha amplitude bond
  split <;> ring

theorem integral_coordinate (e : Edge L) :
    Integrable (fun g : Edge L → ℝ => g e) (std (Edge L)) := by
  have hi : Integrable (fun x : ℝ => x) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable (by simp)
  exact (measurePreserving_eval (fun _ : Edge L => gaussianReal 0 1) e).integrable_comp_of_integrable hi

def bits (h : 2*m ≤ L) (g : Edge L → ℝ) : Spin m :=
  fun i => decide (0 ≤ g (edge h i))

theorem term_int (e : Edge L) (a : ℝ) {F : (Edge L → ℝ) → ℝ}
    (hm : Measurable F) (hb : ∀ g, |F g| ≤ 1) :
    Integrable (fun g => a * g e * F g) (std (Edge L)) := by
  refine ((integral_coordinate e).const_mul a).norm.mono'
    (by fun_prop) (ae_of_all _ fun g => ?_)
  rw [norm_mul,Real.norm_eq_abs (F g)]
  exact mul_le_of_le_one_right (norm_nonneg _) (hb _)

private theorem eval_bits (h : 2*m ≤ L) (c : Spin m → Spin L) (e : Edge L) :
    Measurable (fun g => bond (plant c (bits h g)) e) := by
  let : MeasurableSpace (Spin m) := ⊤
  have he (x : Spin m) : MeasurableSet {g : Edge L → ℝ | bits h g = x} := by
    simp only [funext_iff,Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    cases hx : x i
    · simp only [bits,decide_eq_false_iff_not,not_le]
      exact measurableSet_lt (measurable_pi_apply _) measurable_const
    · simp only [bits,decide_eq_true_eq]
      exact measurableSet_le measurable_const (measurable_pi_apply _)
  have hm : Measurable (bits h) := by
    intro S _
    have he' : bits h ⁻¹' S = ⋃ i : S, {g | bits h g = i.val} := by
      ext g
      simp
    rw [he']
    exact MeasurableSet.iUnion fun i => he _
  exact (show Measurable (fun x => bond (plant c x) e) from fun _ _ => trivial).comp hm

theorem chosen (h : 2*m ≤ L) (c : Spin m → Spin L) (per : Bool) (σ : ℝ) :
    Integrable (fun g => energy per σ g (plant c (bits h g))) (std (Edge L)) ∧
    (∫ g, energy per σ g (plant c (bits h g)) ∂std (Edge L)) = m * gain := by
  let F := fun e g => alpha per σ e * g e * bond (plant c (bits h g)) e
  let A := Finset.univ.image (edge h)
  have hi (e : Edge L) : Integrable (F e) (std (Edge L)) :=
    term_int e _ (eval_bits h c _) (fun _ => (FVTerminal.bond_abs _ _).le)
  have h₁ (e : Edge L) : (∫ g, F e g ∂std (Edge L)) = if e ∈ A then gain else 0 := by
    split
    · rename_i he
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
      have hx (g : Edge L → ℝ) : F (edge h i) g = |g (edge h i)| := by
        unfold F alpha
        rw [nearest,one_mul,assigned]
        by_cases hh : 0 ≤ g (edge h i)
        · simp [bits,signB,hh,abs_of_nonneg]
        · simp [bits,signB,hh,abs_of_neg (not_le.mp hh)]
      simp_rw [hx]
      have he := measurePreserving_eval (fun _ : Edge L => gaussianReal 0 1) (edge h i)
      unfold gain
      rw [← he.map_eq,integral_map he.measurable.aemeasurable (by fun_prop)]
      rfl
    · rename_i he
      have hh (g : Edge L → ℝ) (t : ℝ) :
          bits h (Function.update g e t) = bits h g := by
        funext i
        have hi' : edge h i ≠ e := fun hi' => he (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi'⟩)
        simp only [bits,Function.update_of_ne hi']
      have hx (g : Edge L → ℝ) : (∫ t, F e (Function.update g e t) ∂gaussianReal 0 1) = 0 := by
        simp only [F,hh,Function.update_self]
        rw [integral_mul_const,integral_const_mul,integral_id_gaussianReal,mul_zero,zero_mul]
      erw [integral_resample (fun _ : Edge L => gaussianReal 0 1) e (hi e)]
      simp [hx]
  simp only [energy_expand]
  refine ⟨integrable_finsetSum _ (fun e _ => hi e),?_⟩
  change (∫ g, ∑ e, F e g ∂std (Edge L)) = _
  rw [integral_finsetSum _ (fun e _ => hi e)]
  simp_rw [h₁]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,
    nsmul_eq_mul, Finset.card_image_of_injective _ (edge_inj h),Finset.card_univ,Fintype.card_fin]

end
end PriorCode
