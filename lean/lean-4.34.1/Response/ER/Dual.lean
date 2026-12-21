module

public import Response.ER.Lip
public import Response.ER.Mean
public import Response.ER.Telescope
@[expose] public section
open MeasureTheory Real Finset
noncomputable section
namespace Response.ER
variable {k j : ℕ}
theorem steps_commute (u v : ℝ) (f : State k → ℝ) :
    step u (step v f) = step v (step u f) := by
  funext s
  simp only [step,sum_add_distrib,← mul_sum]
  ring

theorem eval_perm {xs ys : List ℝ} (h : xs.Perm ys) (f : State k → ℝ) :
    eval xs f = eval ys f := by
  induction h generalizing f with
  | nil => rfl
  | cons a _ ih => exact ih (step a f)
  | swap x y l => simp only [eval]; rw [steps_commute]
  | trans _ _ ih₁ ih₂ => exact (ih₁ f).trans (ih₂ f)

theorem count_inputs (x : ℝ) (u : Fin j → UnitInterval) :
    List.count x (inputs u) = ∑ i, if (u i).val = x then 1 else 0 := by
  induction j with
  | zero => simp [inputs]
  | succ j ih =>
    rw [Fin.sum_univ_succ]
    simp only [inputs,List.ofFn_succ,List.count_cons,beq_iff_eq]
    rw [add_comm]
    congr 1
    exact ih (fun i => u i.succ)

theorem inserted_beta (i : Fin (j+1)) (v : UnitInterval) (u : Fin j → UnitInterval) :
    beta k (inputs (i.insertNth (α := fun _ => UnitInterval) v u)) =
      beta k (v.val :: inputs u) := by
  have h : (inputs (i.insertNth (α := fun _ => UnitInterval) v u)).Perm (v.val :: inputs u) := by
    apply List.perm_iff_count.mpr
    intro x
    rw [count_inputs,Fin.sum_univ_succAbove _ i,List.count_cons,count_inputs]
    simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,beq_iff_eq]
    exact add_comm _ _
  unfold beta Y Z
  rw [eval_perm h,eval_perm h]

def LipTest (f : UnitInterval → ℝ) (L : ℝ) :=
  ∀ x y : UnitInterval, |f x-f y| ≤ L * |x.val-y.val|

def Gap (P Q : Law) (C : ℝ) :=
  ∀ (f : UnitInterval → ℝ) (L : ℝ), 0 ≤ L → Continuous f → LipTest f L →
    |(∫ x, f x ∂P.toMeasure) - ∫ x, f x ∂Q.toMeasure| ≤ L * C

theorem gap_initial (P Q : Law) : Gap P Q 2 := by
  intro f L hL hf hl
  have h (R : Law) : |(∫ x, f x ∂R.toMeasure) - f origin| ≤ L := by
    have bound (x : UnitInterval) : ‖f x-f origin‖ ≤ L := by
      rw [norm_eq_abs]
      refine (hl _ _).trans (mul_le_of_le_one_right hL ?_)
      simpa [origin, abs_of_nonneg x.property.1] using x.property.2
    have hi := norm_integral_le_of_norm_le_const (μ := R.toMeasure)
      (f := fun x => f x-f origin) (Filter.Eventually.of_forall bound)
    rw [integral_sub (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (integrable_const _)] at hi
    simpa using hi
  have h₁ := abs_le.mp (h P)
  have h₂ := abs_le.mp (h Q)
  rw [abs_le]
  constructor <;> linarith

theorem gap_unique {P Q : Law} {c : ℝ} (hc : 0 ≤ c) (hlt : c < 1)
    (step : ∀ C : ℝ, 0 ≤ C → Gap P Q C → Gap P Q (c*C)) : P = Q := by
  have h (n : ℕ) : Gap P Q (c^n * 2) := by
    induction n with
    | zero => simpa using gap_initial P Q
    | succ n ih => rw [pow_succ',mul_assoc];exact step _ (by positivity) ih
  apply moment_ext
  intro m
  have ht : LipTest (fun u : UnitInterval => (1-u.val)^m) m := by
    intro u v
    have hu := sub_nonneg.mpr u.property.2
    have hv := sub_nonneg.mpr v.property.2
    have hm : max |1-u.val| |1-v.val| ≤ 1 := by
      rw [abs_of_nonneg hu,abs_of_nonneg hv]
      exact max_le (sub_le_self _ u.property.1) (sub_le_self _ v.property.1)
    apply (abs_pow_sub_pow_le (1-u.val) (1-v.val) m).trans
    rw [show 1-u.val-(1-v.val) = v.val-u.val by ring,abs_sub_comm v.val u.val,
      mul_comm (|u.val-v.val| : ℝ)]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) hm)
  have hbound (n : ℕ) : |moment P m - moment Q m| ≤ m * (c^n * 2) :=
    h n _ _ (Nat.cast_nonneg _) (by fun_prop) ht
  have lim := ((tendsto_pow_atTop_nhds_zero_of_lt_one hc hlt).mul_const (2:ℝ)).const_mul (m:ℝ)
  have hle := le_of_tendsto_of_tendsto' tendsto_const_nhds lim hbound
  simp at hle
  exact sub_eq_zero.mp hle

def outputTest (hk : 2 ≤ k) (R : ArrayLaw j) (f : UnitInterval → ℝ) :=
  ∫ u, f (message hk u) ∂joint R

def withLetter (hk : 2 ≤ k) (u : Fin j → UnitInterval) (v : UnitInterval) : UnitInterval :=
  ⟨beta k (v.val :: inputs u),beta_mem hk _ (by
    intro x hx
    rcases List.mem_cons.mp hx with rfl|h
    · exact v.property
    · exact inputs_mem u _ h)⟩

theorem withLetter_cont (hk : 2 ≤ k) (j : ℕ) {f : UnitInterval → ℝ} (hf : Continuous f) :
    Continuous (fun z : UnitInterval × (Fin j → UnitInterval) => f (withLetter hk z.2 z.1)) := by
  let F := fun z : UnitInterval × (Fin j → UnitInterval) => f (withLetter hk z.2 z.1)
  have hc : Continuous F := by
    have cc : Continuous (fun z : UnitInterval × (Fin j → UnitInterval) =>
        (Fin.cons (α := fun _ : Fin (j+1) => UnitInterval) z.1 z.2)) := by
      apply continuous_pi
      intro l
      cases l using Fin.cases with
      | zero => simp; fun_prop
      | succ a => simp; fun_prop
    have eq : F = fun z => f (message hk (Fin.cons z.1 z.2)) := by
      funext z
      unfold F
      congr 1
      ext
      simp [withLetter,message,inputs,List.ofFn_succ]
    rw [eq]
    exact hf.comp ((continuous_message hk _).comp cc)
  exact hc

theorem message_split (hk : 2 ≤ k) (R : ArrayLaw (j+1)) (i : Fin (j+1))
    {f : UnitInterval → ℝ} (hf : Continuous f) :
    outputTest hk R f =
    ∫ u, ∫ v, f (withLetter hk u v) ∂(R i).toMeasure ∂joint (dropInput R i) := by
  let F := fun z : UnitInterval × (Fin j → UnitInterval) => f (withLetter hk z.2 z.1)
  have hc : Continuous F := withLetter_cont hk j hf
  have hi : Integrable F ((R i).toMeasure.prod (joint (dropInput R i))) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine Eq.trans ?_ (integral_prod_symm F hi)
  unfold outputTest joint
  rw [ProbabilityMeasure.toMeasure_pi, ← ((measurePreserving_piFinSuccAbove
    (α := fun _ => UnitInterval) (fun l => (R l).toMeasure) i).symm).integral_comp']
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro z
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Equiv.coe_fn_mk,F]
  congr 1
  exact Subtype.ext (inserted_beta i z.1 z.2)
end Response.ER
