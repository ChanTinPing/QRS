module

public import Response.Cube.Step
@[expose] public section

noncomputable section
open Set MeasureTheory
open scoped Classical
namespace Response.Cube.Ideal

/-- One fixed sequence of chosen continuing children and maxima.
`first` is its largest event time, or zero on the empty sequence. -/
structure Spine where
  X : Space
  first : X.Ω → ℝ
  valid : Set X.Ω
  first_meas : Measurable first
  valid_meas : MeasurableSet valid
  ge : ∀ x ∈ valid, 0 ≤ first x

namespace Spine
def empty : Spine := ⟨coin,fun _ => 0,univ,measurable_const,MeasurableSet.univ,
  fun _ _ => le_rfl⟩

variable (P : Spine) (d n m : ℕ) (sib : Bool)

abbrev sample := timed (pair P.X (branches (subtree d n) d m))

def extend : Spine where
  X := P.sample d n m
  first := Prod.fst
  valid := {z | z.2.1 ∈ P.valid ∧ P.first z.2.1 ≤ z.1 ∧
    z.2.2 ∈ checkStep (subtree d n) d m sib (P.first z.2.1) z.1}
  first_meas := measurable_fst
  valid_meas := (P.valid_meas.preimage measurable_snd.fst).inter
    ((measurableSet_le (P.first_meas.comp measurable_snd.fst) measurable_fst).inter
      (step_joint _ _ _ _ (P.first_meas.comp measurable_snd.fst) measurable_fst measurable_snd.snd))
  ge := fun _ h => (P.ge _ h.1).trans h.2.1

def below (t : ℝ) := P.valid ∩ {x | P.first x ≤ t}

theorem below_meas (t : ℝ) : MeasurableSet (P.below t) :=
  P.valid_meas.inter (measurableSet_le P.first_meas measurable_const)

def weight (r t : ℝ) := (P.below t).indicator (fun x => 1/(r+P.first x)^2)
def potential (r t : ℝ) := ∫ x, P.weight r t x ∂P.X.μ

theorem weight_nn (r t : ℝ) (x) : 0 ≤ P.weight r t x := by
  unfold weight
  exact indicator_nonneg (fun _ _ => by positivity) _

theorem weight_int {r : ℝ} (hr : 0 < r) (t : ℝ) : Integrable (P.weight r t) P.X.μ := by
  apply Integrable.mono (integrable_const (1/r^2 : ℝ))
  · exact ((measurable_const.div
      ((measurable_const.add P.first_meas).pow_const 2)).indicator
        (P.below_meas t)).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_of_nonneg (P.weight_nn r t x),Real.norm_of_nonneg (by positivity)]
  by_cases h : x ∈ P.below t
  · rw [weight,indicator_of_mem h]
    have a := P.ge x h.1
    gcongr
    linarith
  · rw [weight,indicator_of_notMem h]
    positivity

theorem probability_le {r t : ℝ} (hr : 0 < r) (_ht : 0 ≤ t) :
    P.X.μ.real (P.below t) ≤ (r+t)^2 * P.potential r t := by
  rw [← integral_indicator_one (P.below_meas t),potential,← integral_const_mul]
  apply integral_mono ((integrable_const _).indicator (P.below_meas t))
    ((P.weight_int hr t).const_mul _)
  intro x
  by_cases h : x ∈ P.below t
  · simp only [weight,indicator_of_mem h]
    change (1:ℝ) ≤ (r+t)^2 * (1/(r+P.first x)^2)
    have a := P.ge x h.1
    rw [← mul_div_assoc,mul_one,one_le_div (by positivity)]
    gcongr
    exact h.2
  · simp [weight,h]

def sectionMass (t : ℝ) (x : P.X.Ω) :=
  (branches (subtree d n) d m).μ.real
    (checkStep (subtree d n) d m sib (P.first x) t)

theorem step_section (t : ℝ) :
    let Y := pair P.X (branches (subtree d n) d m)
    let P' := P.extend d n m sib
    Y.μ.real (Prod.mk t ⁻¹' P'.valid) =
      ∫ x, (P.below t).indicator (P.sectionMass d n m sib t) x ∂P.X.μ := by
  intro Y P'
  let A : Set (P.X.Ω × (branches (subtree d n) d m).Ω) := Prod.mk t ⁻¹' P'.valid
  have hm : MeasurableSet A :=
    P'.valid_meas.preimage (measurable_const.prodMk measurable_id)
  change (P.X.μ.prod (branches (subtree d n) d m).μ).real A = _
  have hf : Integrable (A.indicator (1 : P.X.Ω × (branches (subtree d n) d m).Ω → ℝ))
      (P.X.μ.prod (branches (subtree d n) d m).μ) := (integrable_const (1 : ℝ)).indicator hm
  rw [← integral_indicator_one hm, integral_prod _ hf]
  apply integral_congr_ae
  filter_upwards with x
  have h : MeasurableSet (checkStep (subtree d n) d m sib (P.first x) t) := step_joint (subtree d n) d m sib (measurable_const (a:=P.first x))
    (measurable_const (a:=t)) measurable_id
  by_cases he : x ∈ P.below t
  · rw [indicator_of_mem he,sectionMass,← integral_indicator_one h]
    apply integral_congr_ae
    filter_upwards with z
    have le : P.first x ≤ t := he.2
    simp [A,P',extend,indicator,he.1,le]
  · have hn : x ∈ P.valid → ¬ P.first x ≤ t := fun a b => he ⟨a,b⟩
    by_cases a : x ∈ P.valid
    · simp [A,P',extend,indicator,he,a,hn a]
    · simp [A,P',extend,indicator,he,a]

theorem weighted_step (hm : d-2 ≤ m+1) {t r : ℝ}
    (hr : 0 < r) (lo : 0 ≤ t) (hi : t ≤ 1) (small : t^3 ≤ 1/2) :
    let Y := pair P.X (branches (subtree d n) d m)
    let P' := P.extend d n m sib
    (1/(r+t)^2) * Y.μ.real (Prod.mk t ⁻¹' P'.valid) ≤
      2*survivalAt d t*(r+cavityA d t)^2 * P.potential r t := by
  intro Y P'
  rw [step_section,potential,← integral_const_mul,← integral_const_mul]
  apply integral_mono_of_nonneg _ ((P.weight_int hr t).const_mul _)
  · filter_upwards with x
    by_cases e : x ∈ P.below t
    · rw [indicator_of_mem e,weight,indicator_of_mem e]
      have l := P.ge x e.1
      have b := step_bound d n m sib hm hr l e.2 hi small
      apply le_trans (mul_le_mul_of_nonneg_left b (by positivity : (0:ℝ) ≤ 1/(r+t)^2))
      apply le_of_eq
      field_simp
    · simp [weight,e]
  · filter_upwards with x
    exact mul_nonneg (by positivity) (indicator_nonneg (fun _ _ => measureReal_nonneg) _)

/-- Apply the one-step estimate without changing the order of the
clocks on the inner levels of the path. -/
theorem extend_bound (hm : d-2 ≤ m+1) {T r : ℝ}
    (hr : 0 < r) (lo : 0 ≤ T) (hi : T ≤ 1) (small : T^3 ≤ 1/2)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 T)) (major : ∀ t ∈ Icc 0 T, P.potential r t ≤ g t) :
    (P.extend d n m sib).potential r T ≤
      ∫ t in (0:ℝ)..T, 2*survivalAt d t*(r+cavityA d t)^2 * g t := by
  let f := fun t => 2*survivalAt d t*(r+cavityA d t)^2 * g t
  have cont : Continuous (cavityA d) := (clockIso d).symm.continuous
  have hf : ContinuousOn f (Icc 0 T) := by unfold f survivalAt; fun_prop
  have integ : Integrable ((Ioc 0 T).indicator f) uniform := by
    rw [integrable_indicator_iff measurableSet_Ioc,IntegrableOn,uniform,
      Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_self_of_subset_left (Ioc_subset_Ioc_right hi)]
    exact hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have e : (∫ t, (Ioc 0 T).indicator f t ∂uniform) = ∫ t in (0:ℝ)..T, f t := by
    rw [intervalIntegral.integral_of_le lo,integral_indicator measurableSet_Ioc,
      uniform,Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_self_of_subset_left (Ioc_subset_Ioc_right hi)]
  let Q := P.extend d n m sib
  let Y := pair P.X (branches (subtree d n) d m)
  have h : Integrable (Q.weight r T) (uniform.prod Y.μ) := Q.weight_int hr T
  change (∫ p, Q.weight r T p ∂uniform.prod Y.μ) ≤ ∫ t in (0:ℝ)..T, f t
  rw [integral_prod _ h,← e]
  apply integral_mono_ae h.integral_prod_left integ
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with t ht
  by_cases he : t ≤ T
  · rw [indicator_of_mem (show t ∈ Ioc (0:ℝ) T from ⟨ht.1,he⟩)]
    have hs := (pow_le_pow_left₀ ht.1.le he 3).trans small
    have a := (survival_range d ht.1.le hs).1
    apply le_trans _ ((P.weighted_step d n m sib hm hr ht.1.le ht.2 hs).trans
      (mul_le_mul_of_nonneg_left (major t ⟨ht.1.le,he⟩) (by positivity)))
    have hm' : MeasurableSet (Prod.mk t ⁻¹' Q.valid) :=
      Q.valid_meas.preimage (measurable_const.prodMk measurable_id)
    change _ ≤ 1/(r+t)^2 * Y.μ.real (Prod.mk t ⁻¹' Q.valid)
    rw [← integral_indicator_one hm',← integral_const_mul]
    apply le_of_eq
    apply integral_congr_ae
    filter_upwards with y
    have eq : ∀ x : Q.X.Ω, Q.first x = t → Q.weight r T x =
        (1/(r+t)^2)*Q.valid.indicator (1 : Q.X.Ω → ℝ) x := by
      intro x hx
      by_cases a : x ∈ Q.valid <;> simp [indicator,weight,below,hx,a,he]
    have e2 : ∀ y : Y.Ω, Q.valid.indicator (1 : Q.X.Ω → ℝ) (t,y) =
        (Prod.mk t ⁻¹' Q.valid).indicator (1 : Y.Ω → ℝ) y := by
      intro y
      exact (Set.indicator_comp_right (s:=Q.valid) (g:=(1 : Q.X.Ω → ℝ))
        (x:=y) (Prod.mk t)).symm
    exact (eq (t,y) rfl).trans (congrArg (1/(r+t)^2 * ·) (e2 y))
  · rw [indicator_of_notMem (show t ∉ Ioc (0:ℝ) T from fun h => he h.2)]
    have z : ∀ y : Y.Ω, Q.weight r T (t,y) = 0 := fun y =>
      indicator_of_notMem (show (t,y) ∉ Q.below T from fun h => he h.2) _
    simp [z]

end Spine
end Response.Cube.Ideal
