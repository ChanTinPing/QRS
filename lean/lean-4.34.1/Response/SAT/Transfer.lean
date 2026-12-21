module

public import Response.SAT.Row
public import Response.SATModel.Convolution
@[expose] public section
open MeasureTheory Finset
noncomputable section
namespace Response.SAT.Barrier
open Trial
variable {X : Type} {K L : X → X → ℝ} {a : X → ℝ}

theorem finite_trial {ι : Type*} (x : ι → Trial X) (s : Finset ι) :
    ∃ z : Trial X, ∀ f : X → ℝ, s.card*z.val f = ∑ i ∈ s, (x i).val f := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨empty,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨z,hz⟩ := ih
    let t := 1/((s.card:ℝ)+1)
    have h₀ : 0 ≤ t := by unfold t; positivity
    have h₁ : t ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
    refine ⟨mix z (x i) t h₀ h₁,fun f => ?_⟩
    rw [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, sum_insert hi,← hz,Trial.val]
    unfold t
    field_simp
    ring

theorem finite_sum (h : ∀ x : Trial X, form L x x ≤ form K x x)
    {ι : Type*} [Fintype ι] (x : ι → X) :
    0 ≤ ∑ i, ∑ j, (K (x i) (x j)-L (x i) (x j)) := by
  obtain ⟨z,hz⟩ := finite_trial (fun i => point (x i)) univ
  have he (A : X → X → ℝ) :
      ((univ : Finset ι).card:ℝ)*((univ : Finset ι).card*form A z z) =
      ∑ i, ∑ j, A (x i) (x j) := by
    unfold form
    rw [hz,mul_sum]
    exact sum_congr rfl fun i _ => hz (A (x i))
  simp only [sum_sub_distrib]
  rw [← he,← he,sub_nonneg]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h z) (by positivity)) (by positivity)

theorem weighted (h : ∀ x : Trial X, form L x x ≤ form K x x)
    (ha : ∀ i, a i ∈ Set.Icc (0:ℝ) 1) (x : Trial X) :
    form (fun i j => a i*a j*L i j) x x ≤ form (fun i j => a i*a j*K i j) x x := by
  have hx (y : Trial X) :
      ∃ z : Trial X, ∀ f, z.val f = y.val (fun i => a i*f i) := by
    induction y with
    | empty => exact ⟨empty,fun _ => rfl⟩
    | point i => exact ⟨mix empty (point i) (a i) (ha i).1 (ha i).2,fun _ => by simp [Trial.val]⟩
    | mix u v t hl hu hu' hv' =>
      obtain ⟨u',hu'⟩ := hu'
      obtain ⟨v',hv'⟩ := hv'
      exact ⟨mix u' v' t hl hu,fun _ => by simp only [Trial.val,hu',hv']⟩
  obtain ⟨z,hz⟩ := hx x
  have he (A : X → X → ℝ) : form (fun i j => a i*a j*A i j) x x = form A z z := by
    unfold form
    simp only [hz]
    apply congrArg x.val
    funext i
    simpa only [zero_mul,add_zero,mul_assoc] using
      x.lin (a i) 0 (fun j => a j*A i j) (fun _ => 0)
  rw [he,he]
  exact h z

theorem integrate [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {B : ℝ}
    (h : ∀ x : Trial X, form L x x ≤ form K x x)
    (hk : ∀ i j, K i j = K j i) (hl : ∀ i j, L i j = L j i)
    (hd : ∀ i j, |K i j-L i j| ≤ B)
    (hm : Measurable (fun z : X × X => K z.1 z.2-L z.1 z.2)) :
    0 ≤ ∫ i, ∫ j, K i j-L i j ∂μ ∂μ := by
  refine SATModel.Field.empirical_nonneg (μ := μ) (P := fun _ => True) (L := fun _ => B)
    (K := fun i j => K i j-L i j) (by simp) (fun i j => by rw [hk i j,hl i j])
    ?_ ?_ (integrable_const _) (fun i _ => (le_abs_self _).trans (hd i i))
    (fun n x _ => finite_sum h x)
  · exact Integrable.of_bound hm.aestronglyMeasurable B
      (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hd _ _)
  intro i _
  exact Integrable.of_bound (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable B
    (Filter.Eventually.of_forall fun j => by rw [Real.norm_eq_abs]; exact hd _ _)
end Response.SAT.Barrier
