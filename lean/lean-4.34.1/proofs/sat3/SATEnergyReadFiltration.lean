module

public import SATEnergyFiniteReadMean
public import Mathlib.Probability.Martingale.Convergence
@[expose] public section

/-!
# Upward L1 convergence for actual finite label fibres

The scalar posterior on a finite report label is its literal
probability-normalized fibre integral. In a nested family of labels
it converges to conditioning on the sigma algebra the full labels
generate, by Mathlib's Lévy upward theorem. The identification is
made against the genuine measure, including weight-zero labels.
-/
noncomputable section
open scoped Classical BigOperators MeasureTheory ENNReal Topology
open MeasureTheory Set Filter Function
namespace Response.SATModel.EnergyBridge

section Single
variable {Ω A : Type} [MeasurableSpace Ω] [mA : MeasurableSpace A] [Fintype A]
  [MeasurableSingletonClass A]
  (μ : Measure Ω) [IsFiniteMeasure μ] {read : Ω → A} (hr : Measurable read)

include hr

omit [Fintype A] in
theorem finiteReadMean_setIntegral (f : Ω → ℝ) (a : A) :
    (∫ x in read ⁻¹' {a},finiteReadMean μ read f (read x) ∂μ) =
      ∫ x in read ⁻¹' {a},f x ∂μ := by
  let S := read ⁻¹' ({a}:Set A)
  have hS : MeasurableSet S := hr (measurableSet_singleton a)
  change (∫ x in S,finiteReadMean μ read f (read x) ∂μ)=∫ x in S,f x ∂μ
  rw [setIntegral_congr_fun hS (g:=fun _ => finiteReadMean μ read f a)]
  · simp only [setIntegral_const,smul_eq_mul]
    by_cases h : μ.real S=0
    · rw [h,zero_mul,Measure.restrict_eq_zero.mpr ((measureReal_eq_zero_iff (by finiteness)).mp h),integral_zero_measure]
    · exact mul_div_cancel₀ _ h
  · intro x hx
    change finiteReadMean μ read f (read x)=finiteReadMean μ read f a
    rw [Set.mem_singleton_iff.mp hx]

theorem finiteReadMean_ae_condExp (f : Ω → ℝ) (hf : Integrable f μ) :
    (fun x => finiteReadMean μ read f (read x)) =ᵐ[μ] μ[f | mA.comap read] := by
  let K := fun a => finiteReadMean μ read f a
  have hK := readFinite_integrable μ hr K
  refine ae_eq_condExp_of_forall_setIntegral_eq hr.comap_le hf
    (fun _ _ _ => hK.integrableOn) ?_ ?_
  · rintro s ⟨B,hB,rfl⟩ hVol
    let cell (a : B) := read ⁻¹' ({a.val}:Set A)
    have hp : Pairwise (Disjoint on cell) := by
      intro a c he
      change Disjoint (cell a) (cell c)
      rw [Set.disjoint_left]
      intro x ha hc
      exact he (Subtype.ext ((Set.mem_singleton_iff.mp ha).symm.trans (Set.mem_singleton_iff.mp hc)))
    have hm (a : B) : MeasurableSet (cell a) := hr (measurableSet_singleton _)
    have ht : (⋃ a : B,cell a)=read ⁻¹' B := by
      ext x
      constructor
      · intro h
        obtain ⟨a,ha⟩ := mem_iUnion.mp h
        have hx : read x=a.val := Set.mem_singleton_iff.mp ha
        change read x∈B
        rw [hx]
        exact a.property
      · intro h
        exact mem_iUnion.mpr ⟨⟨read x,h⟩,rfl⟩
    rw [← ht,integral_iUnion_fintype hm hp (fun _ => hK.integrableOn),
      integral_iUnion_fintype hm hp (fun _ => hf.integrableOn)]
    apply Finset.sum_congr rfl
    intro a _
    exact finiteReadMean_setIntegral μ hr f a.val
  · have hRead : @Measurable Ω A (mA.comap read) mA read := Measurable.of_comap_le le_rfl
    exact ((measurable_of_countable K).comp hRead).stronglyMeasurable.aestronglyMeasurable
end Single

section Nested
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {R : ℕ → Type}
  [∀ n,MeasurableSpace (R n)] [∀ n,Fintype (R n)] [∀ n, MeasurableSingletonClass (R n)]
  (read : (n : ℕ) → Ω → R n) (hr : ∀ n,Measurable (read n))
  (hmore : ∀ i j,i≤j → ∃ p : R j → R i,read i=p ∘ read j)

def finiteReadFiltration : Filtration ℕ mΩ where
  seq n := MeasurableSpace.comap (read n) inferInstance
  mono' := by
    intro i j hij
    obtain ⟨p,h⟩ := hmore i j hij
    change MeasurableSpace.comap (read i) _ ≤ MeasurableSpace.comap (read j) _
    rw [h,← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_of_countable p).comap_le
  le' n := (hr n).comap_le

theorem tendsto_finiteReadMean (μ : Measure Ω) [IsFiniteMeasure μ] (f : Ω → ℝ) (hf : Integrable f μ) :
    let F := finiteReadFiltration read hr hmore
    Tendsto (fun n => eLpNorm ((fun x => finiteReadMean μ (read n) f (read n x)) -
        μ[f | ⨆ i, F i]) 1 μ) atTop (𝓝 0) := by
  let F := finiteReadFiltration read hr hmore
  have h := MeasureTheory.tendsto_eLpNorm_condExp (μ:=μ) (ℱ:=F) f
  refine h.congr (fun n => eLpNorm_congr_ae ?_)
  filter_upwards [finiteReadMean_ae_condExp μ (hr n) f hf] with x hx
  change μ[f | F n] x-(μ[f | ⨆ i,F i]) x =
    finiteReadMean μ (read n) f (read n x)-(μ[f | ⨆ i,F i]) x
  exact congrArg (fun y : ℝ => y-(μ[f | ⨆ i,F i]) x) hx.symm

/-- The limit sigma-algebra is exactly the one read by the entire consistent label. -/
theorem finiteReadFiltration_full :
    (⨆ n,finiteReadFiltration read hr hmore n) =
      (inferInstance : MeasurableSpace ((n : ℕ) → R n)).comap (fun x n => read n x) := by
  change (⨆ n,MeasurableSpace.comap (read n) (inferInstance : MeasurableSpace (R n))) = _
  simp only [MeasurableSpace.pi,MeasurableSpace.comap_iSup,MeasurableSpace.comap_comp,Function.comp_def]

include hr hmore in
theorem tendsto_finiteReadMean_full (μ : Measure Ω) [IsFiniteMeasure μ]
    (f : Ω → ℝ) (hf : Integrable f μ) :
    Tendsto (fun n => eLpNorm ((fun x => finiteReadMean μ (read n) f (read n x)) -
        μ[f | (inferInstance : MeasurableSpace ((k : ℕ) → R k)).comap (fun x k => read k x)]) 1 μ) atTop (𝓝 0) := by
  simpa only [finiteReadFiltration_full read hr hmore] using tendsto_finiteReadMean read hr hmore μ f hf

#print axioms finiteReadMean_ae_condExp
#print axioms tendsto_finiteReadMean
#print axioms tendsto_finiteReadMean_full
end Nested
end Response.SATModel.EnergyBridge
