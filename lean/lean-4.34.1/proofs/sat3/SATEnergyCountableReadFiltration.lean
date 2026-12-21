module

public import SATEnergyReadFiltration
@[expose] public section

/-! A finite depth of the actual Poisson tree has **countably**, not finitely,
many bare shapes. The conditional mean of a bounded fixed-cylinder probe is
its genuine normalized fibre integral and converges along the nested depths. -/
noncomputable section
open scoped Classical BigOperators MeasureTheory ENNReal Topology
open MeasureTheory Set Filter Function
namespace Response.SATModel.EnergyBridge

section Single

variable {Ω A : Type} [MeasurableSpace Ω] [mA : MeasurableSpace A] [Countable A]
  [MeasurableSingletonClass A]
  (μ : Measure Ω) [IsFiniteMeasure μ] {read : Ω → A} (hr : Measurable read)

include hr in
theorem countableReadMean_ae_condExp (f : Ω → ℝ) (hf : Integrable f μ) (hf₁ : ∀ x,‖f x‖≤1) :
    (fun x => finiteReadMean μ read f (read x)) =ᵐ[μ] μ[f | mA.comap read] := by
  let K := fun a => finiteReadMean μ read f a
  have hg : ∀ a,‖K a‖≤1 := by
    intro a
    let S := read ⁻¹' ({a}:Set A)
    change ‖(∫ x in S,f x ∂μ)/μ.real S‖≤1
    by_cases hz : μ.real S=0
    · simp [hz]
    · have hμ : 0<μ.real S := lt_of_le_of_ne measureReal_nonneg (Ne.symm hz)
      rw [Real.norm_eq_abs,abs_div,abs_of_nonneg hμ.le]
      exact (div_le_iff₀ hμ).mpr (by
        simpa only [Real.norm_eq_abs] using
          norm_setIntegral_le_of_norm_le_const_ae (measure_lt_top μ S) (.of_forall hf₁))
  have hK : Integrable (fun x => K (read x)) μ :=
    (integrable_const (1:ℝ)).mono' ((measurable_of_countable K).comp hr).aestronglyMeasurable
      (.of_forall fun x => hg (read x))
  refine ae_eq_condExp_of_forall_setIntegral_eq hr.comap_le hf
    (fun _ _ _ => hK.integrableOn) ?_ ?_
  · rintro s ⟨B,hB,rfl⟩ _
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
    rw [← ht,integral_iUnion hm hp hK.integrableOn,integral_iUnion hm hp hf.integrableOn]
    apply tsum_congr
    intro a
    exact finiteReadMean_setIntegral μ hr f a.val
  · have hRead : @Measurable Ω A (mA.comap read) mA read := Measurable.of_comap_le le_rfl
    exact ((measurable_of_countable K).comp hRead).stronglyMeasurable.aestronglyMeasurable

end Single

section Nested
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {R : ℕ → Type}
  [∀ n,MeasurableSpace (R n)] [∀ n,Countable (R n)] [∀ n, MeasurableSingletonClass (R n)]
  (read : (n : ℕ) → Ω → R n) (hr : ∀ n,Measurable (read n))
  (hmore : ∀ i j,i≤j → ∃ p : R j → R i,read i=p ∘ read j)

def countableReadFiltration : Filtration ℕ mΩ where
  seq n := MeasurableSpace.comap (read n) inferInstance
  mono' := by
    intro i j hij
    obtain ⟨p,h⟩ := hmore i j hij
    change MeasurableSpace.comap (read i) _ ≤ MeasurableSpace.comap (read j) _
    rw [h,← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_of_countable p).comap_le
  le' n := (hr n).comap_le

theorem countableReadFiltration_full :
    (⨆ n,countableReadFiltration read hr hmore n) =
      (inferInstance : MeasurableSpace ((n : ℕ) → R n)).comap (fun x n => read n x) := by
  change (⨆ n,MeasurableSpace.comap (read n) (inferInstance : MeasurableSpace (R n))) = _
  simp only [MeasurableSpace.pi,MeasurableSpace.comap_iSup,MeasurableSpace.comap_comp,Function.comp_def]

include hr hmore in
theorem tendsto_countableReadMean_full (μ : Measure Ω) [IsFiniteMeasure μ]
    (f : Ω → ℝ) (hf : Integrable f μ) (hf₁ : ∀ x,‖f x‖≤1) :
    Tendsto (fun n => eLpNorm ((fun x => finiteReadMean μ (read n) f (read n x)) -
        μ[f | (inferInstance : MeasurableSpace ((k : ℕ) → R k)).comap (fun x k => read k x)]) 1 μ) atTop (𝓝 0) := by
  let F := countableReadFiltration read hr hmore
  rw [← countableReadFiltration_full read hr hmore]
  have h := MeasureTheory.tendsto_eLpNorm_condExp (μ:=μ) (ℱ:=F) f
  refine h.congr (fun n => eLpNorm_congr_ae ?_)
  filter_upwards [countableReadMean_ae_condExp μ (hr n) f hf hf₁] with x hx
  change μ[f | F n] x-(μ[f | ⨆ i,F i]) x =
    finiteReadMean μ (read n) f (read n x)-(μ[f | ⨆ i,F i]) x
  exact congrArg (fun y : ℝ => y-(μ[f | ⨆ i,F i]) x) hx.symm

#print axioms countableReadMean_ae_condExp
#print axioms tendsto_countableReadMean_full
end Nested
end Response.SATModel.EnergyBridge
