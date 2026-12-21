module

public import SATEnergyEntropyIntegral
public import SATReverseCountableConditionalTV
@[expose] public section

/-! Tangent inequalities and aggregation with zero alphabet cells.
The input rows do not have to have equal total mass. -/
noncomputable section
open scoped Classical Topology
open Filter MeasureTheory Real Finset Response.SATGraph
namespace Response.SATModel.ReverseReport.Cavity
variable {I X : Type} [Fintype I] [MeasurableSpace X]

def code (y : I → ℝ) (i : I) := log (∑ j, y j) - log (y i)

theorem code_eq (x : I → ℝ) : ∑ i, x i * code x i = hrow x := by
  unfold hrow code cash
  simp_rw [mul_sub,sum_sub_distrib,←sum_mul]

theorem code_bound (x y : I → ℝ) (hx : ∀ i,0 ≤ x i) (hy : ∀ i,0 ≤ y i)
    (hs : ∀ i, y i = 0 → x i = 0) :
    hrow x ≤ ∑ i, x i * code y i := by
  let A := ∑ i, x i
  let B := ∑ i, y i
  by_cases ha : A = 0
  · have hx0 (i : I) : x i = 0 :=
      le_antisymm ((single_le_sum (f:=x) (fun j _ => hx j) (mem_univ i)).trans_eq ha) (hx i)
    simp [hrow,hx0,cash]
  have ha' : 0 < A := lt_of_le_of_ne (sum_nonneg (fun i _ => hx i)) (Ne.symm ha)
  have hb : 0 < B := by
    by_contra! hb
    have hy0 (i : I) : y i = 0 :=
      le_antisymm ((single_le_sum (f:=y) (fun j _ => hy j) (mem_univ i)).trans hb) (hy i)
    apply ha
    simp [A,fun i => hs i (hy0 i)]
  have aux (i : I) :
      x i * code x i - x i * code y i ≤ A/B * y i - x i := by
    rcases (hy i).eq_or_lt with hz|hz
    · simp [hs i hz.symm,← hz]
    have h := log_support (hx i) (mul_pos (div_pos ha' hb) hz)
    rw [log_mul (div_ne_zero ha hb.ne') hz.ne',log_div ha hb.ne'] at h
    change x i * (log A - log (x i)) - x i * (log B - log (y i)) ≤ _
    linarith only [h]
  have h := sum_le_sum (s:=univ) (fun i _ => aux i)
  rw [sum_sub_distrib,code_eq,sum_sub_distrib,←mul_sum] at h
  change hrow x - _ ≤ A/B * B - A at h
  rwa [div_mul_cancel₀ _ hb.ne',sub_self,sub_nonpos] at h

theorem hrow_log_card (x : I → ℝ) (hx : ∀ i,0 ≤ x i) :
    hrow x ≤ (∑ i, x i) * log (Fintype.card I) := by
  simpa [code,← sum_mul] using code_bound x (fun _=>1) hx (fun _=>zero_le_one)
    (by simp)

theorem hrow_nonneg (x : I → ℝ) (hx : ∀ i,0 ≤ x i) : 0 ≤ hrow x := by
  rw [←code_eq]
  refine sum_nonneg fun i _ => ?_
  rcases (hx i).eq_or_lt with hz|hz
  · rw [←hz,zero_mul]
  exact mul_nonneg hz.le (sub_nonneg.mpr (log_le_log hz
      (single_le_sum (f:=x) (fun j _ => hx j) (mem_univ i))))

theorem entropy_jensen {μ : Measure X} {x : X → I → ℝ} (h : Rows μ x) :
    H μ x ≤ hrow (fun i => ∫ z, x z i ∂μ) := by
  let y := fun i => ∫ z, x z i ∂μ
  have hy (i) : 0 ≤ y i := integral_nonneg_of_ae (h.nn.mono fun _ hz => hz i)
  have hs (i) : ∀ᵐ z ∂μ, y i = 0 → x z i = 0 := by
    by_cases hi : y i = 0
    · have ha := (integral_eq_zero_iff_of_nonneg_ae (h.nn.mono fun _ hz => hz i)
        (h.int i)).mp hi
      exact ha.mono fun _ hz _ => hz
    · exact ae_of_all _ fun _ hz => (hi hz).elim
  have hu (i) : Integrable (fun z => x z i * code y i) μ :=
    (h.int i).mul_const _
  have hh : H μ x ≤ ∫ z, ∑ i, x z i * code y i ∂μ := by
    refine integral_mono_ae h.cost (integrable_finsetSum _ fun i _ => hu i) ?_
    filter_upwards [h.nn,ae_all_iff.mpr hs] with z hz hz' using code_bound _ y hz hy hz'
  rw [integral_finsetSum _ fun i _ => hu i] at hh
  simp_rw [integral_mul_const] at hh
  exact hh.trans_eq (code_eq y)

#print axioms entropy_jensen
end Response.SATModel.ReverseReport.Cavity
end

/-! Uniform variation comparison using only measurable-event errors
of the two conditional response kernels. -/
noncomputable section
open scoped Classical Topology
open MeasureTheory Filter Finset
namespace Response.SATModel.ReverseReport.Cavity

variable {X I : Type} [MeasurableSpace X] {μ : Measure X}

theorem two_events {u v : X → ℝ} (hu : Integrable u μ) (hv : Integrable v μ)
    {η : ℝ} (h : ∀ s, MeasurableSet s → |(∫ x in s, u x ∂μ) - ∫ x in s, v x ∂μ| ≤ η) :
    (∫ x, |u x - v x| ∂μ) ≤ 2*η := by
  let A := {x | hv.1.mk v x ≤ hu.1.mk u x}
  have hA : MeasurableSet A := measurableSet_le hv.1.measurable_mk hu.1.measurable_mk
  have hw : Integrable (fun z => |u z - v z|) μ := (hu.sub hv).abs
  rw [←integral_add_compl hA hw]
  have h1 : ∫ x in A, |u x-v x| ∂μ = ∫ x in A, u x-v x ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hA,ae_restrict_of_ae hu.1.ae_eq_mk,
      ae_restrict_of_ae hv.1.ae_eq_mk] with x hx h₁ h₂
    exact abs_of_nonneg (sub_nonneg.mpr (by rw [h₁,h₂]; exact hx))
  have h2 : ∫ x in Aᶜ, |u x-v x| ∂μ = ∫ x in Aᶜ, v x-u x ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hA.compl,ae_restrict_of_ae hu.1.ae_eq_mk,
      ae_restrict_of_ae hv.1.ae_eq_mk] with x hx h₁ h₂
    rw [abs_sub_comm]
    exact abs_of_nonneg (sub_nonneg.mpr (by rw [h₁,h₂]; exact le_of_not_ge hx))
  rw [h1,h2,integral_sub hu.integrableOn hv.integrableOn,
    integral_sub hv.integrableOn hu.integrableOn,two_mul]
  exact add_le_add ((abs_le.mp (h A hA)).2) (by linarith only [(abs_le.mp (h _ hA.compl)).1])

variable [Fintype I]
structure Densities (μ : Measure X) (a : I → ℝ) (P : I → Measure X)
    (x : X → I → ℝ) : Prop extends Rows μ x where
  reads : ∀ i s, MeasurableSet s → ∫ z in s,x z i ∂μ = a i * (P i).real s

variable {a : I → ℝ} {P Q : I → Measure X} {x y : X → I → ℝ}

theorem Densities.total_mass (hx : Densities μ a P x) [∀ i,IsProbabilityMeasure (P i)] :
    mass μ x = ∑ i,a i := by
  have h (i : I) : ∫ z, x z i ∂μ = a i := by
    simpa using hx.reads i Set.univ MeasurableSet.univ
  unfold mass
  rw [integral_finsetSum _ (fun i _ => hx.int i)]
  simp_rw [h]

theorem Densities.variation_bound (hx : Densities μ a P x) (hy : Densities μ a Q y)
    [∀ i,IsProbabilityMeasure (P i)] [∀ i,IsProbabilityMeasure (Q i)] (ha : ∀ i,0 ≤ a i) :
    variation μ x y ≤ 2*∑ i,a i*jointEventTV (P i) (Q i) := by
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  apply two_events (hx.int i) (hy.int i)
  intro s hs
  rw [hx.reads i s hs,hy.reads i s hs,←mul_sub,abs_mul,abs_of_nonneg (ha i)]
  exact mul_le_mul_of_nonneg_left (abs_event_le_jointEventTV (P i) (Q i) hs) (ha i)

theorem tv_paid (I : Type) [Fintype I] (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {X : Type} [MeasurableSpace X] {μ : Measure X}
      {a : I → ℝ} {P Q : I → Measure X} {x y : X → I → ℝ},
      (∀ i,IsProbabilityMeasure (P i)) → (∀ i,IsProbabilityMeasure (Q i)) →
      Densities μ a P x → Densities μ a Q y → (∀ i,0 ≤ a i) →
      |H μ x - H μ y| ≤ ε * (∑ i,a i) + C * ∑ i,a i*jointEventTV (P i) (Q i) := by
  obtain ⟨c,hc,h⟩ := hrow_tv I (ε/2) (half_pos he)
  refine ⟨2*c,by positivity,?_⟩
  intro X _ μ a P Q x y hP hQ hx hy ha
  have h₁ := entropy_bound _ _ h hx.toRows hy.toRows
  rw [hx.total_mass,hy.total_mass] at h₁
  exact h₁.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (hx.variation_bound hy ha) hc)).trans_eq (by ring))

def shift (μ ν : Measure X) (x : X → I → ℝ) (z : X) (i : I) :=
  (μ.rnDeriv ν z).toReal * x z i

theorem shift_H {ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : μ ≪ ν)
    (x : X → I → ℝ) : H ν (shift μ ν x) = H μ x := by
  unfold H shift
  simp_rw [hrow_scale]
  exact integral_toReal_rnDeriv_mul h

omit [Fintype I] in
theorem Densities.move {ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hx : Densities μ a P x) (h : μ ≪ ν) : Densities ν a P (shift μ ν x) := by
  refine ⟨⟨?_,fun i => (integrable_toReal_rnDeriv_mul_iff h).mpr (hx.int i)⟩,?_⟩
  · have hh := hx.nn
    rw [←Measure.withDensity_rnDeriv_eq μ ν h,
      ae_withDensity_iff (Measure.measurable_rnDeriv _ _)] at hh
    filter_upwards [hh] with z hz i
    by_cases hn : μ.rnDeriv ν z = 0
    · simp [shift,hn]
    exact mul_nonneg ENNReal.toReal_nonneg (hz hn i)
  · intro i s hs
    exact (setIntegral_toReal_rnDeriv_mul (f:=fun z => x z i) h hs).trans (hx.reads i s hs)

theorem tv_two (I : Type) [Fintype I] (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {X : Type} [MeasurableSpace X] {μ ν : Measure X}
      [IsFiniteMeasure μ] [IsFiniteMeasure ν]
      {a : I → ℝ} {P Q : I → Measure X} {x y : X → I → ℝ},
      (∀ i,IsProbabilityMeasure (P i)) → (∀ i,IsProbabilityMeasure (Q i)) →
      Densities μ a P x → Densities ν a Q y → (∀ i,0 ≤ a i) →
      |H μ x - H ν y| ≤ ε * (∑ i,a i) + C * ∑ i,a i*jointEventTV (P i) (Q i) := by
  obtain ⟨C,hC,h⟩ := tv_paid I ε he
  refine ⟨C,hC,?_⟩
  intro X _ μ ν _ _ a P Q x y hp hq hx hy ha
  have hm : μ ≪ μ+ν := Measure.AbsolutelyContinuous.rfl.add_right ν
  have hn : ν ≪ μ+ν := Measure.AbsolutelyContinuous.rfl.add_right' μ
  rw [←shift_H hm x,←shift_H hn y]
  exact h hp hq (hx.move hm) (hy.move hn) ha

#print axioms tv_two
end Response.SATModel.ReverseReport.Cavity
end

/-! A finite input channel with arbitrary measurable reports.  Use
the sum of the conditional laws only as a dominating measure; all
evaluations may instead use any convenient density representation. -/
noncomputable section
open scoped Classical Topology
open Filter MeasureTheory Finset
namespace Response.SATModel.ReverseReport.Cavity
variable {X I : Type} [MeasurableSpace X] [Fintype I]
def packets (a : I → ℝ) (P : I → Measure X) (z : X) (i : I) :=
  a i * ((P i).rnDeriv (Measure.sum P) z).toReal
def info (a : I → ℝ) (P : I → Measure X) :=
  hrow a - H (Measure.sum P) (packets a P)

variable {a : I → ℝ} {P Q : I → Measure X} [∀ i,IsProbabilityMeasure (P i)]
  [∀ i,IsProbabilityMeasure (Q i)]

theorem packets_read (ha : ∀ i,0 ≤ a i) (P : I → Measure X) [∀ i,IsProbabilityMeasure (P i)] :
    Densities (Measure.sum P) a P (packets a P) := by
  refine ⟨⟨ae_of_all _ fun _ i => mul_nonneg (ha i) ENNReal.toReal_nonneg,?_⟩,?_⟩
  · intro i
    have h : Integrable (fun x => ((P i).rnDeriv (Measure.sum P) x).toReal) (Measure.sum P) :=
      integrableOn_univ.mp (Measure.integrableOn_toReal_rnDeriv (measure_ne_top _ _))
    exact h.const_mul (a i)
  · intro i s hs
    have hi : P i ≪ Measure.sum P := Measure.absolutelyContinuous_of_le (Measure.le_sum _ _)
    unfold packets
    rw [integral_const_mul,Measure.setIntegral_toReal_rnDeriv_eq_withDensity,
      Measure.withDensity_rnDeriv_eq _ _ hi]

theorem info_range (ha : ∀ i,0 ≤ a i) (P : I → Measure X) [∀ i,IsProbabilityMeasure (P i)] :
    0 ≤ info a P ∧ info a P ≤ (∑ i, a i) * Real.log (Fintype.card I) := by
  have h := packets_read ha P
  have ht (i) : ∫ z, packets a P z i ∂Measure.sum P = a i := by
    simpa using h.reads i Set.univ MeasurableSet.univ
  have hl := entropy_jensen h.toRows
  simp_rw [ht] at hl
  have hu : 0 ≤ H (Measure.sum P) (packets a P) :=
    integral_nonneg_of_ae (h.nn.mono fun _ hx => hrow_nonneg _ hx)
  exact ⟨sub_nonneg.mpr hl,(sub_le_self _ hu).trans (hrow_log_card a ha)⟩

theorem info_tv (I : Type) [Fintype I] (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {X : Type} [MeasurableSpace X] (a : I → ℝ)
      (P Q : I → Measure X) [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)],
      (∀ i,0 ≤ a i) →
      |info a P - info a Q| ≤ ε * (∑ i,a i) + C * ∑ i,a i*jointEventTV (P i) (Q i) := by
  obtain ⟨C,hC,h⟩ := tv_two I ε he
  refine ⟨C,hC,?_⟩
  intro X _ a P Q hP hQ ha
  unfold info
  rw [sub_sub_sub_cancel_left,abs_sub_comm]
  exact h hP hQ (packets_read ha P) (packets_read ha Q) ha

#print axioms info_range
#print axioms info_tv
end Response.SATModel.ReverseReport.Cavity
end
