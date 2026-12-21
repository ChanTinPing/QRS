module

public import SATEnergyPriceCompact
public import SATEnergyRoundedProjectedAtomDraft
public import SATEnergyRedrawGarden
public import SATReverseActualEntropyTail
@[expose] public section

/-! The actual retained colour marginal in the inseparable macro.
No approximation in total variation on a hidden history is needed:
clause counts alone determine each retained coordinate. -/
noncomputable section
open scoped Classical ENNReal Topology
open Finset Filter MeasureTheory Response.ER Response.ER.Probe Response.SATGraph
namespace Response.SATModel.EnergyBridge.WindowTrace
open ReverseReport Boundary CensusReturn
set_option Elab.async false
set_option maxHeartbeats 185000
variable {d : ℕ} (e : LiteralEdgeReport d ↪ ℕ)

theorem encode_neq_zero {m : ℕ} {j k : SignedLiteralEdgeReport d}
    (hj : e j.2 < m) (h : encode e m k = encode e m j) : k = j := by
  by_cases hk : e k.2 < m
  · exact encode_inj _ hk hj h
  have ht := congrArg (fun a : Bool × Payload m => a.2.1.val) h
  simp only [encode,keepReport,dite_eq_left hj,dite_eq_right hk,Fin.val_zero] at ht
  omega

theorem encoded_socket {m : ℕ} {j : SignedLiteralEdgeReport d} (hj : e j.2 < m) :
    ∑ t, actualClWordRates d (keepReport d e m) t *
       (finitePortCount (exactClauseWord t) (encode e m j) : ℝ) =
      3 * density * (signedActualEdgeLaw d).real {j} := by
  let φ := keepReport d e m
  have hφ := keep_meas d e m
  let ν := cutActualClauseLaw d φ
  let _ : IsFiniteMeasure ν := cutActualClauseLaw_finite d φ
  have hh := exactClauseSocket_read_mass ν (cutActualClause_exact_degree d hφ) (encode e m j)
  refine hh.symm.trans ?_
  have hs : projectActualSymbol d φ ⁻¹' {encode e m j} = {j} := by
    ext k
    exact ⟨fun h => encode_neq_zero _ hj h, fun h => by cases h; rfl⟩
  have hf := projectActualSymbol_measurable d hφ
  unfold Measure.real
  dsimp only [ν,cutActualClauseLaw]
  rw [wordSocketLaw_project hf,actualClauseSigned_socket,
    Measure.map_apply hf (measurableSet_singleton _),hs,_root_.smul_apply,smul_eq_mul,
    ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal density_pos.le]
  norm_num

def column (j : SignedLiteralEdgeReport d) (m N : ℕ) : ℝ :=
  (↑(∑ t, typedCeil N (actualClWordRates d (keepReport d e m)) t *
      finitePortCount (exactClauseWord t) (encode e m j)) : ℝ) / ↑(MacroN d e m N * 3)

theorem column_limit {m : ℕ} {j : SignedLiteralEdgeReport d} (hj : e j.2 < m) :
    Tendsto (column e j m) atTop (𝓝 ((signedActualEdgeLaw d).real {j})) := by
  let c := actualClWordRates d (keepReport d e m)
  let n := fun t => finitePortCount (exactClauseWord t) (encode e m j)
  have hu := (actualProjected_population_limits d 1 (keep_meas d e m)).2.1
  have hs : Tendsto (fun N : ℕ => ∑ t, ((typedCeil N c t : ℝ)/N) * n t)
      atTop (𝓝 (3*density*(signedActualEdgeLaw d).real {j})) := by
    rw [← encoded_socket e hj]
    exact tendsto_finsetSum _ fun t _ =>
      (typed_ceil_density c t ENNReal.toReal_nonneg).mul_const _
  have hzn : density * 3 ≠ 0 := by have := density_pos; positivity
  have ht := hs.div (hu.mul_const 3) hzn
  rw [show 3*density*(signedActualEdgeLaw d).real {j} / (density*3) =
    (signedActualEdgeLaw d).real {j} by rw [mul_comm 3,mul_div_cancel_left₀ _ hzn]] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  change (∑ t, ((typedCeil N c t : ℝ)/N) * n t) / ((MacroN d e m N:ℝ) / N * 3) =
    (↑(∑ t,typedCeil N c t * n t) : ℝ) / ↑(MacroN d e m N * 3)
  simp only [div_mul_eq_mul_div,← sum_div,Nat.cast_sum,Nat.cast_mul,Nat.cast_ofNat]
  exact div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr hN.ne') _ _

theorem cutoff_event {P : ℕ → ℕ → Prop}
    (h : ∀ᶠ m : ℕ in atTop, ∀ᶠ N : ℕ in atTop, P m N) :
    ∀ᶠ z in threeCutoff, P z.1 z.2.2 := by
  rw [threeCutoff,eventually_curry_iff]
  filter_upwards [h] with m hm
  rw [eventually_curry_iff]
  exact Eventually.of_forall fun _ => hm

theorem cutoff_limit (f : ℕ → ℕ → ℝ) (a : ℝ)
    (h : ∀ᶠ m : ℕ in atTop, Tendsto (f m) atTop (𝓝 a)) :
    Tendsto (fun z : ℕ × ℕ × ℕ => f z.1 z.2.2) threeCutoff (𝓝 a) := by
  rw [tendsto_def]
  intro s hs
  exact cutoff_event (P:=fun m N => f m N ∈ s) (h.mono fun _ hm => hm.eventually hs)

theorem column_filter (j : SignedLiteralEdgeReport d) :
    Tendsto (fun z : ℕ × ℕ × ℕ => column e j z.1 z.2.2) threeCutoff
      (𝓝 ((signedActualEdgeLaw d).real {j})) :=
  cutoff_limit (column e j) _ ((eventually_gt_atTop (e j.2)).mono fun _ hm => column_limit e hm)

theorem macro_filter :
    Tendsto (fun z : ℕ × ℕ × ℕ => (MacroN d e z.1 z.2.2:ℝ) / z.2.2)
      threeCutoff (𝓝 density) :=
  cutoff_limit (fun m N => (MacroN d e m N:ℝ)/N) density
    (Eventually.of_forall fun m => (actualProjected_population_limits d 1 (keep_meas d e m)).2.1)

#print axioms column_filter
#print axioms macro_filter
end Response.SATModel.EnergyBridge.WindowTrace
end

/-! Weak convergence on the countable cube retains exactly the true
signed edge prior, including its zero-mass cells. -/
noncomputable section
open scoped Classical ENNReal Topology
open Finset Filter MeasureTheory Response.ER Response.ER.Probe Response.SATGraph
namespace Response.SATModel.EnergyBridge.WindowTrace
open ReverseReport Boundary CensusReturn
set_option Elab.async false
set_option maxHeartbeats 240000
variable {d : ℕ} {e : LiteralEdgeReport d ↪ ℕ}

theorem live_mass {Y : Type} [Fintype Y] {u : ℕ} [NeZero u]
    (l : Ports u → Bool × Y)
    (P : LiveMacroColour (baseColour l) → Prop) [DecidablePred P]
    (a : Bool × Y) (ha : ∀ x, P x ↔ x.val = a) :
    (∑ x ∈ univ.filter P, (push (Probe.uniform (Fin (u*3))) (live l)).w x) =
      (Nat.card {i // l i = a} : ℝ) / ↑(u * 3) := by
  let g := fun x => if P x then (1:ℝ) else 0
  have hg : (∑ x ∈ univ.filter P, (push (Probe.uniform (Fin (u*3))) (live l)).w x) =
      avg (push (Probe.uniform (Fin (u*3))) (live l)) g := by simp [avg,g,mul_ite,sum_filter]
  have he : Nat.card {i // P (live l i)} = Nat.card {i // l i = a} :=
    Nat.card_congr (Equiv.subtypeEquiv finProdFinEquiv.symm (fun i => ha (live l i)))
  rw [hg,avg_push,← he,Nat.card_eq_fintype_card,Fintype.card_subtype]
  exact (uniform_indicator_mass (fun i => P (live l i))).trans (by rw [Fintype.card_fin])

theorem Size.prior_eq (x : Size e) (j : SignedLiteralEdgeReport d) (hj : e j.2 < x.m) :
    fibreWeight x.letter x.F.sampler.p.w (some j) = column e j x.m x.N := by
  let s := fittedFrame d x.D x.N (keep_meas d e x.m) x.hs
  have h₁ : ∀ a : s.colours, decode e a.val = some j ↔ a.val = encode e x.m j := by
    intro a
    rw [decode_eq,and_iff_right hj,eq_comm]
  have h₂ := live_mass s.l (fun a => decode e a.val = some j) (encode e x.m j) h₁
  refine Eq.trans h₂ ?_
  let c := typedCeil x.N (actualClWordRates d (keepReport d e x.m))
  exact congrArg (fun n : ℕ => (n:ℝ) / ↑(MacroN d e x.m x.N * 3))
    (clauseTableColour_count c exactClauseWord (fun t => t.property) (encode e x.m j))

variable {F : Filter (Witness e)} [NeBot F] {Γ : SignedReports d}

theorem price_bary (hk : Tendsto Witness.key F threeCutoff) (hr : Tendsto Witness.reports F (𝓝 Γ))
    (s : Bool) (j : SignedLiteralEdgeReport d) :
    posteriorBarycentre (Γ s : Measure _) j = signedActualEdgeLaw d {j} := by
  have hμ : Tendsto (fun w : Witness e => w.reports s) F (𝓝 (Γ s)) :=
    tendsto_pi_nhds.mp hr s
  have h₁ : Tendsto (fun w : Witness e => posteriorBarycentre (w.reports s : Measure _) j) F
      (𝓝 (posteriorBarycentre (Γ s : Measure _) j)) :=
    (ProbabilityMeasure.continuous_lintegral_continuousMap
      (compactPosteriorCoeff j)).continuousAt.tendsto.comp hμ
  have h₂ := ENNReal.tendsto_ofReal ((column_filter e j).comp hk)
  let _ : IsProbabilityMeasure (signedActualEdgeLaw d) :=
    (Measure.isProbabilityMeasure_map_iff (signedActualEdgeReport_measurable d).aemeasurable).2 inferInstance
  rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] at h₂
  refine tendsto_nhds_unique h₁ (h₂.congr' ?_)
  have hm : ∀ᶠ z in threeCutoff, e j.2 < z.1 :=
    cutoff_event (P:=fun m _ => e j.2 < m)
      ((eventually_gt_atTop (e j.2)).mono fun _ h => Eventually.of_forall fun _ => h)
  filter_upwards [hk.eventually hm] with w hw
  exact Eq.trans (congrArg ENNReal.ofReal (w.toSize.prior_eq j hw).symm)
    (cut_bary _ _ _ w.bary (!s) j).symm

#print axioms price_bary
end Response.SATModel.EnergyBridge.WindowTrace
end

noncomputable section
open scoped Classical ENNReal Topology
open Finset Filter MeasureTheory Response.ER Response.ER.Probe Response.SATGraph
namespace Response.SATModel.EnergyBridge.WindowTrace
open ReverseReport Boundary CensusReturn
set_option Elab.async false
set_option maxHeartbeats 185000
variable {d : ℕ} (e : LiteralEdgeReport d ↪ ℕ)


theorem projected_socket (m : ℕ) (a : Bool × Payload m) :
    ∑ t, actualClWordRates d (keepReport d e m) t *
       (finitePortCount (exactClauseWord t) a : ℝ) =
      3 * density * ((signedActualEdgeLaw d).map (encode e m)).real {a} := by
  let φ := keepReport d e m
  have hφ := keep_meas d e m
  let ν := cutActualClauseLaw d φ
  let _ : IsFiniteMeasure ν := cutActualClauseLaw_finite d φ
  have hh := exactClauseSocket_read_mass ν (cutActualClause_exact_degree d hφ) a
  refine hh.symm.trans ?_
  have hf := projectActualSymbol_measurable d hφ
  unfold Measure.real
  dsimp only [ν,cutActualClauseLaw]
  rw [wordSocketLaw_project hf,actualClauseSigned_socket,
    Measure.map_smul _ hf.aemeasurable,_root_.smul_apply,smul_eq_mul,
    ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal density_pos.le]
  norm_num [projectActualSymbol,encode]
  exact Or.inl rfl

def rawColumn (m : ℕ) (a : Bool × Payload m) (N : ℕ) : ℝ :=
  (↑(∑ t, typedCeil N (actualClWordRates d (keepReport d e m)) t *
      finitePortCount (exactClauseWord t) a) : ℝ) / ↑(MacroN d e m N * 3)

theorem rawColumn_limit (m : ℕ) (a : Bool × Payload m) :
    Tendsto (rawColumn e m a) atTop (𝓝 (((signedActualEdgeLaw d).map (encode e m)).real {a})) := by
  let c := actualClWordRates d (keepReport d e m)
  let n := fun t => finitePortCount (exactClauseWord t) a
  have hu := (actualProjected_population_limits d 1 (keep_meas d e m)).2.1
  have hs : Tendsto (fun N : ℕ => ∑ t, ((typedCeil N c t : ℝ)/N) * n t)
      atTop (𝓝 (3*density*((signedActualEdgeLaw d).map (encode e m)).real {a})) := by
    rw [← projected_socket e m a]
    exact tendsto_finsetSum _ fun t _ =>
      (typed_ceil_density c t ENNReal.toReal_nonneg).mul_const _
  have hzn : density * 3 ≠ 0 := by have := density_pos; positivity
  have ht := hs.div (hu.mul_const 3) hzn
  rw [show 3*density*((signedActualEdgeLaw d).map (encode e m)).real {a} / (density*3) =
    ((signedActualEdgeLaw d).map (encode e m)).real {a} by rw [mul_comm 3,mul_div_cancel_left₀ _ hzn]] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  change (∑ t, ((typedCeil N c t : ℝ)/N) * n t) / ((MacroN d e m N:ℝ) / N * 3) =
    (↑(∑ t,typedCeil N c t * n t) : ℝ) / ↑(MacroN d e m N * 3)
  simp only [div_mul_eq_mul_div,← sum_div,Nat.cast_sum,Nat.cast_mul,Nat.cast_ofNat]
  exact div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr hN.ne') _ _


theorem actualEntropy_of_finite {X : Type} [Fintype X] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] :
    (countableEntropy μ).toReal = ∑ x, -(μ.real {x} * Real.log (μ.real {x})) := by
  rw [countableEntropy,tsum_fintype,ENNReal.toReal_sum]
  · apply sum_congr rfl
    intro i _
    have h : μ.real {i} ≤ 1 := measureReal_le_one
    rw [countableInformation,ENNReal.toReal_mul]
    have hn : 0 ≤ -Real.log (μ {i}).toReal :=
      neg_nonneg.mpr (Real.log_nonpos ENNReal.toReal_nonneg h)
    rw [ENNReal.toReal_ofReal hn,mul_neg]
    rfl
  · exact fun i _ => ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top

def rawEntropy (m N : ℕ) : ℝ :=
  ∑ a : Bool × Payload m, -(rawColumn e m a N * Real.log (rawColumn e m a N))

theorem rawEntropy_limit (m : ℕ) :
    Tendsto (rawEntropy e m) atTop
      (𝓝 (countableEntropy ((signedActualEdgeLaw d).map (encode e m))).toReal) := by
  let h : Measurable (encode e m) := measurable_of_countable _
  let _ : IsProbabilityMeasure (signedActualEdgeLaw d) :=
    (Measure.isProbabilityMeasure_map_iff (signedActualEdgeReport_measurable d).aemeasurable).2
      inferInstance
  let _ : IsProbabilityMeasure ((signedActualEdgeLaw d).map (encode e m)) :=
    (Measure.isProbabilityMeasure_map_iff h.aemeasurable).2 inferInstance
  rw [actualEntropy_of_finite]
  exact tendsto_finsetSum _ fun a _ =>
    (Real.continuous_mul_log.continuousAt.tendsto.comp (rawColumn_limit e m a)).neg

theorem rawEntropy_bound {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ z in threeCutoff, rawEntropy e z.1 z.2.2 ≤
      (countableEntropy (signedActualEdgeLaw d)).toReal + ε := by
  let _ : IsProbabilityMeasure (signedActualEdgeLaw d) :=
    (Measure.isProbabilityMeasure_map_iff (signedActualEdgeReport_measurable d).aemeasurable).2
      inferInstance
  apply cutoff_event (P:=fun m N => rawEntropy e m N ≤
    (countableEntropy (signedActualEdgeLaw d)).toReal + ε)
  apply Eventually.of_forall
  intro m
  have hh := ENNReal.toReal_mono (signedActualEdgeEntropy_finite d)
    (countableEntropy_map_le (signedActualEdgeLaw d) (show Measurable (encode e m)
      from measurable_of_countable _))
  exact (rawEntropy_limit e m).eventually (ge_mem_nhds (hh.trans_lt (lt_add_of_pos_right _ he)))

#print axioms rawEntropy_bound
end Response.SATModel.EnergyBridge.WindowTrace
end

noncomputable section
open scoped Classical ENNReal Topology
open Finset Filter MeasureTheory Response.ER Response.ER.Probe Response.SATGraph
namespace Response.SATModel.EnergyBridge.WindowTrace
open ReverseReport Boundary CensusReturn

def symbolTax {A : Type} [Fintype A] (p : Probe.Law A) :=
  ∑ x, p.w x * -Real.log (p.w x)

theorem tax_image {A Y : Type} [Fintype A] [Fintype Y] (p : Probe.Law A) (g : A → Y)
    (hg : Function.Injective g) (q : Y → ℝ)
    (hq : ∀ y, (∑ x ∈ univ.filter (fun x => g x = y), p.w x) = q y) :
    symbolTax p = ∑ y, -(q y * Real.log (q y)) := by
  unfold symbolTax
  rw [← sum_fiberwise_of_maps_to (s:=univ) (t:=univ) (g:=g) (fun i _ => mem_univ (g i))]
  apply sum_congr rfl
  intro y _
  rw [←hq y]
  by_cases h : ∃ x, g x = y
  · obtain ⟨x,rfl⟩ := h
    simp only [sum_filter,hg.eq_iff,sum_ite_eq',mem_univ,ite_true,mul_neg]
  · simp only [sum_filter,not_exists.mp h,ite_false,sum_const_zero,zero_mul,neg_zero]

set_option maxHeartbeats 350000
variable {d : ℕ} {e : LiteralEdgeReport d ↪ ℕ}

theorem live_tax {Y : Type} [Fintype Y] {u : ℕ} [NeZero u]
    (l : Ports u → Bool × Y) (q : Bool × Y → ℝ)
    (h : ∀ a, (Nat.card {i // l i = a} : ℝ) / ↑(u * 3) = q a) :
    symbolTax (push (Probe.uniform (Fin (u*3))) (live l)) =
      ∑ a, -(q a * Real.log (q a)) :=
  tax_image _ (fun x => x.val) Subtype.val_injective q
    (fun a => (@live_mass Y _ u _ l (fun b => b.val = a) (fun _ => Classical.propDecidable _) a (fun _ => Iff.rfl)).trans (h a))

theorem Size.tax_eq (x : Size e) :
    symbolTax x.F.sampler.p = rawEntropy e x.m x.N := by
  let s := fittedFrame d x.D x.N (keep_meas d e x.m) x.hs
  refine live_tax s.l (fun a => rawColumn e x.m a x.N) (fun a => ?_)
  let c := typedCeil x.N (actualClWordRates d (keepReport d e x.m))
  exact congrArg (fun n : ℕ => (n:ℝ) / ↑(MacroN d e x.m x.N * 3))
    (clauseTableColour_count c exactClauseWord (fun t => t.property) a)

theorem tax_usc {F : Filter (Witness e)} (hk : Tendsto Witness.key F threeCutoff)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ w in F, symbolTax w.toSize.F.sampler.p ≤
      (countableEntropy (signedActualEdgeLaw d)).toReal + ε := by
  filter_upwards [hk.eventually (rawEntropy_bound e he)] with x hx
  rw [Size.tax_eq]
  exact hx

#print axioms tax_usc
end Response.SATModel.EnergyBridge.WindowTrace
end

