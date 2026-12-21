module

public import SATEnergyFixedWindowRounded
public import SATEnergyWordPortDisintegrate
public import SATEnergyNestedActualWordReads
public import SATEnergyActualCappedRepair
public import SATEnergyFixedWindowSelection
public import SATEnergyFixedWindowOffers
@[expose] public section

/-! Pass from the finite alphabet to the literal signed reports. A report
outside the retained bank loses its bare tree but retains both warning
bits. No union bound in the maximum degree is needed: a fixed transcript
contains only finitely many entering labels and their fibres eventually
become singletons. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 95000
open scoped Classical ENNReal Topology
open MeasureTheory Filter Response.ER Finset Response.SATGraph
namespace Response.SATModel.EnergyBridge.WindowTrace
open CensusReturn
attribute [local instance] listSpace listSingle
variable (d : ℕ)
abbrev World := LiteralEdgeWorld × (Fin 3 → Bool)
abbrev X (d : ℕ) := SignedLiteralEdgeReport d

def nativeMarked (w : World) : AtWordPort (X d) :=
  ⟨actualClauseSignedWord d w, ⟨0,by exact Nat.zero_lt_succ _⟩⟩

theorem nativeMarked_meas : Measurable (nativeMarked d) := by
  let f : (Fin 3 → X d) → AtWordPort (X d) := fun a => ⟨⟨3,a⟩,⟨0,by exact Nat.zero_lt_succ _⟩⟩
  exact (measurable_of_countable f).comp (Measurable.of_eval (fun i : Fin 3 =>
    (signedActualEdgeReport_measurable d).comp
      (((literalFront_rooted_preserving i).measurable.comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd))))

abbrev nativeRoot := Measure.map (nativeMarked d) actualClauseSignedWordBase
theorem base_prob : IsProbabilityMeasure actualClauseSignedWordBase := by
  let : IsProbabilityMeasure rootedClauseWarningLaw := ⟨by
    have h := congrArg (fun μ : Measure BareTriple => μ Set.univ) rootedClauseBare_preserved
    rw [Measure.map_apply measurable_fst MeasurableSet.univ,Set.preimage_univ] at h
    exact h.trans (show clauseBareLaw Set.univ = 1 from measure_univ)⟩
  unfold actualClauseSignedWordBase
  infer_instance

instance native_prob : IsProbabilityMeasure (nativeRoot d) :=
  (Measure.isProbabilityMeasure_map_iff (nativeMarked_meas d).aemeasurable).2 base_prob

def nativeWords : Bool → Measure (CountedReport (X d))
  | false => actualVariableSignedWordLaw d
  | true => actualClauseSignedWordLaw d

abbrev native (pad : X d) :=
  reading pad (nativeRoot d) (fun s => markContinuation (nativeWords d s))

theorem native_read_prob (pad : X d) : ∀ q, IsProbabilityMeasure (native d pad q) := by
  refine reading_prob _ _ _ inferInstance (fun s a => ?_)
  have h : wordSocketLaw (nativeWords d s) = wordSocketLaw (actualVariableSignedWordLaw d) := by
    cases s
    · rfl
    · exact (actualSignedWords_shared_socket d).symm
  let _ : IsFiniteMeasure (wordSocketLaw (nativeWords d s)) := by
    rw [h,actualVariableSigned_socket]
    exact ⟨by rw [_root_.smul_apply,smul_eq_mul,measure_univ,mul_one]; exact
      ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top⟩
  exact markContinuation_probability _ _

variable {Y : Type} [Fintype Y] [Nonempty Y]
  [MeasurableSpace Y] [MeasurableSingletonClass Y]
variable {φ : LiteralEdgeReport d → Y}

omit [Nonempty Y] in
theorem native_root_ge (hφ : Measurable φ) (p : AtWordPort (X d)) :
    nativeRoot d {p} ≤ trueRoot d hφ {projectWordPort (projectActualSymbol d φ) p} := by
  let _ := base_prob
  let _ : IsFiniteMeasure (cutActualClauseLaw d φ) := cutActualClauseLaw_finite d φ
  let _ : MeasurableSingletonClass (CountedReport (Bool × Y)) := countedReport_singleton
  by_cases h : (nativeMarked d ⁻¹' {p}).Nonempty
  · obtain ⟨w,hw⟩ := h
    change nativeMarked d w = p at hw
    subst p
    let W : ExactClauseWord (Bool × Y) :=
      ⟨⟨rawRead (projectActualSymbol d φ) (actualClauseSignedWord d w),le_rfl⟩,rfl⟩
    have hsub : nativeMarked d ⁻¹' {nativeMarked d w} ⊆
        actualClauseSignedWord d ⁻¹' (rawRead (projectActualSymbol d φ) ⁻¹' {W.val.val}) := by
      intro v hv
      exact congrArg (fun z : AtWordPort (X d) => rawRead (projectActualSymbol d φ) z.1)
        (show nativeMarked d v = nativeMarked d w from hv)
    change nativeRoot d {nativeMarked d w} ≤ trueRoot d hφ {rootMark W}
    apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
    change (nativeRoot d {nativeMarked d w}).toReal ≤ (trueRoot d hφ).real {rootMark W}
    rw [draw_point,Probe.avg]
    apply le_trans _ (Finset.single_le_sum
      (f := fun i => (trueRootWeights d hφ).w i * (if rootMark i = rootMark W then (1:ℝ) else 0))
      (fun i _ => mul_nonneg ((trueRootWeights d hφ).nonneg i) (by split <;> norm_num))
      (Finset.mem_univ W))
    rw [ite_eq_left (rfl : rootMark W = rootMark W),mul_one]
    change _ ≤ boundedWordFrequency (cutActualClauseLaw d φ) 3 W.val / Boundary.density
    rw [boundedWordFrequency_at_real_atom]
    unfold cutActualClauseLaw actualClauseSignedWordLaw nativeRoot
    rw [Measure.map_apply (nativeMarked_meas d) (measurableSet_singleton _),
      Measure.map_apply (rawRead_meas (projectActualSymbol_measurable d hφ)) (measurableSet_singleton _),
      _root_.smul_apply,smul_eq_mul,
      Measure.map_apply (actualClauseSignedWord_measurable d)
        ((rawRead_meas (projectActualSymbol_measurable d hφ)) (measurableSet_singleton _)),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal Boundary.density_pos.le,
      mul_div_cancel_left₀ _ Boundary.density_pos.ne']
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
  · rw [nativeRoot,Measure.map_apply (nativeMarked_meas d) (measurableSet_singleton _),
      Set.not_nonempty_iff_eq_empty.mp h,measure_empty]
    exact bot_le


/-- One choice of clocks and cap sequence works before taking any
of the population limits. -/
theorem capped_failure_small {η : ℝ} (hη : 0 < η) :
    ∃ (δ : UnitInterval) (caps : List ℕ), 0 < δ.val ∧
      (actualRootClockLaw δ).real (cappedRootFailure caps) < η := by
  obtain ⟨δ,hδ,L,hL⟩ := actualRootFailure_arbitrarily_small (half_pos hη)
  obtain ⟨caps,_,hc⟩ := cappedRootFailure_le δ L (ENNReal.ofReal_pos.mpr (half_pos hη))
  refine ⟨δ,caps,hδ,?_⟩
  have hs := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨measure_ne_top _ _,ENNReal.ofReal_ne_top⟩) hc.le
  rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (half_pos hη).le] at hs
  exact lt_of_le_of_lt hs ((add_lt_add_left hL _).trans_eq (add_halves _))

#print axioms capped_failure_small
#print axioms native_root_ge
end Response.SATModel.EnergyBridge.WindowTrace
end

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 90000
open scoped Classical ENNReal Topology
open MeasureTheory Filter Response.ER Finset Response.SATGraph
namespace Response.SATModel.EnergyBridge.WindowTrace
open CensusReturn
attribute [local instance] listSpace listSingle
variable (d : ℕ) (e : LiteralEdgeReport d ↪ ℕ)

abbrev keep (m : ℕ) := projectActualSymbol d (keepReport d e m)

theorem keep_isolates (x : X d) :
    ∀ᶠ m : ℕ in atTop, ∀ y, keep d e m y = keep d e m x → y = x := by
  filter_upwards [eventually_gt_atTop (e x.2)] with m hm y hy
  have hs : y.1 = x.1 := congrArg (fun z : Bool × Payload m => z.1) hy
  have hc := congrArg (fun z : Bool × Payload m => z.2.1.val) hy
  simp only [keep,projectActualSymbol,Prod.map,keepReport,hm,dite_true] at hc
  apply Prod.ext hs
  apply e.injective
  by_cases h : e y.2 < m
  · rw [dite_eq_left h] at hc
    exact Nat.succ.inj hc
  · rw [dite_eq_right h] at hc
    exact False.elim (Nat.succ_ne_zero _ hc.symm)

def unkeep (pad : X d) (m : ℕ) (z : Bool × Payload m) : X d :=
  (z.1, (if h : ∃ x, keep d e m x = z then h.choose else pad).2.1,z.2.2)

theorem unkeep_flags (pad : X d) (m : ℕ) (z : Bool × Payload m) :
    (unkeep d e pad m z).1 = z.1 ∧ (unkeep d e pad m z).2.2 = z.2.2 :=
  ⟨rfl,rfl⟩

theorem unkeep_keep (pad x : X d) : ∀ᶠ m : ℕ in atTop, unkeep d e pad m (keep d e m x) = x := by
  filter_upwards [keep_isolates d e x] with m hm
  have hh : ∃ y, keep d e m y = keep d e m x := ⟨x,rfl⟩
  unfold unkeep
  rw [dite_eq_left hh,hm _ hh.choose_spec]
  rfl

abbrev letterTarget (pad : X d) (m : ℕ) :=
  target d (keep_meas d e m) (keep d e m pad)

theorem letter_lower (pad : X d) (q : Queue (X d)) (p : AtWordPort (X d)) :
    ∀ᶠ m : ℕ in atTop, native d pad q {p} ≤
      letterTarget d e pad m (castQueue (keep d e m) q) {projectWordPort (keep d e m) p} := by
  match q with
  | none => exact Eventually.of_forall fun m => native_root_ge d (keep_meas d e m) p
  | some [] =>
    refine Eventually.of_forall fun m => ?_
    change Measure.dirac (defaultWordPort pad) {p} ≤
      Measure.dirac (defaultWordPort (keep d e m pad)) {projectWordPort (keep d e m) p}
    by_cases h : defaultWordPort pad = p
    · subst p
      change _ ≤ Measure.dirac _ {defaultWordPort (keep d e m pad)}
      simp
    · simp [Measure.dirac_apply' _ (measurableSet_singleton _),Set.indicator,h]
  | some ((s,a,_)::_) =>
    filter_upwards [keep_isolates d e a] with m hm
    have h := map_mark_ge (keep d e m) (nativeWords d s) a hm p
    cases s <;> exact h

theorem letter_tv (pad : X d) (r : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ E : Set (List (AtWordPort (X d))),
      |(complete (letterTarget d e pad m) r none).real
        (List.map (projectWordPort (unkeep d e pad m)) ⁻¹' E) -
       (complete (native d pad) r none).real E| < ε :=
  decoded_tv (keep d e) _ (letterTarget d e pad) (unkeep d e pad) (native_read_prob d pad)
    (fun m => target_prob d (keep_meas d e m) (keep d e m pad))
    (letter_lower d e pad) (unkeep_keep d e pad) r he

#print axioms letter_tv
end Response.SATModel.EnergyBridge.WindowTrace
end

/-! Uniform comparison for every finite bank of clock tests, chosen
even after the factory size has been fixed. All quantifiers over test
banks are *inside* the factory witnesses; their size need not be bounded
in terms of the depth, radius, support bank or desired accuracy. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 90000
open scoped Classical ENNReal Topology
open MeasureTheory Filter Response.ER Finset Response.SATGraph
namespace Response.SATModel.EnergyBridge.WindowTrace
open CensusReturn
attribute [local instance] listSpace listSingle

variable (d : ℕ) (e : LiteralEdgeReport d ↪ ℕ) (pad : X d) (r : ℕ)

def decodedInteger (m D N : ℕ) : Measure (List (AtWordPort (X d))) :=
  Measure.map (List.map (projectWordPort (unkeep d e pad m)))
    (complete (integer d D (keepReport d e m) (keep d e m pad) N) r none)

def UniformBankBound {Z : Type} [MeasurableSpace Z] (P Q : Measure Z) (ε : ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] (μ : Probe.Law I) (read : I → Set Z),
    Probe.avg μ (fun i => P.real (read i)) ≤ Probe.avg μ (fun i => Q.real (read i)) + ε

theorem all_banks (T : Finset Shape) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ D : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      ∃ (hm : NeZero (integerMacroCount (typedCeil N (actualClWordRates d (keepReport d e m)))))
        (hSlack : ActualProfileSlack d D N (keepReport d e m)),
        letI := hm
        (∀ a ∈ T, 0 < degree a → ∀ᶠ t : ℕ in atTop,
          (fittedPaperFactoryOfActualProjection d D N (keep_meas d e m) hSlack).short t a ≤ ε) ∧
        UniformBankBound (decodedInteger d e pad r m D N)
          (complete (native d pad) r none) ε := by
  filter_upwards [letter_tv d e pad r (half_pos he)] with m hletter
  filter_upwards [joint_selection d (keep_meas d e m) (keep d e m pad) r (half_pos he) T] with D hD
  filter_upwards [hD] with N hN
  obtain ⟨hm,hSlack,hshort,happrox⟩ := hN
  refine ⟨hm,hSlack,?_,?_⟩
  · intro a ha hp
    filter_upwards [hshort a ha hp] with t ht
    exact ht.trans (half_le_self he.le)
  · intro I _ μ read
    refine bank_bound _ _ ?_ μ read
    intro E
    let pull := List.map (projectWordPort (unkeep d e pad m)) ⁻¹' E
    specialize happrox pull
    specialize hletter E
    rw [Measure.real,decodedInteger,Measure.map_apply (measurable_of_countable _) (show MeasurableSet E from trivial)]
    exact lt_of_le_of_lt (abs_sub_le _ ((complete (letterTarget d e pad m) r none).real pull) _)
      ((add_lt_add happrox hletter).trans_eq (add_halves _))

#print axioms all_banks
end Response.SATModel.EnergyBridge.WindowTrace
end

/-! The two offers must cover the same factory, not merely be
individually satisfiable. This intersection lemma leaves only the
transport from the clock bank and the uniform fixed-law fee. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 90000
open scoped Classical ENNReal Topology
open MeasureTheory Filter Response.ER Finset Response.SATGraph
namespace Response.SATModel.EnergyBridge.WindowTrace
open CensusReturn Boundary
attribute [local instance] listSpace listSingle

def RepairOffer : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in atTop, ∀ (e : LiteralEdgeReport d ↪ ℕ) (pad : X d),
    ∃ (r : ℕ) (η : ℝ), 0 < η ∧
    ∀ᶠ m : ℕ in atTop, ∀ᶠ D : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      ∀ (hm : NeZero (MacroN d e m N)) (hs : ActualProfileSlack d D N (keepReport d e m)),
        letI := hm
        UniformBankBound (decodedInteger d e pad r m D N)
          (complete (native d pad) r none) η →
        ∀ᶠ t : ℕ in atTop, (factory d e m D N hs).repairs t ≤ ε

theorem realization_of_offers (hR : RepairOffer) (hP : PriceOffer) : Realization 0 := by
  intro ε he T
  obtain ⟨d,hR,hP⟩ := ((hR ε he).and (hP ε he)).exists
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat (LiteralEdgeReport d)
  let e : LiteralEdgeReport d ↪ ℕ := ⟨f,hf⟩
  obtain ⟨p⟩ := nonempty_of_isProbabilityMeasure (nativeRoot d)
  let pad := p.1.2 p.2
  obtain ⟨r,η,hη,hR⟩ := hR e pad
  obtain ⟨m,hA,hR,hP⟩ := ((all_banks d e pad r T (lt_min he hη)).and (hR.and (hP e))).exists
  obtain ⟨D,hA,hR,hP⟩ := (hA.and (hR.and hP)).exists
  obtain ⟨N,⟨hm,hs,hshort,hbank⟩,hR,hP⟩ := (hA.and (hR.and hP)).exists
  let _ := hm
  refine ⟨factory d e m D N hs,hR hm hs ?_,?_,hP hm hs⟩
  · intro I _ μ read
    exact (hbank I μ read).trans (by gcongr; exact min_le_right _ _)
  · intro a ha hp
    filter_upwards [hshort a ha hp] with t ht
    exact ht.trans (min_le_left _ _)

#print axioms realization_of_offers
end Response.SATModel.EnergyBridge.WindowTrace
end


/-! Separate the geometric clock transport from its tolerance accounting.
The finite clock bank can depend on N: only the probability of the query
after averaging over that bank must agree on the native window. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 90000
open scoped Classical ENNReal Topology
open MeasureTheory Filter Response.ER Finset Response.SATGraph
namespace Response.SATModel.EnergyBridge.WindowTrace
open CensusReturn Boundary
attribute [local instance] listSpace listSingle

abbrev PlainWindow (d : ℕ) := List (AtWordPort (X d))

def ClockTransport : Prop :=
  ∀ (δ : UnitInterval) (_ : 0 < δ.val) (caps : List ℕ) (η : ℝ) (_ : 0 < η),
    ∀ᶠ d : ℕ in atTop, ∀ (e : LiteralEdgeReport d ↪ ℕ) (pad : X d),
    let r := 2*caps.sum + 2
    ∀ᶠ m : ℕ in atTop, ∀ᶠ D : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      ∀ (hm : NeZero (MacroN d e m N)) (hs : ActualProfileSlack d D N (keepReport d e m)),
        letI := hm
        ∃ (I : Type) (inst : Fintype I), letI := inst; ∃ (μ : Probe.Law I) (read : I → Set (PlainWindow d)),
          (∀ᶠ t : ℕ in atTop, (factory d e m D N hs).repairs t ≤ (density+1) *
            (Probe.avg μ (fun i => (decodedInteger d e pad r m D N).real (read i)) + η)) ∧
          Probe.avg μ (fun i => (complete (native d pad) r none).real (read i)) ≤
            (actualRootClockLaw δ).real (cappedRootFailure caps) + η

theorem transport_to_repairs (h : ClockTransport) : RepairOffer := by
  intro ε he
  have hd : 0 < density + 1 := by have := density_pos; positivity
  let η := ε / (density + 1) / 4
  have hη : 0 < η := div_pos (div_pos he hd) (by norm_num)
  obtain ⟨δ,caps,hδ,hcaps⟩ := capped_failure_small hη
  filter_upwards [h δ hδ caps η hη] with d hD
  intro e pad
  refine ⟨2*caps.sum+2,η,hη,?_⟩
  filter_upwards [hD e pad] with m hm
  filter_upwards [hm] with D hD'
  filter_upwards [hD'] with N hN
  intro hne hs
  let _ := hne
  intro hbank
  obtain ⟨I,inst,μ,read,hf,hp⟩ := hN hne hs
  let _ := inst
  filter_upwards [hf] with t ht
  apply ht.trans
  apply (mul_le_mul_of_nonneg_left ((add_le_add_left
    ((hbank I μ read).trans (add_le_add_left hp η)) η)) hd.le).trans
  rw [← le_div_iff₀' hd]
  change _ ≤ ε / (density+1)
  dsimp only [η] at hcaps ⊢
  linarith only [hcaps]

theorem realization_of_transport (h : ClockTransport) (p : PriceOffer) : Realization 0 :=
  realization_of_offers (transport_to_repairs h) p

#print axioms realization_of_transport
end Response.SATModel.EnergyBridge.WindowTrace
