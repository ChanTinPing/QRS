module

public import SATEnergyActualClauseProductLimit
public import SATEnergyActualVariableVectorLimit
public import SATEnergyActualCylinderStep
@[expose] public section

/-! Put back the arity and the accepted marked word. A fixed test on
the entire depth-zero marked word includes all signs, warnings and the
entry address. It costs no extra modulus in the L1 argument. -/
noncomputable section
open scoped Classical ENNReal BigOperators Topology
open MeasureTheory Finset Filter
namespace Response.SATModel.EnergyBridge
set_option maxHeartbeats 500000
set_option maxRecDepth 4000

abbrev UnitProbe := SignedLiteralStream → Set.Icc (0:ℝ) 1

def atDepth (n : ℕ) (child : WordCylinder (SignedLiteralEdgeReport n)) (s : Bool) : UnitProbe :=
  fun x => ⟨(wordCylinderRead (actualSignedWordSide n) child s (x.val n)).toReal,
    ENNReal.toReal_nonneg, by
      have h := ENNReal.toReal_mono ENNReal.one_ne_top
        (wordCylinderRead_le_one _ (actualSignedWordSide_socket_finite n) child s (x.val n))
      rwa [ENNReal.toReal_one] at h⟩

theorem atDepth_measurable (n : ℕ) (child : WordCylinder (SignedLiteralEdgeReport n)) (s : Bool) :
    Measurable (atDepth n child s) := by
  have h := (measurable_of_countable (fun u =>
    (wordCylinderRead (actualSignedWordSide n) child s u).toReal)).comp
    (streamEval_measurable (fun _ _ h => projectSignedReport h) n)
  exact h.subtype_mk

def extendProbe {k : ℕ} (F : Fin k → UnitProbe) (j : ℕ) : UnitProbe :=
  if h : j < k then F ⟨j,h⟩ else fun _ => ⟨1, zero_le_one,le_rfl⟩

theorem extendProbe_measurable {k : ℕ} {F : Fin k → UnitProbe}
    (hF : ∀ i, Measurable (F i)) (j : ℕ) : Measurable (extendProbe F j) := by
  unfold extendProbe
  split
  · apply hF
  · exact measurable_const

theorem extendProbe_l1 {k : ℕ} {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (a : Ω → SignedLiteralStream) (F : ℕ → Fin k → UnitProbe) (G : Fin k → UnitProbe)
    (h : ∀ i, Tendsto (fun n => ∫⁻ p, ENNReal.ofReal
      |(F n i (a p)).val - (G i (a p)).val| ∂μ) atTop (𝓝 0)) (j : ℕ) :
    Tendsto (fun n => ∫⁻ p, ENNReal.ofReal
      |(extendProbe (F n) j (a p)).val - (extendProbe G j (a p)).val| ∂μ) atTop (𝓝 0) := by
  by_cases hj : j < k
  · simpa only [extendProbe,dite_eq_left hj] using h ⟨j,hj⟩
  · simp [extendProbe,hj]

abbrev RootGate := AtWordPort (SignedLiteralEdgeReport 0) → Bool

def gateAt (n : ℕ) (P : RootGate) := P ∘ projectWordPort (projectSignedReport (Nat.zero_le n))

def rootAccept (k : ℕ) (P : RootGate) (p : AtWordPort (SignedLiteralEdgeReport 0)) : Bool :=
  decide (p.1.1=k) && P p

def retain {Ω : Type} (H : Ω → Bool) (f : Ω → ℝ) (w : Ω) := if H w then f w else 0

theorem retain_limit {Ω : Type} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (H : Ω → Bool) (hH : Measurable H) (F : ℕ → Ω → ℝ) (G : Ω → ℝ)
    (hF : ∀ n, Measurable (F n)) (hG : Measurable G)
    (uF : ∀ n x, F n x ∈ Set.Icc 0 1) (uG : ∀ x, G x ∈ Set.Icc 0 1)
    (hlim : Tendsto (fun n => eLpNorm (F n - G) 1 μ) atTop (𝓝 0))
    (read : ∀ n, Ω → SignedLiteralEdgeReport n)
    (hR : ∀ n, Measurable (read n))
    (hNest : ∀ i j, i ≤ j → ∃ p : SignedLiteralEdgeReport j → SignedLiteralEdgeReport i,read i=p∘read j) :
    Tendsto (fun n=>eLpNorm
      (μ[retain H (F n) | (inferInstance : MeasurableSpace (SignedLiteralEdgeReport n)).comap (read n)] -
       μ[retain H G | (inferInstance : MeasurableSpace ((n : ℕ)→SignedLiteralEdgeReport n)).comap
         (fun p n=>read n p)]) 1 μ) atTop (𝓝 0) := by
  let L := countableReadFiltration read hR hNest
  have hr (f : Ω → ℝ) (hf : Measurable f) (uf : ∀ x, f x ∈ Set.Icc 0 1) :
      Integrable (retain H f) μ := by
    refine (integrable_const (1:ℝ)).mono' ?_ ?_
    · exact (Measurable.ite (hH.eq measurable_const).setOf hf measurable_const).aestronglyMeasurable
    · refine Eventually.of_forall fun x => ?_
      dsimp only [retain]
      split
      · rw [Real.norm_eq_abs,abs_of_nonneg (uf x).1]
        exact (uf x).2
      · simp
  have hi := fun n => hr _ (hF n) (uF n)
  have hj := hr _ hG uG
  change Tendsto (fun n => eLpNorm
    (μ[retain H (F n)|L n] - μ[retain H G |
      (inferInstance : MeasurableSpace ((n : ℕ)→SignedLiteralEdgeReport n)).comap
        (fun p n=>read n p)]) 1 μ) atTop (𝓝 0)
  rw [← countableReadFiltration_full read hR hNest]
  apply nested_condExp_perturbed_limit μ L (fun n => retain H (F n)) (retain H G) hi hj
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  filter_upwards [ENNReal.tendsto_nhds_zero.mp hlim _ hε] with n hn
  refine le_trans (eLpNorm_mono ((hi n).sub hj).aestronglyMeasurable ?_) hn
  intro x
  simp only [Pi.sub_apply,retain]
  split <;> simp

theorem nodeExact (n : ℕ) (s : Bool) (p : AtWordPort (SignedLiteralEdgeReport n))
    (k : ℕ) (P : RootGate) (kids : Fin k → WordCylinder (SignedLiteralEdgeReport n))
    (u : Fin p.1.1 → SignedLiteralStream) (he : ∀ j,(u j).val n = p.1.2 j) :
    (cylinderNodeRead (actualSignedWordSide n) s k (gateAt n P) kids p).toReal =
      if rootAccept k P (projectWordPort (projectSignedReport (Nat.zero_le n)) p) then
        ∏ j ∈ (univ : Finset (Fin p.1.1)).filter (fun j => j.val ≠ p.2.val),
          (extendProbe (fun i => atDepth n (kids i) (!s)) j.val (u j)).val
      else 0 := by
  have hP : rootAccept k P (projectWordPort (projectSignedReport (Nat.zero_le n)) p) =
      (decide (p.1.1=k) && gateAt n P p) := rfl
  rw [hP]
  by_cases hk : p.1.1=k
  · subst k
    have heq : (univ : Finset (Fin p.1.1)).filter (fun j => j.val ≠ p.2.val) =
        univ.erase p.2 := by
      ext i
      simp [Fin.ext_iff]
    rw [heq]
    by_cases ht : gateAt n P p = true
    · have hh : (decide (p.1.1=p.1.1) && gateAt n P p) = true := by simp [ht]
      rw [cylinderNodeRead, dite_eq_left (show p.1.1=p.1.1 from rfl), ite_eq_left ht,
          ENNReal.toReal_prod, ite_eq_left hh]
      change (∏ j ∈ univ.erase p.2, (wordCylinderRead (actualSignedWordSide n)
          (kids j) (!s) (p.1.2 j)).toReal) = _
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [extendProbe, dite_eq_left j.isLt]
      change _ = (wordCylinderRead (actualSignedWordSide n) (kids j) (!s) ((u j).val n)).toReal
      rw [he]
    · simp [cylinderNodeRead,ht]
  · simp [cylinderNodeRead,hk]

def variableGate (k : ℕ) (P : RootGate) := rootAccept k P ∘ actualVariableNamedRead 0

def clauseGate (k : ℕ) (P : RootGate) := rootAccept k P ∘ actualClauseNamedRead 0

theorem variableExact (n k : ℕ) (P : RootGate) (kids : Fin k → WordCylinder (SignedLiteralEdgeReport n)) :
    (fun p => (cylinderNodeRead (actualSignedWordSide n) false k (gateAt n P) kids p).toReal)
        ∘ actualVariableNamedRead n =ᵐ[actualVariableNamedWorldLaw]
    retain (variableGate k P)
      (trueVariableVector (extendProbe (fun i => atDepth n (kids i) true))) := by
  filter_upwards [actualNamedWorld_rootSizes.1] with w hw
  let r := actualVariableSignedWord n w.1
  let p : AtWordPort (SignedLiteralEdgeReport n) := ⟨r,⟨w.2,hw⟩⟩
  have hr : actualVariableNamedRead n w = p := by
    unfold actualVariableNamedRead
    rw [readNamedPhysicalPort,dite_eq_left (show w.2 < r.1 from hw)]
  have hl (i : Fin p.1.1) : (actualVariableNamedStream (w.1,i.val)).val n = p.1.2 i := by
    change atPortLabel (actualVariableNamedRead n (w.1,i.val)) = _
    change atPortLabel (readNamedPhysicalPort (actualVariableSignedWord n)
      (defaultWordPort (defaultSignedEdge n)) (w.1,i.val)) = _
    rw [readNamedPhysicalPort,dite_eq_left (show i.val < r.1 from i.isLt)]
    rfl
  rw [Function.comp_apply,hr]
  have hq : actualVariableNamedRead 0 w =
      projectWordPort (projectSignedReport (Nat.zero_le n)) p := by
    rw [actualVariableNamedRead_nested 0 n (Nat.zero_le n), Function.comp_apply,hr]
  unfold retain variableGate
  rw [Function.comp_apply,hq]
  exact nodeExact n false p k P kids (fun i => actualVariableNamedStream (w.1,i.val)) hl

theorem clauseExact (n k : ℕ) (P : RootGate) (kids : Fin k → WordCylinder (SignedLiteralEdgeReport n)) :
    (fun p => (cylinderNodeRead (actualSignedWordSide n) true k (gateAt n P) kids p).toReal)
        ∘ actualClauseNamedRead n =ᵐ[actualClauseNamedWorldLaw]
    retain (clauseGate k P)
      (trueClauseProduct (fun j => extendProbe (fun i => atDepth n (kids i) false) j.val)) := by
  filter_upwards [actualNamedWorld_rootSizes.2] with w hw
  let r := actualClauseSignedWord n w.1
  let p : AtWordPort (SignedLiteralEdgeReport n) := ⟨r,⟨w.2,hw⟩⟩
  have hr : actualClauseNamedRead n w = p := by
    unfold actualClauseNamedRead
    rw [readNamedPhysicalPort,dite_eq_left (show w.2 < r.1 from hw)]
  have hl (i : Fin p.1.1) : (actualClauseNamedStream (w.1,i.val)).val n = p.1.2 i := by
    change atPortLabel (actualClauseNamedRead n (w.1,i.val)) = _
    change atPortLabel (readNamedPhysicalPort (actualClauseSignedWord n)
      (defaultWordPort (defaultSignedEdge n)) (w.1,i.val)) = _
    rw [readNamedPhysicalPort,dite_eq_left (show i.val < r.1 from i.isLt)]
    rfl
  rw [Function.comp_apply,hr]
  have hq : actualClauseNamedRead 0 w =
      projectWordPort (projectSignedReport (Nat.zero_le n)) p := by
    rw [actualClauseNamedRead_nested 0 n (Nat.zero_le n), Function.comp_apply,hr]
  unfold retain clauseGate
  rw [Function.comp_apply,hq]
  exact nodeExact n true p k P kids (fun i => actualClauseNamedStream (w.1,i.val)) hl

#print axioms retain_limit
#print axioms nodeExact
theorem actualVariableOpen_limit (k : ℕ) (P : RootGate)
    (kids : ∀ n, Fin k → WordCylinder (SignedLiteralEdgeReport n)) (G : Fin k → UnitProbe)
    (hG : ∀ i, Measurable (G i))
    (hLim : ∀ i, Tendsto (fun n => ∫⁻ p, ENNReal.ofReal
      |(atDepth n (kids n i) true (actualClauseNamedStream p)).val -
       (G i (actualClauseNamedStream p)).val| ∂actualClauseNamedWorldLaw) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm
      ((fun w => (wordCylinderRead (actualSignedWordSide n)
         (.openWord k (gateAt n P) (kids n)) false (atPortLabel (actualVariableNamedRead n w))).toReal) -
       actualVariableNamedWorldLaw[retain (variableGate k P)
          (trueVariableVector (extendProbe G)) |
          (inferInstance : MeasurableSpace ((n : ℕ)→SignedLiteralEdgeReport n)).comap
           (fun p n => atPortLabel (actualVariableNamedRead n p))]) 1 actualVariableNamedWorldLaw)
      atTop (𝓝 0) := by
  let U := fun n i => atDepth n (kids n i) true
  let F := fun n => trueVariableVector (extendProbe (U n))
  let B := trueVariableVector (extendProbe G)
  have hU (n i) : Measurable (U n i) := atDepth_measurable _ _ _
  have hL := extendProbe_l1 actualClauseNamedWorldLaw actualClauseNamedStream U G hLim
  have hn : Tendsto (fun n => eLpNorm (F n - B) 1 actualVariableNamedWorldLaw) atTop (𝓝 0) :=
    trueVariableVector_L1 (fun n => extendProbe (U n)) (extendProbe G)
      (fun n j => extendProbe_measurable (hU n) j)
      (fun j => extendProbe_measurable hG j) (fun j => hL j)
  let read := fun n => atPortLabel ∘ actualVariableNamedRead n
  have hR (n : ℕ) : Measurable (read n) :=
    (measurable_of_countable atPortLabel).comp (actualVariableNamedRead_measurable n)
  have hNest : ∀ i j,i≤j→∃ p : SignedLiteralEdgeReport j→SignedLiteralEdgeReport i,read i=p∘read j :=
    fun i j h=>⟨projectSignedReport h,actualVariableLabel_nested i j h⟩
  have hm : Measurable (variableGate k P) :=
    (measurable_of_countable (rootAccept k P)).comp (actualVariableNamedRead_measurable 0)
  have ht := retain_limit actualVariableNamedWorldLaw _ hm F B
    (fun n => trueVariableVector_measurable (fun j => extendProbe_measurable (hU n) j))
    (trueVariableVector_measurable (fun j => extendProbe_measurable hG j))
    (fun _ => trueVariableVector_unit _) (trueVariableVector_unit _) hn read hR hNest
  apply ht.congr'
  refine Eventually.of_forall fun n => ?_
  have he := (actualVariableCylinder_read_condExp n k (gateAt n P) (kids n)).trans
      (condExp_congr_ae (variableExact n k P (kids n)))
  exact eLpNorm_congr_ae (he.symm.sub (Filter.EventuallyEq.rfl))

#print axioms actualVariableOpen_limit

theorem actualClauseOpen_limit (k : ℕ) (P : RootGate)
    (kids : ∀ n, Fin k → WordCylinder (SignedLiteralEdgeReport n)) (G : Fin k → UnitProbe)
    (hG : ∀ i, Measurable (G i))
    (hLim : ∀ i, Tendsto (fun n => ∫⁻ p, ENNReal.ofReal
      |(atDepth n (kids n i) false (actualVariableNamedStream p)).val -
       (G i (actualVariableNamedStream p)).val| ∂actualVariableNamedWorldLaw) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm
      ((fun w => (wordCylinderRead (actualSignedWordSide n)
         (.openWord k (gateAt n P) (kids n)) true (atPortLabel (actualClauseNamedRead n w))).toReal) -
       actualClauseNamedWorldLaw[retain (clauseGate k P)
          (trueClauseProduct (fun j => extendProbe G j.val)) |
          (inferInstance : MeasurableSpace ((n : ℕ)→SignedLiteralEdgeReport n)).comap
           (fun p n => atPortLabel (actualClauseNamedRead n p))]) 1 actualClauseNamedWorldLaw)
      atTop (𝓝 0) := by
  let U := fun n i => atDepth n (kids n i) false
  let F := fun n => trueClauseProduct (fun j => extendProbe (U n) j.val)
  let B := trueClauseProduct (fun j => extendProbe G j.val)
  have hU (n i) : Measurable (U n i) := atDepth_measurable _ _ _
  have hL := extendProbe_l1 actualVariableNamedWorldLaw actualVariableNamedStream U G hLim
  have hn : Tendsto (fun n => eLpNorm (F n - B) 1 actualClauseNamedWorldLaw) atTop (𝓝 0) :=
    trueClauseProduct_L1 (fun n j => extendProbe (U n) j.val) (fun j => extendProbe G j.val)
      (fun n j => extendProbe_measurable (hU n) j.val)
      (fun j => extendProbe_measurable hG j.val) (fun j => hL j.val)
  let read := fun n => atPortLabel ∘ actualClauseNamedRead n
  have hR (n : ℕ) : Measurable (read n) :=
    (measurable_of_countable atPortLabel).comp (actualClauseNamedRead_measurable n)
  have hNest : ∀ i j,i≤j→∃ p : SignedLiteralEdgeReport j→SignedLiteralEdgeReport i,read i=p∘read j :=
    fun i j h=>⟨projectSignedReport h,actualClauseLabel_nested i j h⟩
  have hm : Measurable (clauseGate k P) :=
    (measurable_of_countable (rootAccept k P)).comp (actualClauseNamedRead_measurable 0)
  have ht := retain_limit actualClauseNamedWorldLaw _ hm F B
    (fun n => trueClauseProduct_measurable (fun j => extendProbe_measurable (hU n) j.val))
    (trueClauseProduct_measurable (fun j => extendProbe_measurable hG j.val))
    (fun _ => trueClauseProduct_unit _) (trueClauseProduct_unit _) hn read hR hNest
  apply ht.congr'
  refine Eventually.of_forall fun n => ?_
  have he := (actualClauseCylinder_read_condExp n k (gateAt n P) (kids n)).trans
      (condExp_congr_ae (clauseExact n k P (kids n)))
  exact eLpNorm_congr_ae (he.symm.sub (Filter.EventuallyEq.rfl))

#print axioms actualClauseOpen_limit

end Response.SATModel.EnergyBridge
