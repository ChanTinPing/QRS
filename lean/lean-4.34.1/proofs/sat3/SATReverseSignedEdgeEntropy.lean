module

public import SATReverseBareCodeMean
public import SATReverseEntropyReadout
public import SATEnergyActualSharedWordPalm
@[expose] public section

/-! Finite entropy of the physical native signed fixed-radius
edge alphabet, rather than an a priori finite-alphabet assumption.
Its nested read is a deterministic image of the same three actual
deepest shapes and three bits (two warnings and one fair sign). -/
noncomputable section
open scoped Classical ENNReal BigOperators
open Set Filter MeasureTheory ProbabilityTheory
open Response.SATModel Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

abbrev DeepSignedEdge (d : ℕ) := Bool × (BareEdgeLevel d × (Bool×Bool))

def deepSignedEdgeRead (d : ℕ) (w : LiteralEdgeWorld×Bool) : DeepSignedEdge d :=
  (w.2,literalEdgeBareRead d w.1,literalEdgeBits w.1)

theorem deepSignedEdgeRead_measurable (d : ℕ) : Measurable (deepSignedEdgeRead d) :=
  measurable_snd.prodMk (((literalEdgeBareRead_measurable d).prodMk
    literalEdgeBits_measurable).comp measurable_fst)

def deepSignedEdgeLaw (d : ℕ) : Measure (DeepSignedEdge d) :=
  Measure.map (deepSignedEdgeRead d) (rootedClauseWarningLaw.prod (probeMeasure fairBitLaw))

def deepSignedEdgeLift (d : ℕ) (r : DeepSignedEdge d) : SignedLiteralEdgeReport d :=
  (r.1,literalEdgeReportFromLast d r.2)

theorem rootedClause_actual_probability : IsProbabilityMeasure rootedClauseWarningLaw := inferInstance

theorem deepSignedEdgeLaw_probability (d : ℕ) : IsProbabilityMeasure (deepSignedEdgeLaw d) := by
  let _ := rootedClause_actual_probability
  exact (Measure.isProbabilityMeasure_map_iff (deepSignedEdgeRead_measurable d).aemeasurable).2 inferInstance

theorem signedActualEdgeLaw_deepLift (d : ℕ) :
    signedActualEdgeLaw d=(deepSignedEdgeLaw d).map (deepSignedEdgeLift d) := by
  let _ := rootedClause_actual_probability
  have hM : Measurable (deepSignedEdgeLift d) := measurable_of_countable _
  rw [deepSignedEdgeLaw,Measure.map_map hM (deepSignedEdgeRead_measurable d)]
  apply Measure.map_congr
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (literalEdgeReportFromLast_ae d)] with w hw
  exact Prod.ext rfl hw

def bitCodeLength (_ : Bool) : ℕ := 1

theorem bitReference_mass : (∑' b : Bool,referenceBinaryLength (bitCodeLength b))=1 := by
  rw [tsum_fintype,Fintype.sum_bool]
  norm_num [bitCodeLength,referenceBinaryLength]
  exact ENNReal.inv_two_add_inv_two

def signedEdgeCodeLength (d : ℕ) : DeepSignedEdge d→ℕ :=
  fun w => bitCodeLength w.1+
    ((bareCodeLength d w.2.1.1+
      (bareCodeLength d w.2.1.2.1+bareCodeLength d w.2.1.2.2))+
      (bitCodeLength w.2.2.1+bitCodeLength w.2.2.2))

theorem signedEdgeCodeReference_mass (d : ℕ) :
    (∑' x,referenceBinaryLength (signedEdgeCodeLength d x))=1 := by
  let A := bareCodeLength d
  let T := fun z : BareEdgeLevel d=>A z.1+(A z.2.1+A z.2.2)
  let B := fun z : Bool×Bool=>bitCodeLength z.1+bitCodeLength z.2
  have h := bareCodeReference_mass d
  have hT : (∑' z,referenceBinaryLength (T z))=1 :=
    productCodeReference_mass A (fun p : BareShape d×BareShape d=>A p.1+A p.2) h (productCodeReference_mass A A h h)
  have hB : (∑' z,referenceBinaryLength (B z))=1 :=
    productCodeReference_mass bitCodeLength bitCodeLength bitReference_mass bitReference_mass
  exact productCodeReference_mass bitCodeLength (fun p : BareEdgeLevel d×(Bool×Bool)=>T p.1+B p.2) bitReference_mass
    (productCodeReference_mass T B hT hB)

theorem signedEdgeCodeMean (d : ℕ) :
    (∫⁻ z,(signedEdgeCodeLength d z:ℝ≥0∞) ∂deepSignedEdgeLaw d) = 3+3*trueBareCodeMean d := by
  let _ := rootedClause_actual_probability
  let L := fun w : WholeHalf=>bareWindowLength d (w d)
  have hL : Measurable L := (bareWindowLength_measurable d).comp (measurable_pi_apply d)
  let T := fun p : BareTriple=>L p.1 + L p.2.1 + L p.2.2
  have hT : Measurable T :=
    ((hL.comp measurable_fst).add (hL.comp (measurable_fst.comp measurable_snd))).add
      (hL.comp (measurable_snd.comp measurable_snd))
  have hL' : (∫⁻ w,L w ∂wholeBareLaw)=trueBareCodeMean d := by
    rw [trueBareCodeMean,← show windowMeasure d=(bareWindowLaw d).toMeasure from rfl,
      ← wholeBareLaw_window d,lintegral_map (bareWindowLength_measurable d) (measurable_pi_apply d)]
  rw [deepSignedEdgeLaw,lintegral_map (measurable_of_countable _) (deepSignedEdgeRead_measurable d)]
  have e (w : LiteralEdgeWorld×Bool) :
      (signedEdgeCodeLength d (deepSignedEdgeRead d w):ℝ≥0∞)=
        3+T w.1.1 := by
    simp only [signedEdgeCodeLength,deepSignedEdgeRead,bitCodeLength,literalEdgeBareRead,Nat.cast_add,
      Nat.cast_one,T,L,bareWindowLength]
    ring
  simp_rw [e]
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
  have hW := lintegral_map (μ:=rootedClauseWarningLaw.prod (probeMeasure fairBitLaw))
    (hT.comp measurable_fst) measurable_fst
  simp only [Measure.map_fst_prod,measure_univ,one_smul,Function.comp_apply] at hW
  rw [← hW]
  have hP := lintegral_map (μ:=rootedClauseWarningLaw) hT measurable_fst
  rw [rootedClauseBare_preserved] at hP
  rw [← hP]
  have h1 := lintegral_map (μ:=clauseBareLaw) hL measurable_fst
  have h2 := lintegral_map (μ:=wholeBareLaw.prod wholeBareLaw) hL measurable_fst
  have h3 := lintegral_map (μ:=wholeBareLaw.prod wholeBareLaw) hL measurable_snd
  have h4 := lintegral_map (μ:=clauseBareLaw) (hL.comp measurable_fst) measurable_snd
  have h5 := lintegral_map (μ:=clauseBareLaw) (hL.comp measurable_snd) measurable_snd
  simp only [clauseBareLaw,Measure.map_fst_prod,Measure.map_snd_prod,measure_univ,one_smul,
    Function.comp_apply] at h1 h2 h3 h4 h5
  unfold T clauseBareLaw
  have hTF : Measurable (fun p : BareTriple=>L p.1+L p.2.1) :=
    (hL.comp measurable_fst).add (hL.comp (measurable_fst.comp measurable_snd))
  have hF : Measurable (fun p : BareTriple=>L p.1) := hL.comp measurable_fst
  rw [lintegral_add_left hTF,lintegral_add_left hF,← h1,← h4,← h5,← h2,← h3,hL']
  ring

theorem signedActualEdgeEntropy_finite (d : ℕ) : countableEntropy (signedActualEdgeLaw d)≠∞ := by
  let _ := deepSignedEdgeLaw_probability d
  rw [signedActualEdgeLaw_deepLift]
  refine ne_of_lt ((countableEntropy_map_le (deepSignedEdgeLaw d) (measurable_of_countable _)).trans_lt
    ((countableEntropy_finite_of_code (deepSignedEdgeLaw d) (signedEdgeCodeLength d)
      ((signedEdgeCodeReference_mass d).symm ▸ ENNReal.one_ne_top) ?_).lt_top))
  rw [signedEdgeCodeMean]
  exact (ENNReal.add_lt_top.2 ⟨by norm_num,ENNReal.mul_lt_top (by norm_num) (trueBareCodeMean_finite d).lt_top⟩).ne

#print axioms signedEdgeCodeMean
#print axioms signedActualEdgeEntropy_finite
end Response.SATModel.ReverseReport

