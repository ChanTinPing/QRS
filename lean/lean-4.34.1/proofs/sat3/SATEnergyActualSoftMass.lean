module

public import SATEnergyActualCavityClockKernel
public import SATEnergyActualHalfReadback
@[expose] public section

/-!
# The soft mass of the actual complete half

Its real hard status can be read from the first report window. The
normalization is the actual product of the two retained no-hit lists,
not a separate law imposed on the clock experiment.
-/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory ProbabilityTheory Filter Finset Response.ER Response.SATModel Response.ER.Probe Response.ER.Pins Response.SATGraph
namespace Response.SATModel.EnergyBridge

def completeCodeCoherent (r : MarkedPath) : Prop :=
  ∀ d,(r d).1 = bareFromHistory r ∧ (r d).2 = trimAddressCode d (r (d+1)).2

theorem completeCodeCoherent_measurable : Measurable completeCodeCoherent := by
  apply Measurable.forall
  intro d
  have he := (measurable_fst.comp (measurable_pi_apply d) :
    Measurable (fun r : MarkedPath => (r d).1)).eq bareFromHistory_measurable
  have hf := (finiteWarningRead_measurable d).eq
    ((Measurable.of_discrete (f := trimAddressCode d)).comp (finiteWarningRead_measurable (d+1)))
  exact he.and hf

theorem halfFullKernel_coherent :
    ∀ᵐ p ∂wholeBareLaw,∀ᵐ r ∂halfFullKernel p,completeCodeCoherent r := by
  apply Measure.ae_ae_of_ae_compProd (μ := wholeBareLaw) (κ := halfFullKernel)
    (p := fun x : WholeHalf × MarkedPath => completeCodeCoherent x.2)
  rw [halfFullKernel_exact]
  have hf := bareFromHistory_measurable.prodMk (measurable_id : Measurable (id : MarkedPath → MarkedPath))
  refine (ae_map_iff hf.aemeasurable
    ((completeCodeCoherent_measurable.comp measurable_snd).setOf)).mpr ?_
  exact jointBareWarningLaw_coherent

def trueSoftCodes (p : WholeHalf) : Set TrueAddressCode :=
  {S | codeSafe p true S ∧ codeSafe p false S}

theorem isolatedSoft_iff_window_one (p : WholeHalf) (r : MarkedPath) (i : Fin 3)
    (hb : bareFromHistory r=p) (hc : completeCodeCoherent r)
    (hl : historyLocallyLegal r) :
    r ∈ halfSoftEvent i ↔ finiteWarningRead 1 r ∈ trueSoftCodes p := by
  have hl0 := hl [] (nil_mem_boundedAddresses 1 (r 0).1)
  have he (s : Bool) : completeLocalSafe r [] s ↔ codeSafe p s (finiteWarningRead 1 r) := by
    unfold completeLocalSafe codeSafe finiteWarningRead
    rw [show walkHalves (r 0).1 [] = p from hb]
    simp only [List.nil_append]
    have hside (j : ℕ) (b : Bool) :=
      warningRead_eq_window (fun d => (hc d).2) [(s,j,b)] (d:=1) (by rfl)
    simp only [hside]
  have hh : isolatedHardRead i r = none ↔
      (rootWarning r ≠ true ∧ completeLocalSafe r [] false) := by
    let z := isolateClockHalf i ((r 0).1,r,(fun _ _ => (none,false)),fun _ => false)
    have hr := isolateClockHalf_no_root_hit i ((r 0).1,r,(fun _ _ => (none,false)),fun _ => false)
    have hi : ¬sceneIncoming z.1 (i,[]) := by
      simpa [z,sceneIncoming,receivedWarning] using hr
    unfold isolatedHardRead
    change sceneHardMark z.1 (i,[]) = none ↔ _
    unfold sceneHardMark
    rw [show tripleMarkAt z.1.2 i = r by unfold z; rw [isolateClockHalf_marked,ite_eq_left rfl]]
    by_cases hw : warningRead r [] = true <;> simp [rootWarning,hw,hi,upwardHitFrom]
  change isolatedHardRead i r = none ↔ _
  rw [hh]
  change (¬warningRead r [] = true ∧ completeLocalSafe r [] false) ↔
    codeSafe p true (finiteWarningRead 1 r) ∧ codeSafe p false (finiteWarningRead 1 r)
  rw [hl0.1,he true,he false]
  tauto

theorem exactEncodedLaw_soft (p : WholeHalf) (hp : goodBare p) :
    exactEncodedLaw 1 p (trueSoftCodes p) =
      ENNReal.ofReal (fieldC (bareArmValue (actualArm p true)).val
        (bareArmValue (actualArm p false)).val) := by
  unfold exactEncodedLaw physicalTapeMeasure
  rw [Measure.map_apply Measurable.of_discrete (DiscreteMeasurableSpace.forall_measurableSet _),
    probeMeasure_apply]
  unfold codeTapeLaw
  rw [avg_push]
  let q : PerChildLaws 0 p := fun s i b => physicalTapeLaw 0 (actualChild p s i b)
  let P := physicalArmTapeLaw 0 p q true
  let Q := physicalArmTapeLaw 0 p q false
  let u := physicalArmSafe 0 p true
  let v := physicalArmSafe 0 p false
  have he (t : PhysicalTape 1 p) : tapeCode 1 p t ∈ trueSoftCodes p ↔ u t.2.1 ∧ v t.2.2 := by
    have hside (s b : Bool) (i : ℕ) (hi : i < (actualArm p s).1) :
        [(s,i,b)] ∈ tapeCode 1 p t ↔ tapeChild 0 p t s ⟨i,hi⟩ b = true := by
      unfold tapeCode
      have hmem : [(s,i,b)] ∈ boundedAddresses 1 p := by
        rw [cons_mem_boundedAddresses]
        exact ⟨hi,nil_mem_boundedAddresses 0 (wholeChild (s,i,b) p)⟩
      simp [hmem,tapeAt,hi]
    change (codeSafe p true (tapeCode 1 p t) ∧ codeSafe p false (tapeCode 1 p t)) ↔ _
    have hsafe (s : Bool) : codeSafe p s (tapeCode 1 p t) ↔
        ∀ i : Fin (actualArm p s).1,¬ (tapeChild 0 p t s i false = true ∧ tapeChild 0 p t s i true = true) := by
      constructor
      · intro h i
        simpa only [hside s false i.val i.isLt,hside s true i.val i.isLt] using h i.val i.isLt
      · intro h i hi
        simpa only [hside s false i hi,hside s true i hi] using h ⟨i,hi⟩
    rw [hsafe true,hsafe false]
    rfl
  change ENNReal.ofReal (Probe.avg (physicalTapeLaw 1 p)
    (fun t => if tapeCode 1 p t ∈ trueSoftCodes p then 1 else 0)) = _
  simp_rw [he]
  have ha : eventMass P u = (bareArmValue (actualArm p true)).val :=
    physicalArmTape_mass 0 p q true (fun i b => physicalTapeLaw_bit_mass 0 _
      (wholeChild_coherent (true,i.val,b) hp.1) (actualChild_interior hp.2 true i b))
  have hd : eventMass Q v = (bareArmValue (actualArm p false)).val :=
    physicalArmTape_mass 0 p q false (fun i b => physicalTapeLaw_bit_mass 0 _
      (wholeChild_coherent (false,i.val,b) hp.1) (actualChild_interior hp.2 false i b))
  have hw : 0 < fieldW (eventMass P u) (eventMass Q v) := by
    rw [ha,hd]
    have h := bareArm_pos_of_interior (actualArm p true) (actualArm_interior hp.2 true)
    unfold fieldW
    nlinarith [mul_nonneg (sub_nonneg.mpr (bareArmValue (actualArm p true)).property.2)
      (bareArmValue (actualArm p false)).property.1]
  have hs := (rootSelected_hardSoft P Q u v hw).2.2
  rw [ha,hd] at hs
  congr 1
  change Probe.avg (push (rootSelected P Q u v)
      (fun z => (decide (rootHardFalse u v z),z)))
      (fun t => if u t.2.1 ∧ v t.2.2 then 1 else 0) = _
  rw [avg_push]
  have hi (z : PhysicalArmTape 0 p true × PhysicalArmTape 0 p false) :
      (if u z.1 ∧ v z.2 then (1:ℝ) else 0) = (keep (rootSoft u v)).bit z := by
    by_cases hz : u z.1 ∧ v z.2 <;> simp [hz,keep,rootSoft]
  simp_rw [show ∀ z : PhysicalArmTape 0 p true × PhysicalArmTape 0 p false,
    (if u z.1 ∧ v z.2 then (1:ℝ) else 0) = (keep (rootSoft u v)).bit z from hi]
  exact hs

theorem actualConditionalSoft_mass (i : Fin 3) :
    ∀ᵐ p ∂wholeBareLaw,halfFullKernel p (halfSoftEvent i) =
      ENNReal.ofReal (fieldC (bareArmValue (actualArm p true)).val
        (bareArmValue (actualArm p false)).val) := by
  filter_upwards [halfFullKernel_owns_bare,halfFullKernel_coherent,halfFullKernel_local,halfKernelVerified_ae]
    with p hb hc hl hv
  have hSame : halfSoftEvent i =ᵐ[halfFullKernel p] (finiteWarningRead 1 ⁻¹' trueSoftCodes p) := by
    filter_upwards [hb,hc,hl] with r hr ht hg
    exact isolatedSoft_iff_window_one p r i hr ht hg
  rw [measure_congr hSame,← Measure.map_apply (finiteWarningRead_measurable 1)
    (DiscreteMeasurableSpace.forall_measurableSet _),
    ← Kernel.map_apply _ (finiteWarningRead_measurable 1),halfKernelVerified_is_exact hv 1,
    exactEncodedLaw_soft p hv.1]

#print axioms halfFullKernel_coherent
#print axioms actualConditionalSoft_mass
end Response.SATModel.EnergyBridge
