module

public import SATEnergyPhysicalShapeConditional
@[expose] public section

/-! Cut an actual stationary finite bare tree into a realised outer
shape and the complete physical windows at its frontier.  The former
scalar-only cut is the case k = 0.  Keeping full k-windows is needed
to forget one original reverse descendant without resampling its siblings. -/
noncomputable section
open scoped Classical ENNReal BigOperators
open MeasureTheory Set Finset Response.ER
open Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

def readWindowPrefix (k : ℕ) : (d : ℕ) → FieldWindow (k+d) → BareShape d
  | 0,_ => ()
  | d+1,p => Prod.map
    (rawRead (Prod.map (readWindowPrefix k d) (readWindowPrefix k d)))
    (rawRead (Prod.map (readWindowPrefix k d) (readWindowPrefix k d))) p

theorem readWindowPrefix_measurable (k d : ℕ) : Measurable (readWindowPrefix k d) := by
  induction d with
  | zero => exact measurable_const
  | succ d ih => exact (rawRead_meas (ih.prodMap ih)).prodMap (rawRead_meas (ih.prodMap ih))
def cutFrontier (k : ℕ) (d : ℕ) (s : BareShape d) : Measure (ShapeLeaves d s → FieldWindow k) :=
  Measure.pi (fun _ => (bareWindowLaw k).toMeasure)

instance cutFrontier_probability (k : ℕ) (d : ℕ) (s : BareShape d) :
    IsProbabilityMeasure (cutFrontier k d s) := by
  unfold cutFrontier
  infer_instance

def cutWindow (k : ℕ) : (d : ℕ) → (s : BareShape d) → (ShapeLeaves d s → FieldWindow k) → FieldWindow (k+d)
  | 0,_,v => v ()
  | d+1,s,v =>
    (⟨s.1.1,fun i => (cutWindow k d (s.1.2 i).1 (fun j => v ⟨⟨false,i,false⟩,j⟩),
                    cutWindow k d (s.1.2 i).2 (fun j => v ⟨⟨false,i,true⟩,j⟩))⟩,
    ⟨s.2.1,fun i => (cutWindow k d (s.2.2 i).1 (fun j => v ⟨⟨true,i,false⟩,j⟩),
                    cutWindow k d (s.2.2 i).2 (fun j => v ⟨⟨true,i,true⟩,j⟩))⟩)

theorem cutWindow_measurable (k : ℕ) (d : ℕ) (s : BareShape d) : Measurable (cutWindow k d s) := by
  induction d with
  | zero => exact measurable_pi_apply ()
  | succ d ih =>
    have hs (sign : Bool) (i : Fin (shapeArm d s sign).1) (b : Bool) :
        Measurable (fun v : ShapeLeaves (d+1) s → FieldWindow k =>
          cutWindow k d (slotShape d s ⟨sign,i,b⟩) (fun j => v ⟨⟨sign,i,b⟩,j⟩)) :=
      (ih _).comp (Measurable.of_eval (fun _ => measurable_pi_apply _))
    exact ((measurable_sigma_mk_of s.1.1).comp
      (Measurable.of_eval (fun i => (hs false i false).prodMk (hs false i true)))).prodMk
      ((measurable_sigma_mk_of s.2.1).comp
      (Measurable.of_eval (fun i => (hs true i false).prodMk (hs true i true))))

def cutShapeConditional (k : ℕ) (d : ℕ) (s : BareShape d) : Measure (FieldWindow (k+d)) :=
  Measure.map (cutWindow k d s) (cutFrontier k d s)

instance cutShapeConditional_probability (k : ℕ) (d : ℕ) (s : BareShape d) :
    IsProbabilityMeasure (cutShapeConditional k d s) := by
  constructor
  unfold cutShapeConditional
  rw [Measure.map_apply (cutWindow_measurable k d s) MeasurableSet.univ]
  simp

theorem cutFrontier_split (k : ℕ) (d : ℕ) (s : BareShape (d+1)) :
    Measure.map (fun v : ShapeLeaves (d+1) s → FieldWindow k =>
      fun j : ShapeSlot d s => cutWindow k d (slotShape d s j) (fun l => v ⟨j,l⟩))
      (cutFrontier k (d+1) s) =
    Measure.pi (fun j : ShapeSlot d s => cutShapeConditional k d (slotShape d s j)) := by
  let f := fun j : ShapeSlot d s => cutWindow k d (slotShape d s j)
  let e := MeasurableEquiv.piCurry (fun (j : ShapeSlot d s) (_ : ShapeLeaves d (slotShape d s j)) => FieldWindow k)
  have hf : Measurable (fun x : ∀ j : ShapeSlot d s, ShapeLeaves d (slotShape d s j) → FieldWindow k =>
      fun j => f j (x j)) := Measurable.of_eval (fun j => (cutWindow_measurable k d _).comp (measurable_pi_apply j))
  change Measure.map ((fun x j => f j (x j)) ∘ e) (cutFrontier k (d+1) s)=_
  rw [← Measure.map_map hf e.measurable]
  have he := (piSigma_curry_preserving (I:=ShapeSlot d s)
    (J:=fun j => ShapeLeaves d (slotShape d s j))
    (bareWindowLaw k).toMeasure).map_eq
  change Measure.map (fun x j => f j (x j)) (Measure.map e (cutFrontier k (d+1) s))=_
  change Measure.map e (cutFrontier k (d+1) s)=
    Measure.pi (fun j => cutFrontier k d (slotShape d s j)) at he
  rw [he]
  exact Measure.pi_map_pi (fun j => (cutWindow_measurable k d (slotShape d s j)).aemeasurable)

def cutClauseLaw (k : ℕ) (d : ℕ) (p : ShapesAt d) : Measure (FieldWindow (k+d) × FieldWindow (k+d)) :=
  (cutShapeConditional k d p.1).prod (cutShapeConditional k d p.2)

instance cutClauseLaw_probability (k : ℕ) (d : ℕ) (p : ShapesAt d) : IsProbabilityMeasure (cutClauseLaw k d p) := by
  unfold cutClauseLaw
  infer_instance

def cutArmLaw (k : ℕ) (d : ℕ) (a : CountedReport (ShapesAt d)) :
    Measure (CountedReport (FieldWindow (k+d) × FieldWindow (k+d))) :=
  Measure.map (Sigma.mk (β:=fun n : ℕ => Fin n → FieldWindow (k+d) × FieldWindow (k+d)) a.1)
    (Measure.pi (fun i : Fin a.1 => cutClauseLaw k d (a.2 i)))

instance cutArmLaw_probability (k : ℕ) (d : ℕ) (a : CountedReport (ShapesAt d)) :
    IsProbabilityMeasure (cutArmLaw k d a) := by
  constructor
  unfold cutArmLaw
  rw [Measure.map_apply (measurable_sigma_mk_of a.1) MeasurableSet.univ]
  simp

theorem cutArm_group (k d : ℕ) (a : CountedReport (ShapesAt d)) :
    Measure.map (fun z : (Σ _ : Fin a.1, Bool) → FieldWindow (k+d) =>
      (⟨a.1,fun i => (z ⟨i,false⟩,z ⟨i,true⟩)⟩ : CountedReport (FieldWindow (k+d) × FieldWindow (k+d))))
      (Measure.pi (fun j : Σ _ : Fin a.1,Bool => cutShapeConditional k d (armChildShape d a j.1 j.2))) =
    cutArmLaw k d a := by
  let q := fun i b => cutShapeConditional k d (armChildShape d a i b)
  let e := MeasurableEquiv.piCurry (fun (_ : Fin a.1) (_ : Bool) => FieldWindow (k+d))
  let P := fun x : Bool → FieldWindow (k+d) => (x false,x true)
  have hP : Measurable P := (measurable_pi_apply false).prodMk (measurable_pi_apply true)
  let f := fun x : Fin a.1 → Bool → FieldWindow (k+d) => fun i => P (x i)
  have hf : Measurable f := Measurable.of_eval (fun i => hP.comp (measurable_pi_apply i))
  change Measure.map ((Sigma.mk (β:=fun n : ℕ => Fin n → FieldWindow (k+d)×FieldWindow (k+d)) a.1) ∘ f ∘ e)
    (Measure.pi (fun j : Σ _ : Fin a.1,Bool => q j.1 j.2))=_
  rw [← Measure.map_map (measurable_sigma_mk_of a.1) (hf.comp e.measurable),← Measure.map_map hf e.measurable]
  have hCurry : Measure.map e (Measure.pi (fun j : Σ _ : Fin a.1,Bool => q j.1 j.2)) =
      Measure.pi (fun i => Measure.pi (q i)) := by
    exact (piSigma_curry_measures_preserving (fun i b => q i b)).map_eq
  rw [hCurry]
  have hmap (i : Fin a.1) : Measure.map P (Measure.pi (q i)) = cutClauseLaw k d (a.2 i) :=
    piBool_map_product (q i)
  have instQ (i : Fin a.1) : IsProbabilityMeasure (Measure.map P (Measure.pi (q i))) :=
    (hmap i).symm ▸ inferInstance
  let _ (i : Fin a.1) : IsProbabilityMeasure (Measure.map P (Measure.pi (q i))) := instQ i
  rw [show Measure.map f (Measure.pi (fun i => Measure.pi (q i))) =
      Measure.pi (fun i => Measure.map P (Measure.pi (q i))) from
      Measure.pi_map_pi (fun _ => hP.aemeasurable)]
  simp_rw [hmap]
  rfl

def cutSlotsAssemble (k : ℕ) (d : ℕ) (s : BareShape (d+1))
    (z : ShapeSlot d s → FieldWindow (k+d)) : FieldWindow (k+(d+1)) :=
  (⟨s.1.1,fun i => (z ⟨false,i,false⟩,z ⟨false,i,true⟩)⟩,
   ⟨s.2.1,fun i => (z ⟨true,i,false⟩,z ⟨true,i,true⟩)⟩)

theorem cutSlotsAssemble_measurable (k : ℕ) (d : ℕ) (s : BareShape (d+1)) :
    Measurable (cutSlotsAssemble k d s) := by
  apply Measurable.prodMk
  · exact (measurable_sigma_mk_of s.1.1).comp (Measurable.of_eval (fun i =>
      (measurable_pi_apply (⟨false,i,false⟩ : ShapeSlot d s)).prodMk (measurable_pi_apply (⟨false,i,true⟩ : ShapeSlot d s))))
  · exact (measurable_sigma_mk_of s.2.1).comp (Measurable.of_eval (fun i =>
      (measurable_pi_apply (⟨true,i,false⟩ : ShapeSlot d s)).prodMk (measurable_pi_apply (⟨true,i,true⟩ : ShapeSlot d s))))

theorem cutShapeConditional_step (k : ℕ) (d : ℕ) (s : BareShape (d+1)) :
    cutShapeConditional k (d+1) s = (cutArmLaw k d s.1).prod (cutArmLaw k d s.2) := by
  let b := fun (sign : Bool) => fun j : Σ _ : Fin (shapeArm d s sign).1,Bool =>
    cutShapeConditional k d (armChildShape d (shapeArm d s sign) j.1 j.2)
  let W := CountedReport (FieldWindow (k+d)×FieldWindow (k+d))
  let e := MeasurableEquiv.piCurry (fun (sign : Bool) (_ : Σ _ : Fin (shapeArm d s sign).1,Bool) => FieldWindow (k+d))
  let F := fun (sign : Bool) (z : (Σ _ : Fin (shapeArm d s sign).1,Bool) → FieldWindow (k+d)) =>
    (⟨(shapeArm d s sign).1,fun i => (z ⟨i,false⟩,z ⟨i,true⟩)⟩ : W)
  have hF (sign : Bool) : Measurable (F sign) :=
    (measurable_sigma_mk_of _).comp (Measurable.of_eval (fun i =>
      (measurable_pi_apply (⟨i,false⟩ : Σ _ : Fin (shapeArm d s sign).1,Bool)).prodMk
        (measurable_pi_apply (⟨i,true⟩ : Σ _ : Fin (shapeArm d s sign).1,Bool))))
  let P := fun z : Bool → W => (z false,z true)
  have hP : Measurable P := (measurable_pi_apply false).prodMk (measurable_pi_apply true)
  let M := fun v : ShapeLeaves (d+1) s → FieldWindow k =>
    fun j : ShapeSlot d s => cutWindow k d (slotShape d s j) (fun l => v ⟨j,l⟩)
  have hM : Measurable M := Measurable.of_eval
    (fun j => (cutWindow_measurable k d _).comp (Measurable.of_eval (fun _ => measurable_pi_apply _)))
  have he : cutWindow k (d+1) s = cutSlotsAssemble k d s ∘ M := rfl
  unfold cutShapeConditional
  rw [he,← Measure.map_map (cutSlotsAssemble_measurable k d s) hM,cutFrontier_split k d s]
  change Measure.map (P ∘ (fun x i => F i (x i)) ∘ e)
    (Measure.pi (fun j : ShapeSlot d s => b j.1 j.2))=_
  have hFM : Measurable (fun x : ∀ i : Bool,(Σ _ : Fin (shapeArm d s i).1,Bool) → FieldWindow (k+d) =>
      fun i => F i (x i)) :=
    Measurable.of_eval (fun i => (hF i).comp (measurable_pi_apply i))
  rw [← Measure.map_map hP (hFM.comp e.measurable),← Measure.map_map hFM e.measurable]
  have hC : Measure.map e (Measure.pi (fun j : ShapeSlot d s => b j.1 j.2)) =
      Measure.pi (fun i => Measure.pi (b i)) := (piSigma_curry_measures_preserving b).map_eq
  rw [hC]
  have hG (i : Bool) : Measure.map (F i) (Measure.pi (b i)) = cutArmLaw k d (shapeArm d s i) :=
    cutArm_group k d (shapeArm d s i)
  let _ (i : Bool) : IsProbabilityMeasure (Measure.map (F i) (Measure.pi (b i))) :=
    (hG i).symm ▸ cutArmLaw_probability k d (shapeArm d s i)
  rw [show Measure.map (fun x i => F i (x i)) (Measure.pi (fun i => Measure.pi (b i))) =
      Measure.pi (fun i => Measure.map (F i) (Measure.pi (b i))) from
      Measure.pi_map_pi (fun i => (hF i).aemeasurable)]
  simp_rw [hG]
  exact piBool_map_product (fun i => cutArmLaw k d (shapeArm d s i))

def actualCutMass (k : ℕ) (d : ℕ) (s : BareShape d) : ℝ≥0∞ :=
  (bareWindowLaw (k+d)).toMeasure (reportFibre (readWindowPrefix k d) s)

theorem actualCutMass_ne_top (k : ℕ) (d : ℕ) (s : BareShape d) : actualCutMass k d s≠∞ :=
  (measure_ne_top (bareWindowLaw (k+d)).toMeasure _)

theorem physical_bare_window_restriction (k : ℕ) (d : ℕ) (s : BareShape d) :
    (bareWindowLaw (k+d)).toMeasure.restrict (reportFibre (readWindowPrefix k d) s) =
      actualCutMass k d s • cutShapeConditional k d s := by
  induction d with
  | zero =>
    have hS : reportFibre (readWindowPrefix k 0) s=Set.univ := by
      ext x
      cases s
      simp [reportFibre,readWindowPrefix]
    have hC : cutShapeConditional k 0 s = (bareWindowLaw k).toMeasure := by
      change Measure.map (fun x : Unit → FieldWindow k => x ())
        (Measure.pi (fun _ : Unit => (bareWindowLaw k).toMeasure))=_
      rw [Measure.pi_map_eval]
      simp
    rw [actualCutMass,hS,hC,Measure.restrict_univ,measure_univ,one_smul]
    rfl
  | succ d ih =>
    let Q := (bareWindowLaw (k+d)).toMeasure
    let _ : IsProbabilityMeasure Q := (bareWindowLaw (k+d)).property
    let P : ProbabilityMeasure (FieldWindow (k+d)×FieldWindow (k+d)) := ⟨Q.prod Q,inferInstance⟩
    let a := (countedPoisson Response.SATModel.Boundary.rate P).toMeasure
    let _ : IsProbabilityMeasure a := (countedPoisson Response.SATModel.Boundary.rate P).property
    let f := Prod.map (readWindowPrefix k d) (readWindowPrefix k d)
    let wg := fun p : ShapesAt d => actualCutMass k d p.1*actualCutMass k d p.2
    have hProd (p : ShapesAt d) : P.toMeasure.restrict (reportFibre f p) = wg p • cutClauseLaw k d p := by
      change (Q.prod Q).restrict (reportFibre (Prod.map _ _) p)=_
      rw [reportFibre_prod,← Measure.prod_restrict]
      change ((bareWindowLaw (k+d)).toMeasure.restrict _).prod ((bareWindowLaw (k+d)).toMeasure.restrict _)=_
      rw [ih p.1,ih p.2,Measure.prod_smul_left,Measure.prod_smul_right,← mul_smul]
      rfl
    let w := fun t : CountedReport (ShapesAt d) =>
        ENNReal.ofReal (poissonMass (max Response.SATModel.Boundary.rate 0) t.1) *
        (∏ i : Fin t.1,wg (t.2 i))
    have hArm (t : CountedReport (ShapesAt d)) :
        a.restrict (reportFibre (rawRead f) t) = w t • cutArmLaw k d t := by
      rw [show a=(countedPoisson Response.SATModel.Boundary.rate P).toMeasure from rfl,
        countedPoisson_restrict_rawRead _ P ((readWindowPrefix_measurable k d).prodMap (readWindowPrefix_measurable k d)) t]
      change ENNReal.ofReal (poissonMass (max Response.SATModel.Boundary.rate 0) t.1) •
        Measure.map (Sigma.mk (β:=fun n : ℕ => Fin n → FieldWindow (k+d)×FieldWindow (k+d)) t.1)
          (Measure.pi (fun i : Fin t.1 => P.toMeasure.restrict (reportFibre f (t.2 i)))) = _
      simp_rw [hProd]
      rw [measure_pi_scaled (fun i => cutClauseLaw k d (t.2 i)) (fun i => wg (t.2 i))
        (fun i => ENNReal.mul_ne_top (actualCutMass_ne_top k _ _) (actualCutMass_ne_top k _ _)),
        Measure.map_smul _ (measurable_sigma_mk_of t.1).aemeasurable,← mul_smul]
      rfl
    have hwFin (t : CountedReport (ShapesAt d)) : w t ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.prod_ne_top (fun i _ => ENNReal.mul_ne_top (actualCutMass_ne_top k d (t.2 i).1)
          (actualCutMass_ne_top k d (t.2 i).2)))
    let _ : IsFiniteMeasure (w s.2 • cutArmLaw k d s.2) :=
      (cutArmLaw k d s.2).smul_finite (hwFin s.2)
    have hR : (bareWindowLaw (k+(d+1))).toMeasure.restrict (reportFibre (readWindowPrefix k (d+1)) s) =
        (w s.1*w s.2) • cutShapeConditional k (d+1) s := by
      change (a.prod a).restrict (reportFibre (Prod.map (rawRead f) (rawRead f)) s)=_
      rw [reportFibre_prod,← Measure.prod_restrict,hArm s.1,hArm s.2,
        Measure.prod_smul_left,Measure.prod_smul_right,← mul_smul,← cutShapeConditional_step]
    rw [hR]
    have hm : w s.1*w s.2=actualCutMass k (d+1) s := by
      have hq := congrArg (fun μ : Measure (FieldWindow (k+(d+1))) => μ Set.univ) hR
      rw [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,_root_.smul_apply,
        show cutShapeConditional k (d+1) s Set.univ=1 from
          (cutShapeConditional_probability k (d+1) s).measure_univ,smul_eq_mul,mul_one] at hq
      exact hq.symm
    rw [hm]


#print axioms physical_bare_window_restriction
end Response.SATModel.ReverseReport

namespace Response.SATModel.ReverseReport

def cutBareShape (k : ℕ) :
    (d : ℕ) → (s : BareShape d) → (ShapeLeaves d s → BareShape k) → BareShape (k+d)
  | 0,_,v => v ()
  | d+1,s,v =>
    (⟨s.1.1,fun i => (cutBareShape k d (s.1.2 i).1 (fun j => v ⟨⟨false,i,false⟩,j⟩),
                    cutBareShape k d (s.1.2 i).2 (fun j => v ⟨⟨false,i,true⟩,j⟩))⟩,
    ⟨s.2.1,fun i => (cutBareShape k d (s.2.2 i).1 (fun j => v ⟨⟨true,i,false⟩,j⟩),
                    cutBareShape k d (s.2.2 i).2 (fun j => v ⟨⟨true,i,true⟩,j⟩))⟩)

theorem cutWindow_prefix (k d : ℕ) (s : BareShape d) (z : ShapeLeaves d s → FieldWindow k) :
    readWindowPrefix k d (cutWindow k d s z)=s := by
  induction d with
  | zero => cases s; rfl
  | succ d ih =>
    obtain ⟨⟨m,s⟩,⟨n,t⟩⟩ := s
    simp [readWindowPrefix,cutWindow,rawRead,ih]

theorem cutWindow_fullShape (k d : ℕ) (s : BareShape d) (z : ShapeLeaves d s → FieldWindow k) :
    readBareShape (k+d) (cutWindow k d s z)=
      cutBareShape k d s (fun i => readBareShape k (z i)) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    obtain ⟨⟨m,s⟩,⟨n,t⟩⟩ := s
    change readBareShape (k+d+1) _ = _
    rw [readBareShape]
    simp [cutWindow,cutBareShape,rawRead,ih]

theorem cutWindow_rootField (k d : ℕ) (s : BareShape d) (z : ShapeLeaves d s → FieldWindow k) :
    windowField (k+d) (cutWindow k d s z)=
      windowField d (fixedWindow d s (fun i => windowField k (z i))) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    obtain ⟨⟨m,s⟩,⟨n,t⟩⟩ := s
    change windowField (k+d+1) _ = _
    conv_lhs => rw [windowField]
    conv_rhs => rw [windowField]
    simp [cutWindow,fixedWindow,rawRead,ih]

theorem cutBareShape_injective (k d : ℕ) (s : BareShape d) :
    Function.Injective (cutBareShape k d s) := by
  induction d with
  | zero =>
    intro v w h
    ext u
    cases u
    exact h
  | succ d ih =>
    obtain ⟨⟨m,s⟩,⟨n,t⟩⟩ := s
    intro v w h
    have hL := congrArg Prod.fst h
    have hR := congrArg Prod.snd h
    simp only [cutBareShape,Sigma.mk.injEq,heq_eq_eq,true_and] at hL hR
    funext i
    rcases i with ⟨⟨b,i,c⟩,j⟩
    cases b <;> cases c
    · exact congrFun (ih _ (congrArg Prod.fst (congrFun hL i))) j
    · exact congrFun (ih _ (congrArg Prod.snd (congrFun hL i))) j
    · exact congrFun (ih _ (congrArg Prod.fst (congrFun hR i))) j
    · exact congrFun (ih _ (congrArg Prod.snd (congrFun hR i))) j

theorem cutWindow_oldShape_cell (k d : ℕ) (s : BareShape d) (lab : ShapeLeaves d s → BareShape k) :
    (cutWindow k d s) ⁻¹' reportFibre (readBareShape (k+d)) (cutBareShape k d s lab) =
      Set.univ.pi (fun i => reportFibre (readBareShape k) (lab i)) := by
  ext z
  simp only [Set.mem_preimage,reportFibre,Set.mem_singleton_iff,Set.mem_univ_pi]
  rw [cutWindow_fullShape,(cutBareShape_injective k d s).eq_iff]
  exact funext_iff

#print axioms cutWindow_rootField
#print axioms cutWindow_oldShape_cell
end Response.SATModel.ReverseReport
