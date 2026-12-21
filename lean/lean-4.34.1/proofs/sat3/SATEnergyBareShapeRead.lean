module

public import SATEnergyWholeStar
public import SATEnergyCountableReadFiltration
@[expose] public section

/-! Discrete bare half labels record the signed counts and labelled child
positions, not the real AV boundary field. Shapes are countable and have
honest deterministic ancestor maps on the coherent physical sample space. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Function
namespace Response.SATModel.EnergyBridge

@[reducible] def BareShape : ℕ → Type
  | 0 => Unit
  | d+1 => CountedReport (BareShape d × BareShape d) × CountedReport (BareShape d × BareShape d)

@[instance_reducible] instance bareShapeSpace (d : ℕ) : MeasurableSpace (BareShape d) := by
  induction d with
  | zero => exact inferInstanceAs (MeasurableSpace Unit)
  | succ d ih =>
    letI : MeasurableSpace (BareShape d) := ih
    exact inferInstanceAs (MeasurableSpace
      (CountedReport (BareShape d × BareShape d) × CountedReport (BareShape d × BareShape d)))

instance bareShape_countable (d : ℕ) : Countable (BareShape d) := by
  induction d with
  | zero => exact inferInstanceAs (Countable Unit)
  | succ d ih =>
    let _ : Countable (BareShape d) := ih
    exact inferInstanceAs (Countable
      (CountedReport (BareShape d × BareShape d) × CountedReport (BareShape d × BareShape d)))

theorem countedReport_singleton {X : Type} [MeasurableSpace X] [MeasurableSingletonClass X] :
    MeasurableSingletonClass (CountedReport X) := by
  constructor
  rintro ⟨k,r⟩
  let eqtest (p : CountedReport X) : Bool := decide (p=⟨k,r⟩)
  have hg : Measurable eqtest := by
    apply measurable_of_sigma_components
    intro j
    by_cases h : j=k
    · subst j
      have hE : eqtest ∘ (Sigma.mk (β:=fun n : ℕ => Fin n → X) k) =
          (fun s : Fin k → X => decide (s=r)) := by
        funext s
        simp [eqtest]
      change Measurable (eqtest ∘ (Sigma.mk (β:=fun n : ℕ => Fin n → X) k))
      rw [hE]
      have hS : MeasurableSet {s : Fin k → X | s = r} := measurableSet_singleton r
      have hb : Measurable (fun s : Fin k → X => if s = r then true else false) :=
        Measurable.ite hS measurable_const measurable_const
      convert hb using 1
      funext s
      by_cases h : s = r <;> simp [h]
    · have hE : eqtest ∘ (Sigma.mk (β:=fun n : ℕ => Fin n → X) j) = fun _ => false := by
        funext s
        have hn : (⟨j,s⟩ : CountedReport X) ≠ ⟨k,r⟩ := fun e => h (congrArg Sigma.fst e)
        simp [eqtest,hn]
      change Measurable (eqtest ∘ (Sigma.mk (β:=fun n : ℕ => Fin n → X) j))
      rw [hE]
      exact measurable_const
  convert hg (measurableSet_singleton true) using 1
  ext p
  simp [eqtest]

instance bareShape_singleton (d : ℕ) : MeasurableSingletonClass (BareShape d) := by
  induction d with
  | zero => exact inferInstanceAs (MeasurableSingletonClass Unit)
  | succ d ih =>
    let _ : MeasurableSingletonClass (BareShape d) := ih
    let _ := countedReport_singleton (X:=BareShape d × BareShape d)
    exact inferInstanceAs (MeasurableSingletonClass
      (CountedReport (BareShape d × BareShape d) × CountedReport (BareShape d × BareShape d)))

def readBareShape : (d : ℕ) → FieldWindow d → BareShape d
  | 0,_ => ()
  | d+1,p => Prod.map
    (rawRead (Prod.map (readBareShape d) (readBareShape d)))
    (rawRead (Prod.map (readBareShape d) (readBareShape d))) p

def dropBareShape : (d : ℕ) → BareShape (d+1) → BareShape d
  | 0,_ => ()
  | d+1,p => Prod.map
    (rawRead (Prod.map (dropBareShape d) (dropBareShape d)))
    (rawRead (Prod.map (dropBareShape d) (dropBareShape d))) p

theorem readBareShape_measurable (d : ℕ) : Measurable (readBareShape d) := by
  induction d with
  | zero => exact measurable_const
  | succ d ih => exact (rawRead_meas (ih.prodMap ih)).prodMap (rawRead_meas (ih.prodMap ih))

theorem readBareShape_coarse (d : ℕ) (p : FieldWindow (d+1)) :
    readBareShape d (coarseWindow d p) = dropBareShape d (readBareShape (d+1) p) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    obtain ⟨⟨k,l⟩,⟨j,r⟩⟩ := p
    change (Sigma.mk (β:=fun n : ℕ => Fin n → BareShape d × BareShape d) k (fun i => (readBareShape d (coarseWindow d (l i).1),
        readBareShape d (coarseWindow d (l i).2))),
      Sigma.mk (β:=fun n : ℕ => Fin n → BareShape d × BareShape d) j (fun i => (readBareShape d (coarseWindow d (r i).1),
        readBareShape d (coarseWindow d (r i).2)))) =
      (Sigma.mk (β:=fun n : ℕ => Fin n → BareShape d × BareShape d) k (fun i => (dropBareShape d (readBareShape (d+1) (l i).1),
        dropBareShape d (readBareShape (d+1) (l i).2))),
      Sigma.mk (β:=fun n : ℕ => Fin n → BareShape d × BareShape d) j (fun i => (dropBareShape d (readBareShape (d+1) (r i).1),
        dropBareShape d (readBareShape (d+1) (r i).2))))
    simp_rw [ih]

abbrev CoherentHalf := {p : WholeHalf // windowCoherent p}

def coherentBareRead (d : ℕ) (p : CoherentHalf) : BareShape d := readBareShape d (p.val d)

theorem coherentBareRead_measurable (d : ℕ) : Measurable (coherentBareRead d) :=
  (readBareShape_measurable d).comp ((measurable_pi_apply d).comp measurable_subtypeVal)

theorem coherentBareRead_step (d : ℕ) (p : CoherentHalf) :
    coherentBareRead d p = dropBareShape d (coherentBareRead (d+1) p) := by
  change readBareShape d (p.val d)=dropBareShape d (readBareShape (d+1) (p.val (d+1)))
  rw [p.property d,readBareShape_coarse]

theorem coherentBareRead_nested (i j : ℕ) (h : i≤j) :
    ∃ q : BareShape j → BareShape i,coherentBareRead i=q ∘ coherentBareRead j := by
  induction h with
  | refl => exact ⟨id,rfl⟩
  | @step k _ ih =>
    obtain ⟨q,hq⟩ := ih
    refine ⟨q ∘ dropBareShape k,?_⟩
    funext p
    exact congrFun hq p |>.trans (congrArg q (coherentBareRead_step k p))

#print axioms readBareShape_coarse
#print axioms coherentBareRead_nested
end Response.SATModel.EnergyBridge