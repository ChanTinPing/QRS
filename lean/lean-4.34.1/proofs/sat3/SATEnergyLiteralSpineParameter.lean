module

public import SATEnergyLiteralSignedSpineStep
@[expose] public section

/-! Uniform measurability of the literal signed marking operation with
an arbitrary surviving reader parameter. Needed to compose exact marks,
not just to compare each of their one-dimensional marginals. -/
noncomputable section
open scoped Classical ENNReal BigOperators
open MeasureTheory Set Response.ER
namespace Response.SATModel.EnergyBridge

variable {X Z : Type} [MeasurableSpace X] [MeasurableSpace Z]
abbrev ArmPairOf (X : Type) := PhysicalArmPacket X × PhysicalArmPacket X
abbrev MarkInputs (X : Type) := (X×X) × ArmPairOf X

theorem sideMarkedRead_param_measurable {G : Z×MarkInputs X→ℝ≥0∞} (hG : Measurable G) :
    Measurable (fun p : Z×ArmPairOf X => sideMarkedRead (fun t => G (p.1,t)) p.2) := by
  let C := PhysicalArmPacket X
  let e := fun p : Z×(C×C) => (p.2.1,p.1,p.2.2)
  have he : Measurable e := measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd)
  let f := fun p : C×(Z×C) => sideMarkedRead (fun t => G (p.2.1,t)) (p.1,p.2.2)
  have hm : Measurable f := by
    apply measurable_of_counted_prod_left
    intro k
    cases k with
    | zero => exact measurable_const
    | succ k =>
      change Measurable (fun p : (Fin (k+1)→X×X) × (Z×C) =>
        ∑ j : Fin (k+1),G (p.2.1,p.1 j,⟨k,Fin.removeNth j p.1⟩,p.2.2))
      apply Finset.measurable_sum
      intro j _
      have h₁ : Measurable (fun p : (Fin (k+1)→X×X) × (Z×C) => p.2.1) := measurable_snd.fst
      have h₂ : Measurable (fun p : (Fin (k+1)→X×X) × (Z×C) => p.1 j) :=
        (measurable_pi_apply j).comp measurable_fst
      have h₃ : Measurable (fun p : (Fin (k+1)→X×X) × (Z×C) =>
          (⟨k,Fin.removeNth j p.1⟩ : C)) :=
        (measurable_sigma_mk_of k).comp (Measurable.of_eval (fun i =>
          (measurable_pi_apply (j.succAbove i)).comp measurable_fst))
      have h₄ : Measurable (fun p : (Fin (k+1)→X×X) × (Z×C) => p.2.2) := measurable_snd.snd
      exact hG.comp (h₁.prodMk (h₂.prodMk (h₃.prodMk h₄)))
  change Measurable (f ∘ e)
  exact hm.comp he

theorem bothLiteralSlots_param_measurable {f : X→UnitInterval} (hf : Measurable f)
    {G : Z×(X×SlotEnvironment)→ℝ≥0∞} (hG : Measurable G) :
    Measurable (fun p : Z×MarkInputs X => bothLiteralSlotReads f (fun q => G (p.1,q)) p.2) := by
  let R := Z×MarkInputs X
  let read := fun p : R => oneLiteralSlotRead f (fun q => G (p.1,q)) p.2
  have h₀ : Measurable (fun p : R => p.1) := measurable_fst
  have h₁ : Measurable (fun p : R => p.2.1.1) := measurable_snd.fst.fst
  have h₂ : Measurable (fun p : R => f p.2.1.2) := hf.comp measurable_snd.fst.snd
  have ha : Measurable (fun p : R => fieldArmRead f p.2.2.1) :=
    (fieldArmRead_measurable hf).comp measurable_snd.snd.fst
  have hb : Measurable (fun p : R => fieldArmRead f p.2.2.2) :=
    (fieldArmRead_measurable hf).comp measurable_snd.snd.snd
  have hr : Measurable read := hG.comp (h₀.prodMk (h₁.prodMk (h₂.prodMk (ha.prodMk hb))))
  let sw : R→R := Prod.map id (Prod.map Prod.swap id)
  have hsw : Measurable sw := measurable_id.prodMap (measurable_swap.prodMap measurable_id)
  change Measurable (fun p : R => read p+read (sw p))
  exact hr.add (hr.comp hsw)

theorem literalSignedSlot_param_measurable {f : X→UnitInterval} (hf : Measurable f)
    {G : Z×(X×SignedSlotEnvironment)→ℝ≥0∞} (hG : Measurable G) :
    Measurable (fun p : Z×ArmPairOf X => literalSignedSlotRead f (fun q => G (p.1,q)) p.2) := by
  let A := Z×(X×SlotEnvironment)
  let F (b : Bool) := fun q : A => G (q.1,q.2.1,b,q.2.2)
  have hF (b : Bool) : Measurable (F b) := hG.comp
    (measurable_fst.prodMk (measurable_snd.fst.prodMk (measurable_const.prodMk measurable_snd.snd)))
  let J (b : Bool) := fun q : Z×MarkInputs X => bothLiteralSlotReads f (fun p => F b (q.1,p)) q.2
  have hJ (b : Bool) : Measurable (J b) := bothLiteralSlots_param_measurable hf (hF b)
  let S (b : Bool) := fun q : Z×ArmPairOf X => sideMarkedRead (fun p => J b (q.1,p)) q.2
  have hS (b : Bool) : Measurable (S b) := sideMarkedRead_param_measurable (hJ b)
  change Measurable (fun q : Z×ArmPairOf X => S false q+S true ((Prod.map id Prod.swap) q))
  exact (hS false).add ((hS true).comp (measurable_id.prodMap measurable_swap))

#print axioms sideMarkedRead_param_measurable
#print axioms literalSignedSlot_param_measurable
end Response.SATModel.EnergyBridge
