module

public import SATEnergyPhysicalSlotEnvironment
@[expose] public section

/-! The Campbell step with both physical arms present. Only the chosen
arm is size-biased. The other arm is kept as a fresh independent arm,
rather than conditioned on the parent response. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Response.ER
namespace Response.SATModel.EnergyBridge

variable {X : Type} [MeasurableSpace X] (P : ProbabilityMeasure X)

abbrev PhysicalArmPacket (X : Type) := CountedReport (X×X)

theorem counted_mk_embedding {Y : Type} [MeasurableSpace Y] (k : ℕ) :
    MeasurableEmbedding (Sigma.mk (β:=fun n : ℕ => Fin n → Y) k) where
  injective := fun _ _ h => by injection h
  measurable := measurable_sigma_mk_of k
  measurableSet_image' := by
    intro t ht
    let T := fun p : CountedReport Y => decide (p∈(Sigma.mk (β:=fun n : ℕ => Fin n → Y) k) '' t)
    have hT : Measurable T := by
      apply measurable_of_sigma_components
      intro n
      by_cases h : n=k
      · subst n
        have he (a : Fin k → Y) : T ⟨k,a⟩=decide (a∈t) := by
          unfold T
          congr 1
          apply propext
          constructor
          · rintro ⟨b,hb,he⟩
            have : b=a := by injection he
            exact this ▸ hb
          · exact fun ha => ⟨a,ha,rfl⟩
        simp_rw [he]
        have hbool : Measurable (fun a : Fin k → Y => if a ∈ t then true else false) :=
          Measurable.ite ht measurable_const measurable_const
        convert hbool using 1
        funext a
        by_cases ha : a ∈ t <;> simp [ha]
      · have he (a : Fin n→Y) : T ⟨n,a⟩=false := by
          apply decide_eq_false_iff_not.mpr
          rintro ⟨b,_,hb⟩
          exact h ((congrArg (fun p : CountedReport Y => p.1) hb).symm)
        simp_rw [he]
        exact measurable_const
    convert hT (measurableSet_singleton true) using 1
    ext p
    simp [T]

theorem measurable_of_counted_prod_left {Y T Z : Type} [MeasurableSpace Y] [MeasurableSpace T]
    [MeasurableSpace Z] {f : CountedReport Y × T → Z}
    (h : ∀ k,Measurable (fun q : (Fin k→Y)×T => f (⟨k,q.1⟩,q.2))) : Measurable f := by
  intro s hs
  have he : f ⁻¹' s = ⋃ k : ℕ, Prod.map (Sigma.mk (β:=fun n : ℕ => Fin n → Y) k) id ''
      ((fun q : (Fin k→Y)×T => f (⟨k,q.1⟩,q.2)) ⁻¹' s) := by
    ext q
    constructor
    · intro hq
      exact Set.mem_iUnion.mpr ⟨q.1.1,⟨(q.1.2,q.2),hq,rfl⟩⟩
    · intro hq
      obtain ⟨k,p,hp,rfl⟩ := Set.mem_iUnion.mp hq
      exact hp
  rw [he]
  exact MeasurableSet.iUnion (fun k => ((counted_mk_embedding k).prodMap MeasurableEmbedding.id).measurableSet_image' (h k hs))

def sideMarkedRead (G : (X×X) × (PhysicalArmPacket X × PhysicalArmPacket X) → ℝ≥0∞)
    (p : PhysicalArmPacket X × PhysicalArmPacket X) : ℝ≥0∞ :=
  countedMark (fun z => G (z.1,z.2,p.2)) p.1

theorem sideMarkedRead_measurable
    (G : (X×X) × (PhysicalArmPacket X × PhysicalArmPacket X) → ℝ≥0∞) (hG : Measurable G) :
    Measurable (sideMarkedRead G) := by
  let C := PhysicalArmPacket X
  have hm (k : ℕ) :
      Measurable (fun p : (Fin k → X×X) × C => sideMarkedRead G (⟨k,p.1⟩,p.2)) := by
    cases k with
    | zero => exact measurable_const
    | succ n =>
      change Measurable (fun p : (Fin (n+1) → X×X) × C =>
        ∑ j : Fin (n+1),G (p.1 j,⟨n,Fin.removeNth j p.1⟩,p.2))
      apply Finset.measurable_sum
      intro j _
      have hA : Measurable (fun p : (Fin (n+1) → X×X) × C => p.1 j) :=
        (measurable_pi_apply j).comp measurable_fst
      have hB : Measurable (fun p : (Fin (n+1) → X×X) × C =>
          (⟨n,Fin.removeNth j p.1⟩ : C)) :=
        (measurable_sigma_mk_of n).comp
          (Measurable.of_eval (fun i => (measurable_pi_apply (j.succAbove i)).comp measurable_fst))
      exact hG.comp (hA.prodMk (hB.prodMk measurable_snd))
  exact measurable_of_counted_prod_left hm

set_option maxHeartbeats 650000 in
theorem actual_side_mark_budget {d : ℝ} (hd : 0≤d)
    (G : (X×X) × (PhysicalArmPacket X × PhysicalArmPacket X) → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ p,sideMarkedRead G p
      ∂(physicalChildArmPrior P d).toMeasure.prod (physicalChildArmPrior P d).toMeasure) =
      ENNReal.ofReal d *
      (∫⁻ z,G z ∂(childPairPrior P).toMeasure.prod
        ((physicalChildArmPrior P d).toMeasure.prod (physicalChildArmPrior P d).toMeasure)) := by
  let C := PhysicalArmPacket X
  let A := (physicalChildArmPrior P d).toMeasure
  let Q := (childPairPrior P).toMeasure
  rw [lintegral_prod_symm' _ (sideMarkedRead_measurable G hG)]
  have hp (b : C) : (∫⁻ a,sideMarkedRead G (a,b) ∂A) =
      ENNReal.ofReal d*(∫⁻ p : (X×X)×C,G (p.1,p.2,b) ∂Q.prod A) := by
    have hm : Measurable (fun p : (X×X)×C => (p.1,(p.2,b))) :=
      measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
    let Gb := fun p : (X×X)×C => G (p.1,p.2,b)
    have hGb : Measurable Gb := hG.comp hm
    change (∫⁻ a,countedMark Gb a ∂(countedPoisson d (childPairPrior P)).toMeasure) =
      ENNReal.ofReal d*(∫⁻ p,Gb p ∂Q.prod (countedPoisson d (childPairPrior P)).toMeasure)
    exact countedPoisson_mark_lintegral (childPairPrior P) hd Gb hGb
  rw [show (∫⁻ b,∫⁻ a,sideMarkedRead G (a,b) ∂A ∂A) =
      ∫⁻ b,ENNReal.ofReal d*(∫⁻ p : (X×X)×C,G (p.1,p.2,b) ∂Q.prod A) ∂A from
    lintegral_congr hp]
  rw [lintegral_const_mul' (μ := A) (ENNReal.ofReal d)
    (fun b : C => ∫⁻ p : (X×X)×C,G (p.1,p.2,b) ∂Q.prod A) ENNReal.ofReal_ne_top]
  apply congrArg (fun r : ℝ≥0∞ => ENNReal.ofReal d * r)
  let g := fun p : ((X×X)×C)×C => G (p.1.1,p.1.2,p.2)
  have hg : Measurable g := hG.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  change ∫⁻ b,∫⁻ p,g (p,b) ∂Q.prod A ∂A = _
  rw [← lintegral_prod_symm' g hg]
  have hmap : Measure.map (MeasurableEquiv.prodAssoc (α:=X×X) (β:=C) (γ:=C)) ((Q.prod A).prod A) =
      Q.prod (A.prod A) := (measurePreserving_prodAssoc Q A A).map_eq
  exact (lintegral_map hG (MeasurableEquiv.prodAssoc (α:=X×X) (β:=C) (γ:=C)).measurable).symm.trans
    (congrArg (fun m => ∫⁻ p,G p ∂m) hmap)

#print axioms actual_side_mark_budget
end Response.SATModel.EnergyBridge
