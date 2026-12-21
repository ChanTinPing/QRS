module

public import SATEnergyActualSoftReflection
public import SATEnergyRawMarkedRelayBound
@[expose] public section

/-!
# Physical law of the sign-swapped raw star and its vacancy event
-/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory ProbabilityTheory Filter Response.ER
namespace Response.SATModel.EnergyBridge

theorem swapRootLabelAddress_involutive : Function.Involutive swapRootLabelAddress := by
  intro l
  cases l with
  | nil => rfl
  | cons a l =>
    rcases a with ⟨s,n,b⟩
    cases s <;> rfl

theorem swapRootLabels_measurable : Measurable swapRootLabels := by
  unfold swapRootLabels
  exact (Measurable.of_eval (fun l => (measurable_pi_apply (swapRootLabelAddress l)).comp measurable_fst)).prodMk
    (Measurable.of_eval (fun l => (measurable_pi_apply (swapRootLabelAddress l)).comp measurable_snd))

theorem swapRootLabels_law (δ : UnitInterval) :
    MeasurePreserving swapRootLabels (isolatedLabelLaw δ) (isolatedLabelLaw δ) := by
  refine ⟨swapRootLabels_measurable,?_⟩
  let f := fun x : TapeAddress → ℕ → Option Bool × Bool => fun l => x (swapRootLabelAddress l)
  let g := fun x : TapeAddress → Bool => fun l => x (swapRootLabelAddress l)
  have hf : Measurable f := Measurable.of_eval (fun l => measurable_pi_apply (swapRootLabelAddress l))
  have hg : Measurable g := Measurable.of_eval (fun l => measurable_pi_apply (swapRootLabelAddress l))
  unfold isolatedLabelLaw
  change Measure.map (Prod.map f g) _ = _
  rw [← Measure.map_prod_map _ _ hf hg,iid_read_injective _ _ swapRootLabelAddress_involutive.injective,
    iid_read_injective _ _ swapRootLabelAddress_involutive.injective]

theorem swapStarChild_twice (p : WholeStar) (c : PhysicalChildIndex (gatherStar p)) :
    swapStarChild p (swapStarChild p.swap c) = c := by
  apply physicalChildAddress_injective (gatherStar p)
  rcases c with ⟨s,j,b⟩
  cases s <;> rfl

def swapStarChildEquiv (p : WholeStar) :
    PhysicalChildIndex (gatherStar p.swap) ≃ PhysicalChildIndex (gatherStar p) where
  toFun := swapStarChild p
  invFun := swapStarChild p.swap
  left_inv := swapStarChild_twice p.swap
  right_inv := swapStarChild_twice p

theorem swapStarChildReports_law (p : WholeStar) :
    MeasurePreserving (swapStarChildReports p) (rawChildHistories (gatherStar p))
      (rawChildHistories (gatherStar p.swap)) := by
  refine ⟨Measurable.of_eval (fun c => measurable_pi_apply (swapStarChild p c)),?_⟩
  let e := swapStarChildEquiv p
  let f := MeasurableEquiv.piCongrLeft (fun _ : PhysicalChildIndex (gatherStar p.swap) => MarkedPath) e.symm
  have he : swapStarChildReports p = f := by
    funext r c
    have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => MarkedPath) e.symm r (e c)
    rw [Equiv.symm_apply_apply] at h
    exact h.symm
  let μ := fun c : PhysicalChildIndex (gatherStar p.swap) =>
    halfFullKernel (indexedPhysicalHalf (gatherStar p.swap) c)
  have he' (c : PhysicalChildIndex (gatherStar p)) :
      μ (e.symm c) = halfFullKernel (indexedPhysicalHalf (gatherStar p) c) := by
    unfold μ
    congr 1
    rw [swapStarChild_bare]
    exact congrArg (indexedPhysicalHalf (gatherStar p)) (e.apply_symm_apply c)
  rw [he]
  unfold rawChildHistories
  simp_rw [← he']
  exact Measure.pi_map_piCongrLeft e.symm (β := fun _ => MarkedPath) μ

theorem physicalHalf_all_windows_ae :
    ∀ᵐ p ∂wholeBareLaw,∀ᵐ r ∂halfFullKernel p,∀ d,(r d).1=p := by
  filter_upwards [halfFullKernel_owns_bare,halfFullKernel_coherent] with p hp hc
  filter_upwards [hp,hc] with r hr ht
  exact fun d => (ht d).1.trans hr

theorem physicalHalf_all_windows_measurable :
    MeasurableSet {p : WholeHalf | ∀ᵐ r ∂halfFullKernel p,∀ d,(r d).1=p} := by
  let P : Set (WholeHalf × MarkedPath) := {x | ¬ ∀ d,(x.2 d).1=x.1}
  have hp : MeasurableSet P := by
    apply Measurable.setOf
    apply Measurable.not
    apply Measurable.forall
    intro d
    have hd : Measurable (fun r : MarkedPath => (r d).1) :=
      measurable_fst.comp (measurable_pi_apply d)
    exact (hd.comp measurable_snd).eq measurable_fst
  have he : {p : WholeHalf | ∀ᵐ r ∂halfFullKernel p,∀ d,(r d).1=p} =
      {p : WholeHalf | halfFullKernel p (Prod.mk p ⁻¹' P) = 0} := by
    ext p
    exact ae_iff
  rw [he]
  exact measurableSet_eq_fun (Kernel.measurable_kernel_prodMk_left hp) measurable_const

theorem trueRawChildren_all_windows (p : WholeHalf)
    (h : ∀ c,∀ᵐ r ∂halfFullKernel (indexedPhysicalHalf p c),∀ d,(r d).1=indexedPhysicalHalf p c) :
    ∀ᵐ r ∂rawChildHistories p,∀ c d,(r c d).1=indexedPhysicalHalf p c := by
  rw [ae_all_iff]
  intro c
  exact (measurePreserving_eval (μ := fun i : PhysicalChildIndex p =>
    halfFullKernel (indexedPhysicalHalf p i)) c).quasiMeasurePreserving.ae (h c)

theorem swappedRawOffVacancy_membership (p : WholeStar) (r : ChildHistoryFamily (gatherStar p))
    (Z : HalfClockLabels) (i : Fin 3) (L : ℕ)
    (hb : ∀ c d,(r c d).1 = indexedPhysicalHalf (gatherStar p) c) :
    (swapStarChildReports p r,swapRootLabels Z) ∈ rawOffVacancy (gatherStar p.swap) i L ↔
      (r,Z) ∈ rawOffVacancy (gatherStar p) i L := by
  let q := gatherStar p
  let q' := gatherStar p.swap
  let rr := swapStarChildReports p r
  let ZZ := swapRootLabels Z
  have hf : trueSoft (starClockWorld i q' rr ZZ) none i ↔ trueSoft (starClockWorld i q r Z) none i := by
    rw [starClockWorld_soft,starClockWorld_soft,swapStarArm_safe p r true,swapStarArm_safe p r false]
    exact and_comm
  have hre (p : WholeHalf) (r : ChildHistoryFamily p) (Z : HalfClockLabels) :
      (r,Z) ∈ rawOffVacancy p i L ↔ trueSoft (starClockWorld i p r Z) none i ∧
        isolatedClock i L (p,assembledHalf p r,Z) = L := by
    change (isolatedHardRead i (assembledHalf p r) = none ∧ _) ↔
      (isolatedHard i (buildIsolatedHalf (assembledHalf p r,Z)) = none ∧ _)
    rw [isolatedHard_matches]
    rfl
  rw [hre,hre,hf]
  apply and_congr_right
  intro hs
  rw [(swapPhysicalVacancy_clock p r Z i L hs hb).2]

theorem swappedRawOffVacancy_mass (δ : UnitInterval) (i : Fin 3) (t : ℕ) (p : WholeStar)
    (h : ∀ c,∀ᵐ r ∂halfFullKernel (indexedPhysicalHalf (gatherStar p) c),∀ d,
      (r d).1=indexedPhysicalHalf (gatherStar p) c) :
    ((rawChildHistories (gatherStar p.swap)).prod (isolatedLabelLaw δ))
      (rawOffVacancy (gatherStar p.swap) i t) =
    ((rawChildHistories (gatherStar p)).prod (isolatedLabelLaw δ))
      (rawOffVacancy (gatherStar p) i t) := by
  have hm := measurePreserving_pair (swapStarChildReports_law p) (swapRootLabels_law δ)
  rw [← hm.map_eq,Measure.map_apply hm.measurable (rawOffVacancy_measurable _ _ _)]
  apply measure_congr
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (trueRawChildren_all_windows _ h)] with x hx
  exact swappedRawOffVacancy_membership p x.1 x.2 i t hx

#print axioms swappedRawOffVacancy_mass
end Response.SATModel.EnergyBridge
