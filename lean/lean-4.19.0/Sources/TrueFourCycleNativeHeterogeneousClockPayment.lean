module

public import TrueFourCycleOrderedPartialCombined
public import TrueFourCycleNativeActualInvokedOldSection
public import TrueFourCycleNativeLatePrivateProduct
public import TrueFourCycleEffectiveFlipPay
@[expose] public section

/-! Finish one fixed-code product/time payment with heterogeneous
catalogues: the old actual assay may ban the enlarged retained
support, while the new singleton tapes use the *original* effective
core ban. No monotonicity in changing one ban into the other is
asserted or needed. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.Eager JSP960.BookSingleSurvival.OffPathTiming
open JSP960.BookSingleSurvival.PreparedCalibration
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity MeasureTheory Set
open scoped ENNReal BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {g : Graph} {os : List Offer} {B m : ℕ}

abbrev PrivateTapeForBan (g : Graph) (os : List Offer) (B : ℕ) (ban : Finset Offer) :=
  Address Unit g (trimOffers os ban) B→ℝ

local instance privateTapeForBan_probability (ban : Finset Offer) :
    IsProbabilityMeasure (PriorityClockLaw.clockMeasure clockMeasure : Measure (PrivateTapeForBan g os B ban)) := by
  letI := clockMeasure_isProbability
  unfold PriorityClockLaw.clockMeasure
  infer_instance

def freshPairedPrivateSection (fresh : Finset (Fin m)) (lateBan : Finset Offer)
    (k : ℕ) (c : fresh→Bool→Call Unit g (trimOffers os lateBan) B) (t : Fin m→ℝ) :
    Set (fresh×Bool→PrivateTapeForBan g os B lateBan) :=
  {y | ∀ j : fresh×Bool,(timed (y j) catalog nextCall k (c j.1 j.2) (t j.1.val)).2=true}

theorem fresh_paired_private_section_exact
    (fresh : Finset (Fin m)) (lateBan : Finset Offer)
    (k : ℕ) (c : fresh→Bool→Call Unit g (trimOffers os lateBan) B) (t : Fin m→ℝ) :
    (Measure.pi (fun _ : fresh×Bool=>(PriorityClockLaw.clockMeasure clockMeasure :
        Measure (PrivateTapeForBan g os B lateBan)))) (freshPairedPrivateSection fresh lateBan k c t) =
      ∏ j : fresh,callMass (c j false) k (t j.val)*callMass (c j true) k (t j.val) := by
  classical
  let S (j : fresh×Bool) := {y : PrivateTapeForBan g os B lateBan |
    (timed y catalog nextCall k (c j.1 j.2) (t j.1.val)).2=true}
  have hRect : freshPairedPrivateSection fresh lateBan k c t=univ.pi S := by
    ext y
    simp [freshPairedPrivateSection,S]
  rw [hRect,Measure.pi_pi,Fintype.prod_prod_type]
  have hSingle (j : fresh×Bool) : PriorityClockLaw.clockMeasure clockMeasure (S j)=
      callMass (c j.1 j.2) k (t j.1.val) := by
    unfold S callMass
    congr 1
    ext y
    exact Iff.of_eq (congrArg (·=true) (congrArg Prod.snd
      (timed_reads y catalog nextCall k (c j.1 j.2) (t j.1.val))))
  simp only [hSingle,Fintype.prod_bool]
  apply Finset.prod_congr rfl
  intro j _
  exact mul_comm _ _

set_option maxHeartbeats 2100000 in
theorem fixed_code_heterogeneous_old_and_fresh_clock_payment
    {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SFinite ν]
    (old fresh : Finset (Fin m)) (hDis : Disjoint old fresh)
    (D : ℝ) (hD : 0<D) (β₀ β₁ : ℝ≥0∞)
    (oldBan lateBan : Finset Offer) (k₀ k₁ : ℕ)
    (a : old→Call Unit g (trimOffers os oldBan) B)
    (b : fresh→Bool→Call Unit g (trimOffers os lateBan) B)
    (L : (Fin m→ℝ)→Set Y)
    {E : Set ((Fin m→ℝ)×(Y×(fresh×Bool→PrivateTapeForBan g os B lateBan)))}
    (hE : MeasurableSet E)
    (hOrder : ∀ x : Fin m→ℝ, ¬StrictMono x → Prod.mk x ⁻¹' E=∅)
    (hBox : ∀ x : Fin m→ℝ, ¬(∀ j,x j∈Icc (0:ℝ) 1) → Prod.mk x ⁻¹' E=∅)
    (hCover : ∀ x : Fin m→ℝ, StrictMono x → (∀ j,x j∈Icc (0:ℝ) 1) →
      Prod.mk x ⁻¹' E⊆L x×ˢfreshPairedPrivateSection fresh lateBan k₁ b x)
    (hOldSection : ∀ x : Fin m→ℝ, StrictMono x → (∀ j,x j∈Icc (0:ℝ) 1) →
      ν (L x)≤∏ j : old,callMass (a j) k₀ (x j.val))
    (hOldCal : ∀ j : old,∀ t∈Icc (0:ℝ) 1,callMass (a j) k₀ t≤β₀*weightENN D t)
    (hLateCal : ∀ j : fresh,∀ t∈Icc (0:ℝ) 1,
      callMass (b j false) k₁ t*callMass (b j true) k₁ t≤β₁*weightENN D t) :
    let ρ := Measure.pi (fun _ : fresh×Bool=>(PriorityClockLaw.clockMeasure clockMeasure :
      Measure (PrivateTapeForBan g os B lateBan)))
    ((Measure.pi (fun _ : Fin m=>clockMeasure)).prod (ν.prod ρ)) E ≤
      (β₀^old.card*β₁^fresh.card*(ENNReal.ofReal (1+2*D))^((Finset.univ \ (old∪fresh)).card)) *
      ((ENNReal.ofReal (paidWindowMass D 1))^m * (m.factorial : ℝ≥0∞)⁻¹) := by
  classical
  intro ρ
  apply fixed_ordered_prefix_suffix_with_skips ν ρ old fresh hDis D hD hE L
    (freshPairedPrivateSection fresh lateBan k₁ b) (β₀^old.card) (β₁^fresh.card) hOrder hBox hCover
  · intro x hX hU
    refine (hOldSection x hX hU).trans ((Finset.prod_le_prod' (fun j _=>hOldCal j _ (hU j.val))).trans_eq ?_)
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_coe]
    congr 1
    exact (Finset.prod_subtype old (fun _=>Iff.rfl) (fun j : Fin m=>weightENN D (x j))).symm
  · intro x _ hU
    rw [show ρ (freshPairedPrivateSection fresh lateBan k₁ b x)=_ from
      fresh_paired_private_section_exact fresh lateBan k₁ b x]
    refine (Finset.prod_le_prod' (fun j _=>hLateCal j _ (hU j.val))).trans_eq ?_
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_coe]
    congr 1
    exact (Finset.prod_subtype fresh (fun _=>Iff.rfl) (fun j : Fin m=>weightENN D (x j))).symm

end
end JSP960.TrueFourCycle

