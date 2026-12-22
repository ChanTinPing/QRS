module

public import TrueFourCycleEagerOccurrenceLifetime
public import TrueFourCycleDiagnosticSuffixMass
@[expose] public section

/-! Fixed-code reverse estimate: complete the actual private occurrence
lanes beyond the first physical diagnostic. Their paired cavity
probabilities are not supplied as a jointly independent hypothesis:
independence follows from the occurrence product and exact scanner
lifetime encoding. The physical history and its support certificate
are left unchanged. -/
namespace JSP960.TrueFourCycle
open JSP960.RemovalProcess JSP960.TerminalInvariants
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Replay
open JSP960.BookSingleSurvival.PreparedCalibration JSP960.BookSingleSurvival.OffPathTiming
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section

abbrev EffectiveLateSlot {m : ℕ} (old : Finset (Fin m)) := {j : Fin m // j ∉ old}

abbrev PrivateShapeTape (g : Graph) (os : List Offer)
    (F : LabelledPlane PhysicalShapeNode) (B : ℕ) :=
  Address Unit g (trimOffers os F.shapeBan) B → ℝ

def privateShapeTapeLaw (g : Graph) (os : List Offer)
    (F : LabelledPlane PhysicalShapeNode) (B : ℕ) :
    Measure (PrivateShapeTape g os F B) :=
  Measure.pi (fun _ => clockMeasure)

local instance privateShapeTapeLaw_probability (g : Graph) (os : List Offer)
    (F : LabelledPlane PhysicalShapeNode) (B : ℕ) :
    IsProbabilityMeasure (privateShapeTapeLaw g os F B) := by
  unfold privateShapeTapeLaw
  infer_instance

def freshEffectiveSuffixSection {m : ℕ} (old : Finset (Fin m))
    {g : Graph} {os : List Offer} (F : LabelledPlane PhysicalShapeNode) (B k : ℕ)
    (q : EffectiveLateSlot old → ShapeAssayRequest) (x : Fin m → ℝ) :
    Set (EffectiveLateSlot old → PrivateShapeTape g os F B) :=
  if ∀ j, x j ∈ Icc (0:ℝ) 1 then
    {y | ∀ j, x j.val ≤ shapePrivateLifetime F B k 2 (q j) (y j)}
  else ∅

theorem fresh_effective_suffix_section_paid
    {m : ℕ} (old : Finset (Fin m))
    {g : Graph} {os : List Offer} (F : LabelledPlane PhysicalShapeNode) (B k : ℕ)
    (q : EffectiveLateSlot old → ShapeAssayRequest) (x : Fin m → ℝ)
    (D : ℝ) (β : ℝ≥0∞)
    (hCall : ∀ j : EffectiveLateSlot old, ∀ t ∈ Icc (0:ℝ) 1,
      callMass (rootCall (g:=g) (os:=trimOffers os F.shapeBan) (L:=B) () (requestHostFocus g (q j))) k t
        ≤ β*weightENN D t) :
    (Measure.pi (fun _ : EffectiveLateSlot old => privateShapeTapeLaw g os F B))
        (freshEffectiveSuffixSection old F B k q x) ≤
      β^((Finset.univ \ old).card) * ∏ j ∈ Finset.univ \ old, weightENN D (x j) := by
  classical
  by_cases hX : ∀ j, x j ∈ Icc (0:ℝ) 1
  · unfold freshEffectiveSuffixSection
    rw [ite_eq_left hX]
    have hLim (j : EffectiveLateSlot old) : x j.val ≤ (2:ℝ) :=
      (hX j.val).2.trans (by norm_num)
    change (Measure.pi (fun _ : EffectiveLateSlot old => privateShapeTapeLaw g os F B))
      {y | ∀ j : EffectiveLateSlot old, x j.val≤shapePrivateLifetime F B k 2 (q j) (y j)} ≤ _
    have hJ := joint_shape_private_lifetime_law (g:=g) (os:=os) F B k 2 q
      (fun j => x j.val) hLim
    change (Measure.pi (fun _ : EffectiveLateSlot old => privateShapeTapeLaw g os F B))
      {y | ∀ j : EffectiveLateSlot old, x j.val≤shapePrivateLifetime F B k 2 (q j) (y j)} = _ at hJ
    rw [hJ]
    refine (Finset.prod_le_prod (fun j _ => hCall j _ (hX j.val))).trans_eq ?_
    rw [Finset.prod_mul_distrib]
    have hSub (i : Fin m) : i ∈ Finset.univ \ old ↔ i ∉ old := by simp
    rw [Finset.prod_subtype (Finset.univ \ old) hSub]
    simp only [Finset.prod_const]
    have hCard : (Finset.univ : Finset (EffectiveLateSlot old)).card = (Finset.univ \ old).card :=
      Finset.card_univ.trans (Fintype.card_of_subtype (Finset.univ \ old) hSub)
    rw [hCard]
  · unfold freshEffectiveSuffixSection
    rw [ite_eq_right hX,measure_empty]
    exact zero_le

theorem true_cut_paid_chain_with_actual_occurrence_suffix
    {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SFinite ν]
    (D : ℝ) (hD : 0 < D) (m : ℕ) (old : Finset (Fin m))
    {g : Graph} {os : List Offer} (F : LabelledPlane PhysicalShapeNode) (B k : ℕ)
    (q : EffectiveLateSlot old → ShapeAssayRequest)
    {E : Set ((Fin m → ℝ) ×
      (Y × (EffectiveLateSlot old → PrivateShapeTape g os F B)))} (hE : MeasurableSet E)
    (L : (Fin m → ℝ) → Set Y) (bL β : ℝ≥0∞)
    (hOrder : ∀ x : Fin m → ℝ, ¬StrictMono x → Prod.mk x ⁻¹' E=∅)
    (hCover : ∀ x : Fin m → ℝ, StrictMono x →
       Prod.mk x ⁻¹' E ⊆ L x ×ˢ (freshEffectiveSuffixSection old F B k q x))
    (hL : ∀ x : Fin m → ℝ, StrictMono x → ν (L x) ≤ bL*∏ j ∈ old, weightENN D (x j))
    (hCall : ∀ j : EffectiveLateSlot old, ∀ t ∈ Icc (0:ℝ) 1,
      callMass (rootCall (g:=g) (os:=trimOffers os F.shapeBan) (L:=B) () (requestHostFocus g (q j))) k t
        ≤ β*weightENN D t) :
    let ρ := Measure.pi (fun _ : EffectiveLateSlot old => privateShapeTapeLaw g os F B)
    ((Measure.pi (fun _ : Fin m => clockMeasure)).prod (ν.prod ρ)) E ≤
      (bL*β^((Finset.univ \ old).card)) *
        ((ENNReal.ofReal (paidWindowMass D 1))^m * (m.factorial : ℝ≥0∞)⁻¹) := by
  intro ρ
  exact true_cut_paid_chain_with_abstract_suffix ν ρ D hD m old hE L
    (freshEffectiveSuffixSection old F B k q) bL (β^((Finset.univ \ old).card))
    hOrder hCover hL (fun x _ => fresh_effective_suffix_section_paid old F B k q x D β hCall)

/-- In an effective core replay each endpoint's route uses **two distinct
singleton** tapes, not a paired-root tape. Give them different occurrence
addresses even if their actual physical faces coincide after the stop. -/
def freshEffectiveTwoLaneSection {m : ℕ} (old : Finset (Fin m))
    {g : Graph} {os : List Offer} (F : LabelledPlane PhysicalShapeNode) (B k : ℕ)
    (q : EffectiveLateSlot old → Bool → ShapeAssayRequest) (x : Fin m → ℝ) :
    Set ((EffectiveLateSlot old × Bool) → PrivateShapeTape g os F B) :=
  if ∀ j, x j ∈ Icc (0:ℝ) 1 then
    {y | ∀ j : EffectiveLateSlot old × Bool,
      x j.1.val ≤ shapePrivateLifetime F B k 2 (q j.1 j.2) (y j)}
  else ∅

theorem fresh_effective_two_lane_section_paid
    {m : ℕ} (old : Finset (Fin m))
    {g : Graph} {os : List Offer} (F : LabelledPlane PhysicalShapeNode) (B k : ℕ)
    (q : EffectiveLateSlot old → Bool → ShapeAssayRequest) (x : Fin m → ℝ)
    (D : ℝ) (β : ℝ≥0∞)
    (hCall : ∀ j : EffectiveLateSlot old, ∀ t ∈ Icc (0:ℝ) 1,
      callMass (rootCall (g:=g) (os:=trimOffers os F.shapeBan) (L:=B) () (requestHostFocus g (q j false))) k t *
      callMass (rootCall (g:=g) (os:=trimOffers os F.shapeBan) (L:=B) () (requestHostFocus g (q j true))) k t
        ≤ β*weightENN D t) :
    (Measure.pi (fun _ : EffectiveLateSlot old × Bool => privateShapeTapeLaw g os F B))
        (freshEffectiveTwoLaneSection old F B k q x) ≤
      β^((Finset.univ \ old).card) * ∏ j ∈ Finset.univ \ old, weightENN D (x j) := by
  classical
  by_cases hX : ∀ j, x j ∈ Icc (0:ℝ) 1
  · unfold freshEffectiveTwoLaneSection
    rw [ite_eq_left hX]
    let J := EffectiveLateSlot old × Bool
    have hLim (j : J) : x j.1.val ≤ (2:ℝ) := (hX j.1.val).2.trans (by norm_num)
    have hJ := joint_shape_private_lifetime_law (g:=g) (os:=os) F B k 2
      (fun j : J => q j.1 j.2) (fun j : J => x j.1.val) hLim
    change (Measure.pi (fun _ : J => privateShapeTapeLaw g os F B))
      {y | ∀ j : J, x j.1.val≤shapePrivateLifetime F B k 2 (q j.1 j.2) (y j)} = _ at hJ
    rw [hJ,Fintype.prod_prod_type]
    simp only [Fintype.prod_bool,mul_comm (a :=
      callMass (rootCall () (requestHostFocus g (q _ true))) k _)]
    refine (Finset.prod_le_prod (fun j _ => hCall j _ (hX j.val))).trans_eq ?_
    rw [Finset.prod_mul_distrib]
    have hSub (i : Fin m) : i ∈ Finset.univ \ old ↔ i ∉ old := by simp
    rw [Finset.prod_subtype (Finset.univ \ old) hSub]
    simp only [Finset.prod_const]
    have hCard : (Finset.univ : Finset (EffectiveLateSlot old)).card = (Finset.univ \ old).card :=
      Finset.card_univ.trans (Fintype.card_of_subtype (Finset.univ \ old) hSub)
    rw [hCard]
  · unfold freshEffectiveTwoLaneSection
    rw [ite_eq_right hX,measure_empty]
    exact zero_le

theorem true_cut_paid_chain_with_two_occurrence_lanes
    {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SFinite ν]
    (D : ℝ) (hD : 0 < D) (m : ℕ) (old : Finset (Fin m))
    {g : Graph} {os : List Offer} (F : LabelledPlane PhysicalShapeNode) (B k : ℕ)
    (q : EffectiveLateSlot old → Bool → ShapeAssayRequest)
    {E : Set ((Fin m → ℝ) ×
      (Y × ((EffectiveLateSlot old × Bool) → PrivateShapeTape g os F B)))} (hE : MeasurableSet E)
    (L : (Fin m → ℝ) → Set Y) (bL β : ℝ≥0∞)
    (hOrder : ∀ x : Fin m → ℝ, ¬StrictMono x → Prod.mk x ⁻¹' E=∅)
    (hCover : ∀ x : Fin m → ℝ, StrictMono x →
       Prod.mk x ⁻¹' E ⊆ L x ×ˢ (freshEffectiveTwoLaneSection old F B k q x))
    (hL : ∀ x : Fin m → ℝ, StrictMono x → ν (L x) ≤ bL*∏ j ∈ old, weightENN D (x j))
    (hCall : ∀ j : EffectiveLateSlot old, ∀ t ∈ Icc (0:ℝ) 1,
      callMass (rootCall (g:=g) (os:=trimOffers os F.shapeBan) (L:=B) () (requestHostFocus g (q j false))) k t *
      callMass (rootCall (g:=g) (os:=trimOffers os F.shapeBan) (L:=B) () (requestHostFocus g (q j true))) k t
        ≤ β*weightENN D t) :
    let ρ := Measure.pi (fun _ : EffectiveLateSlot old × Bool => privateShapeTapeLaw g os F B)
    ((Measure.pi (fun _ : Fin m => clockMeasure)).prod (ν.prod ρ)) E ≤
      (bL*β^((Finset.univ \ old).card)) *
        ((ENNReal.ofReal (paidWindowMass D 1))^m * (m.factorial : ℝ≥0∞)⁻¹) := by
  intro ρ
  exact true_cut_paid_chain_with_abstract_suffix ν ρ D hD m old hE L
    (freshEffectiveTwoLaneSection old F B k q) bL (β^((Finset.univ \ old).card))
    hOrder hCover hL (fun x _ => fresh_effective_two_lane_section_paid old F B k q x D β hCall)


end
end JSP960.TrueFourCycle

