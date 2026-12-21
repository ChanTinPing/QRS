module

public import BookSingleSurvivalLayoutCoverage
@[expose] public section

/-!
# Regroup the concrete tilted witness factors by parent call

The only analytic inputs below are the calibrated exact full private
survival probability and the lower bound on a single kept factor.
All geometry, competitor lists, and cost allocation are specialized
to the actual canonical path layout.
-/
namespace JSP960.BookSingleSurvival.PreparedCalibration
open MeasureTheory Set
open TerminalInvariants RemovalProcess Catalog Eager Replay
open LayoutCoverage LayoutDegrees PathLayout PreparedWitness SelectedChildren PathProjection
open OffPathEnvelope OffPathTiming CompetitionCones CompetitionConditioning WitnessTilt
open CandidateIntegral
open JSP960.BookPrivateCavity
open scoped ENNReal BigOperators List
universe u
noncomputable section

variable {Root : Type u} [Fintype Root] [DecidableEq Root]
variable {g : Graph} {os : List Offer} {L : Nat}
local instance : DecidableEq Offer := Classical.decEq _
local instance : DecidableEq (Address Root g os L) := Classical.decEq _
local instance (X : Layout Root os L) (focus : Root → Finset (HostEdge g)) :
    Fintype (Opps X focus) := Fintype.ofFinite _
local instance (X : Layout Root os L) (focus : Root → Finset (HostEdge g)) :
    DecidableEq (Opps X focus) := Classical.decEq _

def failMass (o : Address Root g os L) (j : Nat) (s : ℝ) : ℝ≥0∞ :=
  (Measure.pi (fun _ : Address Root g os L => clockMeasure)) {get |
    get o < s → rawFailed o j get}

omit [DecidableEq Root] in
theorem failMass_le_one (o : Address Root g os L) (j : Nat) (s : ℝ) :
    failMass o j s ≤ 1 := prob_le_one

def callMass (c : Call Root g os L) (j : Nat) (s : ℝ) : ℝ≥0∞ :=
  (Measure.pi (fun _ : Address Root g os L => clockMeasure)) {get |
    ((callScan c j s).run get).2 = true}

omit [DecidableEq Root] in
theorem full_factors (c : Call Root g os L) (j : Nat)
    (h : c.history.back.length + j ≤ L) (s : ℝ) :
    callMass c (j+1) s =
      ∏ o ∈ (catalog c).toFinset, failMass o j s := by
  classical
  rw [callMass,private_call_recursion clockMeasure c j h s,Finset.prod_subtype
    ((catalog c).toFinset) (fun o => List.mem_toFinset) (fun o => failMass o j s)]
  apply Finset.prod_congr rfl
  intro o _
  apply (raw_failure_complement clockMeasure o.1 j ?_ s).symm
  simpa only [(catalog_mem.mp o.2).1] using h

def childFuel (c : Call Root g os L) (fuel : Nat) : Nat :=
  fuel - c.history.back.length - 1

omit [Fintype Root] [DecidableEq Root] in
theorem childFuel_cap (c : Call Root g os L) (fuel : Nat) (hcap : fuel ≤ L+1) :
    c.history.back.length + childFuel c fuel ≤ L := by
  have := c.history.bounded
  unfold childFuel
  omega

variable (X : Layout Root os L) (focus : Root → Finset (HostEdge g))

def offAt (c : Call Root g os L) : Finset (Opps X focus) := by
  classical
  exact Finset.univ.filter (fun i => i.1.1 = c)

omit [DecidableEq Root] in
theorem offAt_spec (c : Call Root g os L) (i : Opps X focus) :
    i ∈ offAt X focus c ↔ i.1.1 = c := by
  classical
  simp [offAt]

omit [DecidableEq Root] in
theorem offAt_disjoint :
    (↑(sites X focus) : Set (Call Root g os L)).PairwiseDisjoint (offAt X focus) := by
  intro c _ d _ hne
  exact Finset.disjoint_left.mpr (fun i hc hd => hne (((offAt_spec X focus c i).mp hc).symm.trans
    ((offAt_spec X focus d i).mp hd)))

omit [DecidableEq Root] in
theorem offAt_union :
    (sites X focus).biUnion (offAt X focus) = Finset.univ := by
  classical
  ext i
  simp only [Finset.mem_univ,iff_true]
  obtain ⟨j,hj⟩ := i.2.2.2.2
  exact Finset.mem_biUnion.mpr ⟨i.1.1,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hj⟩,
    (offAt_spec X focus _ i).mpr rfl⟩

omit [DecidableEq Root] in
theorem offAt_root_empty (c : Call Root g os L) (h : rootSite c = true) :
    offAt X focus c = ∅ := by
  classical
  ext i
  simp only [Finset.notMem_empty,iff_false]
  intro hi
  exact i.2.2.1 (((offAt_spec X focus c i).mp hi).symm ▸ (rootSite_spec _).mp h)

omit [DecidableEq Root] in
theorem offAt_image_eq (c : Call Root g os L) (hc : c ∈ sites X focus) (h : rootSite c = false) :
    (offAt X focus c).image Subtype.val = (catalog c).toFinset \ selectedAt X focus c := by
  classical
  ext o
  simp only [Finset.mem_image,Finset.mem_sdiff,List.mem_toFinset]
  constructor
  · rintro ⟨i,hi,rfl⟩
    have ho := (offAt_spec X focus c i).mp hi
    subst c
    exact ⟨i.2.1,fun h => i.2.2.2.1
      ((selectedAt_iff_word X focus i.1 hc).mp h)⟩
  · intro hi
    have hOwn : o.1 = c := (catalog_mem.mp hi.1).1
    subst c
    have hNZ : o.1.history.back ≠ [] := by
      intro he
      have hh := (rootSite_spec _).mpr he
      simp [h] at hh
    have hSel : ¬selected X.r X.s (X.stem++X.left) (X.stem++X.right) o.1.root (word o) :=
      fun hh => hi.2 ((selectedAt_iff_word X focus o hc).mpr hh)
    have hSib : ∃ j : Ind X, (X.clock focus j).1 = o.1 := by
      obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hc
      exact ⟨j,hj⟩
    have hLegal : prospective X focus o := ⟨hi.1,hNZ,hSel,hSib⟩
    exact ⟨⟨o,hLegal⟩,(offAt_spec X focus _ _).mpr rfl,rfl⟩

omit [Fintype Root] [DecidableEq Root] in
theorem childrenOf_nonempty (c : Call Root g os L) (h : c ∈ sites X focus) :
    (childrenOf X focus c).Nonempty := by
  classical
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
  exact ⟨i,(childrenOf_spec X focus c i).mpr hi⟩

def siteCut (y : Triple X.lenStem X.lenLeft X.lenRight) (c : Call Root g os L) : ℝ := by
  classical
  exact if h : (childrenOf X focus c).Nonempty then (childrenOf X focus c).sup' h (slotTime y) else 0

omit [DecidableEq Root] in
theorem siteCut_eq_maxCut (y : Triple X.lenStem X.lenLeft X.lenRight)
    (c : Call Root g os L) (hc : c ∈ sites X focus) (o : Opps X focus)
    (ho : o ∈ offAt X focus c) : siteCut X focus y c = maxCut X focus y o := by
  classical
  have he : childrenOf X focus c = siblingSlots X focus o := by
    ext j
    rw [childrenOf_spec,siblingSlots_spec,(offAt_spec X focus c o).mp ho]
  unfold siteCut maxCut
  rw [dite_eq_left (childrenOf_nonempty X focus c hc)]
  exact Finset.sup'_congr _ he (fun _ _ => rfl)

omit [Fintype Root] [DecidableEq Root] in
theorem siteCut_of_max (y : Triple X.lenStem X.lenLeft X.lenRight)
    (c : Call Root g os L) (hc : c ∈ sites X focus) (i : Ind X)
    (hi : i ∈ childrenOf X focus c)
    (hm : ∀ j ∈ childrenOf X focus c, slotTime y j ≤ slotTime y i) :
    siteCut X focus y c = slotTime y i := by
  classical
  unfold siteCut
  rw [dite_eq_left (childrenOf_nonempty X focus c hc)]
  exact le_antisymm ((Finset.sup'_le_iff _ _).mpr hm) (Finset.le_sup' _ hi)

def siteMass (fuel : Nat) (y : Triple X.lenStem X.lenLeft X.lenRight)
    (c : Call Root g os L) : ℝ :=
  ∏ i ∈ offAt X focus c, (failMass i.1 (childFuel c fuel) (siteCut X focus y c)).toReal

omit [DecidableEq Root] in
theorem siteMass_nonneg (fuel : Nat) (y : Triple X.lenStem X.lenLeft X.lenRight)
    (c : Call Root g os L) : 0 ≤ siteMass X focus fuel y c :=
  Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg

omit [DecidableEq Root] in
theorem siteMass_le_one (fuel : Nat) (y : Triple X.lenStem X.lenLeft X.lenRight)
    (c : Call Root g os L) : siteMass X focus fuel y c ≤ 1 := by
  unfold siteMass
  apply Finset.prod_le_one₀ (fun _ _ => ENNReal.toReal_nonneg)
  intro i _
  rw [← ENNReal.toReal_one]
  apply ENNReal.toReal_mono ENNReal.one_ne_top
  exact failMass_le_one _ _ _

/-- Exact calibration hypotheses at calls of the retained witness.
They are expressed in original private query probabilities. -/
def SiteCalibrated (D : ℝ) (fuel : Nat) : Prop :=
  ∀ c ∈ sites X focus, rootSite c = false → ∀ t ∈ Icc (0:ℝ) 1,
    (callMass c (childFuel c fuel + 1) t).toReal ≤ (9:ℝ)/8 * weight D t ∧
      ∀ o ∈ selectedAt X focus c, (3:ℝ)/4 ≤ (failMass o (childFuel c fuel) t).toReal

omit [DecidableEq Root] in
theorem siteMass_of_calibrated {D : ℝ} (fuel : Nat) (hCap : fuel ≤ L+1)
    (hLegal : ∀ i : Ind X, X.clock focus i ∈ catalog (X.clock focus i).1)
    (hCal : SiteCalibrated X focus D fuel)
    (y : Triple X.lenStem X.lenLeft X.lenRight) (hUnit : y ∈ clockBox _ _ _)
    (c : Call Root g os L) (hc : c ∈ sites X focus) (hr : rootSite c = false)
    (i : Ind X) (hi : i ∈ childrenOf X focus c)
    (hm : ∀ j ∈ childrenOf X focus c, slotTime y j ≤ slotTime y i) :
    siteMass X focus fuel y c ≤ 2 * weight D (slotTime y i) := by
  classical
  let F (o : Address Root g os L) :=
    (failMass o (childFuel c fuel) (slotTime y i)).toReal
  have hProd : siteMass X focus fuel y c = ∏ o ∈ (catalog c).toFinset \ selectedAt X focus c, F o := by
    unfold siteMass
    rw [siteCut_of_max X focus y c hc i hi hm,← offAt_image_eq X focus c hc hr,
      Finset.prod_image (fun x _ z _ h => Subtype.ext h)]
  have hsub : selectedAt X focus c ⊆ (catalog c).toFinset := by
    intro o ho
    obtain ⟨hOwner,j,rfl⟩ := (mem_selectedAt X focus c o).mp ho
    exact List.mem_toFinset.mpr (hOwner ▸ hLegal j)
  have hSize : (selectedAt X focus c).card ≤ 2 := by
    rw [selectedAt_card]
    exact childrenOf_card_le X focus c
  have hC := hCal c hc hr (slotTime y i) (hUnit i)
  have hAll : (∏ o ∈ (catalog c).toFinset, F o) ≤ (9:ℝ)/8 * weight D (slotTime y i) := by
    rw [← ENNReal.toReal_prod,
      ← full_factors c _ (childFuel_cap c fuel hCap)]
    exact hC.1
  rw [hProd]
  exact remove_at_most_two (catalog c).toFinset (selectedAt X focus c) hsub hSize F
    (fun _ _ => ENNReal.toReal_nonneg) hC.2 hAll

omit [DecidableEq Root] in
theorem local_product_as_site (fuel : Nat) (hCap : fuel ≤ L+1)
    (y : Triple X.lenStem X.lenLeft X.lenRight) :
    (∏ i : Opps X focus,
      (Measure.pi (fun _ : {q // assignCone (fun o : Opps X focus => o.1) q = some i} => clockMeasure))
        (allowedCompetitor (fun o : Opps X focus => o.1) i
          (fun o => childFuel o.1.1 fuel) (maxCut X focus y))).toReal =
    ∏ c ∈ sites X focus, siteMass X focus fuel y c := by
  classical
  rw [ENNReal.toReal_prod,← offAt_union X focus,Finset.prod_biUnion (offAt_disjoint X focus)]
  apply Finset.prod_congr rfl
  intro c hc
  unfold siteMass
  apply Finset.prod_congr rfl
  intro i hi
  have hOwner := (offAt_spec X focus c i).mp hi
  have hDis (i j : Opps X focus) (h : i ≠ j) : Disjoint (Cone i.1) (Cone j.1) :=
    distinct_off_cones _ (selected_prefix_closed X.r X.s _ _) focus
      (prospect_nonroot X focus i).off (prospect_nonroot X focus j).off
      (prospect_encoded X focus i) (prospect_encoded X focus j) (fun hh => h (Subtype.ext hh))
  have hCap' (i : Opps X focus) : i.1.1.history.back.length + childFuel i.1.1 fuel ≤ L :=
    childFuel_cap _ _ hCap
  have hh := local_failure_integral clockMeasure (fun o : Opps X focus => o.1) hDis
    (fun o => childFuel o.1.1 fuel) hCap' (maxCut X focus y) i
  have he := raw_failure_complement clockMeasure i.1 (childFuel i.1.1 fuel) (hCap' i) (maxCut X focus y i)
  rw [hh, ← he]
  change (failMass i.1 (childFuel i.1.1 fuel) (maxCut X focus y i)).toReal = _
  rw [hOwner,← siteCut_eq_maxCut X focus y c hc i hi]

omit [DecidableEq Root] in
/-- For prepared genuine witness templates, no clock or branching
factor remains a hypothesis: only the two exact cavity estimates in
SiteCalibrated (and that the selected children are legal candidates). -/
theorem prepared_calibrated {D : ℝ} (hD : 0 ≤ D) (fuel : Nat) (hCap : fuel ≤ L+1)
    (hLegal : ∀ i : Ind X, X.clock focus i ∈ catalog (X.clock focus i).1)
    (hCal : SiteCalibrated X focus D fuel) :
    WitnessTilt.Shape.Calibrated (prepared X focus fuel hCap) D
      (ENNReal.ofReal ((scale D)^3 * (2:ℝ)^(X.lenStem+X.lenLeft+X.lenRight))) := by
  classical
  intro y hy
  have hUnit : y ∈ clockBox _ _ _ := hy.2
  let f₀ := fun i : Opps X focus =>
    (Measure.pi (fun _ : {q // assignCone (fun o : Opps X focus => o.1) q = some i} => clockMeasure))
      (allowedCompetitor (fun o : Opps X focus => o.1) i
        (fun o => childFuel o.1.1 fuel) (maxCut X focus y))
  have hf : ∀ i, f₀ i ≤ 1 := fun _ => prob_le_one
  have hFT : (∏ i, f₀ i) ≠ ⊤ :=
    ((Finset.prod_le_one (fun i _ => hf i)).trans_lt
      ENNReal.one_lt_top).ne
  have hU : ∀ i ∈ (Finset.univ : Finset (Ind X)), 0 ≤ slotTime y i := fun i _ => (hUnit i).1
  have hP : ∀ c ∈ sites X focus, siteMass X focus fuel y c ≤
      (2:ℝ)^(childrenOf X focus c).card * scale D ^ penalty (rootSite c) (childrenOf X focus c).card *
        ∏ j ∈ childrenOf X focus c, weight D (slotTime y j) := by
    intro c hc
    apply local_allocation (childrenOf X focus c) (slotTime y)
      (fun i _ => hUnit i) hD (rootSite c) (childrenOf_card_le X focus c)
      (siteMass_le_one X focus fuel y c)
    exact siteMass_of_calibrated X focus fuel hCap hLegal hCal y hUnit c hc
  have hRes := assemble_allocation (sites X focus) (childrenOf X focus) rootSite Finset.univ
    (sites_children_univ X focus).symm (sites_children_disjoint X focus)
    D hD (slotTime y) hU (siteMass X focus fuel y) (fun c _ => siteMass_nonneg X focus fuel y c)
    hP (scale_cost_le_three X focus)
  have hEq := local_product_as_site X focus fuel hCap y
  have hCard : (Finset.univ : Finset (Ind X)).card = X.lenStem+X.lenLeft+X.lenRight := by
    simp [Ind,Slots]
  rw [hCard,← hEq] at hRes
  change (∏ i, f₀ i) ≤ _
  have hEN := ENNReal.ofReal_le_ofReal hRes
  have hn : 0 ≤ (scale D)^3 * (2:ℝ)^(X.lenStem+X.lenLeft+X.lenRight) :=
    mul_nonneg (pow_nonneg (scale_pos hD).le _) (by positivity)
  rw [ENNReal.ofReal_toReal hFT,ENNReal.ofReal_mul hn,
    ENNReal.ofReal_prod_of_nonneg (fun i hi => (weight_pos hD (hU i hi)).le)] at hEN
  convert hEN using 1
  rw [threeWeight,Fintype.prod_sum_type,Fintype.prod_sum_type]
  rfl

end
end JSP960.BookSingleSurvival.PreparedCalibration
