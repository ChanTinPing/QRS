module

public import TrueFourCycleNativeLateTetraExteriorDeck
@[expose] public section

/-! On an actual host and a fixed chart code, reconstruct the uniquely
marked candidate and the exact original-tape event. Nonlive,
incompatible or absent chart entries are empty, never reweighted. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
open JSP960.BookSingleSurvival.PreparedCalibration JSP960.BookSingleSurvival.OffPathTiming
open AnnotatedProgram MeasureTheory Set
open scoped List ENNReal
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B n b C m : ℕ}
local instance (P : Prop) : Decidable P := Classical.propDecidable P

def tetraExteriorCataloguedEvent
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (hSix : seed.card=6) (seen : Finset ℕ) (ban : Finset Offer)
    (q : ℕ) (phys : OfferType os≃Fin m)
    (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (code : CappedShapeCode n seed.card b 0 1 C) (j : tetraExteriorAlphabet)
    (Y : List (OfferType (trimOffers os ban))) (s : ℕ) :
    Set (ScopeKeys g os B ban Bool→ℝ) :=
  match tetraExteriorCardDeck (g:=g) (os:=os) seed hSix seen ban code j,
    tetraExteriorDeckMarker (g:=g) (os:=os) (B:=B) seed hSix seen ban code j Y with
  | some d,some (.inr (e,p)) =>
    let core := d.plane.decodedScaffold seed ∅
    let Js := sixGroupedPhysicalStages phys (rawMarkerOf ban (.inr (e,p))) r t
    if d.marks.card≤20 ∧ s≤(addressGateWord p).length-(d.seam-1) ∧
        within (lateDecodedSeen seen d.plane) g.toFinset=core ∧ seed⊆core
    then tetraFixedExteriorEvent hinit seed seen ban q Js hCanon hAll e p d.plane d.marks d.seam b
    else ∅
  | _,_ => ∅

theorem tetra_exterior_catalogued_event_admits_fixed_cell
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (hSix : seed.card=6) (seen : Finset ℕ) (ban : Finset Offer)
    (q : ℕ) (phys : OfferType os≃Fin m)
    (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (code : CappedShapeCode n seed.card b 0 1 C) (j : tetraExteriorAlphabet)
    (Y : List (OfferType (trimOffers os ban))) (s : ℕ)
    (d : TetraExteriorChartData g os ban) (e : HostEdge g) (p : Address Unit g (trimOffers os ban) B)
    (hD : tetraExteriorCardDeck seed hSix seen ban code j=some d)
    (hM : tetraExteriorDeckMarker seed hSix seen ban code j Y=some (.inr (e,p)))
    (hd : d.marks.card≤20 ∧ s≤(addressGateWord p).length-(d.seam-1) ∧
      within (lateDecodedSeen seen d.plane) g.toFinset=d.plane.decodedScaffold seed ∅ ∧
      seed⊆d.plane.decodedScaffold seed ∅) :
    tetraExteriorCataloguedEvent hinit seed hSix seen ban q phys r t hCanon hAll code j Y s=
      tetraFixedExteriorEvent hinit seed seen ban q
        (sixGroupedPhysicalStages phys (rawMarkerOf ban (.inr (e,p))) r t)
        hCanon hAll e p d.plane d.marks d.seam b := by
  unfold tetraExteriorCataloguedEvent
  rw [hD,hM]
  exact ite_eq_left hd

set_option maxHeartbeats 10000000 in
theorem tetra_exterior_catalogued_uniform_mass [Fintype Root]
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (hSix : seed.card=6) (seen : Finset ℕ) (ban : Finset Offer)
    (q : ℕ) (phys : OfferType os≃Fin m)
    (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ)
    (hCap : q+q≤B) (hq : 0<q)
    (hRoot : ∀ i,(physicalCall (r i)).focus⊆seed ∧ (r i).history.back=[] ∧ (r i).parent=none)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (code : CappedShapeCode n seed.card b 0 1 C) (j : tetraExteriorAlphabet)
    (Y : List (OfferType (trimOffers os ban))) (s : ℕ)
    (κ : ℝ) (hκ : 1024≤κ)
    (hPriceAfterTrim : ∀ assayBan : Finset Offer,
      (∀ e : HostEdge g,(incidence (os.toFinset\(trimOffers os assayBan).toFinset) e.val).card≤78) →
      ∀ u v : HostEdge g,u≠v→∀ p : Offer,p∉(trimOffers os assayBan).toFinset→
      u.val∈faceEdges p→v.val∈faceEdges p→∀ s∈Icc (0:ℝ) 1,
      callMass (rootCall (os:=trimOffers os assayBan) (L:=B) () {u,v}) q s≤
        (4:ℝ≥0∞)*weightENN κ s)
    (hw : ∀ T∈(trimOffers os ban).toFinset,Eligible g T)
    (hC : let C := physicalCatalog g (trimOffers os ban).toFinset hw
      ∀ n∈({q,q+1}:Finset ℕ),∀ e p,p∈C.offers e→∀ s∈Icc (0:ℝ) 1,
        C.omit (C.depthHit n) e p s≤2*benchmark κ s)
    (hS : ∀ (e : HostEdge g) (s : ℝ),s∈Icc (0:ℝ) 1 →
      (callMass (rootCall (os:=trimOffers os ban) (L:=B) e {e}) (q+1) s).toReal≤2*benchmark κ s) :
    let α := paidWindowMass κ 1
    let v := b+s-443
    ((PriorityClockLaw.clockMeasure clockMeasure)
      (tetraExteriorCataloguedEvent hinit seed hSix seen ban q phys r t hCanon hAll code j Y s)).toReal ≤
      (6:ℝ)^20*Real.exp 336*(336:ℝ)^(b+s)*(α^v/(v.factorial:ℝ)) := by
  classical
  intro α v
  have hα : 0≤α := (paid_window_small_on_unit hκ (by norm_num : (1:ℝ)∈Icc 0 1)).1
  have hNon : 0≤(6:ℝ)^20*Real.exp 336*(336:ℝ)^(b+s)*(α^v/(v.factorial:ℝ)) :=
    mul_nonneg (by positivity) (div_nonneg (pow_nonneg hα _) (Nat.cast_nonneg _))
  unfold tetraExteriorCataloguedEvent
  split
  next d e p hD hP =>
    dsimp only
    split
    next hd =>
      apply tetra_fixed_exterior_event_uniform_mass hinit seed hSix seen ban q _
        (by omega) hCap hq
      · simp [sixGroupedPhysicalStages]
      · simp [sixGroupedPhysicalStages]
      · intro J hJ
        unfold sixGroupedPhysicalStages at hJ
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hJ
        exact hRoot (sixSelectorRoot i)
      all_goals first
        | assumption
        | exact hd.1
        | exact hd.2.1
        | exact hd.2.2.1
        | exact hd.2.2.2
    next _ => simpa only [measure_empty,ENNReal.toReal_zero] using hNon
  next _ _ _ => simpa only [measure_empty,ENNReal.toReal_zero] using hNon

end
end JSP960.TrueFourCycle
