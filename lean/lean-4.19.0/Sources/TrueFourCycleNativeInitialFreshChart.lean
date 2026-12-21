module

public import TrueFourCycleNativeInitialFreshGeometry
@[expose] public section

/-! Fixed all-fresh effective chart, on its literal common keyed
probability space. The two singleton rows of a named arrival share
one mark clock and jointly pay Q²; a private arrival has one paired
row paying Q². No row is divided by its positive outcome, and the
clock order uses a single factorial. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Visits
open JSP960.BookSingleSurvival.PreparedCalibration JSP960.BookSingleSurvival.OffPathTiming
open JSP960.BookSingleSurvival.CompetitionCones JSP960.BookSingleSurvival.CompetitionConditioning
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead JSP960.BookPrivateCavity
open Set MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {g : Graph} {os : List Offer} {B : ℕ} (ban : Finset Offer)
local instance {R : Type*} {g : Graph} {os : List Offer} {B : ℕ} :
    DecidableEq (Address R g os B) := Classical.decEq _
local notation "Addr" => Address (HostEdge g) g (trimOffers os ban) B
local notation "Cl" => Call (HostEdge g) g (trimOffers os ban) B

set_option maxHeartbeats 4600000 in
theorem actual_initial_fresh_scoped_rows_factorial
    {J Rep : Type*} [Fintype J] [Fintype Rep] {m : ℕ}
    (c : J→Cl) (ter : HostEdge g→List (OfferType (trimOffers os ban)))
    (fuel : J→ℕ) (hCap : ∀ j,(c j).history.back.length+fuel j≤B)
    (hStem : ∀ j,List.IsPrefix (callStem (c j)) (ter (c j).root))
    (hOne : ∀ i j,(c i).root=(c j).root →
      callStem (c i)=callStem (c j) → i=j)
    (pin : Fin m ↪ EffectiveScopedBase g os B ban)
    (hPin : ∀ p e a,pin p=.inr (e,a) → List.IsPrefix (addressGateWord a) (ter e))
    (rPin : Fin m→Rep) (rSide : J→Addr→Rep) (slot : J→Fin m)
    (paid : Finset (Fin m)) (D : ℝ) (hD : 0<D) (β : ℝ≥0∞)
    (hRows : ∀ t : Fin m→ℝ,(∀ j,t j∈Icc (0:ℝ) 1) →
      (∏ j,firstRowPassMass (c j) (retainedSideCatalog {ter (c j).root} (c j))
        (fuel j) (t (slot j)))≤β*∏ j∈paid,weightENN D (t j)) :
    let mark (x : ScopeKeys g os B ban Rep→ℝ) (i : Fin m) := x (pin i,rPin i)
    let bank (x : ScopeKeys g os B ban Rep→ℝ) (j : J) (q : Addr) :=
      x (taggedAttachmentScopeEmbedding ban (q,rSide j q))
    PriorityClockLaw.clockMeasure clockMeasure
      {x : ScopeKeys g os B ban Rep→ℝ | StrictMono (mark x) ∧ (∀ j,mark x j∈Icc (0:ℝ) 1) ∧
        ∀ j,privateRowPass (retainedSideCatalog {ter (c j).root} (c j)) (fuel j) (mark x (slot j)) (bank x j)}≤
      (β*(ENNReal.ofReal (1+2*D))^((Finset.univ \ paid).card)) *
        ((ENNReal.ofReal (paidWindowMass D 1))^m * (m.factorial : ℝ≥0∞)⁻¹) := by
  classical
  intro mark bank
  let row j := retainedSideCatalog {ter (c j).root} (c j)
  let I := Σ j : J, {a : Addr // a∈row j}
  let a : I→Addr := fun i=>i.2.val
  have hR (i j : I) (h : i.1=j.1) (he : a i=a j) : i=j := by
    rcases i with ⟨i,x⟩
    rcases j with ⟨j,y⟩
    change i=j at h
    subst j
    exact congrArg (Sigma.mk i) (Subtype.ext he)
  have hCat (i : I) : a i∈retainedSideCatalog {ter (c i.1).root} (c i.1) := i.2.property
  have hDis := initial_fresh_rows_tagged_geometry ban c ter Sigma.fst a hCat hR hStem hOne
  have hAvoid := initial_fresh_pins_avoid_tagged_cones ban c ter Sigma.fst a hCat pin hPin
  let key := decodedScopeBankEmbedding ban a hDis pin rPin (fun (i : I)=>rSide i.1) hAvoid
  have hF (i : I) : (a i).1.history.back.length+fuel i.1≤B := by
    rw [(catalog_mem.mp (retainedSideCatalog_subset _ _ (hCat i))).1]
    exact hCap _
  have hProduct (t : Fin m→ℝ) (ht : ∀ j,t j∈Icc (0:ℝ) 1) :
      (∏ i : I,failMass (a i) (fuel i.1) (t (slot i.1)))≤β*∏ j∈paid,weightENN D (t j) := by
    refine (le_of_eq ?_).trans (hRows t ht)
    rw [Fintype.prod_sigma]
    apply Finset.prod_congr rfl
    intro j _
    rw [first_row_pass_mass_exact (c j) (row j) (retainedSideCatalog_subset _ _) (fuel j) (hCap j)]
    exact (Finset.prod_subtype (row j).toFinset (fun _=>List.mem_toFinset)
      (fun o=>failMass o (fuel j) (t (slot j)))).symm
  refine (measure_mono ?_).trans
    (actual_initial_extra_all_fresh_chart_factorial paid D hD β a (fun i : I=>fuel i.1)
      hF key (fun i : I=>slot i.1) hProduct)
  intro x hx
  change StrictMono (mark x) ∧ (∀ j,mark x j∈Icc (0:ℝ) 1) ∧
    ∀ j,privateRowPass (row j) (fuel j) (mark x (slot j)) (bank x j) at hx
  refine ⟨⟨hx.1,hx.2.1⟩,?_⟩
  intro i
  change (bank x i.1 ∘ Subtype.val)∈freshCandidateConeMass (a i) (fuel i.1) (mark x (slot i.1))
  change bank x i.1 (a i)<mark x (slot i.1) → rawFailed (a i) (fuel i.1)
    (fillUnread (fun q=>q∈Cone (a i)) (bank x i.1 ∘ Subtype.val))
  have hAgree (q : Addr) (hq : q∈Cone (a i)) :
      fillUnread (fun q=>q∈Cone (a i)) (bank x i.1 ∘ Subtype.val) q=bank x i.1 q := by
    simp [fillUnread,hq]
  intro ht
  have h0 := (private_row_pass_iff _ _ _ _).mp (hx.2.2 i.1) (a i) i.2.property ht
  unfold rawFailed at *
  rw [branch_congr (a i) (fuel i.1) (hF i) _ _ hAgree]
  exact h0

end
end JSP960.TrueFourCycle

