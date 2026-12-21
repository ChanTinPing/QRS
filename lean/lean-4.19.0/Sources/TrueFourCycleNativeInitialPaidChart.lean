module

public import TrueFourCycleNativeRankedClockChambers
public import TrueFourCycleNativeInitialPaidOnlyCorrection
@[expose] public section

/-! Union the fixed exact ordered row chambers using only the
actual source color alphabet. Named and private omitted marks
are not coordinates in this paid-only query. The ranked
comparison and no-ties facts earn precisely the entropy factor. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Visits
open JSP960.BookSingleSurvival.PreparedCalibration JSP960.BookSingleSurvival.OffPathTiming
open JSP960.BookSingleSurvival.CompetitionCones JSP960.BookSingleSurvival.CompetitionConditioning
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open Set MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {g : Graph} {os : List Offer} {B : ℕ} (ban : Finset Offer)
local notation "Addr" => Address (HostEdge g) g (trimOffers os ban) B
local notation "Cl" => Call (HostEdge g) g (trimOffers os ban) B
variable {J K Rep Col : Type*} [Fintype J] [Fintype K] [Fintype Rep] [Fintype Col] [DecidableEq J] [DecidableEq K]

set_option maxHeartbeats 4600000 in
theorem actual_initial_paid_chart_all_ranked_chambers
    {m : ℕ} (hm : Fintype.card (J⊕K)=m) (color : J⊕K→Col) (rank : J⊕K→ℕ)
    (c : ({j : J // j∈(Finset.univ : Finset J)}×Bool)⊕{k : K // k∈(Finset.univ : Finset K)}→Cl)
    (ter : HostEdge g→List (OfferType (trimOffers os ban)))
    (q : ℕ) (hCap : ∀ j,(c j).history.back.length+q≤B)
    (hStem : ∀ j,List.IsPrefix (callStem (c j)) (ter (c j).root))
    (hOne : ∀ i j,(c i).root=(c j).root →
      callStem (c i)=callStem (c j) → i=j)
    (pin : (J⊕K) ↪ EffectiveScopedBase g os B ban)
    (hPin : ∀ p e a,pin p=.inr (e,a) → List.IsPrefix (addressGateWord a) (ter e))
    (rPin : J⊕K→Rep)
    (rSide : (({j : J // j∈(Finset.univ : Finset J)}×Bool)⊕{k : K // k∈(Finset.univ : Finset K)})→Addr→Rep)
    (D : ℝ) (hD : 0<D)
    (hN : ∀ j b s,s∈Icc (0:ℝ) 1 →
      let r := c (.inl (j,b))
      firstRowPassMass r (retainedSideCatalog {ter r.root} r) q s≤ENNReal.ofReal (4*benchmark D s))
    (hP : ∀ j s,s∈Icc (0:ℝ) 1 →
      let r := c (.inr j)
      firstRowPassMass r (retainedSideCatalog {ter r.root} r) q s≤8*weightENN D s) :
    let mark (x : ScopeKeys g os B ban Rep→ℝ) (i : J⊕K) := x (pin i,rPin i)
    let bank (x : ScopeKeys g os B ban Rep→ℝ) j (a : Addr) :=
      x (taggedAttachmentScopeEmbedding ban (a,rSide j a))
    let src (j : ({j : J // j∈(Finset.univ : Finset J)}×Bool)⊕{k : K // k∈(Finset.univ : Finset K)}) :
        J⊕K := Sum.elim (fun z=>.inl z.1.val) (fun z=>.inr z.val) j
    PriorityClockLaw.clockMeasure clockMeasure
      {x : ScopeKeys g os B ban Rep→ℝ |
        Function.Injective (mark x) ∧ (∀ j,mark x j∈Icc (0:ℝ) 1) ∧
        (∀ i j,color i=color j → mark x i<mark x j → rank i<rank j) ∧
        ∀ j,privateRowPass (retainedSideCatalog {ter (c j).root} (c j)) q (mark x (src j)) (bank x j)}≤
      (Fintype.card Col:ℝ≥0∞)^m*(16:ℝ≥0∞)^m*
        ((ENNReal.ofReal (paidWindowMass D 1))^m * (m.factorial : ℝ≥0∞)⁻¹) := by
  classical
  intro mark bank src
  let Q := ScopeKeys g os B ban Rep
  let μ := PriorityClockLaw.clockMeasure (I:=Q) clockMeasure
  let O := RankCompatibleRouteOrders (m:=m) color rank
  letI : Fintype O := Subtype.fintype _
  let E (σ : O) : Set (Q→ℝ) := {x |
    StrictMono (mark x∘σ.val) ∧ (∀ j,mark x j∈Icc (0:ℝ) 1) ∧
    ∀ j,privateRowPass (retainedSideCatalog {ter (c j).root} (c j)) q (mark x (src j)) (bank x j)}
  let weight := (16:ℝ≥0∞)^m*((ENNReal.ofReal (paidWindowMass D 1))^m*(m.factorial:ℝ≥0∞)⁻¹)
  have hPrice (σ : O) : μ (E σ)≤weight := by
    have hpaid : paidRouteChartTimes (Finset.univ : Finset J) (Finset.univ : Finset K) σ.val=Finset.univ := by
      ext i
      cases hi : σ.val i <;> simp [paidRouteChartTimes,hi]
    have h := actual_initial_fixed_order_row_chart_price ban Finset.univ Finset.univ σ.val c ter q hCap hStem hOne
      pin hPin rPin rSide D hD hN hP
    dsimp only at h
    rw [hpaid,Finset.sdiff_self,Finset.card_empty,pow_zero,mul_one,Finset.card_univ,Fintype.card_fin] at h
    refine (measure_mono ?_).trans h
    intro x hx
    refine ⟨hx.1,(fun j=>hx.2.1 _),?_⟩
    intro j
    have hS : σ.val (paidRouteChartSlot Finset.univ Finset.univ σ.val j)=src j := by
      cases j <;> simp [paidRouteChartSlot,src]
    simpa only [hS] using hx.2.2 j
  refine (measure_mono (t:=⋃ σ,E σ) ?_).trans ?_
  · intro x hx
    obtain ⟨σ,hσ⟩ := strictly_sorted_paid_clocks_fit_rank_chamber hm color rank
      (mark x) hx.1 hx.2.2.1
    exact mem_iUnion.mpr ⟨σ,hσ,hx.2.1,hx.2.2.2⟩
  · have hCo0 := rank_compatible_route_orders_card (m:=m) color rank
    have hCo : Fintype.card O≤(Fintype.card Col)^m := by
      simpa only [Nat.card_eq_fintype_card,O] using hCo0
    calc
      _ ≤ ∑ σ,μ (E σ) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _ : O,weight := Finset.sum_le_sum (fun σ _=>hPrice σ)
      _ = (Fintype.card O:ℝ≥0∞)*weight := by
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      _ ≤ _ := by
        rw [mul_assoc]
        apply mul_le_mul_right'
        exact_mod_cast hCo

end
end JSP960.TrueFourCycle

