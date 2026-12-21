module

public import TrueFourCycleNativeInitialRowCalibration
@[expose] public section

/-! A complete fixed ordered initial-defect clock chart. An ordinal
is named or private, whether paid or not. For a paid named ordinal
exactly two retained singleton rows use the same real pin; a paid
private ordinal has exactly one retained paired child. This is an
iid scoped event, proved on the literal master tape. -/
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
variable {J K Rep : Type*} [Fintype J] [Fintype K] [Fintype Rep] [DecidableEq J] [DecidableEq K]

def paidRouteChartSlot {m : ℕ} (S : Finset J) (T : Finset K) (order : Fin m≃J⊕K) :
    (S×Bool)⊕T→Fin m :=
  Sum.elim (fun a=>order.symm (.inl a.1.val)) (fun a=>order.symm (.inr a.val))

def paidRouteChartTimes {m : ℕ} (S : Finset J) (T : Finset K) (order : Fin m≃J⊕K) :
    Finset (Fin m) := by
  classical
  exact Finset.univ.filter (fun j=>match order j with | .inl u=>u∈S | .inr u=>u∈T)

omit [Fintype J] [Fintype K] in
set_option maxHeartbeats 5500000 in
theorem actual_initial_fixed_order_row_chart_price
    {m : ℕ} (S : Finset J) (T : Finset K) (order : Fin m≃J⊕K)
    (c : (S×Bool)⊕T→Cl) (ter : HostEdge g→List (OfferType (trimOffers os ban)))
    (q : ℕ) (hCap : ∀ j,(c j).history.back.length+q≤B)
    (hStem : ∀ j,List.IsPrefix (callStem (c j)) (ter (c j).root))
    (hOne : ∀ i j,(c i).root=(c j).root →
      callStem (c i)=callStem (c j) → i=j)
    (pin : (J⊕K) ↪ EffectiveScopedBase g os B ban)
    (hPin : ∀ p e a,pin p=.inr (e,a) → List.IsPrefix (addressGateWord a) (ter e))
    (rPin : J⊕K→Rep) (rSide : (S×Bool)⊕T→Addr→Rep)
    (D : ℝ) (hD : 0<D)
    (hN : ∀ j b s,s∈Icc (0:ℝ) 1 →
      let r := c (.inl (j,b))
      firstRowPassMass r (retainedSideCatalog {ter r.root} r) q s≤ENNReal.ofReal (4*benchmark D s))
    (hP : ∀ j s,s∈Icc (0:ℝ) 1 →
      let r := c (.inr j)
      firstRowPassMass r (retainedSideCatalog {ter r.root} r) q s≤8*weightENN D s) :
    let slot := paidRouteChartSlot S T order
    let paid := paidRouteChartTimes S T order
    let mark (x : ScopeKeys g os B ban Rep→ℝ) (i : Fin m) := x (pin (order i),rPin (order i))
    let bank (x : ScopeKeys g os B ban Rep→ℝ) (j : (S×Bool)⊕T) (a : Addr) :=
      x (taggedAttachmentScopeEmbedding ban (a,rSide j a))
    PriorityClockLaw.clockMeasure clockMeasure
      {x : ScopeKeys g os B ban Rep→ℝ | StrictMono (mark x) ∧ (∀ j,mark x j∈Icc (0:ℝ) 1) ∧
        ∀ j,privateRowPass (retainedSideCatalog {ter (c j).root} (c j)) q (mark x (slot j)) (bank x j)}≤
      ((16:ℝ≥0∞)^paid.card*(ENNReal.ofReal (1+2*D))^((Finset.univ \ paid).card)) *
        ((ENNReal.ofReal (paidWindowMass D 1))^m * (m.factorial : ℝ≥0∞)⁻¹) := by
  classical
  intro slot paid mark bank
  let embed : Fin m↪EffectiveScopedBase g os B ban := order.toEmbedding.trans pin
  refine actual_initial_fresh_scoped_rows_factorial ban c ter (fun _=>q) hCap hStem hOne embed
    (fun p e a h=>hPin (order p) e a h) (rPin∘order) rSide slot paid D hD _ ?_
  intro s hs
  let M (j : (S×Bool)⊕T) :=
    firstRowPassMass (c j) (retainedSideCatalog {ter (c j).root} (c j)) q (s (slot j))
  have hLost (i : Fin m) (hi : i∉paid) (j : (S×Bool)⊕T) : slot j≠i := by
    intro heq
    apply hi
    subst i
    cases j with
    | inl j => simp [paid,slot,paidRouteChartTimes,paidRouteChartSlot]
    | inr j => simp [paid,slot,paidRouteChartTimes,paidRouteChartSlot]
  refine two_singletons_or_one_pair_purchase_one_weight slot paid D hD.le s
    (fun i=>(hs i).1) M hLost ?_
  intro i hi
  cases ho : order i with
  | inl j =>
    have hj : j∈S := by simpa [paid,paidRouteChartTimes,ho] using hi
    let a : (S×Bool)⊕T := .inl (⟨j,hj⟩,false)
    let b : (S×Bool)⊕T := .inl (⟨j,hj⟩,true)
    have ha : slot a=i := order.injective (by simp [a,slot,paidRouteChartSlot,ho])
    have hb : slot b=i := order.injective (by simp [b,slot,paidRouteChartSlot,ho])
    refine .inr ⟨a,b,by simp [a,b],?_,?_,?_⟩
    · ext z
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
      constructor
      · intro hz
        have hEq := congrArg order hz
        cases z with
        | inl z =>
          simp only [slot,paidRouteChartSlot,Sum.elim_inl,Equiv.apply_symm_apply,ho,Sum.inl.injEq] at hEq
          have hZ : z.1=⟨j,hj⟩ := Subtype.ext hEq
          rcases z with ⟨u,c⟩
          change u=⟨j,hj⟩ at hZ
          subst u
          cases c <;> simp [a,b]
        | inr z => simp [slot,paidRouteChartSlot,ho] at hEq
      · rintro (rfl|rfl)
        · exact ha
        · exact hb
    · unfold M; rw [ha]; exact hN ⟨j,hj⟩ false _ (hs i)
    · unfold M; rw [hb]; exact hN ⟨j,hj⟩ true _ (hs i)
  | inr j =>
    have hj : j∈T := by simpa [paid,paidRouteChartTimes,ho] using hi
    let a : (S×Bool)⊕T := .inr ⟨j,hj⟩
    have ha : slot a=i := order.injective (by simp [a,slot,paidRouteChartSlot,ho])
    refine .inl ⟨a,?_,?_⟩
    · ext z
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
      constructor
      · intro hz
        have hEq := congrArg order hz
        cases z with
        | inl z => simp [slot,paidRouteChartSlot,ho] at hEq
        | inr z =>
          apply congrArg Sum.inr
          apply Subtype.ext
          simpa [slot,paidRouteChartSlot,ho] using hEq
      · rintro rfl
        exact ha
    · unfold M; rw [ha]; exact hP ⟨j,hj⟩ _ (hs i)

end
end JSP960.TrueFourCycle

