module

public import BookJointSurvivalAnnealedTails
public import BookJointSurvivalOrderLaw
@[expose] public section

/-! Finite stopped ledger in the actual annealed physical-clock law:
all branch events refer to one prefix gate. The only probabilistic
inputs are explicit prefix support spread and private-cavity
calibration, not any bookkeeping assumption on real nested histories. -/

namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.CodegreeMomentAssembly
open JSP960.BookSingleSurvival.Catalog JSP960.BookPrivateCavity
open JSP960.BookSingleSurvival.RankPermutation
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable local instance : DecidableEq Offer := Classical.decEq _

section Events
variable {H : Type*}
variable (host : H → Graph) (os : H → List Offer) (good : H → Bool) (F : Finset Edge)
variable (hinit : ∀ h T, T ∈ os h → Eligible (host h) T) (D B : ℕ)

noncomputable def suffixQuery (h : H) : Set (OfferType (os h) → ℝ) :=
  if good h then orderedEvent (os h) (fun order => survives F (scan (host h) order).1) else ∅

noncomputable def zeroBranch (h : H) : Set (OfferType (os h) → ℝ) :=
  {x | good h = true ∧ ∃ hF : F ⊆ (host h).toFinset,
    x ∈ seedClockZero (B := B) (hinit h) hF D}

noncomputable def rawBranch (h : H) : Set (OfferType (os h) → ℝ) :=
  {x | bareSeed host good F h = true ∧ rawOfferWalkWithin (os h).toFinset (physicalTapeExtend (os h) x) D}

noncomputable def initialBranch (h : H) : Set (OfferType (os h) → ℝ) :=
  {_x | bareSeed host good F h = true ∧ F.card+1 ≤ (initialExtra (host h) F).card}

noncomputable def normalBranch (h : H) : Set (OfferType (os h) → ℝ) :=
  {x | good h = true ∧ Function.Injective x ∧
    ¬rawOfferWalkWithin (os h).toFinset (physicalTapeExtend (os h) x) D ∧
    ∃ hF : F ⊆ (host h).toFinset,
      let tr := seedTrace (os := os h) (B := B) hF (physicalTapeExtend (os h) x) D
      let j := (seedExtra (hinit h) hF tr.1).card
      tr.2 = true ∧ 0 < j ∧ j ≤ F.card}

noncomputable def capBranch (h : H) : Set (OfferType (os h) → ℝ) :=
  {x | good h = true ∧ Function.Injective x ∧
    ¬rawOfferWalkWithin (os h).toFinset (physicalTapeExtend (os h) x) D ∧
    ∃ hF : F ⊆ (host h).toFinset,
      let tr := seedTrace (os := os h) (B := B) hF (physicalTapeExtend (os h) x) D
      (initialExtra (host h) F).card < F.card+1 ∧
        F.card+1 ≤ (seedExtra (hinit h) hF tr.1).card}

theorem five_branch_cover (h : H) (hg : (host h).Nodup) (hos : (os h).Nodup) :
    ∀ᵐ x ∂offerClock (os h), x ∈ suffixQuery host os good F h →
      x ∈ zeroBranch host os good F hinit D B h ∨
      x ∈ normalBranch host os good F hinit D B h ∨
      x ∈ capBranch host os good F hinit D B h ∨
      x ∈ initialBranch host os good F h ∨ x ∈ rawBranch host os good F D h := by
  classical
  have hUnit : ∀ᵐ x ∂offerClock (os h), ∀ i : OfferType (os h), x i < 1 := by
    let : NullSingletonClass clockMeasure := by unfold clockMeasure; infer_instance
    have hu : ∀ᵐ q : ℝ ∂clockMeasure,q ∈ Ioc (0:ℝ) 1 := by
      unfold clockMeasure
      exact ae_restrict_mem measurableSet_Ioc
    have hs : ∀ᵐ q : ℝ ∂clockMeasure,q < 1 := by
      filter_upwards [hu, (Ioo_ae_eq_Ioc (μ := clockMeasure) (a := (0:ℝ)) (b := 1))] with q hq he
      exact (show q ∈ Ioo (0:ℝ) 1 from he.mpr hq).2
    unfold offerClock PriorityClockLaw.clockMeasure
    apply Filter.eventually_all.2
    intro i
    exact (Measure.tendsto_eval_ae_ae (i := i) (μ := fun _ : OfferType (os h) => clockMeasure)).eventually hs
  filter_upwards [hUnit] with x hx hS
  by_cases hGood : good h = true
  · simp only [suffixQuery,hGood,ite_true] at hS
    obtain ⟨r,hr,hS⟩ := (orderedEvent_mem_iff (os h) _ x).mp hS
    have hF : F ⊆ (host h).toFinset := by
      intro e he
      exact List.mem_toFinset.mpr (mem_of_mem_scan _ _ (hS e he))
    have hBare : bareSeed host good F h = true := by simp [bareSeed,hGood,hF]
    by_cases hRaw : rawOfferWalkWithin (os h).toFinset (physicalTapeExtend (os h) x) D
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hBare,hRaw⟩)))
    by_cases hInit : F.card+1 ≤ (initialExtra (host h) F).card
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hBare,hInit⟩)))
    have hPass := (actual_seed_trace_survives_iff (B := B) (hinit h) hF D hg
      (physicalTapeExtend (os h) x) (rankList r) (rankList_perm_roster hos r)
      (rankList_strictly_ordered hr)
      (fun T ht => by
        let o : OfferType (os h) := ⟨T,List.mem_toFinset.mpr ht⟩
        change physicalTapeExtend (os h) x o.val < 1
        rw [physicalTapeExtend_apply]
        exact hx o)
      hRaw).mpr hS
    let tr := seedTrace (os := os h) (B := B) hF (physicalTapeExtend (os h) x) D
    let j := (seedExtra (hinit h) hF tr.1).card
    have hi := PriorityClockLaw.injective_of_chamber hr
    by_cases hJ : j = 0
    · exact Or.inl ⟨hGood,hF,hPass,Finset.card_eq_zero.mp hJ⟩
    · by_cases hK : j ≤ F.card
      · exact Or.inr (Or.inl ⟨hGood,hi,hRaw,hF,hPass,Nat.pos_of_ne_zero hJ,hK⟩)
      · have hj : F.card+1 ≤ j := by omega
        exact Or.inr (Or.inr (Or.inl ⟨hGood,hi,hRaw,hF,by omega,hj⟩))
  · simp [suffixQuery,hGood] at hS

end Events

end JSP960.BookJointSurvival.Timeline

