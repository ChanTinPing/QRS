module

public import TrueFourCycleEffectiveMarkMeasurable
public import TrueFourCycleNativePreStableConeClip
public import TrueFourCycleEffectiveNamedOrderTail
@[expose] public section

/-! Factorial probability bound for comparison with the actual clipped
prefix on the single routed tape, before any stationary lifetime
replacement or covariance calculation. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open JSP960.BookPrivateCavity MeasureTheory Set
open scoped ENNReal
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B L : ℕ}

theorem effective_ordered_prefix_of_consecutive_marks
    (m : Fin L→ℝ) (d : ℕ) (hDL : d≤L) (s : ℝ)
    (h : ∀ i : Fin d,m ⟨i.val,i.isLt.trans_le hDL⟩ <
      (if i.val=0 then s else m ⟨i.val-1,lt_of_le_of_lt (Nat.sub_le _ _) (i.isLt.trans_le hDL)⟩)) :
    EffectiveOrderedMarkPrefix m d s := by
  classical
  let f (j : ℕ) : ℝ := if hL : j<L then m ⟨j,hL⟩ else 0
  have hStep (i : ℕ) (hi : i<d) : f i < if i=0 then s else f (i-1) := by
    have hL := hi.trans_le hDL
    have hPred := (Nat.sub_le i 1).trans_lt hL
    simpa [f,hL,hPred] using h ⟨i,hi⟩
  have hCon (i : ℕ) (hi : i+1<d) : f (i+1)<f i := by simpa using hStep (i+1) hi
  have hBelow (i : ℕ) : ∀ hi : i<d,f i<s := by
    induction i with
    | zero => intro hi; simpa using hStep 0 hi
    | succ i ih => intro hi; exact (hCon i hi).trans (ih (by omega))
  have hAnti (j : ℕ) : ∀ i<j,j<d→f j<f i := by
    induction j with
    | zero => intro i hi; omega
    | succ j ih =>
      intro i hi hj
      by_cases h' : i=j
      · subst i; exact hCon j hj
      · exact (hCon j hj).trans (ih i (by omega) (by omega))
  refine ⟨?_,?_⟩
  · intro j hj
    simpa [f,j.isLt] using hBelow j.val hj
  · intro i j hij hj
    simpa [f,i.isLt,j.isLt] using hAnti j.val i.val hij hj

set_option maxHeartbeats 7500000 in
theorem true_routed_left_clipped_discrepancy_factorial
    (hinit : ∀ U∈os,Eligible g U) (ban : Finset Offer)
    (v : ℕ) (xs : Fin (L+1)↪ℕ) (hV : ∀ i,v≠xs i)
    (τ : Fin L→OfferType os) (hτ : ∀ j,faceVerts (τ j).val={v,xs j.castSucc,xs j.succ})
    (hBan : ∀ U∈os,U∈ban↔∃ j,(τ j).val=U)
    (r : Call Root g os B) (hF : (physicalCall r).focus={coneSpoke v xs 0})
    (hP : r.parent=none) (hSup : supportedFocus r)
    (q d : ℕ) (hDL : d≤L) (hDQ : d≤q) (s : ℝ) :
    let I := EffectiveScopedBase g os B ban
    let A := nativeLeftConePrefixKeys ban r τ d
    let key := realRoutedEffectiveKey (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    let cat := realRoutedEffectiveCatalogue (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    let nxt := realRoutedEffectiveNext (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    (PriorityClockLaw.clockMeasure clockMeasure) {x : I→ℝ |
      (timed (x∘key) cat nxt q (.inl r) s).2≠
        (timed ((clippedNativePrefixTape A x)∘key) cat nxt q (.inl r) s).2} ≤
        (d.factorial:ℝ≥0∞)⁻¹ := by
  classical
  intro I A key cat nxt
  let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  let : NullSingletonClass clockMeasure := by unfold clockMeasure; infer_instance
  let e : Fin L↪I := ⟨fun j=>.inl (τ j),by
    intro i j he
    exact coneNamedOffer_injective v xs hV (fun j=>(τ j).val) hτ (congrArg Subtype.val (Sum.inl.inj he))⟩
  let proj (x : I→ℝ) (j : Fin L) := x (e j)
  let μ : Measure (I→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
  let D : Set (Fin L→ℝ) := {m | EffectiveOrderedMarkPrefix m d s}
  have hM : MeasurableSet D := effective_ordered_prefix_measurable d s
  have hProj : MeasurePreserving proj μ (PriorityClockLaw.clockMeasure clockMeasure) :=
    clock_marginal_embedding clockMeasure e
  calc
    _≤μ (proj ⁻¹' D) := by
      apply measure_mono
      intro x h
      exact effective_ordered_prefix_of_consecutive_marks (proj x) d hDL s
        (actual_left_clipped_root_mismatch_forces_decreasing_named hinit ban x v xs hV τ hτ
          hBan r hF hP hSup q d hDL hDQ s h)
    _=(PriorityClockLaw.clockMeasure clockMeasure) D := by
      rw [←Measure.map_apply hProj.measurable hM,hProj.map_eq]
    _≤_ := effective_named_prefix_factorial_bound hDL clockMeasure s

end
end JSP960.TrueFourCycle
