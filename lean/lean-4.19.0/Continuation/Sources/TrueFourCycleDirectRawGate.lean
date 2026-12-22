module

public import TrueFourCycleDirectRootPhysicalCut
public import TrueFourCycleNativeTerminalRawFailure
public import TrueFourCycleNativeTerminalRate
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

def directRawGood {os : List Offer} (k : ℕ) (x : OfferType os→ℝ) : Prop :=
  Function.Injective x ∧ (∀ u,x u≤1) ∧ ¬rawOfferWalkWithin os.toFinset (forwardNamedPrio x) k

theorem direct_raw_offer_walk_typed {os : List Offer} (k : ℕ) (x : OfferType os→ℝ)
    (h : rawOfferWalkWithin os.toFinset (forwardNamedPrio x) k) :
    ∃ ls : List (OfferType os),ls.length=k ∧
      ls.IsChain (fun a b=>OfferAdj a.val b.val) ∧ ls.Pairwise (fun a b=>x b<x a) := by
  obtain ⟨ls,hLen,hMem,hChain,hTime⟩ := h
  let lift (T : {T // T∈ls}) : OfferType os := ⟨T.val,hMem T.val T.property⟩
  let out := ls.attach.map lift
  have hOut : out.map Subtype.val=ls := by simp [out,lift,List.map_map,Function.comp_def]
  refine ⟨out,by simpa only [List.length_map] using (congrArg List.length hOut).trans hLen,?_,?_⟩
  · rw [←hOut,List.isChain_map] at hChain
    exact hChain
  · rw [List.pairwise_map]
    rw [←List.attach_map_subtype_val ls,List.pairwise_map] at hTime
    apply hTime.imp
    intro a b h
    change forwardNamedPrio x (lift b).val < forwardNamedPrio x (lift a).val at h
    simpa only [forwardNamedPrio_on_type] using h

theorem direct_raw_failure_local (os : List Offer) (k row : ℕ) (hk : 0<k) (hr : 0<row)
    (hRows : ∀ e,(incidence os.toFinset e).card≤row) :
    let μ : Measure (OfferType os→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
    (μ {x | ¬directRawGood k x}).toReal≤
      (os.toFinset.card:ℝ)*(6*(row:ℝ))^k/(k.factorial:ℝ) := by
  classical
  intro μ
  let : NullSingletonClass clockMeasure := by unfold clockMeasure; infer_instance
  let F : Set (OfferType os→ℝ) := {x | ∃ ls : List (OfferType os),ls.length=k ∧
      ls.IsChain (fun a b=>OfferAdj a.val b.val) ∧ ls.Pairwise (fun a b=>x b<x a)}
  have hS : {x | ¬directRawGood k x}≤ᵐ[μ] F := by
    filter_upwards [PriorityClockLaw.ae_injective (I:=OfferType os) clockMeasure,
      iid_clock_coordinates_unit (I:=OfferType os)] with x hI hU
    intro hx
    apply direct_raw_offer_walk_typed
    by_contra h
    exact hx ⟨hI,fun u=>(hU u).2,h⟩
  have hB := raw_adjacency_walk_mass clockMeasure (fun a b : OfferType os=>OfferAdj a.val b.val)
    (B:=6*row) (by omega) (fun u=>(catalogue_neighbor_card_le os row hRows u).trans (by omega)) k hk
  have hFin : (((Fintype.card (OfferType os)*(6*row)^k : ℕ):ℝ≥0∞)*
      (k.factorial:ℝ≥0∞)⁻¹)≠⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (by simp [Nat.factorial_ne_zero])
  have h := ENNReal.toReal_mono hFin ((measure_mono_ae hS).trans hB)
  rw [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_inv,ENNReal.toReal_natCast] at h
  simpa [Fintype.card_coe,Nat.cast_mul,Nat.cast_pow,div_eq_mul_inv] using h

theorem eventually_direct_raw_failure_small (a : ℝ) (_ha : 0≤a) :
    ∀ᶠ n : ℕ in atTop,∀ os : List Offer,
      os.toFinset.card≤n^3 →
      (∀ e,(incidence os.toFinset e).card≤sharedUpperRows n) →
      ((PriorityClockLaw.clockMeasure clockMeasure)
        {x : OfferType os→ℝ | ¬directRawGood (nativeTerminalDepth n) x}).toReal≤(n:ℝ)^(-a) := by
  filter_upwards [eventually_native_terminal_raw_after_candidates a,native_terminal_integer_bounds]
    with n hRaw hNums
  intro os hCard hRows
  obtain ⟨_,_,hk,hr,_,_,_,_,_,_⟩ := hNums
  refine (direct_raw_failure_local os _ _ hk hr hRows).trans ?_
  change (n:ℝ)^3*((6*(sharedUpperRows n:ℝ))^nativeTerminalDepth n/
    ((nativeTerminalDepth n).factorial:ℝ))≤(n:ℝ)^(-a) at hRaw
  rw [mul_div_assoc]
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) (by positivity)).trans hRaw

end
end JSP960.TrueFourCycle
