module

public import TrueFourCycleThinEmptyShortScore
public import TrueFourCycleThinPositiveWholeClockBill
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut JSP960.TerminalDegreeAdaptive
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology
noncomputable section

/-- A closed tape's support consists of the two starting labels
and at most m−1 interior labels, even if one arm is empty. -/
theorem off_thin_empty_old_tip_width
    (N a b : ℕ) (G : Graph) (e : Edge) (side : Bool) (R : List ℕ) (hR : R.length=a+b) (hm : 0<a+b) :
    (offThinEmptyRimTipSet N G e side a R true).card≤a+b+1 := by
  let s := offThinEmptyStart e side
  let f := edge (offThinEmptyAnchor e side) (((s::R)[a]?).getD s)
  let P := ({e.1,e.2}:Finset ℕ)∪R.dropLast.toFinset
  let T := liveProposals (physicalCompleteOffers N) G
  have hU : (offThinEmptyRimTipSet N G e side a R true).card≤P.card := by
    unfold offThinEmptyRimTipSet
    change ((offFreshIncidentOffers T f.1 f.2).filter
      (fun τ=>decide (degreeGateThird (canonicalEdge f.1 f.2) τ∈P)=true)).card≤P.card
    simp only [decide_eq_true_eq]
    exact off_native_equal_focus_old_tip_card T f.1 f.2 P
  have hDrop : R.dropLast.toFinset.card≤a+b-1 := by
    exact (List.toFinset_card_le (l:=R.dropLast)).trans (by rw [List.length_dropLast,hR])
  have hPair : ({e.1,e.2}:Finset ℕ).card≤2 := by
    simpa only [Finset.card_singleton] using Finset.card_insert_le e.1 ({e.2}:Finset ℕ)
  have hP : P.card≤2+(a+b-1) :=
    (Finset.card_union_le ({e.1,e.2}:Finset ℕ) R.dropLast.toFinset).trans (Nat.add_le_add hPair hDrop)
  omega

/-- Fixed-root physical count for the zero-common long old tip.
It spends two initial endpoint choices and no common birth. -/
theorem off_thin_empty_old_long_actual_card_schedule (r : ℕ) :
    ∃ q : ℕ,∀ᶠ N : ℕ in atTop,∀ i G,offLongRootJointGuard r N i G → ∀ base : Offer,
      let J := longInjectiveMiddleLogCut N 10
      let h := sharedBFLD N i
      let d₀ := (N:ℝ)*sharedBFLp N i
      offThinPositiveRimError N i q≤1 →
      ∀ e∈G.toFinset,∀ a b,2*(q+1)≤a+b → a+b≤J → ∀ d>J,
      (((offThinEmptyCell N d a b G base true).filter (fun z=>z.1=e)).card:ℝ)≤
        (4*((J+1:ℕ):ℝ)/d₀)*h^(a+b) := by
  obtain ⟨q,hCount⟩ := off_thin_actual_spoke_rim_count_schedule r
  refine ⟨q,?_⟩
  filter_upwards [hCount,off_long_root_actual_clock_numbers,eventually_ge_atTop (12:ℕ)] with N hCount hNum hN
  intro i G hg base J h d₀ hError e he a b hLong hJ d hd
  have hSharp := hg.2.1.1
  have hi := hSharp.1
  have hG := hg.1.2.2
  have hSort (f : Edge) (hf : f∈G.toFinset) : f.1<f.2 :=
    (physicalCompleteGraph_labels N (hG.subset (List.mem_toFinset.mp hf))).1
  have hE := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (hG.subset (List.mem_toFinset.mp he)),
    List.mem_toFinset.mp he⟩
  have hh : 0<h := zero_lt_one.trans_le (hNum i hi).1
  have hd₀ : 0<d₀ := mul_pos (by exact_mod_cast (show 0<N by omega)) (longInjective_density_pos hN hi)
  have hRim (side : Bool) : ((offThinEmptyPortRims G e he hSort side (a+b)).card:ℝ)≤2*(h^(a+b)/d₀) := by
    let A := offThinEmptyPhysicalPort G e he hSort side
    have H := hCount i G hg A.x A.s A.t (a+b) {e.1,e.2} hSort hLong hJ
    have hB : (({e.1,e.2}:Finset ℕ).card:ℝ)≤2 := by
      exact_mod_cast (show ({e.1,e.2}:Finset ℕ).card≤2 by
        simpa only [Finset.card_singleton] using Finset.card_insert_le e.1 ({e.2}:Finset ℕ))
    have hRoom : ((a+b+1:ℕ):ℝ)≤((J+3:ℕ):ℝ) := by exact_mod_cast (show a+b+1≤J+3 by omega)
    have hRoom' : ((a+b+1:ℕ):ℝ)+(({e.1,e.2}:Finset ℕ).card:ℝ)≤2*((J+3:ℕ):ℝ) := by
      push_cast at hRoom ⊢
      linarith only [hB,hRoom,Nat.cast_nonneg (α:=ℝ) J]
    have hArg : 4*((a+b+1:ℕ):ℝ)*(((a+b+1:ℕ):ℝ)+(({e.1,e.2}:Finset ℕ).card:ℝ))/h≤
        8*((J+3:ℕ):ℝ)^2/h := by
      apply div_le_div_of_nonneg_right _ hh.le
      calc
        _ ≤ 4*((J+3:ℕ):ℝ)*(2*((J+3:ℕ):ℝ)) := by gcongr
        _ = _ := by ring
    have hBound := (add_le_add_right hArg (longInjectiveLinkWindowError N i q
      (longInjectiveMiddleLogCut N 11))).trans hError
    have hU := (abs_le.mp H).2
    have hP := mul_le_mul_of_nonneg_right hBound (by positivity : 0≤h^(a+b)/d₀)
    change ((offThinEmptyPortRims G e he hSort side (a+b)).card:ℝ)-h^(a+b)/d₀≤_ at hU
    linarith only [hU,hP]
  have hTips (side : Bool) (R : ↥(offThinEmptyPortRims G e he hSort side (a+b))) :
      ((offThinEmptyRimTipSet N G e side a R.val true).card:ℝ)≤((J+1:ℕ):ℝ) := by
    have hLen : R.val.length=a+b := by
      obtain ⟨w,_,hw⟩ := Finset.mem_image.mp R.property
      rw [←hw,List.length_map,off_fresh_tape_reached_length]
    exact_mod_cast (off_thin_empty_old_tip_width N a b G e side R.val hLen (by omega)).trans (by omega : a+b+1≤J+1)
  have hCard := off_thin_empty_actual_card_product N d a b G e base true hSort he hE (by omega) (by omega)
  have hCard' : (((offThinEmptyCell N d a b G base true).filter (fun z=>z.1=e)).card:ℝ)≤
      ∑ side : Bool,∑ R : ↥(offThinEmptyPortRims G e he hSort side (a+b)),
        ((offThinEmptyRimTipSet N G e side a R.val true).card:ℝ) := by exact_mod_cast hCard
  refine hCard'.trans ?_
  calc
    _ ≤ ∑ side : Bool,∑ _R : ↥(offThinEmptyPortRims G e he hSort side (a+b)),((J+1:ℕ):ℝ) :=
      Finset.sum_le_sum (fun side _=>Finset.sum_le_sum (fun R _=>hTips side R))
    _ = ∑ side : Bool,((offThinEmptyPortRims G e he hSort side (a+b)).card:ℝ)*((J+1:ℕ):ℝ) := by
      simp [nsmul_eq_mul, mul_add]
    _ ≤ ∑ _side : Bool,(2*(h^(a+b)/d₀))*((J+1:ℕ):ℝ) :=
      Finset.sum_le_sum (fun side _=>mul_le_mul_of_nonneg_right (hRim side) (by positivity))
    _ = _ := by simp [nsmul_eq_mul]; ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
