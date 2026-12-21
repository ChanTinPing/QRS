module

public import TrueFourCycleThinFreshTicketBijection
public import TrueFourCycleThinTicketProduct
public import TrueFourCycleThinPositiveNormalize
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology
noncomputable section

theorem off_thin_clean_trunk_actual_relative_row
    (N i : ℕ) (hN : 12≤N) (G : Graph) (hG : G.Sublist (physicalCompleteGraph N))
    (hSharp : sharedBFLBeforeStrips N canonicalBFLM longInjectiveGamma i G)
    (e : Edge) (he : e∈G.toFinset) (U : Finset ℕ) :
    let h := sharedBFLD N i
    let δ := longInjectiveDelta N i
    let T := liveProposals (physicalCompleteOffers N) G
    |((offThinCleanTrunkRow T e U).card:ℝ)-h|≤δ*h+U.card := by
  intro h δ T
  have hSort := (physicalCompleteGraph_labels N (hG.subset (List.mem_toFinset.mp he))).1.le
  have hE : canonicalEdge e.1 e.2=e := Prod.ext (min_eq_left hSort) (max_eq_right hSort)
  have hRow : offThinCleanTrunkRow T e U=
      (offFreshIncidentOffers T e.1 e.2).filter
        (fun τ=>degreeGateThird (canonicalEdge e.1 e.2) τ∉U) := by
    ext τ
    simp [offThinCleanTrunkRow,offFreshIncidentOffers,hE,mem_faceEdges,and_assoc]
  rw [hRow]
  exact (off_thin_actual_tip_width N i hN G hG hSharp ⟨e,he⟩ U).1

def offThinPositiveTrunkError (N i : ℕ) : ℝ :=
  let J := longInjectiveMiddleLogCut N 10
  let h := sharedBFLD N i
  let δ := longInjectiveDelta N i
  Real.exp (((J+1:ℕ):ℝ)*(δ+((J+3:ℕ):ℝ)/h))-1

def offThinPositiveRimError (N i q : ℕ) : ℝ :=
  let J := longInjectiveMiddleLogCut N 10
  let h := sharedBFLD N i
  let ξ := longInjectiveLinkWindowError N i q (longInjectiveMiddleLogCut N 11)
  ξ+8*((J+3:ℕ):ℝ)^2/h

def offThinPositiveTipError (N i : ℕ) : ℝ :=
  let J := longInjectiveMiddleLogCut N 10
  longInjectiveDelta N i+((J+3:ℕ):ℝ)/sharedBFLD N i

def offThinPositiveGeometryError (N i q : ℕ) : ℝ :=
  (1+offThinPositiveTrunkError N i)*(1+offThinPositiveRimError N i q)*
    (1+offThinPositiveTipError N i)-1

/-- The physical ticket equivalence transfers the actual simultaneous
product estimate to the literal ordered native root bank. -/
theorem off_thin_positive_fresh_native_card_schedule (r : ℕ) :
    ∃ q : ℕ,∀ᶠ N : ℕ in atTop,∀ i G,offLongRootJointGuard r N i G → ∀ base : Offer,
      let J := longInjectiveMiddleLogCut N 10
      let h := sharedBFLD N i
      let d₀ := (N:ℝ)*sharedBFLp N i
      let εA := offThinPositiveTrunkError N i
      let εC := offThinPositiveRimError N i q
      let εD := offThinPositiveTipError N i
      εA≤1 → εC≤1 → εD≤1 →
      ∀ e∈G.toFinset,∀ k a b, 2*(q+1)≤a+b → 3≤a+b → k+1+a+b≤J → ∀ d>J,
      |((offThinPositiveFreshRootRoster N d J G base e (k,a,b)).card:ℝ)-
        (6*h/d₀)*h^(k+a+b+1)*2^k|≤
        offThinPositiveGeometryError N i q*((6*h/d₀)*h^(k+a+b+1)*2^k) := by
  obtain ⟨q,hPrice⟩ := off_thin_actual_fresh_ticket_port_schedule r
  refine ⟨q,?_⟩
  filter_upwards [hPrice,off_long_root_actual_clock_numbers,eventually_ge_atTop (12:ℕ)] with N hP hNum hN
  intro i G hg base J h d₀ εA εC εD hSA hSC hSD e he k a b hLong hThree hJ d hd
  have hG := hg.1.2.2
  have hSharp := hg.2.1.1
  have hi : i≤sharedBFLH N := hSharp.1
  obtain ⟨h1,hδ,_,_,_,_,_,_,_,_⟩ := hNum i hi
  have hh : 0<h := zero_lt_one.trans_le h1
  have hN0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hd₀ : 0<d₀ := mul_pos hN0 (longInjective_density_pos hN hi)
  have hSort (f : Edge) (hf : f∈G.toFinset) : f.1<f.2 :=
    (physicalCompleteGraph_labels N (hG.subset (List.mem_toFinset.mp hf))).1
  have he' : e∈(physicalCompleteGraph N).toFinset.filter (fun f=>f∈G) :=
    Finset.mem_filter.mpr
      ⟨List.mem_toFinset.mpr (hG.subset (List.mem_toFinset.mp he)),List.mem_toFinset.mp he⟩
  have hD0 : 0≤εD := by unfold εD offThinPositiveTipError; positivity
  have hN1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hLog : 0≤Real.log (N:ℝ) := Real.log_nonneg hN1
  have hC0 : 0≤εC := by
    change 0≤longInjectiveLinkWindowError N i q (longInjectiveMiddleLogCut N 11)+
      8*((J+3:ℕ):ℝ)^2/h
    unfold longInjectiveLinkWindowError longInjectiveLinkBaseError longInjectiveDegreeRelative
      longInjectiveDegreeThreshold
    positivity
  have hA0 : 0≤εA := by
    unfold εA offThinPositiveTrunkError
    exact sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity))
  have hTrunk :
      |(Fintype.card (OffThinActualTrunk N G e k):ℝ)-(2:ℝ)^k*h^(k+1)|≤
        εA*((2:ℝ)^k*h^(k+1)) := by
    have hRoom : ({e.1,e.2}:Finset ℕ).card+k≤J+3 := by
      have H : ({e.1,e.2}:Finset ℕ).card≤2 := by
        simpa only [Finset.card_singleton] using Finset.card_insert_le e.1 ({e.2}:Finset ℕ)
      omega
    have hC := off_thin_clean_trunk_card_relative N (J+3) G h εD hh hD0 hSD
      (fun f hf U hU=>by
        refine (off_thin_clean_trunk_actual_relative_row N i hN G hG hSharp f hf U).trans ?_
        have hV : (U.card:ℝ)≤((J+3:ℕ):ℝ) := by exact_mod_cast hU
        change longInjectiveDelta N i*h+(U.card:ℝ)≤εD*h
        unfold εD offThinPositiveTipError
        have H : (longInjectiveDelta N i+((J+3:ℕ):ℝ)/h)*h=
          longInjectiveDelta N i*h+((J+3:ℕ):ℝ) := by rw [add_mul,div_mul_cancel₀ _ hh.ne']
        rw [H]
        gcongr) k e he {e.1,e.2} hRoom
    have hCut : ((k+1:ℕ):ℝ)≤((J+1:ℕ):ℝ) := by exact_mod_cast (show k+1≤J+1 by omega)
    have H := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hCut hD0)
    have hExp : Real.exp (((k+1:ℕ):ℝ)*εD)-1≤εA := by
      change Real.exp (((k+1:ℕ):ℝ)*εD)-1≤Real.exp (((J+1:ℕ):ℝ)*εD)-1
      exact sub_le_sub_right H 1
    simpa only [OffThinActualTrunk,Fintype.card_coe] using
      hC.trans (mul_le_mul_of_nonneg_right hExp (by positivity))
  have hCount := off_thin_positive_fresh_tickets_relative N G e k a b hSort h d₀ εA εC εD hh hd₀
    hA0 hC0 hD0 hSA hSC hSD hTrunk
    (fun c p=>by
      have H := (hP i G hg e k a b (hSort e he).ne hSort hLong hJ c p).1
      refine H.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      unfold εC offThinPositiveRimError
      apply add_le_add_left
      apply div_le_div_of_nonneg_right _ hh.le
      have h₁ : ((a+b+1:ℕ):ℝ)≤((J+3:ℕ):ℝ) := by exact_mod_cast (show a+b+1≤J+3 by omega)
      have h₂ : ((a+b+1:ℕ):ℝ)+((3+k:ℕ):ℝ)≤2*((J+3:ℕ):ℝ) := by
        have H : ((3+k:ℕ):ℝ)≤((J+3:ℕ):ℝ) := by exact_mod_cast (show 3+k≤J+3 by omega)
        linarith
      calc
        _ ≤ 4*((J+3:ℕ):ℝ)*(2*((J+3:ℕ):ℝ)) := by gcongr
        _ = _ := by ring)
    (fun c p R=>by
      have H := (hP i G hg e k a b (hSort e he).ne hSort hLong hJ c p).2 R
      refine H.trans ?_
      have hCut : ((k+a+b+2:ℕ):ℝ)≤((J+3:ℕ):ℝ) := by exact_mod_cast (show k+a+b+2≤J+3 by omega)
      unfold εD offThinPositiveTipError
      rw [add_mul,div_mul_cancel₀ _ hh.ne']
      gcongr)
  have hEq := Fintype.card_congr (off_thin_positive_fresh_actual_ticket_equiv N d J k a b G
    base e hG hSort he' hThree hJ hd)
  rw [hEq,Fintype.card_coe] at hCount
  exact hCount

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
