module

public import TrueFourCycleThinPositiveOldTicketBijection
public import TrueFourCycleThinPositiveWholeClockBill
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut JSP960.TerminalDegreeAdaptive
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology
noncomputable section

/-- The actual old marked count saves the live third-label row:
each counted physical rim has at most J+2 enclosed old tips. -/
theorem off_thin_positive_old_native_card_schedule (r : ℕ) :
    ∃ q : ℕ,∀ᶠ N : ℕ in atTop,∀ i G,offLongRootJointGuard r N i G → ∀ base : Offer,
      let J := longInjectiveMiddleLogCut N 10
      let h := sharedBFLD N i
      let d₀ := (N:ℝ)*sharedBFLp N i
      offThinPositiveTrunkError N i≤1 → offThinPositiveRimError N i q≤1 →
      offThinPositiveTipError N i≤1 →
      ∀ e∈G.toFinset,∀ k a b, 2*(q+1)≤a+b → k+1+a+b≤J → ∀ d>J,
        (((offThinPositiveOldCell N d G base (k,a,b)).filter (fun z=>z.1=e)).card:ℝ)≤
          (24*((J+2:ℕ):ℝ)/d₀)*h^(k+a+b+1)*2^k := by
  obtain ⟨q,hPrice⟩ := off_thin_actual_fresh_ticket_port_schedule r
  refine ⟨q,?_⟩
  filter_upwards [hPrice,off_long_root_actual_clock_numbers,eventually_ge_atTop (12:ℕ)] with N hP hNum hN
  intro i G hg base J h d₀ hSA hSC hSD e he k a b hLong hJ d hd
  have hG := hg.1.2.2
  have hSharp := hg.2.1.1
  have hi : i≤sharedBFLH N := hSharp.1
  obtain ⟨h1,hδ,_,_,_,_,_,_,_,_⟩ := hNum i hi
  have hh : 0<h := zero_lt_one.trans_le h1
  have hd₀ : 0<d₀ :=
    mul_pos (by exact_mod_cast (show 0<N by omega)) (longInjective_density_pos hN hi)
  have hSort (f : Edge) (hf : f∈G.toFinset) : f.1<f.2 :=
    (physicalCompleteGraph_labels N (hG.subset (List.mem_toFinset.mp hf))).1
  have he' : e∈(physicalCompleteGraph N).toFinset.filter (fun f=>f∈G) :=
    Finset.mem_filter.mpr
      ⟨List.mem_toFinset.mpr (hG.subset (List.mem_toFinset.mp he)),List.mem_toFinset.mp he⟩
  let εD := offThinPositiveTipError N i
  have hD0 : 0≤εD := by unfold εD offThinPositiveTipError; positivity
  have hTrunk : (Fintype.card (OffThinActualTrunk N G e k):ℝ)≤
      2*((2:ℝ)^k*h^(k+1)) := by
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
        rw [add_mul,div_mul_cancel₀ _ hh.ne']
        gcongr) k e he {e.1,e.2} hRoom
    have hCut : ((k+1:ℕ):ℝ)≤((J+1:ℕ):ℝ) := by exact_mod_cast (show k+1≤J+1 by omega)
    have H := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hCut hD0)
    have hExp : Real.exp (((k+1:ℕ):ℝ)*εD)-1≤1 := by
      change Real.exp (((J+1:ℕ):ℝ)*εD)-1≤1 at hSA
      linarith only [H,hSA]
    have hu := (abs_le.mp hC).2
    have hv := mul_le_mul_of_nonneg_right hExp (by positivity : 0≤(2:ℝ)^k*h^(k+1))
    have hFinal : ((offThinCleanTrunkRoster (liveProposals (physicalCompleteOffers N) G)
      k e {e.1,e.2}).card:ℝ)≤2*((2:ℝ)^k*h^(k+1)) := by
      linarith only [hu,hv]
    simpa only [OffThinActualTrunk,Fintype.card_coe] using hFinal
  have hRim (c : OffThinActualTrunk N G e k) (p : ↥(offThinTrunkPorts N G e k c)) :
      ((offThinTrunkPortRims N G e k (a+b) hSort c p).card:ℝ)≤2*(h^(a+b)/d₀) := by
    have H := (hP i G hg e k a b (hSort e he).ne hSort hLong hJ c p).1
    have h₁ : ((a+b+1:ℕ):ℝ)≤((J+3:ℕ):ℝ) := by exact_mod_cast (show a+b+1≤J+3 by omega)
    have h₂ : ((a+b+1:ℕ):ℝ)+((3+k:ℕ):ℝ)≤2*((J+3:ℕ):ℝ) := by
      have H : ((3+k:ℕ):ℝ)≤((J+3:ℕ):ℝ) := by exact_mod_cast (show 3+k≤J+3 by omega)
      linarith
    have hc : 4*((a+b+1:ℕ):ℝ)*(((a+b+1:ℕ):ℝ)+((3+k:ℕ):ℝ))/h≤
        8*((J+3:ℕ):ℝ)^2/h := by
      apply div_le_div_of_nonneg_right _ hh.le
      calc
        _ ≤ 4*((J+3:ℕ):ℝ)*(2*((J+3:ℕ):ℝ)) := by gcongr
        _ = _ := by ring
    have hE :=
      (add_le_add_right hc (longInjectiveLinkWindowError N i q (longInjectiveMiddleLogCut N 11))).trans hSC
    have hU := (abs_le.mp H).2
    have hD := mul_le_mul_of_nonneg_right hE (by positivity : 0≤h^(a+b)/d₀)
    linarith only [hU,hD]
  have hC := off_thin_positive_old_actual_cell_card_upper N d J k a b G base e hSort he'
    (by omega) hJ hd
  have hC' : (((offThinPositiveOldCell N d G base (k,a,b)).filter (fun z=>z.1=e)).card:ℝ)≤
      ∑ c : OffThinActualTrunk N G e k,∑ p : ↥(offThinTrunkPorts N G e k c),
        ((offThinTrunkPortRims N G e k (a+b) hSort c p).card:ℝ)*((k+a+b+2:ℕ):ℝ) := by
    exact_mod_cast hC
  refine hC'.trans ?_
  have hTip : ((k+a+b+2:ℕ):ℝ)≤((J+2:ℕ):ℝ) := by exact_mod_cast (show k+a+b+2≤J+2 by omega)
  calc
    _ ≤ ∑ c : OffThinActualTrunk N G e k,∑ p : ↥(offThinTrunkPorts N G e k c),
        (2*(h^(a+b)/d₀))*((J+2:ℕ):ℝ) := by
      exact Finset.sum_le_sum (fun c _=>Finset.sum_le_sum (fun p _=>
        mul_le_mul (hRim c p) hTip (by positivity) (by positivity)))
    _ = (Fintype.card (OffThinActualTrunk N G e k):ℝ)*6*
        ((2*(h^(a+b)/d₀))*((J+2:ℕ):ℝ)) := by
      simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_coe,
        off_thin_trunk_ports_card,Nat.cast_ofNat]
      ring
    _ ≤ (2*((2:ℝ)^k*h^(k+1)))*6*((2*(h^(a+b)/d₀))*((J+2:ℕ):ℝ)) := by gcongr
    _ = _ := by
      rw [show k+a+b+1=(k+1)+(a+b) by omega,pow_add h (k+1) (a+b)]
      ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
