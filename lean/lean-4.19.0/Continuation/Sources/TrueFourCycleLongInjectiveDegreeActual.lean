module

public import TrueFourCycleLongInjectiveDegreeNumbers
public import TrueFourCycleLongInjectiveDegreeHorizon
public import BookPrivateCavityBFLActualDegree
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.RemovalTerminalLaw JSP960.BookPrivateCavity
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookJointSurvival.Timeline
open scoped Topology BigOperators
noncomputable section

def longInjectiveDegreeStop (n : ℕ) (z : TrackingState) : Prop :=
  ¬physicalCompleteStateOK n z ∨ ¬longInjectiveStripe n z

def longInjectiveDegreeBad (n : ℕ) (z : TrackingState) : Prop :=
  z.index≤sharedBFLH n ∧ ∃ u∈Finset.range n,
    longInjectiveDegreeThreshold n z.index≤
      |(degree z.graph u:ℝ)/sharedBFLp n z.index-((n-1:ℕ):ℝ)|

/-- Same accepted chain and same shared integer cut, before the refined
stripe or shape fails. The strict rank alias is a separate step. -/
theorem eventually_longInjective_actual_degrees (q : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      trackingHit (physicalCompleteOffers n) ∅ (longInjectiveDegreeStop n)
        (longInjectiveDegreeBad n) (sharedBFLH n) (physicalCompleteTrackingState n) ≤
        2*(n:ℝ)^(-q) := by
  filter_upwards [eventually_longInjective_degree_numbers (q+2),
    eventually_ge_atTop (12:ℕ)] with n hNum hn
  let m : ℝ := (n.choose 2:ℝ)
  let H := sharedBFLH n
  let G := physicalCompleteGraph n
  let s := physicalCompleteTrackingState n
  let T := physicalCompleteOffers n
  let x : ℝ := n
  have hx : 0<x := by unfold x; exact_mod_cast (show 0<n by omega)
  have hx12 : 12≤x := by unfold x; exact_mod_cast hn
  have hm : 0<m := by
    unfold m
    exact_mod_cast Nat.choose_pos (show 2≤n by omega)
  have hEdge := integer_cut_log_and_edges
    (show 0≤(1/10000000000:ℝ) by norm_num)
    (show (1/10000000000:ℝ)≤1/2 by norm_num) hn
  have hMass : 3≤m-3*(H:ℝ) := by
    refine le_trans ?_ hEdge.1
    rw [←Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (show (3:ℝ)^2≤x by linarith)
  have hLog : Real.log m-Real.log (m-3*(H:ℝ))≤(1/2:ℝ)*Real.log x := hEdge.2.2
  have hHC : ((H+1:ℕ):ℝ)≤x^2 := by
    have HH : (H:ℝ)+1≤x^2 := by
      have hMass' := hMass
      dsimp [m] at hMass'
      rw [Nat.cast_choose_two] at hMass'
      nlinarith only [hMass',hx]
    exact_mod_cast HH
  have hStart : s.graph.Nodup := (physicalCompleteStateOK_start n).1
  have hInd (u : ℕ) (hu : u∈Finset.range n) :
      degree s.graph u=n-1 :=
    physicalCompleteGraph_degree n u (Finset.mem_range.mp hu)
  have hB (i : ℕ) (hi : i≤H) : 0≤longInjectiveDegreeThreshold n i := (hNum i hi).2.1
  have hInit (i : ℕ) (hi : i≤H) (u : ℕ) (hu : u∈Finset.range n) :
      (degree s.graph u:ℝ)+longInjectiveDegreeThreshold n i≤2*x := by
    rw [hInd u hu]
    have hu' : ((n-1:ℕ):ℝ)≤x := by unfold x; exact_mod_cast (Nat.sub_le n 1)
    linarith only [hu',(hNum i hi).2.2.1]
  have hDLog (i : ℕ) (hi : i≤H) :
      longInjectiveDelta n i*(Real.log m-Real.log (m-3*(i:ℝ)))≤
        longInjectiveDegreeThreshold n i/(32*(2*x)) := by
    have his : (i:ℝ)≤(H:ℝ) := by exact_mod_cast hi
    have hDiff : Real.log m-Real.log (m-3*(i:ℝ))≤(1/2:ℝ)*Real.log x := by
      refine le_trans (sub_le_sub_left (Real.log_le_log ?_ ?_) _) hLog
      · linarith only [hMass]
      · linarith only [his]
    have hδ := (hNum i hi).1.1
    refine (mul_le_mul_of_nonneg_left hDiff hδ).trans ?_
    have hxL : 0≤Real.log x := Real.log_nonneg (by linarith)
    have hFact : longInjectiveDegreeThreshold n i/(32*(2*x)) =
        2*longInjectiveDelta n i*Real.log x := by
      unfold longInjectiveDegreeThreshold
      change (128*x*longInjectiveDelta n i*Real.log x)/(32*(2*x))=_
      field_simp [hx.ne']
      ring
    rw [hFact]
    nlinarith only [mul_nonneg hδ hxL]
  have hGood (z : TrackingState) (hz : ¬longInjectiveDegreeStop n z) (hi : z.index<H) :
      z.graph.Nodup ∧ (z.graph.toFinset.card:ℝ)=m-3*(z.index:ℝ) ∧
      ∃ D>0,∀ e∈z.graph,
        |((trackingWedges T z.graph e).card:ℝ)-D|≤longInjectiveDelta n z.index*D := by
    have hs' : physicalCompleteStateOK n z := not_not.mp (fun h=>hz (Or.inl h))
    have hStrip : longInjectiveStripe n z := not_not.mp (fun h=>hz (Or.inr h))
    obtain ⟨hN,hM,_,_,hRows⟩ := longInjective_actual_live_row hn z hi.le hs' hStrip
    exact ⟨hN,hM,sharedBFLD n z.index,by
      unfold sharedBFLD
      exact mul_pos hx (pow_pos (longInjective_density_pos hn hi.le) _),hRows⟩
  have h0 : s.index=0 := rfl
  have hSum := longInjective_degree_horizon_union T (Finset.range n)
    (longInjectiveDegreeStop n) m (2*x) H s (longInjectiveDelta n)
    (longInjectiveDegreeThreshold n) hStart hm hMass h0 (by positivity)
    (fun i hi=>(hNum i hi).1) hB hInit hDLog (longInjectiveDelta_monotone hn) hGood
  have hHit :
      trackingHit T ∅ (longInjectiveDegreeStop n) (longInjectiveDegreeBad n) H s ≤
        ∑ j∈Finset.range (H+1), 2*x*Real.exp
          (-sharedBFLp n j*(longInjectiveDegreeThreshold n j)^2/(144*(2*x))) := by
    refine (trackingHit_mono T ∅ (longInjectiveDegreeStop n) (longInjectiveDegreeBad n)
      (fun z=>z.index≤H ∧ ∃ u∈Finset.range n,
        longInjectiveDegreeThreshold n z.index≤
          |(degree z.graph u:ℝ)/sharedBFLp n z.index-(degree s.graph u:ℝ)|)
      (fun z hz=>?_) H s).trans ?_
    · obtain ⟨hi,u,hu,hU⟩ := hz
      exact ⟨hi,u,hu,by rw [hInd u hu]; exact hU⟩
    · simpa only [Finset.card_range] using! hSum
  refine hHit.trans ?_
  calc
    _ ≤ ∑ _j∈Finset.range (H+1), 2*x^(-(q+2)) := sum_le_sum fun j hj =>
      (hNum j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).2.2.2
    _ = ((H+1:ℕ):ℝ)*(2*x^(-(q+2))) := by simp
    _ ≤ x^2*(2*x^(-(q+2))) := mul_le_mul_of_nonneg_right hHC (by positivity)
    _ = 2*x^(-q) := by
      calc
        _ = 2*(x^(2:ℝ)*x^(-(q+2))) := by rw [Real.rpow_two]; ring
        _ = _ := by rw [←Real.rpow_add hx]; congr 2; ring

end
end JSP960.TrueFourCycle
