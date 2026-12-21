module

public import BookJointSurvivalAllPairPool
@[expose] public section

/-! The all-pair cutoff deviation is controlled by a stopped Bennett
bound using just the already tracked live codegree corridor. -/
namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookSingleSurvival.IntegerCut Filter
open scoped Topology BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem trackingHit_same_event_in_stop (T : Finset Offer) (F : Finset Edge)
    (stop hit : TrackingState → Prop) (H : ℕ) (s : TrackingState) :
    trackingHit T F (fun z => (stop z ∨ hit z) ∨ H ≤ z.index) hit H s =
      trackingHit T F (fun z => stop z ∨ H ≤ z.index) hit H s := by
  unfold trackingHit
  congr 1
  funext z
  apply propext
  tauto

set_option maxHeartbeats 1500000 in
theorem eventually_allPair_bad_from_live_rows {a b : ℝ} (ha : 0 < a)
    (haThin : a ≤ 2*sharedCutEta) (hb : 0 ≤ b) (hab : b ≤ a/4) :
    ∀ᶠ n : ℕ in atTop,
      trackingHit (physicalCompleteOffers n) ∅
        (fun z => ¬canonicalLiveRowGuard n ((n:ℝ)^(-a)) z.index z.graph)
        (fun z => canonicalAllPairBad n b z.index z.graph)
        (lowerCommonSteps n) (physicalCompleteTrackingState n) ≤
      2*((physicalCompleteEdges n).card:ℝ)*Real.exp (-((n:ℝ)^(1-b))^2*
        (commonPrefixDensity n (lowerCommonSteps n))^2/(64*(64*(n:ℝ)))) := by
  have hNcast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hDom := (log_nat_pow_div_rpow_zero 1 (show 0 < a-b by linarith)).eventually_lt_const
    (show (0:ℝ)<1/104 by norm_num)
  have hDelta := hNcast.eventually ((tendsto_rpow_atTop ha).eventually_ge_atTop (2:ℝ))
  have hMass := hNcast.eventually ((tendsto_rpow_atTop (show (0:ℝ)<1/2 by norm_num)).eventually_ge_atTop (3:ℝ))
  filter_upwards [hDom,hDelta,hMass,eventually_ge_atTop (12:ℕ)] with n hDomN hDeltaN hMassN hn
  let T := physicalCompleteOffers n
  let E := physicalCompleteEdges n
  let H := lowerCommonSteps n
  let s := physicalCompleteTrackingState n
  let m₀ := lowerCommonM₀ n
  let m := wheelCutMass m₀
  let p := commonPrefixDensity n
  let D := wheelCutDensity n m₀
  let δ := (n:ℝ)^(-a)
  let Q := (n:ℝ)^(1-b)
  let L := 64*(n:ℝ)
  let C := 72/(m H)+192*δ+48/(D H)
  let B (i : ℕ) := if i < H then (n:ℝ)/(m i)*C else 0
  let good := canonicalLiveRowGuard n δ
  let bad := canonicalAllPairBad n b
  let stop (z : TrackingState) : Prop := ¬good z.index z.graph
  let hit (z : TrackingState) : Prop := bad z.index z.graph
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hE := sharedCutEta_lower_admissible
  have hη : sharedCutEta ≤ 1/2 := by norm_num [sharedCutEta]
  obtain ⟨hMH,_,hLog⟩ := integer_cut_log_and_edges hE.1.le hη hn
  change (n:ℝ)^((1:ℝ)/2) ≤ m H at hMH
  change Real.log m₀-Real.log (m H) ≤ (1:ℝ)/2*Real.log (n:ℝ) at hLog
  have hmH3 : 3 ≤ m H := hMassN.trans hMH
  have hmH : 0 < m H := by linarith
  have hm₀ : 0 < m₀ := by unfold m wheelCutMass at hmH; linarith [Nat.cast_nonneg (α:=ℝ) H]
  have hMlo : (n:ℝ)^a ≤ m H :=
    (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith [hE.2])).trans hMH
  have hDlo : (n:ℝ)^a ≤ D H :=
    (Real.rpow_le_rpow_of_exponent_le hn1 haThin).trans
      (integer_cut_polynomial_corridor hE.1.le hη hn).2.2.1
  have hD1 : 1 ≤ D H := (Real.one_le_rpow hn1 ha.le).trans hDlo
  have hδ0 : 0 ≤ δ := by unfold δ; positivity
  have hδHalf : δ ≤ 1/2 := by
    unfold δ
    rw [Real.rpow_neg hn0.le,←one_div]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hDeltaN
  have hm_i (i : ℕ) (hi : i ≤ H) : m H ≤ m i := by
    have hh : (i:ℝ) ≤ H := by exact_mod_cast hi
    unfold m wheelCutMass
    linarith
  have hp_i (i : ℕ) (hi : i ≤ H) : 0 < p i := div_pos (hmH.trans_le (hm_i i hi)) hm₀
  have hD_i (i : ℕ) (hi : i ≤ H) : D H ≤ D i := by
    have hh : p H ≤ p i := div_le_div_of_nonneg_right (hm_i i hi) hm₀.le
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hp_i H le_rfl).le hh 2) hn0.le
  have hC0 : 0 ≤ C := by
    unfold C
    have hh : 0 < D H := by linarith
    positivity
  have hIb (m' : ℝ) (hm' : (n:ℝ)^a ≤ m') : m'⁻¹ ≤ δ := by
    change _ ≤ (n:ℝ)^(-a)
    rw [Real.rpow_neg hn0.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hn0 _) hm'
  have hC : C ≤ 312*δ := by
    have h1 := mul_le_mul_of_nonneg_left (hIb _ hMlo) (show 0 ≤ (72:ℝ) by norm_num)
    have h2 := mul_le_mul_of_nonneg_left (hIb _ hDlo) (show 0 ≤ (48:ℝ) by norm_num)
    unfold C
    simp only [div_eq_mul_inv]
    linarith only [h1,h2]
  have hB0 (i : ℕ) : 0 ≤ B i := by
    unfold B
    split
    · rename_i hi
      have hh := hmH.trans_le (hm_i i hi.le)
      positivity
    · exact le_rfl
  have hBudget : (∑ i ∈ Finset.range H, B i) ≤ Q/2 := by
    have hsum := tracking_reciprocal_edge_sum m₀ H hmH
    have hS : (∑ i ∈ Finset.range H, B i) =
        ((n:ℝ)*C/3)*(∑ i ∈ Finset.range H, 3/m i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [B,Finset.mem_range.mp hi,ite_true]
      ring
    have hlog0 : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg hn1
    have hprod : 52*(n:ℝ)*δ*Real.log (n:ℝ) ≤ Q/2 := by
      change (Real.log (n:ℝ))^1/(n:ℝ)^(a-b) < 1/104 at hDomN
      have he := (div_lt_iff₀ (Real.rpow_pos_of_pos hn0 _)).mp hDomN
      rw [pow_one] at he
      have hh := mul_le_mul_of_nonneg_left he.le (show 0 ≤ 52*(n:ℝ)*δ by positivity)
      have hf : 52*(n:ℝ)*δ*(1/104*(n:ℝ)^(a-b)) = Q/2 := by
        unfold δ Q
        rw [show 52*(n:ℝ)*(n:ℝ)^(-a)*(1/104*(n:ℝ)^(a-b)) =
          (52/104)*((n:ℝ)*((n:ℝ)^(-a)*(n:ℝ)^(a-b))) by ring,
          ←Real.rpow_add hn0,show -a+(a-b) = -b by ring]
        have hpow : (n:ℝ)*(n:ℝ)^(-b) = (n:ℝ)^(1-b) := by
          calc
            _ = (n:ℝ)^(1:ℝ)*(n:ℝ)^(-b) := by rw [Real.rpow_one]
            _ = _ := by rw [←Real.rpow_add hn0]; congr 1
        rw [hpow]
        ring
      exact hh.trans_eq hf
    rw [hS]
    calc
      _ ≤ ((n:ℝ)*C/3)*(Real.log m₀-Real.log (m H)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ ≤ ((n:ℝ)*C/3)*((1:ℝ)/2*Real.log (n:ℝ)) :=
        mul_le_mul_of_nonneg_left hLog (by positivity)
      _ ≤ 52*(n:ℝ)*δ*Real.log (n:ℝ) := by
        have hh := mul_le_mul_of_nonneg_left hC
          (show 0 ≤ (n:ℝ)*Real.log (n:ℝ)/6 by positivity)
        nlinarith only [hh]
      _ ≤ _ := hprod
  have hQ0 : 0 ≤ Q := Real.rpow_nonneg hn0.le _
  have hQ : Q ≤ n := by
    change (n:ℝ)^(1-b) ≤ n
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn1 (show 1-b ≤ (1:ℝ) by linarith)
  have hGuard (e : Edge) (he : e ∈ E) (z : TrackingState) (hz : ¬(stop z ∨ hit z))
      (hi : z.index < H) (hA : (ordinaryChoices T z.graph ∅).Nonempty) :
      z.graph.Nodup ∧ (z.graph.toFinset.card:ℝ)=m₀-3*(z.index:ℝ) ∧
      trackedDrift T z.graph ∅ e ≤ L*((z.graph.toFinset.card:ℝ)/m₀)^2/(z.graph.toFinset.card:ℝ) ∧
      |((6/(z.graph.toFinset.card:ℝ)-9/(z.graph.toFinset.card:ℝ)^2)*
        ((allPairWedges T z.graph e).card:ℝ)-trackedDrift T z.graph ∅ e)/
        (((z.graph.toFinset.card:ℝ)-3)/m₀)^2| ≤ B z.index := by
    have hGood : good z.index z.graph := Classical.byContradiction (fun h => hz (Or.inl h))
    have hBad : ¬bad z.index z.graph := fun h => hz (Or.inr h)
    obtain ⟨hIdx,hR,hRows⟩ := hGood
    obtain ⟨hNd,hM,hLab⟩ := complete_accepted_geometry hR
    have hM' : (z.graph.toFinset.card:ℝ)=m z.index := hM
    have hMin := hmH.trans_le (hm_i z.index hIdx)
    have hnE : z.graph.toFinset.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp (hM'.symm ▸ hMin))
    have hDp := hD1.trans (hD_i z.index hIdx)
    have hd0 : 0 < D z.index := by linarith
    have hRows' (f : Edge) (hf : f ∈ z.graph) :
        (1-δ)*D z.index ≤ ((trackingWedges T z.graph f).card:ℝ) ∧
          ((trackingWedges T z.graph f).card:ℝ) ≤ (1+δ)*D z.index := by
      have hh := abs_le.mp (hRows f (List.mem_toFinset.mpr hf))
      rw [←incidence_eq_edgeHitChoices,incidence_live_eq_tracking] at hh
      exact ⟨by linarith only [hh.1],by linarith only [hh.2]⟩
    have hDr := allPair_drift_from_live_corridor T z.graph e (D z.index) δ hd0 hδ0 hδHalf hnE hA hRows'
    dsimp only at hDr
    rw [hM'] at hDr
    have hpHalf : p z.index/2 ≤ (m z.index-3)/m₀ := by
      have hh := hm_i (z.index+1) hi
      have he : m (z.index+1)=m z.index-3 := by unfold m wheelCutMass; push_cast; ring
      rw [he] at hh
      change (m z.index/m₀)/2 ≤ (m z.index-3)/m₀
      calc
        (m z.index/m₀)/2 = (m z.index/2)/m₀ := by ring
        _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hm₀.le
    have hCmax := allPair_cap_before_bad hb (show 1 ≤ n by omega) hIdx (hp_i _ hIdx) hBad he
    have hNum := allPair_budget_from_live_corridor_numeric hMin (hp_i _ hIdx) hpHalf hn0 rfl hDp hδ0 hδHalf
      (Nat.cast_nonneg _) hCmax hDr
    refine ⟨hNd,hM,?_,?_⟩
    · rw [hM']
      exact hNum.1
    · rw [hM',show B z.index=(n:ℝ)/m z.index*C by simp only [B,hi,ite_true]]
      apply hNum.2.trans
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold C
      have hMe := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 72 by norm_num) hmH (hm_i z.index hIdx)
      have hDe := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 48 by norm_num)
        (show 0 < D H by linarith) (hD_i z.index hIdx)
      change 72/m z.index+192*δ+48/D z.index ≤ 72/m H+192*δ+48/D H
      linarith only [hMe,hDe]
  have h := allPair_normalized_uniform T ∅ E (fun z => stop z ∨ hit z) m₀ L Q B H s
    hm₀ hmH3 (by unfold L; positivity) hQ0 (by unfold L; linarith) rfl hB0 hBudget hGuard
  change trackingHit T ∅ (fun z => (stop z ∨ hit z) ∨ H ≤ z.index) hit H s ≤ _ at h
  rw [trackingHit_same_event_in_stop] at h
  have hIndex (z : TrackingState) (h : hit z) : z.index ≤ H := by
    obtain ⟨e,_,hi,_⟩ := h
    exact hi
  have hh := trackingHit_accepted_cutoff T ∅ stop hit H hIndex H H s le_rfl (by simp [s,physicalCompleteTrackingState])
  exact hh.trans_le h

end
end JSP960.BookJointSurvival.Timeline
