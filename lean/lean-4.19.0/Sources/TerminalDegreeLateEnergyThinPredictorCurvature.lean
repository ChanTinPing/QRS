module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostGoodMean
public import BookPrivateCavitySameMStaticTrueDegreeGateHostFiniteStates
public import BookPrivateCavitySameMStaticTrueDegreeGateHostTemplateMean
public import BookPrivateCavitySameMStaticTrueDegreeGateHostPaidTemplateMean
public import BookPrivateCavitySameMStaticTrueDegreeGateHostPlanMean
public import BookPrivateCavitySameMStaticTrueDegreeGateHostActualInventory
public import BookPrivateCavitySameMStaticTrueDegreeGateHostInjectiveInventory
public import BookPrivateCavitySameMStaticTrueDegreeGateHostRepeatedMean
public import BookPrivateCavitySameMStaticTrueDegreeGateHostSectorMean
public import BookPrivateCavitySameMStaticTrueDegreeGateHostCombinedMean
public import BookPrivateCavitySameMStaticTrueDegreeGateHostNativeCoeffMean
public import BookPrivateCavitySameMStaticTrueDegreeGateHostAbsWindow
public import BookPrivateCavitySameMStaticTrueDegreeGateHostLimitBound
public import BookPrivateCavitySameMStaticTrueDegreeGateHostActualLimitBound
public import TerminalDegreeLateEnergyThinPredictorSpread
public import TerminalDegreeLateEnergyThinPredictorCal
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Filter Real Set NormedSpace JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut JSP960.TerminalDegreeAdaptive
open scoped Classical BigOperators ENNReal Topology
noncomputable section
set_option maxHeartbeats 3500000
theorem degree_gate_native_host_row_bound_portable (N : ℕ) (a cutoff : ℝ) (wheel : ℕ) (h L : ℕ) (G : Graph)
    (hG : lateDegreePortableGuard cutoff a wheel N h G)
    (hL : (1+(N:ℝ)^(-a))*wheelCutDensity N (lowerCommonM₀ N) h≤L) :
    ∀ x y, ((liveProposals (physicalCompleteOffers N) G).filter fun t=>canonicalEdge x y∈t.edges).card≤L := by
  intro x y
  let e := canonicalEdge x y
  by_cases he : e∈G
  · have hRow := hG.1.2.2 e (List.mem_toFinset.mpr he)
    have hUpper := (abs_le.mp hRow).2
    have h : ((edgeHitChoices (liveProposals (physicalCompleteOffers N) G) e).card:ℝ) ≤ L := by
      linarith only [hUpper,hL]
    exact_mod_cast h
  · have hEmpty : ((liveProposals (physicalCompleteOffers N) G).filter fun t=>e∈t.edges)=∅ := by
      apply Finset.eq_empty_iff_forall_not_mem.mpr
      intro t ht
      obtain ⟨ht,hE⟩ := mem_filter.mp ht
      have hLive := (mem_filter.mp ht).2
      exact he (eligible_iff_edges.mp hLive _ hE)
    rw [hEmpty]
    simp


theorem degree_gate_common_finite_row_depth_portable (N i : ℕ) (a cutoff : ℝ) (wheel : ℕ)
    (b : ℝ≥0∞) [Fact (b≤1)] (h H : ℝ)
    (hEach : ∀ G,lateDegreePortableGuard cutoff a wheel N i G → ∃ q,DegreeGatePhysicalRowCal N q G b h H) :
    ∃ q, ∀ G,lateDegreePortableGuard cutoff a wheel N i G → DegreeGatePhysicalRowCal N q G b h H := by
  let X := (degreeGateBoundedHostGraphs N).filter (lateDegreePortableGuard cutoff a wheel N i)
  let depth (G : Graph) := if hg : lateDegreePortableGuard cutoff a wheel N i G then (hEach G hg).choose else 0
  refine ⟨X.sup depth,?_⟩
  intro G hg t ht j hj r Z hZ u hu
  have hIn : G∈X := mem_filter.mpr ⟨degree_gate_bounded_host_graph_mem N i G hg.1.2.1,hg⟩
  have hLe : depth G≤j := (Finset.le_sup (f:=depth) hIn).trans hj
  have hQ : (hEach G hg).choose≤j := by simpa only [depth,dif_pos hg] using hLe
  exact (hEach G hg).choose_spec t ht j hQ r Z hZ u hu


theorem degree_gate_host_template_mean_portable {a c cutoff : ℝ} (hc0 : 0≤cutoff) (hc1 : cutoff≤1/2) (wheel : ℕ)
    (hc : 0<c) (hca : 6*c≤a) (hcw : 6*c≤2*cutoff) (hcm : 6*c≤1/2)
    (K : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ h ≤ (JSP960.BookSingleSurvival.IntegerCut.actualCut cutoff N), ∀ v : ℕ,∀ E : Finset Edge,
      (∀ e∈E,e.1<e.2 ∧ e.2<v+1) →
      (E.card : ℝ)≤K*(Real.log (N:ℝ))^2 →
      let A : Finset (Fin (v+1)→Fin N) := Finset.univ.filter Function.Injective
      let p := degreeAuxMass N h/degreeAuxMass N 0
      guardedHostMean (physicalCompleteOffers N) (lateDegreePortableGuard cutoff a wheel N)
        (degreeAuxTemplateCount A (degreeAuxPhysicalMotif E)) h 0 (physicalCompleteGraph N)
          ≤ (1+2*(N:ℝ)^(-c))*(N:ℝ)^(v+1)*p^(E.card:ℝ) := by
  filter_upwards [degree_aux_portable_logsize_relative hc0 hc1 hc hca hcw hcm K
      (fun N=>lateDegreePortableGuard cutoff a wheel N) (fun N i G h=>h.1),eventually_ge_atTop (12:ℕ)] with N hR hN
  intro h hh v E hOrd hSize A p
  obtain ⟨hp,_,_⟩ := aux_portable_cut_log hc0 hc1 N h hN hh
  let T := physicalCompleteOffers N
  let good := lateDegreePortableGuard cutoff a wheel N
  let F := degreeAuxPhysicalMotif (N:=N) (v:=v) E
  let z : DegreeAuxState := ⟨physicalCompleteGraph N,false⟩
  have hD := degree_aux_dominates_actual_good T good (degreeAuxTemplateCount A F)
    (fun G => by
      unfold degreeAuxTemplateCount
      exact Finset.sum_nonneg fun _ _ => by unfold degreeAuxSeedPay; split_ifs <;> norm_num)
    h 0 (physicalCompleteGraph N)
  change _ ≤ degreeAuxMean T good (degreeAuxTemplateCount A F) h 0 z at hD
  refine hD.trans ?_
  rw [degree_aux_mean_template_first]
  have hLocal (f : Fin (v+1)→Fin N) (hf : f∈A) :
      degreeAuxMean T good (degreeAuxSeedPay (F f)) h 0 z
        ≤ (1+2*(N:ℝ)^(-c))*p^(E.card:ℝ) := by
    obtain ⟨hSub,hCard⟩ := degree_aux_physical_motif_complete E hOrd f (mem_filter.mp hf).2
    have hl := hR h hh (F f) hSub (by rw [hCard]; exact hSize)
    dsimp only at hl
    rw [hCard] at hl
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hp _)).mp hl.2
  have hCard : (A.card : ℝ) ≤ (N:ℝ)^(v+1) := by
    have hn := card_filter_le (s:=(univ : Finset (Fin (v+1)→Fin N))) Function.Injective
    simp only [card_univ, Fintype.card_fun, Fintype.card_fin] at hn
    exact_mod_cast hn
  calc
    _ ≤ ∑ _f∈A, (1+2*(N:ℝ)^(-c))*p^(E.card:ℝ) := sum_le_sum hLocal
    _ = (A.card:ℝ) * ((1+2*(N:ℝ)^(-c))*p^(E.card:ℝ)) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      calc
        _ ≤ (N:ℝ)^(v+1) * ((1+2*(N:ℝ)^(-c))*p^(E.card:ℝ)) :=
          mul_le_mul_of_nonneg_right hCard (by positivity)
        _ = _ := by ring


theorem degree_gate_host_paid_template_mean_portable {a c cutoff : ℝ} (hc0 : 0≤cutoff) (hc1 : cutoff≤1/2) (wheel : ℕ)
    (hc : 0<c) (hca : 6*c≤a) (hcw : 6*c≤2*cutoff) (hcm : 6*c≤1/2) (K : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ h ≤ (JSP960.BookSingleSurvival.IntegerCut.actualCut cutoff N), ∀ s : ℕ, ∀ P : Fin s → ℕ×ℕ,
      (∀ i, (P i).1 ≠ (P i).2) → (∀ i, (P i).1 < i.val+2 ∧ (P i).2 < i.val+2) →
      ∀ x : Edge, x.1<x.2 → x.2<s+2 → x∉degreeGateSlotTemplate P →
      (2+2*(s:ℝ))≤K*(Real.log (N:ℝ))^2 →
      let E := insert x (degreeGateSlotTemplate P)
      let A : Finset (Fin (s+2)→Fin N) := Finset.univ.filter Function.Injective
      let p := degreeAuxMass N h/degreeAuxMass N 0
      guardedHostMean (physicalCompleteOffers N) (lateDegreePortableGuard cutoff a wheel N)
        (degreeAuxTemplateCount A (degreeAuxPhysicalMotif (v:=s+1) E)) h 0 (physicalCompleteGraph N)
          ≤ (1+2*(N:ℝ)^(-c))*(N:ℝ)^2*p^2*((N:ℝ)*p^2)^s := by
  filter_upwards [degree_gate_host_template_mean_portable hc0 hc1 wheel hc hca hcw hcm K,eventually_ge_atTop (12:ℕ)]
    with N hM _
  intro h hh s P hP hO x hX hV hAbsent hSize E A p
  have hCard : E.card = 2+2*s := degree_gate_slot_template_with_chord P hP x hAbsent
  have hOrd (e : Edge) (he : e∈E) : e.1<e.2 ∧ e.2<s+1+1 := by
    rcases mem_insert.mp he with rfl|he
    · exact ⟨hX,hV⟩
    · exact degree_gate_slot_template_legal P hO e he
  have hS : (E.card : ℝ)≤K*(Real.log (N:ℝ))^2 := by
    rw [hCard]
    exact_mod_cast hSize
  have h := hM h hh (s+1) E hOrd hS
  refine h.trans_eq ?_
  rw [hCard, Real.rpow_natCast, show s+1+1=2+s by omega]
  rw [pow_add (N:ℝ) 2 s,pow_add p 2 (2*s),pow_mul p 2 s,mul_pow]
  ring


theorem degree_gate_host_actual_plan_mean_portable {a c cutoff : ℝ} (hc0 : 0≤cutoff) (hc1 : cutoff≤1/2) (wheel : ℕ)
    (hc : 0<c) (hca : 6*c≤a) (hcw : 6*c≤2*cutoff) (hcm : 6*c≤1/2) (K : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ h ≤ (JSP960.BookSingleSurvival.IntegerCut.actualCut cutoff N), ∀ s : ℕ,∀ P : ℕ→Option (ℕ×Bool),
      ∀ x : Edge, x.1<x.2 → x.2<s+2 → x∉degreeGateSlotTemplate (degreeGateSymbolicParents P s) →
      (2+2*(s:ℝ))≤K*(Real.log (N:ℝ))^2 →
      let p := degreeAuxMass N h/degreeAuxMass N 0
      guardedHostMean (physicalCompleteOffers N) (lateDegreePortableGuard cutoff a wheel N)
        (fun G => ((degreeGatePaidPrefixRoster (N:=N) (s:=s) P x G).card:ℝ))
        h 0 (physicalCompleteGraph N) ≤ (1+2*(N:ℝ)^(-c))*(N:ℝ)^2*p^2*((N:ℝ)*p^2)^s := by
  filter_upwards [degree_gate_host_paid_template_mean_portable hc0 hc1 wheel hc hca hcw hcm K] with N hM
  intro h hh s P x hx hX hAbsent hSize p
  have H := degree_gate_symbolic_parents P s
  refine (guardedHostMean_mono _ _ _ _ (degree_gate_paid_prefix_count_le P x) _ _ _).trans
    (hM h hh s (degreeGateSymbolicParents P s) (fun i=>(H i).1) (fun i=>(H i).2) x hx hX hAbsent hSize)


theorem degree_gate_host_actual_repeated_inventory_mean_portable {a c cutoff : ℝ} (hc0 : 0≤cutoff) (hc1 : cutoff≤1/2) (wheel : ℕ)
    (hc : 0<c) (hca : 6*c≤a) (hcw : 6*c≤2*cutoff) (hcm : 6*c≤1/2) (K : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ h ≤ (JSP960.BookSingleSurvival.IntegerCut.actualCut cutoff N), ∀ s : ℕ,∀ P₀ : ℕ→Option (ℕ×Bool),
      ∀ x : Edge, x.1<x.2 → x.2<s+2 → x∉degreeGateSlotTemplate (degreeGateSymbolicParents P₀ s) →
      (2+2*(s:ℝ))≤K*(Real.log (N:ℝ))^2 →
      ∀ L : ℕ, (1+(N:ℝ)^(-a))*wheelCutDensity N (lowerCommonM₀ N) h≤L →
      ∀ (Q : List DegreeGateCompletionSlot) (P : DegreeGatePlanLabels N s→List ℕ→ℕ×ℕ)
        (S : DegreeGatePlanLabels N s→List ℕ) (ends : DegreeGatePlanLabels N s→List ℕ→Edge×Edge),
      Q.count .repeated=1 →
      let p := degreeAuxMass N h/degreeAuxMass N 0
      guardedHostMean (physicalCompleteOffers N) (lateDegreePortableGuard cutoff a wheel N)
        (fun G => ((degreeGateHostActualRepeatedInventory N s (physicalCompleteOffers N)
          Q P₀ x P S ends G).card:ℝ)) h 0 (physicalCompleteGraph N)
        ≤ ((L:ℝ)^(Q.count .fresh+1)*(s+2)) *
          ((1+2*(N:ℝ)^(-c))*(N:ℝ)^2*p^2*((N:ℝ)*p^2)^s) := by
  filter_upwards [degree_gate_host_actual_plan_mean_portable hc0 hc1 wheel hc hca hcw hcm K] with N hM
  intro h hh s P₀ x hx hX hAbsent hSize L hL Q P S ends hQ p
  let A := physicalCompleteOffers N
  let good := lateDegreePortableGuard cutoff a wheel N
  let F (G : Graph) := ((degreeGateHostActualRepeatedInventory N s A Q P₀ x P S ends G).card:ℝ)
  let R (G : Graph) := degreeGatePaidPrefixRoster (N:=N) (s:=s) P₀ x G
  let B := ((L:ℝ)^(Q.count .fresh+1)*(s+2))
  have hB : 0≤B := by dsimp [B]; positivity
  have hPoint (G : Graph) (hG : good (0+h) G) : F G≤B*(R G).card := by
    have hR := degree_gate_native_host_row_bound_portable N a cutoff wheel h L G (by simpa [good] using hG) hL
    have hV (f : DegreeGatePlanLabels N s) :
        (((univ : Finset (Fin (s+2))).image fun j => (f j).val).card)≤s+2 := by
      simpa using (card_image_le (s:=(univ : Finset (Fin (s+2)))) (f:=fun j => (f j).val))
    have hC := degree_gate_paid_marker_count_one_repeat (R G) (liveProposals A G) P
      (fun f => (univ : Finset (Fin (s+2))).image fun j => (f j).val) Q S
      (fun f W => let FF := ends f W; (liveProposals A G).filter fun t =>
        canonicalEdge FF.1.1 FF.1.2∈t.edges ∧ canonicalEdge FF.2.1 FF.2.2∈t.edges)
      L (s+2) hR (fun f _=>hV f) (by
        intro f _ W
        let FF := ends f W
        have sub : ((liveProposals A G).filter fun t=>
            canonicalEdge FF.1.1 FF.1.2∈t.edges ∧ canonicalEdge FF.2.1 FF.2.2∈t.edges) ⊆
            ((liveProposals A G).filter fun t=>canonicalEdge FF.1.1 FF.1.2∈t.edges) := by
          intro y hy
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1,(Finset.mem_filter.mp hy).2.1⟩
        exact (card_le_card sub).trans (hR FF.1.1 FF.1.2)) hQ
    dsimp [F,B]
    have H : ((degreeGateHostActualRepeatedInventory N s A Q P₀ x P S ends G).card:ℝ) ≤
        (R G).card*((L:ℝ)^(Q.count .fresh+1)*(s+2)) := by exact_mod_cast hC
    simpa only [mul_comm] using H
  refine (degree_gate_guarded_mean_mono_terminal A good F (fun G=>B*(R G).card) h 0
    (physicalCompleteGraph N) hPoint).trans ?_
  rw [guardedHostMean_mul]
  exact mul_le_mul_of_nonneg_left (hM h hh s P₀ x hx hX hAbsent hSize) hB


theorem degree_gate_host_actual_injective_inventory_mean_portable {a c cutoff : ℝ} (hc0 : 0≤cutoff) (hc1 : cutoff≤1/2) (wheel : ℕ)
    (hc : 0<c) (hca : 6*c≤a) (hcw : 6*c≤2*cutoff) (hcm : 6*c≤1/2) (K : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ h ≤ (JSP960.BookSingleSurvival.IntegerCut.actualCut cutoff N), ∀ s : ℕ,∀ P : ℕ→Option (ℕ×Bool),
      ∀ x : Edge, x.1<x.2 → x.2<s+2 → x∉degreeGateSlotTemplate (degreeGateSymbolicParents P s) →
      (2+2*(s:ℝ))≤K*(Real.log (N:ℝ))^2 →
      ∀ ends : DegreeGatePlanLabels N s→Edge×Edge,
      let p := degreeAuxMass N h/degreeAuxMass N 0
      guardedHostMean (physicalCompleteOffers N) (lateDegreePortableGuard cutoff a wheel N)
        (fun G => ((degreeGateHostInjectiveInventory N s (physicalCompleteOffers N) P x ends G).card:ℝ))
        h 0 (physicalCompleteGraph N) ≤
          (1+2*(N:ℝ)^(-c))*(N:ℝ)^2*p^2*((N:ℝ)*p^2)^s := by
  filter_upwards [degree_gate_host_actual_plan_mean_portable hc0 hc1 wheel hc hca hcw hcm K] with N hM
  intro h hh s P x hx hX hAbsent hSize ends p
  refine (degree_gate_guarded_mean_mono_terminal (physicalCompleteOffers N) (lateDegreePortableGuard cutoff a wheel N)
    (fun G => ((degreeGateHostInjectiveInventory N s (physicalCompleteOffers N) P x ends G).card:ℝ))
    (fun G => ((degreeGatePaidPrefixRoster (N:=N) (s:=s) P x G).card:ℝ))
    h 0 (physicalCompleteGraph N) (fun G _ => ?_)).trans (hM h hh s P x hx hX hAbsent hSize)
  dsimp only
  exact_mod_cast degree_gate_host_injective_inventory_le N s (physicalCompleteOffers N) P x ends G


theorem degree_gate_repeated_sector_guarded_mean_portable {a c cutoff : ℝ} (hc0 : 0≤cutoff) (hc1 : cutoff≤1/2) (wheel : ℕ)
    (hc : 0<c) (hca : 6*c≤a) (hcw : 6*c≤2*cutoff) (hcm : 6*c≤1/2) (K : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ h ≤ (JSP960.BookSingleSurvival.IntegerCut.actualCut cutoff N), ∀ l r k : ℕ,
      ∀ D : DegreeGateForkPlanCode k (l-k) (r-k),
      ∀ j : DegreeGateRepeatPattern l r k, j∈degreeGateRepeatPatterns l r k →
      let u := l+(r-k)
      (2+2*(u:ℝ))≤K*(Real.log (N:ℝ))^2 →
      ∀ L : ℕ, (1+(N:ℝ)^(-a))*wheelCutDensity N (lowerCommonM₀ N) h≤L →
      let p := degreeAuxMass N h/degreeAuxMass N 0
      (N:ℝ)*p^2 ≤ L →
      guardedHostMean (physicalCompleteOffers N) (lateDegreePortableGuard cutoff a wheel N)
        (fun G => ((degreeGateRepeatedSectorImage N (physicalCompleteOffers N) G l r k j.1.val
          j.2.1.val j.2.2.val D).card:ℝ)) h 0 (physicalCompleteGraph N) ≤
        ((u:ℝ)+2)^3 * ((1+2*(N:ℝ)^(-c))*(N:ℝ)^2*p^2*(L:ℝ)^u) := by
  filter_upwards [degree_gate_host_actual_repeated_inventory_mean_portable hc0 hc1 wheel hc hca hcw hcm K] with N hM
  intro h hh l r k D j hj u hSize L hL p hpL
  let R := degreeGateEarlierForkSlots l j.1.val j.2.1.val k
  let s := R.card
  have hs : s<u := degree_gate_repeat_prefix_card_lt l r k j hj
  let A := physicalCompleteOffers N
  let good := lateDegreePortableGuard cutoff a wheel N
  let Z := degreeGateRepeatSchedule u j.2.2.val R
  let P := degreeGateReindexPlan (degreeGateForkPlan k (l-k) (r-k) D) Z
  let E := degreeGateCountDecodedEnds (N:=N) (s:=s) A l r k (degreeGateForkBit D) D.2 Z
  let Q := degreeGateHostRepeatedTail (u-s-1)
  let X := degreeGateHostChordSlots s P
  let F := fun x H => degreeGateHostActualRepeatedInventory N s A Q P x
    (degreeGateCountReplayParent P) degreeGateCountPrefix E H
  let decode := fun (_ : Edge) (z : DegreeGatePlanLabels N s × List ℕ × Offer) =>
    degreeGateCountDecode A l r k (degreeGateForkBit D) D.2 Z z.1 z.2.1 z.2.2
  let B := (1+2*(N:ℝ)^(-c))*(N:ℝ)^2*p^2
  have hB : 0≤B := by dsimp [B]; positivity
  have hPow : (L:ℝ)^(u-s) * ((N:ℝ)*p^2)^s ≤ (L:ℝ)^u := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hpL _) (by positivity)).trans_eq ?_
    rw [←pow_add,Nat.sub_add_cancel hs.le]
  let bnd := ((u:ℝ)+2)*(B*(L:ℝ)^u)
  have hbnd : 0≤bnd := by dsimp [bnd]; positivity
  have H := degree_gate_guarded_mean_image_union A good (physicalCompleteGraph N) h 0 X F decode
  refine H.trans ?_
  calc
    _ ≤ ∑ x∈X, bnd := by
      apply sum_le_sum
      intro x hx
      obtain ⟨hX,hN,hAbsent⟩ := (degree_gate_host_chord_slots_mem s P x).mp hx
      have hS : 2+2*(s:ℝ) ≤ K*(Real.log (N:ℝ))^2 := by
        have he : (s:ℝ) ≤ u := by exact_mod_cast hs.le
        linarith
      have hC := hM h hh s P x hX hN hAbsent hS L hL Q (degreeGateCountReplayParent P)
        degreeGateCountPrefix E (degree_gate_host_repeated_tail_count _)
      have hPowQ : Q.count .fresh+1=u-s := by
        dsimp [Q]
        rw [degree_gate_host_fresh_tail_count]
        omega
      rw [hPowQ] at hC
      refine hC.trans ?_
      have hs' : (s:ℝ)+2 ≤ (u:ℝ)+2 := by exact_mod_cast Nat.add_le_add_right hs.le 2
      dsimp [bnd,B] at *
      have hR := mul_le_mul_of_nonneg_left hPow hB
      have hT := mul_le_mul hs' hR (by positivity) (by positivity)
      convert hT using 1; ring
    _ = (X.card:ℝ)*bnd := by simp
    _ ≤ _ := by
      have hx : (X.card:ℝ) ≤ ((u:ℝ)+2)^2 := by
        have H := (degree_gate_host_chord_slots_card s P).trans (Nat.pow_le_pow_left (Nat.add_le_add_right hs.le 2) 2)
        exact_mod_cast H
      refine (mul_le_mul_of_nonneg_right hx hbnd).trans_eq ?_
      dsimp [bnd,B]
      ring


theorem degree_gate_injective_sector_guarded_mean_portable {a c cutoff : ℝ} (hc0 : 0≤cutoff) (hc1 : cutoff≤1/2) (wheel : ℕ)
    (hc : 0<c) (hca : 6*c≤a) (hcw : 6*c≤2*cutoff) (hcm : 6*c≤1/2) (K : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ h ≤ (JSP960.BookSingleSurvival.IntegerCut.actualCut cutoff N), ∀ l r k : ℕ,
      ∀ D : DegreeGateForkPlanCode k (l-k) (r-k),
      let s := k+(l-k)+(r-k)
      (2+2*(s:ℝ))≤K*(Real.log (N:ℝ))^2 →
      let p := degreeAuxMass N h/degreeAuxMass N 0
      guardedHostMean (physicalCompleteOffers N) (lateDegreePortableGuard cutoff a wheel N)
        (fun G => ((degreeGateInjectiveSectorImage N (physicalCompleteOffers N) G l r k D).card:ℝ))
        h 0 (physicalCompleteGraph N) ≤
        ((s:ℝ)+2)^2 * ((1+2*(N:ℝ)^(-c))*(N:ℝ)^2*p^2*((N:ℝ)*p^2)^s) := by
  filter_upwards [degree_gate_host_actual_injective_inventory_mean_portable hc0 hc1 wheel hc hca hcw hcm K] with N hM
  intro h hh l r k D s hSize p
  let A := physicalCompleteOffers N
  let good := lateDegreePortableGuard cutoff a wheel N
  let P := degreeGateForkPlan k (l-k) (r-k) D
  let Z := List.range (l+(r-k))
  let E := fun I : DegreeGatePlanLabels N s =>
    degreeGateCountDecodedEnds A l r k (degreeGateForkBit D) D.2 Z I (degreeGateCountPrefix I)
  let X := degreeGateHostChordSlots s P
  let F := fun x H => degreeGateHostInjectiveInventory N s A P x E H
  let decode := fun (_ : Edge) (z : DegreeGatePlanLabels N s × Offer) =>
    degreeGateCountDecode A l r k (degreeGateForkBit D) D.2 Z z.1 (degreeGateCountPrefix z.1) z.2
  let B := (1+2*(N:ℝ)^(-c))*(N:ℝ)^2*p^2*((N:ℝ)*p^2)^s
  have hB : 0≤B := by dsimp [B]; positivity
  have H := degree_gate_guarded_mean_image_union A good (physicalCompleteGraph N) h 0 X F decode
  refine H.trans ?_
  calc
    _ ≤ ∑ x∈X, B := by
      apply sum_le_sum
      intro x hx
      obtain ⟨hX,hN,hAbsent⟩ := (degree_gate_host_chord_slots_mem s P x).mp hx
      exact hM h hh s P x hX hN hAbsent hSize E
    _ = (X.card:ℝ)*B := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast degree_gate_host_chord_slots_card s P) hB


theorem degree_gate_combined_sector_guarded_mean_portable {a c cutoff : ℝ} (hc0 : 0≤cutoff) (hc1 : cutoff≤1/2) (wheel : ℕ)
    (hc : 0<c) (hca : 6*c≤a) (hcw : 6*c≤2*cutoff) (hcm : 6*c≤1/2) (K : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ h ≤ (JSP960.BookSingleSurvival.IntegerCut.actualCut cutoff N), ∀ l r k : ℕ, k≤l →
      let u := l+(r-k)
      (2+2*(u:ℝ))≤K*(Real.log (N:ℝ))^2 →
      ∀ L : ℕ, (1+(N:ℝ)^(-a))*wheelCutDensity N (lowerCommonM₀ N) h≤L →
      let p := degreeAuxMass N h/degreeAuxMass N 0
      (N:ℝ)*p^2 ≤ L →
      guardedHostMean (physicalCompleteOffers N) (lateDegreePortableGuard cutoff a wheel N)
        (fun G => ((degreeGateMarkedSectorImage N (physicalCompleteOffers N) G l r k).card:ℝ))
        h 0 (physicalCompleteGraph N) ≤
        2^(u+1) * (((u:ℝ)+2)^2 + ((l+1)*(r+1)*u:ℕ)*((u:ℝ)+2)^3) *
        ((1+2*(N:ℝ)^(-c))*(N:ℝ)^2*p^2*(L:ℝ)^u) := by
  filter_upwards [degree_gate_injective_sector_guarded_mean_portable hc0 hc1 wheel hc hca hcw hcm K,
    degree_gate_repeated_sector_guarded_mean_portable hc0 hc1 wheel hc hca hcw hcm K] with N hI hR
  intro h hh l r k hk u hSize L hL p hp
  let A := physicalCompleteOffers N
  let good := lateDegreePortableGuard cutoff a wheel N
  let G := physicalCompleteGraph N
  let B := (1+2*(N:ℝ)^(-c))*(N:ℝ)^2*p^2*(L:ℝ)^u
  have hB : 0≤B := by dsimp [B]; positivity
  let X := (univ : Finset (DegreeGateForkPlanCode k (l-k) (r-k)))
  let Q := degreeGateRepeatPatterns l r k
  let inj := fun D H => degreeGateInjectiveSectorImage N A H l r k D
  let rep := fun D (j : DegreeGateRepeatPattern l r k) H =>
    degreeGateRepeatedSectorImage N A H l r k j.1.val j.2.1.val j.2.2.val D
  let score := fun D H => inj D H ∪ (Q.biUnion fun j=>rep D j H)
  have hS : k+(l-k)+(r-k)=u := by dsimp [u]; omega
  have hI' (D : DegreeGateForkPlanCode k (l-k) (r-k)) :
      guardedHostMean A good (fun H => ((inj D H).card:ℝ)) h 0 G ≤ ((u:ℝ)+2)^2*B := by
    have hM := hI h hh l r k D
    dsimp only at hM
    rw [hS] at hM
    refine (hM hSize).trans ?_
    dsimp [B]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hp u) (by positivity)) (by positivity)
  have hR' (D : DegreeGateForkPlanCode k (l-k) (r-k)) :
      guardedHostMean A good (fun H => ((Q.biUnion fun j => rep D j H).card:ℝ)) h 0 G ≤
        ((l+1)*(r+1)*u:ℕ)*((u:ℝ)+2)^3*B := by
    refine (degree_gate_guarded_mean_finset_biUnion A good G h 0 Q (rep D)).trans ?_
    calc
      _ ≤ ∑ j∈Q, ((u:ℝ)+2)^3*B := by
        apply sum_le_sum
        intro j hj
        exact hR h hh l r k D j hj hSize L hL hp
      _ = (Q.card:ℝ)*(((u:ℝ)+2)^3*B) := by simp
      _ ≤ _ := by
        have hCard : (Q.card:ℝ) ≤ ((l+1)*(r+1)*u:ℕ) := by
          exact_mod_cast degree_gate_repeat_patterns_card l r k
        exact (mul_le_mul_of_nonneg_right hCard (by positivity)).trans_eq (by ring)
  refine (degree_gate_guarded_mean_finset_biUnion A good G h 0 X score).trans ?_
  calc
    _ ≤ ∑ D∈X, (((u:ℝ)+2)^2 + ((l+1)*(r+1)*u:ℕ)*((u:ℝ)+2)^3)*B := by
      apply sum_le_sum
      intro D _
      refine (degree_gate_guarded_mean_finset_union A good G h 0 (inj D) (fun H => Q.biUnion fun j=>rep D j H)).trans ?_
      nlinarith only [add_le_add (hI' D) (hR' D)]
    _ = _ := by
      have hX : X.card=2^(u+1) := by
        change Fintype.card (DegreeGateForkPlanCode k (l-k) (r-k))=_
        rw [degree_gate_fork_plan_code_count,hS,pow_succ]
      rw [sum_const, nsmul_eq_mul, hX]
      norm_num [Nat.cast_pow,Nat.cast_ofNat]
      dsimp [B]
      ring


theorem degree_gate_native_sector_abs_mean_portable {a c cutoff : ℝ} (hc0 : 0≤cutoff) (hc1 : cutoff≤1/2) (wheel : ℕ)
    (hc : 0<c) (hca : 6*c≤a) (hcw : 6*c≤2*cutoff) (hcm : 6*c≤1/2) (K : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ i ≤ (JSP960.BookSingleSurvival.IntegerCut.actualCut cutoff N), ∀ l r k : ℕ, k≤l →
      let u := l+(r-k)
      (2+2*(u:ℝ))≤K*(Real.log (N:ℝ))^2 →
      ∀ L : ℕ, (1+(N:ℝ)^(-a))*wheelCutDensity N (lowerCommonM₀ N) i≤L →
      let p := degreeAuxMass N i/degreeAuxMass N 0
      (N:ℝ)*p^2 ≤ L →
      ∀ d q : ℕ, q+l+1≤d → q+r+1≤d →
      ∀ (s h H : ℝ), s∈Set.Icc 0 1 → 0<h → 0≤H →
      ∀ (b : ℝ≥0∞) [Fact (b≤1)],
      (∀ G,lateDegreePortableGuard cutoff a wheel N i G → DegreeGatePhysicalRowCal N q G b h H) →
      ∀ _base : Offer,
      let B := 2*(H^(1+2*u)*degreeGateModelQ h s*degreeGateForkMass h (l-k) (r-k) k 1)
      guardedHostMean (physicalCompleteOffers N) (lateDegreePortableGuard cutoff a wheel N)
        (fun G => degreeGateNativeSectorAbs N d l r k G s b.toReal)
        i 0 (physicalCompleteGraph N) ≤
        B * (2^(u+1) * (((u:ℝ)+2)^2 + ((l+1)*(r+1)*u:ℕ)*((u:ℝ)+2)^3) *
        ((1+2*(N:ℝ)^(-c))*(N:ℝ)^2*p^2*(L:ℝ)^u)) := by
  filter_upwards [degree_gate_combined_sector_guarded_mean_portable hc0 hc1 wheel hc hca hcw hcm K] with N hM
  intro i hi l r k hk u hu L hL p hp d q hl hr s h H hs hh hH b hb hCal base B
  let A := physicalCompleteOffers N
  let good := lateDegreePortableGuard cutoff a wheel N
  let G₀ := physicalCompleteGraph N
  let F := fun G => degreeGateNativeSectorAbs N d l r k G s b.toReal
  let J := fun G => (degreeGateMarkedSectorImage N A G l r k).card
  have hB : 0≤B := by
    dsimp [B]
    apply mul_nonneg (by norm_num)
    apply mul_nonneg
    · unfold degreeGateModelQ
      positivity
    · rw [degree_gate_shared_trunk_fork_mass h hh,degree_gate_chain_mass_closed h hh]
      · have hP : 0≤degreeGatePriorityPrimitive h 1 := by
          unfold degreeGatePriorityPrimitive
          exact div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
        positivity
      · norm_num
      · norm_num
  have hMono (G : Graph) (hG : good (0+i) G) : F G ≤ B * J G := by
    let X := degreeGateNativeMarkedSector N d l r k G
    have hLocal (z : DegreeGateHostMarkedObject) (hz : z∈X) :
        |degreeGateNativeMarkedCoefficient N d G s b.toReal z|≤B :=
      degree_gate_native_sector_coefficient_bound N d q l r k G s h H b hs hh hH hl hr
        (hCal G (by simpa using hG)) z hz
    change (∑ z∈X,_) ≤ _
    calc
      _ ≤ ∑ _z∈X,B := sum_le_sum hLocal
      _ = B*X.card := by simp [mul_comm]
      _ ≤ _ := by
        have hJ : (X.card:ℝ)≤J G := by
          exact_mod_cast (Finset.card_le_card (degree_gate_native_marked_sector_subset N d l r k G base))
        exact mul_le_mul_of_nonneg_left hJ hB
  refine (degree_gate_guarded_mean_mono_terminal A good F (fun G=>B*J G) i 0 G₀ hMono).trans ?_
  rw [guardedHostMean_mul]
  exact mul_le_mul_of_nonneg_left (hM i hi l r k hk hu L hL hp) hB


theorem degree_gate_native_window_abs_mean_portable {a c cutoff : ℝ} (hc0 : 0≤cutoff) (hc1 : cutoff≤1/2) (wheel : ℕ)
    (hc : 0<c) (hca : 6*c≤a) (hcw : 6*c≤2*cutoff) (hcm : 6*c≤1/2) (K : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ i ≤ (JSP960.BookSingleSurvival.IntegerCut.actualCut cutoff N), ∀ J : ℕ,
      (2+2*(J:ℝ))≤K*(Real.log (N:ℝ))^2 →
      ∀ L : ℕ, (1+(N:ℝ)^(-a))*wheelCutDensity N (lowerCommonM₀ N) i≤L →
      let p := degreeAuxMass N i/degreeAuxMass N 0
      (N:ℝ)*p^2 ≤ L →
      ∀ d q : ℕ, q+J+1≤d →
      ∀ (s h H ζ η : ℝ), s∈Set.Icc 0 1 → 0<h → 0≤H →
      0≤ζ → 0≤η →
      H^2=1+ζ → (L:ℝ)=h*(1+η) →
      degreeGateNormHorizon h*(ζ+η+ζ*η)≤1 →
      ∀ (b : ℝ≥0∞) [Fact (b≤1)],
      (∀ G,lateDegreePortableGuard cutoff a wheel N i G → DegreeGatePhysicalRowCal N q G b h H) →
      ∀ _base : Offer,
      guardedHostMean (physicalCompleteOffers N) (lateDegreePortableGuard cutoff a wheel N)
        (fun G => degreeGateNativeWindowAbs N d J G s b.toReal)
        i 0 (physicalCompleteGraph N) ≤
        8*Real.exp 4*H*degreeGateModelQ h s*degreeGateWindowPoly J *
        ((1+2*(N:ℝ)^(-c))*(N:ℝ)^2*p^2) * (1+2*h)^2 := by
  filter_upwards [degree_gate_native_sector_abs_mean_portable hc0 hc1 wheel hc hca hcw hcm K] with N hM
  intro i hi J hSize L hL p hp d q hDepth s h H ζ η hs hh hH hζ hη hHZ hLη hSmall b hb hCal base
  let A := physicalCompleteOffers N
  let good := lateDegreePortableGuard cutoff a wheel N
  let G₀ := physicalCompleteGraph N
  let C := 4*H*degreeGateModelQ h s*degreeGateWindowPoly J * ((1+2*(N:ℝ)^(-c))*(N:ℝ)^2*p^2)
  have hQ : 0 ≤ degreeGateModelQ h s := by unfold degreeGateModelQ; positivity
  have hC : 0 ≤ C := by dsimp [C,degreeGateWindowPoly]; positivity
  unfold degreeGateNativeWindowAbs
  rw [guardedHostMean_finite_sum]
  apply le_trans (b:=C*(∑ m∈range (J+1),∑ k∈range (m+1),∑ l∈range (m-k+1),
      ((1+ζ)*(1+η))^m*((2:ℝ)^m*h^m*degreeGateForkMass h l (m-k-l) k 1)))
  · simp only [mul_sum]
    apply sum_le_sum
    intro m hm
    rw [guardedHostMean_finite_sum]
    apply sum_le_sum
    intro k hk
    rw [guardedHostMean_finite_sum]
    apply sum_le_sum
    intro l hl
    have hmJ : m≤J := Nat.le_of_lt_succ (mem_range.mp hm)
    have hkM : k≤m := Nat.le_of_lt_succ (mem_range.mp hk)
    have hlM : l≤m-k := Nat.le_of_lt_succ (mem_range.mp hl)
    let u := (k+l)+(m-l-k)
    have hu : u=m := by dsimp [u]; omega
    have hLeft : q+(k+l)+1≤d := by omega
    have hRight : q+(m-l)+1≤d := by omega
    have hS : 2+2*(u:ℝ) ≤ K*(Real.log (N:ℝ))^2 := by
      have hm' : (m:ℝ)≤J := by exact_mod_cast hmJ
      rw [hu]
      linarith
    refine (hM i hi (k+l) (m-l) k (Nat.le_add_right _ _) hS L hL hp d q hLeft hRight s h H
      hs hh hH b hCal base).trans ?_
    change 2*(H^(1+2*u)*degreeGateModelQ h s*degreeGateForkMass h (k+l-k) (m-l-k) k 1) *
      (2^(u+1)*(((u:ℝ)+2)^2+(((k+l+1)*(m-l+1)*u:ℕ):ℝ)*((u:ℝ)+2)^3) *
      ((1+2*(N:ℝ)^(-c))*(N:ℝ)^2*p^2*(L:ℝ)^u)) ≤ _
    rw [hu,Nat.add_sub_cancel_left,show m-l-k=m-k-l by omega]
    have hPoly : ((m:ℝ)+2)^2+(((k+l+1)*(m-l+1)*m:ℕ):ℝ)*((m:ℝ)+2)^3 ≤ degreeGateWindowPoly J := by
      have hM : (m:ℝ)≤J := by exact_mod_cast hmJ
      have hL' : ((k+l+1:ℕ):ℝ) ≤ (J:ℝ)+1 := by exact_mod_cast (show k+l+1≤J+1 by omega)
      have hR' : ((m-l+1:ℕ):ℝ) ≤ (J:ℝ)+1 := by exact_mod_cast (show m-l+1≤J+1 by omega)
      have h1 : (((k+l+1)*(m-l+1)*m:ℕ):ℝ) ≤ ((J:ℝ)+1)^2*(J:ℝ) := by
        push_cast at hL' hR' ⊢
        rw [pow_two]
        exact mul_le_mul (mul_le_mul hL' hR' (by positivity) (by positivity)) hM (by positivity) (by positivity)
      unfold degreeGateWindowPoly
      exact add_le_add (pow_le_pow_left₀ (by positivity) (by linarith) 2)
        (mul_le_mul h1 (pow_le_pow_left₀ (by positivity) (by linarith) 3) (by positivity) (by positivity))
    have hFork := degree_gate_fork_mass_pos h hh l (m-k-l) k
    have hStep := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPoly (show 0 ≤ (2:ℝ)^(m+1) by positivity))
        (show 0≤(1+2*(N:ℝ)^(-c))*(N:ℝ)^2*p^2*(L:ℝ)^m by positivity))
      (show 0≤2*(H^(1+2*m)*degreeGateModelQ h s*degreeGateForkMass h l (m-k-l) k 1)
        from mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (pow_nonneg hH _) hQ) hFork))
    refine hStep.trans_eq ?_
    dsimp [C]
    rw [pow_add H 1 (2*m),pow_one,pow_mul H 2 m,hHZ,hLη,mul_pow,mul_pow,pow_succ (2:ℝ)]
    ring
  · have H0 := degree_gate_perturbed_fork_time h hh (range (J+1)) ζ η hζ hη hSmall
    have H1 := mul_le_mul_of_nonneg_left H0 hC
    refine H1.trans_eq ?_
    dsimp [C]
    ring


theorem degree_gate_prefix_limiting_absolute_portable {a c cutoff : ℝ} (hc0 : 0≤cutoff) (hc1 : cutoff≤1/2) (wheel : ℕ)
    (hc : 0<c) (hca : 6*c≤a) (hcw : 6*c≤2*cutoff) (hcm : 6*c≤1/2) (K : ℝ) :
    ∀ᶠ N : ℕ in atTop,∀ i≤(JSP960.BookSingleSurvival.IntegerCut.actualCut cutoff N),∀ J : ℕ,
      (2+2*(J:ℝ))≤K*(Real.log (N:ℝ))^2 →
      ∀ L : ℕ, (1+(N:ℝ)^(-a))*wheelCutDensity N (lowerCommonM₀ N) i≤L →
      let p := degreeAuxMass N i/degreeAuxMass N 0
      (N:ℝ)*p^2 ≤ L →
      ∀ (h H ζ η : ℝ), 0<h → 0≤H → 0≤ζ → 0≤η →
      H^2=1+ζ → (L:ℝ)=h*(1+η) → degreeGateNormHorizon h*(ζ+η+ζ*η)≤1 →
      ∀ (b : ℝ≥0∞) [Fact (b≤1)],
      (∀ G,lateDegreePortableGuard cutoff a wheel N i G → ∃ q,DegreeGatePhysicalRowCal N q G b h H) →
      ∀ base : Offer,
      guardedHostMean (physicalCompleteOffers N) (lateDegreePortableGuard cutoff a wheel N)
        (fun G => degreeGatePhysicalCurvLimitAbs N G base b.toReal)
        i 0 (physicalCompleteGraph N) ≤
        degreeGatePrefixMainCurvCap N J c p h H + degreeGatePrefixTailCurvCap N J L h H := by
  filter_upwards [degree_gate_native_window_abs_mean_portable hc0 hc1 wheel hc hca hcw hcm K] with N hM
  intro i hi J hJ L hL p hp h H ζ η hh hH hζ hη hHZ hLη hSmall b hb hCal base
  obtain ⟨q,hQ⟩ := degree_gate_common_finite_row_depth_portable N i a cutoff wheel b h H hCal
  let A := physicalCompleteOffers N
  let good := lateDegreePortableGuard cutoff a wheel N
  let G₀ := physicalCompleteGraph N
  let B := degreeGatePrefixMainCurvCap N J c p h H
  let C := degreeGatePrefixTailCurvCap N J L h H
  have hbReal : b.toReal∈Set.Icc (0:ℝ) 1 :=
    ⟨ENNReal.toReal_nonneg,by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hb.out⟩
  have hMain (d : ℕ) (hd : q+J+1≤d) :
      guardedHostMean A good (fun G=> 2*degreeGateNativeWindowAbs N d J G 1 b.toReal) i 0 G₀≤B := by
    rw [guardedHostMean_mul]
    have h0 := hM i hi J hJ L hL hp d q hd 1 h H ζ η (by norm_num) hh hH hζ hη hHZ hLη hSmall b hQ base
    exact (mul_le_mul_of_nonneg_left h0 (by norm_num : (0:ℝ)≤2)).trans_eq (by unfold B degreeGatePrefixMainCurvCap; ring)
  have hC : 0≤C := by
    unfold C degreeGatePrefixTailCurvCap degreeGateModelQ
    positivity
  have hMid (d : ℕ) :
      guardedHostMean A good (fun G=>2*degreeGateNativeLongMiddleAbs N d q J G 1 b.toReal) i 0 G₀≤C := by
    refine (degree_gate_guarded_mean_mono_terminal A good
      _ (fun _=>C*1) i 0 G₀ (fun G hG => ?_)).trans ?_
    · have hG' : good i G := by simpa using hG
      have hm := degree_gate_native_long_middle_abs N d q J L G 1 h H ζ η b (by norm_num)
        hh hH hζ hη hHZ hLη hSmall (hQ G hG') (degree_gate_native_host_row_bound_portable N a cutoff wheel i L G hG' hL)
      exact (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ)≤2)).trans_eq (by unfold C degreeGatePrefixTailCurvCap; ring)
    · rw [guardedHostMean_mul]
      exact (mul_le_mul_of_nonneg_left (degree_gate_guarded_mean_one_le A good i 0 G₀) hC).trans_eq (mul_one C)
  let F := fun d G => degreeGatePhysicalNativeCurvAbs N d G 1 b.toReal
  let E := fun d G => degreeGatePhysicalDeepCurvAbs N d q G 1 b.toReal
  have hF := degree_gate_guarded_mean_tendsto_pointwise A good F
    (fun G=>degreeGatePhysicalCurvLimitAbs N G base b.toReal)
    (fun G=>degree_gate_physical_curv_limit_abs_tendsto N G base b.toReal hbReal) i 0 G₀
  have hE := degree_gate_guarded_mean_tendsto_pointwise A good E (fun _=>0)
    (fun G=>degree_gate_physical_deep_abs_tendsto N q G 1 (by norm_num) b base) i 0 G₀
  have z0 : guardedHostMean A good (fun _=>0) i 0 G₀=0 := by
    have H := guardedHostMean_mul A good (fun _=>1) 0 i 0 G₀
    simpa using H
  rw [z0] at hE
  have hConst : Tendsto (fun _ : ℕ => B+C) atTop (𝓝 (B+C)) := tendsto_const_nhds
  have hR := hConst.add hE
  rw [add_zero] at hR
  apply le_of_tendsto_of_tendsto hF hR
  filter_upwards [eventually_ge_atTop (q+J+1)] with d hd
  have hPart := degree_gate_guarded_mean_mono_terminal A good (F d)
    (fun G => (2*degreeGateNativeWindowAbs N d J G 1 b.toReal+
      2*degreeGateNativeLongMiddleAbs N d q J G 1 b.toReal)+E d G)
    i 0 G₀ (fun G _=>degree_gate_physical_curv_abs_partition N d q J G 1 b.toReal hd)
  rw [degree_gate_guarded_mean_add,degree_gate_guarded_mean_add] at hPart
  exact hPart.trans (add_le_add_right (add_le_add (hMain d hd) (hMid d)) _)


theorem degree_gate_actual_prefix_curvature_abs_portable {a c cutoff : ℝ} (hc0 : 0≤cutoff) (hc1 : cutoff≤1/2) (wheel : ℕ)
    (hc : 0<c) (hca : 6*c≤a) (haε : a≤2*cutoff) (hcm : 6*c≤1/2)
    (hj : 3≤2^(wheel+1)) (hSize : 1≤(2*cutoff)*((2^wheel-1:ℕ):ℝ)) :
    ∀ᶠ N : ℕ in atTop, ∀ i≤(JSP960.BookSingleSurvival.IntegerCut.actualCut cutoff N),∀ base : Offer,∀ b∈Set.Icc (0:ℝ) 1,
      guardedHostMean (physicalCompleteOffers N) (lateDegreePortableGuard cutoff a wheel N)
        (fun G => degreeGatePhysicalCurvLimitAbs N G base b)
        i 0 (physicalCompleteGraph N) ≤ degreeGateAbsolutePhysicalCap N i a c := by
  have ha : 0<a := by linarith
  have hReal : Tendsto (fun n:ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLog : ∀ᶠ n : ℕ in atTop, 1≤Real.log (n:ℝ) :=
    (Real.tendsto_log_atTop.comp hReal).eventually_ge_atTop 1
  filter_upwards [degree_gate_prefix_limiting_absolute_portable hc0 hc1 wheel hc hca (hca.trans haε) hcm 6,
    degree_gate_portable_physical_cal_from_good ha hc0 hc1 haε wheel hj hSize, hReal.eventually (degree_gate_actual_temporal_numbers ha),
    hLog,eventually_ge_atTop (12:ℕ)] with N hLim hCal hNum hLog hN
  intro i hi base b hb
  let D := wheelCutDensity N (lowerCommonM₀ N) i
  let p := degreeAuxMass N i/degreeAuxMass N 0
  let J := degreeGateAbsoluteWindowLength N
  let L := degreeGateRowRounded (N:ℝ) a D
  let H := 1+20*(N:ℝ)^(-a/4)
  let ζ := H^2-1
  let η := (L:ℝ)/D-1
  have hN1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hD := wheel_integerCut_corridor hN hc0 hc1 i hi
  have hDL : (N:ℝ)^a≤D := (Real.rpow_le_rpow_of_exponent_le hN1 haε).trans hD.2.2.1
  have hh : 0<D := (Real.rpow_pos_of_pos (by linarith) _).trans_le hDL
  obtain ⟨hL,hLH,_,hH,_,hζ,hη,hHZ,hLη,hSmall⟩ := hNum D hDL hD.2.2.2
  have hJ : 2+2*(J:ℝ)≤6*(Real.log (N:ℝ))^2 := by
    have hCeil : (J:ℝ)<(Real.log (N:ℝ))^2+1 := Nat.ceil_lt_add_one (sq_nonneg _)
    nlinarith only [hCeil,hLog,sq_nonneg (Real.log (N:ℝ)-1)]
  have hp : (N:ℝ)*p^2 ≤ L := (degree_gate_density_physical_prefix N i).symm ▸ hLH
  let w := ENNReal.ofReal b
  letI : Fact (w≤1) := ⟨by unfold w; simpa using ENNReal.ofReal_le_ofReal hb.2⟩
  have hw : w.toReal=b := ENNReal.toReal_ofReal hb.1
  have hRow (G : Graph) (hg : lateDegreePortableGuard cutoff a wheel N i G) : ∃ q,DegreeGatePhysicalRowCal N q G w D H :=
    hCal i hi G hg w
  have hBound := hLim i hi J hJ L hL hp D H ζ η hh hH hζ hη hHZ hLη hSmall w hRow base
  rwa [hw] at hBound


#print axioms degree_gate_actual_prefix_curvature_abs_portable
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
