module

public import TrueFourCycleIndependentOffNativeMinimalDisjointTwoExtraActualRoster
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.IntegerCut JSP960.TrueFourCycle
open scoped Classical BigOperators Topology
noncomputable section

theorem off_native_minimal_two_extra_packet_mean {a c : ℝ} (equal : Bool)
    (hc : 0<c) (hca : 6*c≤a) (hcw : 6*c≤2*sharedCutEta) (hcm : 6*c≤1/2) (K : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ h≤lowerCommonSteps N, ∀ d l r k : ℕ,
      ∀ D : DegreeGateForkPlanCode k (l-k) (r-k),
      ∀ j : DegreeGateRepeatPattern l r k, j∈degreeGateRepeatPatterns l r k →
      let u := l+(r-k)
      u≤d → (3+2*(u:ℝ))≤K*(Real.log (N:ℝ))^2 →
      ∀ L : ℕ, (1+(N:ℝ)^(-a))*wheelCutDensity N (lowerCommonM₀ N) h≤L →
      let p := degreeAuxMass N h/degreeAuxMass N 0
      (N:ℝ)*p^2≤L →
      guardedHostMean (physicalCompleteOffers N) (t4ActualGood N a)
        (fun G => ((offNativeMinimalTwoExtraPacket equal N d (physicalCompleteOffers N) G l r k D j).card:ℝ))
        h 0 (physicalCompleteGraph N) ≤
        ((u:ℝ)+2)^6 * (2*(d:ℝ)+2)^2 *
          ((1+2*(N:ℝ)^(-c))*(N:ℝ)^2*p^3*(L:ℝ)^(u-1)) := by
  filter_upwards [off_native_actual_multi_repeat_two_chord_mean hc hca hcw hcm K, eventually_ge_atTop (12:ℕ)] with N hM hN
  intro h hh d l r k D j hj u hud hSize L hL p hpL
  let R := degreeGateEarlierForkSlots l j.1.val j.2.1.val k
  let s := R.card
  let A := physicalCompleteOffers N
  let g := physicalCompleteGraph N
  let good := t4ActualGood N a
  let Z := degreeGateRepeatSchedule u j.2.2.val R
  let P := degreeGateReindexPlan (degreeGateForkPlan k (l-k) (r-k) D) Z
  let X := degreeGateHostChordSlots s P
  let Tags := (offNativeRepeatTagRoster (u-s) (offNativeMinimalRepeatQuota equal)).filter fun Q =>
    Q.count .repeated=offNativeMinimalRepeatQuota equal ∧ Q.count .fresh+offNativeMinimalRepeatQuota equal=u-s
  let mark (G : Graph) (I : DegreeGatePlanLabels N s) (O : List ℕ) :=
    offNativeDisjointDecodedMarks equal A G l r k (degreeGateForkBit D) D.2 Z I O
  let F Q x y G := offNativeActualMultiRepeatTwoChordInventory N s d A Q P x y
    (degreeGateCountReplayParent P) degreeGateCountPrefix (mark G) G
  let decode := fun (_ : Edge) (z : DegreeGatePlanLabels N s × List ℕ × Offer) =>
    degreeGateCountDecode A l r k (degreeGateForkBit D) D.2 Z z.1 z.2.1 z.2.2
  have hp₀ : 0≤p := by
    have hEnd := (integer_cut_log_and_edges (show 0≤sharedCutEta by norm_num [sharedCutEta])
      (show sharedCutEta≤1/2 by norm_num [sharedCutEta]) hN).1
    change (N:ℝ)^(1/2:ℝ)≤(N.choose 2:ℝ)-3*(lowerCommonSteps N:ℝ) at hEnd
    have hiR : (h:ℝ)≤(lowerCommonSteps N:ℝ) := by exact_mod_cast hh
    change 0≤degreeAuxMass N h/degreeAuxMass N 0
    simp only [degreeAuxMass,Nat.cast_zero,mul_zero,sub_zero]
    exact div_nonneg (by linarith only [hEnd,hiR,Real.rpow_nonneg (Nat.cast_nonneg N) (1/2:ℝ)])
      (Nat.cast_nonneg _)
  let B := (1+2*(N:ℝ)^(-c))*(N:ℝ)^2*p^3
  let b := (2*(d:ℝ)+2)^2 * (B*(L:ℝ)^(u-1))
  have hb : 0≤b := by unfold b B; positivity
  have hs : s<u := degree_gate_repeat_prefix_card_lt l r k j hj
  have hX : (X.card:ℝ)≤((u:ℝ)+2)^2 := by
    exact_mod_cast (degree_gate_host_chord_slots_card s P).trans
      (Nat.pow_le_pow_left (Nat.add_le_add_right hs.le 2) 2)
  have hTagNat : Tags.card≤(u+2)^2 := by
    refine (card_filter_le _ _).trans ((off_native_repeat_tag_roster_card (u-s) _).trans ?_)
    cases equal
    · change (u-s).choose 1≤_
      rw [Nat.choose_one_right]
      have hu : u-s≤u+2 := by omega
      exact hu.trans (by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (by omega))
    · change (u-s).choose 2≤_
      exact (Nat.choose_le_pow (u-s) 2).trans (Nat.pow_le_pow_left (by omega) _)
  have hTags : (Tags.card:ℝ)≤((u:ℝ)+2)^2 := by exact_mod_cast hTagNat
  have hEach (Q) (hQ : Q∈Tags) (x) (hx : x∈X) (y) (hy : y∈X.erase x) :
      guardedHostMean A good (fun G=>((F Q x y G).card:ℝ)) h 0 g≤b := by
    obtain ⟨hRep,hFresh⟩ := (mem_filter.mp hQ).2
    obtain ⟨hx₁,hx₂,hx₃⟩ := (degree_gate_host_chord_slots_mem s P x).mp hx
    obtain ⟨hy₁,hy₂,hy₃⟩ := (degree_gate_host_chord_slots_mem s P y).mp (mem_erase.mp hy).2
    have hsReal : (s:ℝ)≤u := by exact_mod_cast hs.le
    have hSizeS : 3+2*(s:ℝ)≤K*(Real.log (N:ℝ))^2 := by linarith
    let W := offNativeDisjointRepeatMarkWidth equal L
    have hMark (G) (hG : good h G) (I O) : (mark G I O).card≤W :=
      off_native_disjoint_decoded_marks_cap equal A G l r k (degreeGateForkBit D) D.2 Z I O L
        (degree_gate_native_host_row_bound N a h L G hG hL)
    have hh' := hM h hh s d P x y hx₁ hy₁ hx₂ hy₂ (mem_erase.mp hy).1.symm hx₃ hy₃ hSizeS L W hL Q
      (degreeGateCountReplayParent P) degreeGateCountPrefix mark hMark
    refine hh'.trans ?_
    have hD : ((s+2+d:ℕ):ℝ)≤2*(d:ℝ)+2 := by
      push_cast
      have hsd : (s:ℝ)≤d := by exact_mod_cast hs.le.trans hud
      linarith
    have hDS : ((s+2+d:ℕ):ℝ)^(Q.count .repeated)≤(2*(d:ℝ)+2)^2 := by
      rw [hRep]
      cases equal
      · change ((s+2+d:ℕ):ℝ)^1≤_
        rw [pow_one]
        refine hD.trans ?_
        rw [pow_two]
        exact le_mul_of_one_le_right (by positivity) (by linarith only [Nat.cast_nonneg (α:=ℝ) d])
      · exact pow_le_pow_left₀ (Nat.cast_nonneg _) hD 2
    have hQuota : Q.count .fresh+offNativeDisjointRepeatQuota equal=(u+1)-s := by
      have hShift : offNativeDisjointRepeatQuota equal=offNativeMinimalRepeatQuota equal+1 := by
        cases equal <;> rfl
      rw [hShift]
      omega
    have hP : (L:ℝ)^(Q.count .fresh)*((N:ℝ)*p^2)^s*(W:ℝ)≤(L:ℝ)^(u-1) := by
      rw [show u-1=(u+1)-2 by omega]
      exact off_native_disjoint_repeat_slot_price equal (u+1) s (Q.count .fresh) L
          ((N:ℝ)*p^2) (by positivity) hpL hQuota (by omega)
    calc
      _ = ((s+2+d:ℕ):ℝ)^(Q.count .repeated) *
          (B * ((L:ℝ)^(Q.count .fresh) * ((N:ℝ)*p^2)^s * (W:ℝ))) := by unfold B; ring
      _ ≤ b := by
        unfold b
        exact mul_le_mul hDS (mul_le_mul_of_nonneg_left hP (by unfold B; positivity))
          (by unfold B; positivity) (by positivity)
  have hInner (Q) (hQ : Q∈Tags) (x) (hx : x∈X) :
      guardedHostMean A good (fun G=>(((X.erase x).biUnion fun y=>(F Q x y G).image (decode x)).card:ℝ))
        h 0 g≤(X.card:ℝ)*b := by
    refine (degree_gate_guarded_mean_image_union A good g h 0 (X.erase x) (F Q x) (fun _=>decode x)).trans ?_
    calc
      _ ≤ ∑ _y∈X.erase x,b := sum_le_sum fun y hy=>hEach Q hQ x hx y hy
      _ = ((X.erase x).card:ℝ)*b := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (card_le_card (erase_subset x X))) hb
  have HH := degree_gate_guarded_mean_finset_biUnion A good g h 0 Tags
    (fun Q G=>X.biUnion fun x => (X.erase x).biUnion fun y => (F Q x y G).image (decode x))
  refine HH.trans ?_
  calc
    _ ≤ ∑ _Q∈Tags,(X.card:ℝ)*((X.card:ℝ)*b) := by
      apply sum_le_sum
      intro Q hQ
      refine (degree_gate_guarded_mean_finset_biUnion A good g h 0 X
        (fun x G => (X.erase x).biUnion fun y => (F Q x y G).image (decode x))).trans ?_
      simpa only [sum_const,nsmul_eq_mul] using (sum_le_sum (fun x hx=>hInner Q hQ x hx))
    _ = (Tags.card:ℝ)*((X.card:ℝ)*((X.card:ℝ)*b)) := by simp
    _ ≤ ((u:ℝ)+2)^2 * (((u:ℝ)+2)^2*(((u:ℝ)+2)^2*b)) := by
      have hb' := mul_nonneg (Nat.cast_nonneg (α:=ℝ) X.card) hb
      exact mul_le_mul hTags (mul_le_mul hX (mul_le_mul_of_nonneg_right hX hb) hb' (by positivity))
        (mul_nonneg (Nat.cast_nonneg _) hb') (by positivity)
    _ = _ := by unfold b B; ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
