module

public import CriticalQueryActualLateCanonicalCutBias
public import CriticalQueryActualLateAggregateOneRow
public import CriticalQueryActualLateChronologicalDebtSum
public import CriticalQueryActualLateExactMaskTapeTV
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 900000 in
theorem actual_canonical_retained_surplus_tape_tv
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G) (W : ℕ)
    (d : V) (hr : Wh.r≤(univ : Finset V).card) (k B s depth radius : ℕ)
    (hk : k≤Wh.K) (hDepth0 : 2≤depth) (hDepth : s≤depth) (hRadius : 12*(s+1)≤radius)
    (c : ℕ→IntegerAction W)
    (p : ℝ) (hp : 0<p) (hp1 : p<1)
    (hSupport : 0<(pathLaw (cappedIntegerReference p hp hp1 Wh.cap (literalReferenceRemaining Wh.r)) [] k).mass
      (chronologicalFixedCounts c k))
    (hWidth : ∀ j≤k,literalLayerWidthGood B (finalHistory j [] (chronologicalFixedCounts c j)))
    (hHalfRoot : 2*(Wh.K*Wh.Δ+Wh.K)≤Fintype.card V)
    (hHalfChild : ∀ w,2*(Wh.K*Wh.B+Wh.K+Wh.cap)≤(neighbors G w).card)
    (hD : 8≤FixedRawHostWindow.mean G) (hFresh : ((Wh.K*Wh.B+Wh.K:ℕ):ℝ)≤FixedRawHostWindow.mean G/4)
    (q : ℝ) (hq : 0≤q) (hq1 : q≤1)
    (hCal : q=FixedRawHostWindow.mean G/((Fintype.card V:ℝ)-1))
    (hQFit : ((Wh.cap*B:ℕ):ℝ)*q≤1)
    (ε β : ℝ) (hε : 0≤ε) (hβ : 0≤β) (hβ1 : β≤1)
    (hB : ((Wh.cap*B:ℕ):ℝ)*Wh.B/(FixedRawHostWindow.mean G)≤β)
    (hω : FixedRawHostWindow.ω G Wh≤1)
    (hMix : (FixedRawHostWindow.ω G Wh)^s*(2*(Fintype.card V:ℝ))≤ε)
    (hMix1 : (FixedRawHostWindow.ω G Wh)^s*(2*(Fintype.card V:ℝ))≤1) :
    let D := FixedRawHostWindow.mean G
    let T := initCanonical (univ : Finset V) Wh.r hr
    let Q := orderedFixedReferenceCounts G T W k [] (chronologicalFixedCounts c k)
    let markers := actualLateMaskMarkSet G W Wh.r depth radius d
    let S := fun j=>if j<k then lateOrdinalSurplusMask Wh.r depth radius
      (finalHistory j [] (chronologicalFixedCounts c j)) (c j) else ∅
    let ref := fun j=>mapLaw (iidExactMarkSet (A:=↥(S j)) q hq hq1)
      (fun z=>z.map (Function.Embedding.subtype (fun a=>a∈S j)))
    let Λ := frozenLiteralTripleBudget G Wh s
    let δ := oneOrdinalScoreFactor s*((∑ v,|degreeReal G v-D|)/(Fintype.card V:ℝ))
    halfMassL1 (mapLaw Q (fun a=>mapPath Prod.snd k
      (fixedCountStampedTruth markers k [] (chronologicalFixedCounts c k) a)))
      (fixedIndependentMarkProduct ref k)≤
      (∑ j∈range k,literalMaskNumericalBill j (S j).card D Wh.B ((Wh.K*Wh.B+Wh.K:ℕ):ℝ) Λ δ)+
      (∑ j∈range k,(((S j).card:ℝ)*FixedRawHostWindow.rateBill G Wh (2*s+1) ε+
        4*((B*(s+1):ℕ):ℝ)*β^2)) +
      (∑ j∈range k,(3/2)*(((S j).card:ℝ)*q)^2) := by
  classical
  let : DecidableEq (OrderedArrival W V) := Classical.decEq _
  let D := FixedRawHostWindow.mean G
  let T := initCanonical (univ : Finset V) Wh.r hr
  let M := fun h=>orderedCursorUpdate G W (canonicalArrival (orderedFineCursor G T W h))
  let g := actualLateMaskMarkSet G W Wh.r depth radius d
  let raw := actualLateMaskRawLaw G W Wh.r depth radius d D β Wh.mean_pos.le hβ1
  let H := fun j=>finalHistory j [] (chronologicalFixedCounts c j)
  let S := fun j=>if j<k then lateOrdinalSurplusMask Wh.r depth radius (H j) (c j) else ∅
  let η := fun j=>((S j).card:ℝ)*FixedRawHostWindow.rateBill G Wh (2*s+1) ε
  let Λ := frozenLiteralTripleBudget G Wh s
  let δ := oneOrdinalScoreFactor s*((∑ v,|degreeReal G v-D|)/(Fintype.card V:ℝ))
  let e := fun j=>literalMaskNumericalBill j (S j).card D Wh.B ((Wh.K*Wh.B+Wh.K:ℕ):ℝ) Λ δ
  let C := cappedIntegerReference (W:=W) p hp hp1 Wh.cap (literalReferenceRemaining Wh.r)
  have hPos (j : ℕ) (hj : j≤k) : 0<(pathLaw C [] j).mass (chronologicalFixedCounts c j) :=
    chronological_count_prefix_positive C c k j hj hSupport
  have hGood (j : ℕ) (hj : j≤k) : ordinalCountListGood Wh.cap (H j) :=
    ordinal_count_list_good_of_script Wh.cap j [] (chronologicalFixedCounts c j) True.intro
      (literal_reference_good_full_script Wh.r Wh.cap p hp hp1 j [] (chronologicalFixedCounts c j) (hPos j hj))
  have hAct (j : ℕ) (hj : j<k) : ordinalCountActionGood (ordinalFromCounts (H j)) Wh.cap (c j) := by
    have hG := hGood (j+1) hj
    have hSnoc (j : ℕ) (past : List (IntegerAction W)) (w : Path (IntegerAction W) j) (next : IntegerAction W) :
        finalHistory (j+1) past (snocMarkPath j w next)=next::finalHistory j past w := by
      induction j generalizing past with
      | zero => rfl
      | succ j ih => exact ih (w.1::past) w.2
    change ordinalCountListGood Wh.cap (finalHistory (j+1) []
      (snocMarkPath j (chronologicalFixedCounts c j) (c j))) at hG
    rw [hSnoc] at hG
    exact hG.2
  have hSize (j : ℕ) : (S j).card≤Wh.cap*B := by
    unfold S
    split
    · rename_i hj
      exact literal_surplus_mask_card_bound Wh.r depth radius Wh.cap B (H j) (c j)
        (ordinal_count_good_yields_queue_suffix Wh.cap _ (hGood j hj.le))
        (literal_layer_width_flat_bound Wh.cap B _ (hGood j hj.le) (hWidth j hj.le)) (hAct j hj)
    · simp
  have hs (j : ℕ) : (∑ _i : ↥(S j),q)≤1 := by
    simp only [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hSize j)) hq).trans hQFit
  have hLog (j : ℕ) (hj : j<k) : ((lateOrdinalSurplusMask Wh.r depth radius (H j) (c j)).card:ℝ)*Wh.B/D≤β := by
    have hS : S j=lateOrdinalSurplusMask Wh.r depth radius (H j) (c j) := ite_eq_left hj
    rw [←hS]
    apply le_trans _ hB
    apply div_le_div_of_nonneg_right _ Wh.mean_pos.le
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hSize j)) (by positivity)
  have hR : 2*s+1≤radius := by omega
  obtain ⟨cuts,hCut⟩:=actual_canonical_late_cut_bias_family G Wh W d hr p hp hp1 k B s depth radius
    hk hDepth hR c hSupport hWidth ε β hε hβ hβ1 hB hω hMix
  let B1 := fun (h : List (IntegerAction W×OrderedArrival W V)) a=>
    halfMassL1 (mapLaw (M h a) (g h a)) (mapLaw (raw h a) singletonMark)
  let B2 := fun (h : List (IntegerAction W×OrderedArrival W V)) a=>
    markMultiWeight (mapLaw (M h a) (g h a))
  let B3 := fun (h : List (IntegerAction W×OrderedArrival W V)) a=>B1 h a+B2 h a
  let x0 := fun j=>constantTrace (none : OrderedArrival W V) (cuts j).recent
  have hT := fixed_count_exact_masked_adjacency_tape_tv M g raw [] c k cuts S x0 β q η
    hβ hβ1 hq hq1 hs (actual_late_mask_raw_law_cap G W Wh.r depth radius d D β Wh.mean_pos.le hβ1 hβ)
    (fun j hj z hz=>by
      have h := (hCut j hj).2 z hz
      have hS : S j=lateOrdinalSurplusMask Wh.r depth radius (H j) (c j) := ite_eq_left hj
      change hazardL1 _ (maskedOrdinalRates (S j) (fun _=>q))≤
        ((S j).card:ℝ)*FixedRawHostWindow.rateBill G Wh (2*s+1) ε
      rw [hS,hCal]
      exact h)
    B1 B2 (fun _ _=>le_rfl) (fun _ _=>le_rfl)
  have hb (j : ℕ) (hj : j<k) :
      pathMean (fixedCountExplicitUpdates M j [] (chronologicalFixedCounts c j))
        (fun w=>B3 (finalHistory j [] (zipCountLabels j (chronologicalFixedCounts c j) w)) (c j))≤e j := by
    cases hm : c j with
    | none =>
      have hg : (fun w : Path (OrderedArrival W V) j =>
        B3 (finalHistory j [] (zipCountLabels j (chronologicalFixedCounts c j) w)) none)=fun _=>0 := by
        funext w
        let old := finalHistory j [] (zipCountLabels j (chronologicalFixedCounts c j) w)
        have H0 := literal_empty_mask_cost_zero G W Wh.r depth radius d D β Wh.mean_pos.le hβ hβ1 old
          none (M old none) rfl
        unfold B3 B1 B2
        change _=_ 
        dsimp only at H0
        rw [H0.1,H0.2]
        norm_num
      rw [hg,finite_path_mean_const]
      simp [e,S,hj,hm,lateOrdinalSurplusMask,literalMaskNumericalBill]
    | some m =>
      have H0 := actual_literal_mask_full_row_expectation G Wh W d hr j depth radius hDepth0
        (chronologicalFixedCounts c j) p hp hp1 (hPos j hj.le) (hj.trans_le hk) hHalfRoot hHalfChild s hMix1 hRadius
        D β hD rfl hβ hβ1 hFresh m (hm ▸ hAct j hj) (hm ▸ hLog j hj)
      unfold e S
      simp only [ite_eq_left hj,hm]
      exact H0
  have hDebt := fixed_count_calendar_debt_by_prefixes M B3 [] c k e hb
  rw [←fixed_count_mark_debt_add M B1 B2] at hDebt
  have hc : (∑ j∈range k,(η j+4*((cuts j).recent:ℝ)*β^2))≤
      ∑ j∈range k,(η j+4*((B*(s+1):ℕ):ℝ)*β^2) := by
    apply sum_le_sum
    intro j hj
    have hh := (hCut j (mem_range.mp hj)).1
    have hh' : ((cuts j).recent:ℝ)≤((B*(s+1):ℕ):ℝ) := Nat.cast_le.mpr hh
    nlinarith only [mul_le_mul_of_nonneg_right hh' (sq_nonneg β)]
  exact hT.trans (add_le_add_left (add_le_add hDebt hc) _)

#print axioms actual_canonical_retained_surplus_tape_tv
end
end JSP960.CriticalQuery.FixedSample

