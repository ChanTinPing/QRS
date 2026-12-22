module

public import CriticalQueryActualLateCanonicalRetainedTV
public import CriticalQueryActualLateReferenceNested
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 1300000 in
theorem actual_canonical_full_surplus_tape_tv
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
    (hD_ineq : 8≤FixedRawHostWindow.mean G) (hFresh : ((Wh.K*Wh.B+Wh.K:ℕ):ℝ)≤FixedRawHostWindow.mean G/4)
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
    let markers := actualLateMaskMarkSet G W Wh.r 0 0 d
    let S := fun j=>if j<k then lateOrdinalSurplusMask Wh.r depth radius
      (finalHistory j [] (chronologicalFixedCounts c j)) (c j) else ∅
    let F := fun j=>lateOrdinalSurplusMask Wh.r 0 0
      (finalHistory j [] (chronologicalFixedCounts c j)) (c j)
    let R := k*Wh.cap*(Wh.cap+2)^radius+Wh.cap*B*
      ordinalCountRestarts (finalHistory k [] (chronologicalFixedCounts c k))*(Wh.cap+2)^depth
    let Λ := frozenLiteralTripleBudget G Wh s
    let δ := oneOrdinalScoreFactor s*((∑ v,|degreeReal G v-D|)/(Fintype.card V:ℝ))
    halfMassL1 (mapLaw Q (fun a=>mapPath Prod.snd k
      (fixedCountStampedTruth markers k [] (chronologicalFixedCounts c k) a)))
      (fixedIndependentMarkProduct (fun j=>iidMarkOnMask (F j) q hq hq1) k)≤
      (4*(Wh.B:ℝ)/D+q)*(R:ℝ)+(
      (∑ j∈range k,literalMaskNumericalBill j (S j).card D Wh.B ((Wh.K*Wh.B+Wh.K:ℕ):ℝ) Λ δ)+
      (∑ j∈range k,(((S j).card:ℝ)*FixedRawHostWindow.rateBill G Wh (2*s+1) ε+
        4*((B*(s+1):ℕ):ℝ)*β^2)) +
      (∑ j∈range k,(3/2)*(((S j).card:ℝ)*q)^2)) := by
  classical
  let D := FixedRawHostWindow.mean G
  let H := fun j=>finalHistory j [] (chronologicalFixedCounts c j)
  let S := fun j=>if j<k then lateOrdinalSurplusMask Wh.r depth radius (H j) (c j) else ∅
  let F := fun j=>lateOrdinalSurplusMask Wh.r 0 0 (H j) (c j)
  let R := k*Wh.cap*(Wh.cap+2)^radius+Wh.cap*B*ordinalCountRestarts (H k)*(Wh.cap+2)^depth
  have hD := actual_frozen_full_to_retained_surplus_tv G Wh W d hr k B depth radius hk c p hp hp1
    hSupport hWidth hFresh
  have hKeep := actual_canonical_retained_surplus_tape_tv G Wh W d hr k B s depth radius hk hDepth0 hDepth hRadius
    c p hp hp1 hSupport hWidth hHalfRoot hHalfChild hD_ineq hFresh q hq hq1 hCal hQFit ε β hε hβ hβ1 hB hω hMix hMix1
  have hRef := iid_mark_product_discard_tv S F k (fun j hj=>by
    simpa only [S,ite_eq_left hj,F] using late_ordinal_surplus_mask_nested Wh.r depth radius (H j) (c j)) q hq hq1
  let P := fixedIndependentMarkProduct (fun j=>iidMarkOnMask (F j) q hq hq1) k
  let Q := fixedIndependentMarkProduct (fun j=>iidMarkOnMask (S j) q hq hq1) k
  have hSym : halfMassL1 Q P=halfMassL1 P Q := by
    unfold halfMassL1
    simp_rw [abs_sub_comm (Q.mass _) (P.mass _)]
  have hRef' : halfMassL1 Q P≤∑ j∈range k,(((F j)\(S j)).card:ℝ)*q :=
    hSym.trans_le hRef
  have hSum : (∑ j∈range k,(((F j)\(S j)).card:ℝ)*q)≤(R:ℝ)*q := by
    have hm : (∑ j∈range k,(((F j)\(S j)).card:ℝ))≤(R:ℝ) := by
      rw [←Nat.cast_sum]
      apply Nat.cast_le.mpr
      have ht := frozen_calendar_discard_positions_total Wh.r k Wh.cap B depth radius c p hp hp1 hSupport hWidth
      change (∑ j∈range k,(lateDiscardedOrdinalPositions Wh.r depth radius (H j) (c j)).card)≤R at ht
      convert ht using 1
      apply sum_congr rfl
      intro j hj
      simp only [F,S,ite_eq_left (mem_range.mp hj),lateDiscardedOrdinalPositions]
    rw [←sum_mul]
    exact mul_le_mul_of_nonneg_right hm hq
  let T := initCanonical (univ : Finset V) Wh.r hr
  let count := chronologicalFixedCounts c k
  let L := orderedFixedReferenceCounts G T W k [] count
  let X := mapLaw L (fun a=>mapPath Prod.snd k
    (fixedCountStampedTruth (actualLateMaskMarkSet G W Wh.r 0 0 d) k [] count a))
  let Y := mapLaw L (fun a=>mapPath Prod.snd k
    (fixedCountStampedTruth (actualLateMaskMarkSet G W Wh.r depth radius d) k [] count a))
  let Λ := frozenLiteralTripleBudget G Wh s
  let δ := oneOrdinalScoreFactor s*((∑ v,|degreeReal G v-D|)/(Fintype.card V:ℝ))
  let E := (∑ j∈range k,literalMaskNumericalBill j (S j).card D Wh.B ((Wh.K*Wh.B+Wh.K:ℕ):ℝ) Λ δ)+
    (∑ j∈range k,(((S j).card:ℝ)*FixedRawHostWindow.rateBill G Wh (2*s+1) ε+
      4*((B*(s+1):ℕ):ℝ)*β^2)) + (∑ j∈range k,(3/2)*(((S j).card:ℝ)*q)^2)
  change halfMassL1 X P≤(4*(Wh.B:ℝ)/D+q)*(R:ℝ)+E
  have hXY : halfMassL1 X Y≤(4*(Wh.B:ℝ)/D)*(R:ℝ) := by
    convert hD using 1
    simp only [R,Nat.cast_add]
    rfl
  have hYQ : halfMassL1 Y Q≤E := hKeep
  have hQP : halfMassL1 Q P≤(R:ℝ)*q := hRef'.trans hSum
  calc
    _≤halfMassL1 X Y+(halfMassL1 Y Q+halfMassL1 Q P) :=
      (halfMassL1_triangle X Y P).trans
        (add_le_add_right (halfMassL1_triangle Y Q P) (halfMassL1 X Y))
    _≤(4*(Wh.B:ℝ)/D)*(R:ℝ)+(E+(R:ℝ)*q) := add_le_add hXY (add_le_add hYQ hQP)
    _=_ := by ring

#print axioms actual_canonical_full_surplus_tape_tv
end
end JSP960.CriticalQuery.FixedSample
