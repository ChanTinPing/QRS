module

public import CriticalQueryActualLateUniformMarkerBudget
public import CriticalQueryActualLateMaskMixture
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def canonicalFullMarkerRef {W : ℕ} (r K : ℕ) (q : ℝ) (hq : 0≤q) (hq1 : q≤1)
    (a : Path (IntegerAction W) K) : FiniteLaw (Path (Finset (Fin (W+3)×Fin r)) K) :=
  let c := finiteCountCalendar K a
  fixedIndependentMarkProduct (fun j=>iidMarkOnMask
    (lateOrdinalSurplusMask r 0 0 (finalHistory j [] (chronologicalFixedCounts c j)) (c j)) q hq hq1) K

set_option maxHeartbeats 1300000 in
theorem actual_canonical_uniform_full_marker_tv
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G) (W : ℕ)
    (d : V) (hr : Wh.r≤(univ : Finset V).card) (K U J s depth radius : ℕ)
    (hk : K≤Wh.K) (hDepth0 : 2≤depth) (hDepth : s≤depth) (hRadius : 12*(s+1)≤radius)
    (a : Path (IntegerAction W) K)
    (p : ℝ) (hp : 0<p) (hp1 : p<1)
    (hSupport : 0<(pathLaw (cappedIntegerReference p hp hp1 Wh.cap (literalReferenceRemaining Wh.r)) [] K).mass a)
    (hGood : boundedCountCalendar K U J a)
    (hHalfRoot : 2*(Wh.K*Wh.Δ+Wh.K)≤Fintype.card V)
    (hHalfChild : ∀ w,2*(Wh.K*Wh.B+Wh.K+Wh.cap)≤(neighbors G w).card)
    (hD : 8≤FixedRawHostWindow.mean G) (hFresh : ((Wh.K*Wh.B+Wh.K:ℕ):ℝ)≤FixedRawHostWindow.mean G/4)
    (q : ℝ) (hq : 0≤q) (hq1 : q≤1)
    (hCal : q=FixedRawHostWindow.mean G/((Fintype.card V:ℝ)-1))
    (hQFit : ((Wh.cap*U:ℕ):ℝ)*q≤1)
    (ε β : ℝ) (hε : 0≤ε) (hβ : 0≤β) (hβ1 : β≤1)
    (hB : ((Wh.cap*U:ℕ):ℝ)*Wh.B/(FixedRawHostWindow.mean G)≤β)
    (hω : FixedRawHostWindow.ω G Wh≤1)
    (hMix : (FixedRawHostWindow.ω G Wh)^s*(2*(Fintype.card V:ℝ))≤ε)
    (hMix1 : (FixedRawHostWindow.ω G Wh)^s*(2*(Fintype.card V:ℝ))≤1) :
    let T := initCanonical (univ : Finset V) Wh.r hr
    let L := orderedFixedReferenceCounts G T W K [] a
    let marks := actualLateMaskMarkSet G W Wh.r 0 0 d
    halfMassL1 (mapLaw L (fun w=>mapPath Prod.snd K (fixedCountStampedTruth marks K [] a w)))
      (canonicalFullMarkerRef Wh.r K q hq hq1 a)≤canonicalFullMarkerBudget G Wh K U J s depth radius q ε β := by
  classical
  let c := finiteCountCalendar K a
  let D := FixedRawHostWindow.mean G
  let H := fun j=>finalHistory j [] (chronologicalFixedCounts c j)
  let S := fun j=>if j<K then lateOrdinalSurplusMask Wh.r depth radius (H j) (c j) else ∅
  let F := fun j=>lateOrdinalSurplusMask Wh.r 0 0 (H j) (c j)
  let M := Wh.cap*U
  let R0 := K*Wh.cap*(Wh.cap+2)^radius+Wh.cap*U*ordinalCountRestarts (H K)*(Wh.cap+2)^depth
  let R := K*Wh.cap*(Wh.cap+2)^radius+Wh.cap*U*J*(Wh.cap+2)^depth
  let Λ := frozenLiteralTripleBudget G Wh s
  let δ := oneOrdinalScoreFactor s*((∑ v,|degreeReal G v-D|)/(Fintype.card V:ℝ))
  let A1 := literalMaskNumericalBill K M D Wh.B ((Wh.K*Wh.B+Wh.K:ℕ):ℝ) Λ δ
  let A2 := (M:ℝ)*FixedRawHostWindow.rateBill G Wh (2*s+1) ε+4*((U*(s+1):ℕ):ℝ)*β^2
  let A3 := (3/2)*((M:ℝ)*q)^2
  have hc : chronologicalFixedCounts c K=a:=count_calendar_recovers K a
  have hS : 0<(pathLaw (cappedIntegerReference p hp hp1 Wh.cap (literalReferenceRemaining Wh.r)) [] K).mass
      (chronologicalFixedCounts c K) := hc ▸ hSupport
  have hRoot : ordinalCountRestarts (H K)≤J := by
    change ordinalCountRestarts (finalHistory K [] (chronologicalFixedCounts c K))≤J
    rw [hc]
    exact hGood.2
  have hR : (R0:ℝ)≤R := Nat.cast_le.mpr
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hRoot)) _)
  have h1 := actual_canonical_full_surplus_tape_tv G Wh W d hr K U s depth radius hk hDepth0 hDepth hRadius c
    p hp hp1 hS hGood.1 hHalfRoot hHalfChild hD hFresh q hq hq1 hCal hQFit ε β hε hβ hβ1 hB hω hMix hMix1
  let T := initCanonical (univ : Finset V) Wh.r hr
  let g := actualLateMaskMarkSet G W Wh.r 0 0 d
  let x := fun z : Path (IntegerAction W) K=>mapLaw (orderedFixedReferenceCounts G T W K [] z)
    (fun w=>mapPath Prod.snd K (fixedCountStampedTruth g K [] z w))
  change halfMassL1 (x (chronologicalFixedCounts c K))
    (fixedIndependentMarkProduct (fun j=>iidMarkOnMask (F j) q hq hq1) K)≤
    (4*(Wh.B:ℝ)/D+q)*(R0:ℝ)+((∑ j∈range K,literalMaskNumericalBill j (S j).card D Wh.B ((Wh.K*Wh.B+Wh.K:ℕ):ℝ) Λ δ)+
      (∑ j∈range K,(((S j).card:ℝ)*FixedRawHostWindow.rateBill G Wh (2*s+1) ε+4*((U*(s+1):ℕ):ℝ)*β^2))+
      (∑ j∈range K,(3/2)*(((S j).card:ℝ)*q)^2)) at h1
  rw [hc] at h1
  change halfMassL1 (x a) (fixedIndependentMarkProduct (fun j=>iidMarkOnMask (F j) q hq hq1) K)≤_
  have hBudget : (4*(Wh.B:ℝ)/D+q)*(R:ℝ)+(K:ℝ)*(A1+A2+A3)=
      canonicalFullMarkerBudget G Wh K U J s depth radius q ε β := by
    simp only [canonicalFullMarkerBudget,A1,A2,A3]
    ring
  rw [←hBudget]
  apply h1.trans
  have hnon : 0≤D:=Wh.mean_pos.le
  have hΛ : 0≤Λ := by unfold Λ frozenLiteralTripleBudget; positivity
  have hδ : 0≤δ := by unfold δ oneOrdinalScoreFactor; positivity
  have hP (j : ℕ) (hj : j<K) : (S j).card≤M := by
    unfold S
    simp only [ite_eq_left hj]
    exact bounded_calendar_mask_cap Wh.r K Wh.cap U J depth radius a hGood p hp hp1 hSupport j hj
  have hA1 : (∑ j∈range K,literalMaskNumericalBill j (S j).card D Wh.B ((Wh.K*Wh.B+Wh.K:ℕ):ℝ) Λ δ)≤(K:ℝ)*A1 := by
    calc
      _≤∑ _j∈range K,A1 := sum_le_sum (fun j hj=>
        literal_mask_numerical_bill_monotone j K (S j).card M (mem_range.mp hj).le (hP j (mem_range.mp hj))
          D Wh.B ((Wh.K*Wh.B+Wh.K:ℕ):ℝ) Λ δ hnon (by positivity) (by positivity) hΛ hδ)
      _=_ := by simp
  have hA2 : (∑ j∈range K,(((S j).card:ℝ)*FixedRawHostWindow.rateBill G Wh (2*s+1) ε+4*((U*(s+1):ℕ):ℝ)*β^2))≤(K:ℝ)*A2 := by
    calc
      _≤∑ _j∈range K,A2 := sum_le_sum (fun j hj=>add_le_add_left (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (hP j (mem_range.mp hj))) (fixed_raw_host_rate_bill_nonneg G Wh (2*s+1) ε hε)) _)
      _=_ := by simp
  have hA3 : (∑ j∈range K,(3/2)*(((S j).card:ℝ)*q)^2)≤(K:ℝ)*A3 := by
    calc
      _≤∑ _j∈range K,A3 := sum_le_sum (fun j hj=>mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hP j (mem_range.mp hj))) hq) _)
        (by norm_num))
      _=_ := by simp
  have hErr := mul_le_mul_of_nonneg_left hR (show 0≤4*(Wh.B:ℝ)/D+q by positivity)
  rw [mul_add (K:ℝ) (A1+A2) A3,mul_add (K:ℝ) A1 A2]
  exact add_le_add hErr (add_le_add (add_le_add hA1 hA2) hA3)

#print axioms actual_canonical_uniform_full_marker_tv
end
end JSP960.CriticalQuery.FixedSample

