module

public import CriticalQueryActualLateNativeTunedRestrictionCompare
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference
open scoped Classical
noncomputable section

theorem native_reference_roster_veto_half {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (q : ℝ) (hq : 0<q) (h1 : q<1) (hμ : (S.card:ℝ)*q≤5/4) :
    1/2≤eventProb (bitField (E:=Finset V) q hq.le h1.le) (erTriangleFree S) := by
  let P := bitField (E:=Finset V) q hq.le h1.le
  let T := fun i : Finset V=>allPresent (triangleMask i)
  let F := erTriangleFree S
  have he : (fun x=>¬F x)=(fun x=>∃ i∈triangleRoster S,T i x) := by
    funext x
    simp [F,erTriangleFree,avoids,T]
  have hA (i : Finset V) (hi : i∈triangleRoster S) : eventProb P (T i)=q^3 := by
    rw [eventProb_all_present,triangleMask_card hi]
  have hB := eventProb_union_le P (triangleRoster S) T
  rw [←he,sum_congr rfl hA,sum_const,nsmul_eq_mul,show (triangleRoster S).card=S.card.choose 3 from card_powersetCard _ _] at hB
  have hRaw := Nat.choose_le_pow_div (α:=ℝ) 3 S.card
  norm_num at hRaw
  have hSum := mul_le_mul_of_nonneg_right hRaw (pow_nonneg hq.le 3)
  have hμ3 := pow_le_pow_left₀ (show 0≤(S.card:ℝ)*q by positivity) hμ 3
  rw [mul_pow] at hμ3
  norm_num at hμ3
  have hP := probability_compl_sum P F
  change eventProb P F+eventProb P (fun x=>¬F x)=1 at hP
  change (1:ℝ)/2≤eventProb P F
  linarith only [hP,hB,hSum,hμ3]

theorem native_reference_roster_restriction_small_cost {r k : ℕ} (hr : 0<r) (e : Fin k↪Fin r)
    (q : ℝ) (hq : 0<q) (h1 : q<1) (hμ : (r:ℝ)*q≤5/4) :
    EventTVBound
      (mapLaw (nativeERResidualOrdinalLaw r q hq h1) (readEnumerationPairs e)).mass
      (nativeERResidualOrdinalLaw k q hq h1).mass
      (2*((r-k:ℕ):ℝ)/(r:ℝ)) := by
  let S := (univ : Finset (Fin k)).map e
  let P := bitField (E:=Finset (Fin r)) q hq.le h1.le
  let N := (r:ℝ)
  let d := ((r-k:ℕ):ℝ)
  have hN : 0<N := by unfold N; exact_mod_cast hr
  have hS : S.card≤r := by simpa using card_le_univ S
  have h1' : 1/2≤eventProb P (erTriangleFree S) :=
    native_reference_roster_veto_half S q hq h1 ((mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hS : (S.card:ℝ)≤r) hq.le).trans hμ)
  have hR := native_reference_roster_restriction_tv e q hq h1
  change EventTVBound _ _ (d*(r.choose 2:ℝ)*q^3/eventProb P (erTriangleFree S)) at hR
  have hDen : 0<eventProb P (erTriangleFree S) := (by norm_num : 0<(1:ℝ)/2).trans_le h1'
  have hPairRaw := Nat.choose_le_pow_div (α:=ℝ) 2 r
  norm_num at hPairRaw
  have hPair : (r.choose 2:ℝ)≤N^2/2 := hPairRaw
  have hμ3 : N^3*q^3≤(5/4:ℝ)^3 := by
    rw [←mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hN.le hq.le) hμ _
  have hq3 : q^3≤2/N^3 := by
    apply (le_div_iff₀ (pow_pos hN _)).mpr
    rw [mul_comm]
    exact hμ3.trans (by norm_num)
  have hCost : d*(r.choose 2:ℝ)*q^3/eventProb P (erTriangleFree S)≤2*d/N := by
    refine (div_le_div_of_nonneg_left (by positivity) (by norm_num : 0<(1:ℝ)/2) h1').trans ?_
    have hA : d*(r.choose 2:ℝ)*q^3 ≤ d*(N^2/2)*(2/N^3) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hPair (by positivity)) hq3 (by positivity) (by positivity)
    refine (div_le_div_of_nonneg_right hA (by norm_num)).trans_eq ?_
    field_simp [hN.ne']; ring
  exact fun E=>(hR E).trans hCost

#print axioms native_reference_roster_restriction_small_cost
end
end JSP960.CriticalQuery.FixedSample

