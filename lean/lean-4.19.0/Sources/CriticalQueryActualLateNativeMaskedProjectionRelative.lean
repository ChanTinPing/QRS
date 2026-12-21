module

public import CriticalQueryActualLateNativeMaskRelativeJanson
public import CriticalQueryActualLateNativeMaskedAdjacency
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Reference Predictable Poissonization Filter
open scoped Topology
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 1800000 in
theorem native_masked_relative_normalizer_covariance (R : Finset V) (M : Finset (Finset V))
    (q : ℝ) (hq : 0≤q) (h1 : q<1) :
    let A := bitField (E:=↥M) q hq h1.le
    let B := bitField (E:={e : Finset V // e∉M}) q hq h1.le
    let C := nativeMaskedOkBool R M
    twoReplicas A B C*eventProb A (nativeVisibleMaskGood R M)≤
      (oneReplica A B C)^2*Real.exp (nativeMaskHingeExponent R q) := by
  dsimp only
  let A := bitField (E:=↥M) q hq h1.le
  let B := bitField (E:={e : Finset V // e∉M}) q hq h1.le
  let C := nativeMaskedOkBool R M
  let v := eventProb A (nativeVisibleMaskGood R M)
  let μ := oneReplica A B C
  let s := twoReplicas A B C
  let k := (triangleRoster R).card
  let j := (maskedVisibleTriangleRoster (triangleRoster R) M).card
  let l := (maskedTwoTriangleRoster R M).card
  let a := 1-q^3
  let ev := (j:ℝ)*(3*(R.card:ℝ)*q^5)/a
  let es := (l:ℝ)*(6*(R.card:ℝ)*q^5+q^4)/a
  have ha : 0<a := sub_pos.mpr (pow_lt_one₀ hq h1 (by norm_num))
  have hμ : a^k≤μ := by
    unfold μ A B C
    rw [native_one_replica_masked_reference]
    exact native_mask_relative_one_lower R q hq h1
  have hv : v≤a^j*Real.exp ev := by
    unfold v A
    rw [native_visible_constraints_normalizer]
    exact native_mask_relative_visible_avoidance R M q hq h1
  have hs : s≤a^l*Real.exp es := by
    unfold s A B C
    rw [native_two_replicas_masked_reference]
    exact native_mask_relative_two_avoidance R M q hq h1
  have hv0 : 0≤v := eventProb_nonneg _ _
  have hx : j≤k := card_le_card (filter_subset _ _)
  have hY : l=k+(k-j) := masked_two_triangle_roster_card R M
  have hl : l≤2*k := by omega
  have hid : a^l*a^j=(a^k)^2 := by rw [←pow_add,←pow_mul,show l+j=k*2 by omega]
  have hkj : (j:ℝ)≤k := by exact_mod_cast hx
  have hlk : (l:ℝ)≤2*(k:ℝ) := by exact_mod_cast hl
  have hBudget : es+ev≤nativeMaskHingeExponent R q := by
    unfold es ev nativeMaskHingeExponent
    rw [←add_div]
    apply div_le_div_of_nonneg_right _ ha.le
    have hA := mul_le_mul_of_nonneg_right hlk (show (0:ℝ)≤6*(R.card:ℝ)*q^5+q^4 by positivity)
    have hB := mul_le_mul_of_nonneg_right hkj (show (0:ℝ)≤3*(R.card:ℝ)*q^5 by positivity)
    exact (add_le_add hA hB).trans_eq (by unfold k; ring)
  change s*v≤μ^2*Real.exp (nativeMaskHingeExponent R q)
  calc
    _ ≤ (a^l*Real.exp es)*(a^j*Real.exp ev) :=
      mul_le_mul hs hv hv0 (mul_nonneg (pow_nonneg ha.le _) (Real.exp_pos _).le)
    _ = (a^k)^2*Real.exp (es+ev) := by rw [Real.exp_add,←hid]; ring
    _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (pow_nonneg ha.le _) hμ 2)
      (Real.exp_le_exp.mpr hBudget) (Real.exp_pos _).le (sq_nonneg _)

theorem native_masked_reference_visible_tf_relative_tv
    (R : Finset V) (M : Finset (Finset V)) (q : ℝ) (hq : 0<q) (h1 : q<1) :
    let P := criticalReferenceTFLaw R q hq h1
    let A := bitField (E:=↥M) q hq.le h1.le
    ∃ hA : 0<eventProb A (nativeVisibleMaskGood R M),
      EventTVBound (mapLaw P (fun x (i : ↥M)=>x i.val)).mass
        (nativeVetoNormalizedLaw A (nativeVisibleMaskGood R M) hA).mass
        (√(Real.exp (nativeMaskHingeExponent R q)-1)/2) := by
  classical
  dsimp only
  let A := bitField (E:=↥M) q hq.le h1.le
  let B := bitField (E:={e : Finset V // e∉M}) q hq.le h1.le
  let C := nativeMaskedOkBool R M
  let Q := nativeVisibleMaskGood R M
  let μ := oneReplica A B C
  let J := nativeMaskHingeExponent R q
  let E := μ^2*(Real.exp J-1)
  have hA : 0<eventProb A Q := native_visible_constraints_positive R M q hq h1
  have hμ : 0<μ := by
    unfold μ A B C
    rw [native_one_replica_masked_reference]
    exact (pow_pos (sub_pos.mpr (pow_lt_one₀ hq.le h1 (by norm_num))) _).trans_le
      (native_mask_relative_one_lower R q hq.le h1)
  have h := native_masked_relative_normalizer_covariance R M q hq.le h1
  have hc : twoReplicas A B C*eventProb A Q≤μ^2+E := by
    apply h.trans_eq
    unfold E J μ
    ring
  refine ⟨hA,?_⟩
  have hTV := native_masked_conditioning_two_replicas A B C Q hA hμ
    (native_full_veto_implies_visible_mask R M) E hc
  have hm : (mapLaw (criticalReferenceTFLaw R q hq h1) (fun x (i : ↥M)=>x i.val)).mass=
      tiltedMass A (completion B C) :=
    native_masked_reference_projection_exact R M q hq.le h1.le
  rw [hm]
  have he : E/μ^2=Real.exp J-1 := by unfold E; rw [mul_div_cancel_left₀ _ (sq_pos_of_pos hμ).ne']
  change EventTVBound (tiltedMass A (completion B C)) (nativeVetoNormalizedLaw A Q hA).mass
    (√(E/μ^2)/2) at hTV
  rwa [he] at hTV

theorem native_tf_reference_adjacency_mask_relative
    (k : ℕ) (M : Finset (Finset (Fin k)))
    (hM : M⊆(univ : Finset (Fin k)).powersetCard 2)
    (q : ℝ) (hq : 0<q) (h1 : q<1) :
    let S : Finset (Fin k) := univ
    let A := bitField (E:=↥M) q hq.le h1.le
    ∃ hA : 0<eventProb A (nativeVisibleMaskGood S M),
      EventTVBound (mapLaw (nativeERResidualOrdinalLaw k q hq h1) (nativeAdjacencyMaskProjection M)).mass
        (nativeVetoNormalizedLaw A (nativeVisibleMaskGood S M) hA).mass
        (√(Real.exp (nativeMaskHingeExponent S q)-1)/2) := by
  dsimp only
  obtain ⟨hA,hTV⟩ := native_masked_reference_visible_tf_relative_tv (univ : Finset (Fin k)) M q hq h1
  refine ⟨hA,?_⟩
  have hEq : mapLaw (nativeERResidualOrdinalLaw k q hq h1) (nativeAdjacencyMaskProjection M)=
      mapLaw (criticalReferenceTFLaw univ q hq h1) (fun x (e : ↥M)=>x e.val) := by
    unfold nativeERResidualOrdinalLaw
    rw [map_comp_law]
    congr 1
    funext x
    exact native_adjacency_mask_ref_bits_exact k M hM x
  rwa [hEq]

#print axioms native_masked_relative_normalizer_covariance
#print axioms native_tf_reference_adjacency_mask_relative
end
end JSP960.CriticalQuery.FixedSample
