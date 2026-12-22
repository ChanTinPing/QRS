module

public import CriticalQueryActualLateNativeLayerMaskVeto
public import CriticalQueryActualLateNativeLayerMaskLaw
public import CriticalQueryActualLateNativeMaskedConditioning
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
def nativeVisibleMaskGood (R : Finset V) (M : Finset (Finset V)) (v : VisibleMaskBits M) : Prop :=
  avoids (fun t=>allPresent (triangleMask t)) (maskedVisibleTriangleRoster (triangleRoster R) M)
    (nativeMaskedFill M v (fun _=>false))

omit [Fintype V] in
theorem native_visible_constraints_independent_of_hidden (R : Finset V) (M : Finset (Finset V))
    (v : VisibleMaskBits M) (h : HiddenMaskBits M) :
    nativeVisibleMaskGood R M v ↔
      avoids (fun t=>allPresent (triangleMask t)) (maskedVisibleTriangleRoster (triangleRoster R) M)
        (nativeMaskedFill M v h) := by
  constructor
  · intro h0 t ht h1
    apply h0 t ht
    intro e he
    have hx := h1 e he
    have hM := (mem_filter.mp ht).2 he
    simpa only [nativeMaskedFill,dite_eq_left hM] using hx
  · intro h1 t ht h0
    apply h1 t ht
    intro e he
    have hx := h0 e he
    have hM := (mem_filter.mp ht).2 he
    simpa only [nativeMaskedFill,dite_eq_left hM] using hx

omit [Fintype V] in
theorem native_full_veto_implies_visible_mask (R : Finset V) (M : Finset (Finset V))
    (v : VisibleMaskBits M) (h : HiddenMaskBits M) (hOk : nativeMaskedOkBool R M v h=true) :
    nativeVisibleMaskGood R M v := by
  apply (native_visible_constraints_independent_of_hidden R M v h).mpr
  intro t ht
  exact (native_masked_ok_bool_iff R M v h).mp hOk t (mem_filter.mp ht).1

theorem native_visible_constraints_normalizer (R : Finset V) (M : Finset (Finset V))
    (q : ℝ) (hq : 0≤q) (h1 : q≤1) :
    eventProb (bitField (E:=↥M) q hq h1) (nativeVisibleMaskGood R M)=
      eventProb (bitField (E:=Finset V) q hq h1)
        (avoids (fun t=>allPresent (triangleMask t)) (maskedVisibleTriangleRoster (triangleRoster R) M)) := by
  classical
  rw [←eventProb_bit_restrict M q hq h1 (nativeVisibleMaskGood R M)]
  apply congrArg (eventProb _)
  funext x
  have y : nativeMaskedFill M (fun e=>x e.val) (fun e=>x e.val)=x := by
    funext z
    unfold nativeMaskedFill
    split <;> rfl
  exact propext ((native_visible_constraints_independent_of_hidden R M (fun e=>x e.val) (fun e=>x e.val)).trans
    (by rw [y]))

theorem native_visible_constraints_positive (R : Finset V) (M : Finset (Finset V))
    (q : ℝ) (hq : 0<q) (h1 : q<1) :
    0<eventProb (bitField (E:=↥M) q hq.le h1.le) (nativeVisibleMaskGood R M) := by
  rw [native_visible_constraints_normalizer]
  apply eventProb_of_positive_atom _ _ (fun _=>false) _ (er_bit_atom_positive hq h1 _)
  intro t ht hp
  have hc := triangleMask_card (mem_filter.mp ht).1
  have hN : (triangleMask t).Nonempty := card_pos.mp (by omega)
  obtain ⟨e,he⟩ := hN
  have hf := hp e he
  contradiction

def nativeMaskedApproxError (R : Finset V) (q : ℝ) : ℝ :=
  (triangleRoster R).card*(21*(R.card:ℝ)*(q^5+q^6)+2*(q^4+q^6))

theorem native_masked_normalizer_covariance (R : Finset V) (M : Finset (Finset V))
    (q : ℝ) (hq : 0≤q) (h1 : q≤1) :
    let A := bitField (E:=↥M) q hq h1
    let B := bitField (E:={e : Finset V // e∉M}) q hq h1
    let C := nativeMaskedOkBool R M
    twoReplicas A B C*eventProb A (nativeVisibleMaskGood R M)≤
      (oneReplica A B C)^2+nativeMaskedApproxError R q := by
  dsimp only
  let A := bitField (E:=↥M) q hq h1
  let B := bitField (E:={e : Finset V // e∉M}) q hq h1
  let C := nativeMaskedOkBool R M
  let v := eventProb A (nativeVisibleMaskGood R M)
  let μ := oneReplica A B C
  let s := twoReplicas A B C
  let k := (triangleRoster R).card
  let j := (maskedVisibleTriangleRoster (triangleRoster R) M).card
  let l := (maskedTwoTriangleRoster R M).card
  let a := 1-q^3
  let e := (k:ℝ)*(3*(R.card:ℝ))*(q^5+q^6)
  let ev := (j:ℝ)*(3*(R.card:ℝ))*(q^5+q^6)
  let es := (l:ℝ)*(6*(R.card:ℝ)*(q^5+q^6)+(q^4+q^6))
  have ha : 0≤a := sub_nonneg.mpr (pow_le_one₀ hq h1)
  have ha' : a≤1 := sub_le_self _ (pow_nonneg hq _)
  have hμ : |μ-a^k|≤e := by
    unfold μ A B C
    rw [native_one_replica_masked_reference]
    simpa only [triangleRoster,card_powersetCard,k,a,e] using er_triangle_free_product_approx R q hq h1
  have hv : |v-a^j|≤ev := by
    unfold v A
    rw [native_visible_constraints_normalizer]
    exact native_visible_mask_avoidance_approx R M q hq h1
  have hs : |s-a^l|≤es := by
    unfold s A B C
    rw [native_two_replicas_masked_reference]
    exact native_two_masked_layer_avoidance_approx R M q hq h1
  have hv0 : 0≤v := eventProb_nonneg _ _
  have hv1 : v≤1 := eventProb_le_one _ _
  have hμ0 : 0≤μ := by unfold μ A B C; rw [native_one_replica_masked_reference]; exact eventProb_nonneg _ _
  have hμ1 : μ≤1 := by unfold μ A B C; rw [native_one_replica_masked_reference]; exact eventProb_le_one _ _
  have hx : j≤k := card_le_card (filter_subset _ _)
  have hY : l=k+(k-j) := masked_two_triangle_roster_card R M
  have hl : l≤2*k := by omega
  have hid : a^l*a^j=(a^k)^2 := by rw [←pow_add,←pow_mul,show l+j=k*2 by omega]
  have hb : |s*v-a^l*a^j|≤es+ev := by
    rw [show s*v-a^l*a^j=(s-a^l)*v+a^l*(v-a^j) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg hv0,abs_of_nonneg (pow_nonneg ha _)]
    apply add_le_add
    · exact (mul_le_mul_of_nonneg_right hs hv0).trans
        (mul_le_of_le_one_right (by positivity : 0≤es) hv1)
    · exact (mul_le_mul_of_nonneg_left hv (pow_nonneg ha _)).trans
        (mul_le_of_le_one_left (by positivity : 0≤ev) (pow_le_one₀ ha ha'))
  have hc : |(a^k)^2-μ^2|≤2*e := by
    rw [show (a^k)^2-μ^2=(a^k-μ)*(a^k+μ) by ring,abs_mul,abs_of_nonneg (add_nonneg (pow_nonneg ha _) hμ0),abs_sub_comm (a^k) μ]
    exact (mul_le_mul_of_nonneg_right hμ (add_nonneg (pow_nonneg ha _) hμ0)).trans
      ((mul_le_mul_of_nonneg_left (show a^k+μ≤2 by linarith only [pow_le_one₀ ha ha' (n:=k),hμ1]) (by positivity : 0≤e)).trans_eq (mul_comm _ _))
  have hCov : s*v≤μ^2+es+ev+2*e := by linarith only [(abs_le.mp hb).2,(abs_le.mp hc).2,hid]
  have hkj : (j:ℝ)≤k := by exact_mod_cast hx
  have hlk : (l:ℝ)≤2*(k:ℝ) := by exact_mod_cast hl
  have hBudget : es+ev+2*e≤nativeMaskedApproxError R q := by
    have hA := mul_le_mul_of_nonneg_right hlk (show (0:ℝ)≤6*(R.card:ℝ)*(q^5+q^6)+(q^4+q^6) by positivity)
    have hB := mul_le_mul_of_nonneg_right hkj (show (0:ℝ)≤3*(R.card:ℝ)*(q^5+q^6) by positivity)
    change es≤_ at hA
    have hB' : ev≤(k:ℝ)*(3*(R.card:ℝ))*(q^5+q^6) := by
      unfold ev
      simpa only [mul_assoc] using hB
    have hh := add_le_add (add_le_add hA hB') (le_refl (2*e))
    exact hh.trans_eq (by unfold e nativeMaskedApproxError k; ring)
  change s*v≤μ^2+nativeMaskedApproxError R q
  linarith only [hCov,hBudget]

#print axioms native_masked_normalizer_covariance
end
end JSP960.CriticalQuery.Reference
