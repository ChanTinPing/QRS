module

public import CriticalQueryActualLateNativeMaskedNormalizers
public import CriticalQueryActualLateNativeMaskProjectionLaw
public import CriticalQueryActualLateNativeNominalDensityTV
@[expose] public section

/-! Uniform in each deterministic mask: globally conditioned ER
becomes its iid visible coordinates conditioned on the fully visible
triangles only. This does not assert a result for adaptive masks. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Reference Predictable
noncomputable section

theorem native_masked_reference_visible_tf_tv (k : ℕ) (M : Finset (Finset (Fin k)))
    (p R : ℝ) (hp : 0<p) (h1 : p<1) (hR : 3≤R) (hk : (k:ℝ)≤2*R) (hpU : p≤2/R)
    (hLarge : 3072/R≤Real.exp (-128)/2) :
    let S : Finset (Fin k) := univ
    let P := criticalReferenceTFLaw S p hp h1
    let A := bitField (E:=↥M) p hp.le h1.le
    ∃ hA : 0<eventProb A (nativeVisibleMaskGood S M),
      EventTVBound (mapLaw P (fun x (i : ↥M)=>x i.val)).mass
        (nativeVetoNormalizedLaw A (nativeVisibleMaskGood S M) hA).mass
        (Real.exp 128*√(22016/R)) := by
  classical
  dsimp only
  let S : Finset (Fin k) := univ
  let A := bitField (E:=↥M) p hp.le h1.le
  let B := bitField (E:={e : Finset (Fin k) // e∉M}) p hp.le h1.le
  let C := nativeMaskedOkBool S M
  let Q := nativeVisibleMaskGood S M
  let μ := oneReplica A B C
  let E := nativeMaskedApproxError S p
  let γ := Real.exp (-128)/2
  have hA : 0<eventProb A Q := native_visible_constraints_positive S M p hp h1
  have hγ : 0<γ := by unfold γ; positivity
  have hμ : γ≤μ := by
    unfold μ C A B
    rw [native_one_replica_masked_reference]
    exact native_sparse_tf_veto_positive k p R hp h1 hR hk hpU hLarge
  have hE₀ : 0≤E := by unfold E nativeMaskedApproxError; positivity
  have hAb := native_masked_normalizer_covariance S M p hp.le h1.le
  have hTV := native_masked_conditioning_two_replicas A B C Q hA (hγ.trans_le hμ)
    (native_full_veto_implies_visible_mask S M) E hAb
  have hL : (mapLaw (criticalReferenceTFLaw S p hp h1) (fun x (i : ↥M)=>x i.val)).mass=
      tiltedMass A (completion B C) :=
    native_masked_reference_projection_exact S M p hp.le h1.le
  have hE : E≤22016/R := by
    have hR0 : 0<R := by linarith
    obtain ⟨_,_,hQ,_,_⟩ := native_reference_veto_raw_scales R p k 0 hR hp.le hpU hk
    have hS : (S.card:ℝ)=(k:ℝ) := by simp [S]
    have hC : ((triangleRoster S).card:ℝ)=(k.choose 3:ℝ) := by
      simp only [triangleRoster,card_powersetCard,S,card_univ,Fintype.card_fin]
    have hC₁ : ((triangleRoster S).card:ℝ)≤(2*R)^3 := by
      rw [hC]
      have h₁ : (k.choose 3:ℝ)≤(k:ℝ)^3 := by exact_mod_cast Nat.choose_le_pow k 3
      exact h₁.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hk 3)
    have hp6 : p^6≤p^4 := by
      rw [show (6:ℕ)=4+2 by norm_num,pow_add]
      exact mul_le_of_le_one_right (pow_nonneg hp.le _) (pow_le_one₀ hp.le h1.le)
    have hp4 : p^4≤(2/R)^4 := pow_le_pow_left₀ hp.le hpU 4
    have hpB : p^4+p^6≤2*(2/R)^4 := by linarith only [hp6,hp4]
    have hb : 2*((triangleRoster S).card:ℝ)*(p^4+p^6)≤512/R := by
      have h := mul_le_mul (mul_le_mul_of_nonneg_left hC₁ (by norm_num : (0:ℝ)≤2))
        hpB (by positivity) (by positivity : 0≤2*(2*R)^3)
      exact h.trans_eq (by field_simp [hR0.ne']; ring)
    have hQ' : ((triangleRoster S).card:ℝ)*(3*(S.card:ℝ))*(p^5+p^6)≤3072/R := by
      simpa only [hC,hS] using hQ
    unfold E nativeMaskedApproxError
    calc
      _ = 7*(((triangleRoster S).card:ℝ)*(3*(S.card:ℝ))*(p^5+p^6))+
          2*((triangleRoster S).card:ℝ)*(p^4+p^6) := by ring
      _ ≤ 7*(3072/R)+512/R := add_le_add (mul_le_mul_of_nonneg_left hQ' (by norm_num)) hb
      _ = _ := by ring
  refine ⟨hA,?_⟩
  rw [hL]
  intro b
  refine (hTV b).trans ?_
  have hdd := div_le_div_of_nonneg_left hE₀ (sq_pos_of_pos hγ)
    (pow_le_pow_left₀ hγ.le hμ 2)
  have he := (div_le_div_of_nonneg_right hE (sq_nonneg γ)).trans' hdd
  apply (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt he) (show (0:ℝ)≤2 by norm_num)).trans_eq
  rw [Real.sqrt_div (show 0≤22016/R by positivity),Real.sqrt_sq hγ.le]
  unfold γ
  rw [Real.exp_neg,div_div_eq_mul_div,div_inv_eq_mul]
  ring

#print axioms native_masked_reference_visible_tf_tv
end
end JSP960.CriticalQuery.FixedSample
