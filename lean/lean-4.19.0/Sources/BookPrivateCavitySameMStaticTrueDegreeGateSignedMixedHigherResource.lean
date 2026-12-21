module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedMixedHigherCatalogue
@[expose] public section

namespace JSP960.BookPrivateCavity
open Finset JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical BigOperators
noncomputable section
variable {E T : Type} [DecidableEq T] [Fintype T]

set_option maxHeartbeats 600000 in
theorem degree_gate_signed_mixed_catalog_second_resource (C : Catalog (E:=E) (T:=T))
    (Z : T→E→DegreeGateParameterJet) (Y : T→E→T→DegreeGateParameterJet) (k : T→T→ℝ)
    (a h B D K M₁ N₁ M₂ N₂ m₁ n₁ m₂ n₂ : ℝ) (ha : 0≤a) (hh : 0<h)
    (hB : 0≤B) (hD : 0≤D) (hm₁ : 0≤m₁) (hm₂ : 0≤m₂)
    (hn₁ : 0≤n₁) (hn₂ : 0≤n₂) (e : E)
    (hW : ∀ τ q,q∈C.offers e→C.degreeGateParameterWeight τ e q=DegreeGateParameterJet.affine 1 (-k q τ))
    (hk : ∀ q∈C.offers e,∀ τ,0≤k q τ ∧ a*k q τ≤1)
    (hK : ∀ q∈C.offers e,∑ τ,k q τ≤K)
    (hBase : ∀ τ q,q∈C.offers e→
      |Real.exp ((C.degreeGateParameterFaceExponent (Z τ) (Y τ) e q).v a)|≤B ∧
      |Real.exp ((C.degreeGateParameterFaceExponent (Z τ) (Y τ) e q).v a)-1|≤D)
    (hZord : (∀ τ i,|(Z τ i).d a|≤m₁ ∧ |(Z τ i).dd a|≤m₂)) (hZmix : ∀ i,(∑ τ,|(Z τ i).d a|)≤M₁ ∧ (∑ τ,|(Z τ i).dd a|)≤M₂)
    (hYord : ∀ q∈C.offers e,∀ i∈[e,C.left e q,C.right e q],∀ τ,(Y τ i q).v a≤1/2 ∧ |(Y τ i q).d a|≤n₁ ∧ |(Y τ i q).dd a|≤n₂)
    (hYmix : ∀ q∈C.offers e, ∀ i∈[e,C.left e q,C.right e q], (∑ τ,|(Y τ i q).d a|)≤N₁ ∧ (∑ τ,|(Y τ i q).dd a|)≤N₂) :
    (∑ τ,|(C.degreeGateParameterLogForce τ (Z τ) (Y τ) h e).dd a+
      ((∑ q∈C.offers e,((Z τ (C.left e q)).dd a+(Z τ (C.right e q)).dd a))/h)|) ≤
    (((C.offers e).card:ℝ)/h)*(2*D*M₂+2*m₂*a*B*K+6*B*N₂+B*(12*n₁*N₁+((2*m₁+6*n₁)*(2*M₁+6*N₁)+2*(2*m₁+6*n₁)*K))) := by
  let top := fun τ i=>(Z τ i).dd a
  let b := fun q τ=>Real.exp ((C.degreeGateParameterFaceExponent (Z τ) (Y τ) e q).v a)
  let l := fun q τ=>top τ (C.left e q)
  let r := fun q τ=>top τ (C.right e q)
  let p := fun i q τ=>degreeGateJetLinearDD (Y τ i q) a
  let c := fun i q τ=>degreeGateJetCorrDD (Y τ i q) a
  let cSum := fun q τ=>c (C.left e q) q τ+c (C.right e q) q τ+c e q τ
  let x := fun q τ=>(C.degreeGateParameterFaceExponent (Z τ) (Y τ) e q).d a
  let raw := fun q τ=>b q τ*((1-a*k q τ)*(l q τ+r q τ+p (C.left e q) q τ+p (C.right e q) q τ+p e q τ+cSum q τ+x q τ^2)-2*k q τ*x q τ)
  apply degree_gate_signed_mixed_catalog_higher_resource C top _ raw h _ hh e
  · intro τ
    rw [degree_gate_signed_face_second_exact C τ (Z τ) (Y τ) (fun q=>k q τ) h a e (hW τ)]
    congr 2
    apply sum_congr rfl
    intro q _
    rw [degree_gate_signed_face_second_profile]
  · intro q hq
    have hp (i : E) (hi : i∈[e,C.left e q,C.right e q]) : ∑ τ,|p i q τ|≤2*N₂ :=
      (degree_gate_mixed_bounded_divisor (univ:Finset T) (fun τ=>(Y τ i q).dd a)
        (fun τ=>1-(Y τ i q).v a) N₂ n₂ hn₂
        (fun τ _=>by linarith [(hYord q hq i hi τ).1])
        (hYmix q hq i hi).2 (fun τ _=>(hYord q hq i hi τ).2.2)).1
    have hc (i : E) (hi : i∈[e,C.left e q,C.right e q]) : ∑ τ,|c i q τ|≤4*n₁*N₁ :=
      degree_gate_mixed_denom_second_correction (univ:Finset T) (fun τ=>Y τ i q) a N₁ n₁ hn₁
        (fun τ _=>(hYord q hq i hi τ).1) (hYmix q hq i hi).1 (fun τ _=>(hYord q hq i hi τ).2.1)
    have hcS : ∑ τ,|cSum q τ|≤12*n₁*N₁ :=
      (degree_gate_finite_sum_abs_add univ _ _ (degree_gate_finite_sum_abs_add univ _ _
        (hc (C.left e q) (by simp)) (hc (C.right e q) (by simp))) (hc e (by simp))).trans_eq (by ring)
    have hx (τ : T) : |x q τ|≤2*m₁+6*n₁ :=
      degree_gate_signed_face_first_bound C (Z τ) (Y τ) e q a m₁ n₁ hn₁ (fun i=>(hZord τ i).1)
        (fun i hi=>⟨(hYord q hq i hi τ).2.1,(hYord q hq i hi τ).1⟩)
    have hxM : ∑ τ,|x q τ|≤2*M₁+6*N₁ := by
      let d := fun i τ=>degreeGateLogDenomD (Y τ i q).v (Y τ i q).d a
      have hd (i : E) (hi : i∈[e,C.left e q,C.right e q]) : ∑ τ,|d i τ|≤2*N₁ :=
        degree_gate_finite_mixed_denom_first univ (fun τ=>Y τ i q) a n₁ N₁ hn₁ (fun τ _=>(hYord q hq i hi τ).1)
          (fun τ _=>(hYord q hq i hi τ).2.1) (hYmix q hq i hi).1
      have he (τ : T) : x q τ=(Z τ (C.left e q)).d a+(Z τ (C.right e q)).d a+d (C.left e q) τ+d (C.right e q) τ+d e τ :=
        degree_gate_signed_face_first_profile C (Z τ) (Y τ) e q a
      simp_rw [he]
      exact (degree_gate_finite_mixed_profile_five univ _ _ _ _ _ M₁ (2*N₁)
        (hZmix _).1 (hZmix _).1 (hd _ (by simp)) (hd _ (by simp)) (hd _ (by simp))).trans_eq (by ring)

    have H := degree_gate_signed_mixed_second_candidate (univ:Finset T) (b q) (k q) (l q) (r q)
      (p (C.left e q) q) (p (C.right e q) q) (p e q) (x q)  (cSum q)
      a B D K M₂ (2*N₂) m₂ (2*m₁+6*n₁) (2*M₁+6*N₁)  (12*n₁*N₁)
      ha hB hD hm₂ (by positivity)  (fun τ _=>hBase τ q hq) (fun τ _=>hk q hq τ) (hK q hq)
      ((hZmix _).2) ((hZmix _).2) (fun τ _=>(hZord τ _).2) (fun τ _=>(hZord τ _).2)
      (hp _ (by simp)) (hp _ (by simp)) (hp _ (by simp)) (fun τ _=>hx τ) hxM  hcS
    exact H.trans_eq (by ring)

set_option maxHeartbeats 600000 in
theorem degree_gate_signed_mixed_catalog_third_resource (C : Catalog (E:=E) (T:=T))
    (Z : T→E→DegreeGateParameterJet) (Y : T→E→T→DegreeGateParameterJet) (k : T→T→ℝ)
    (a h B D K M₁ N₁ M₂ N₂ m₁ n₁ m₂ n₂ M₃ N₃ m₃ n₃ : ℝ) (ha : 0≤a) (hh : 0<h)
    (hB : 0≤B) (hD : 0≤D) (hm₁ : 0≤m₁) (hm₂ : 0≤m₂)
    (hm₃ : 0≤m₃) (hn₁ : 0≤n₁) (hn₂ : 0≤n₂) (hn₃ : 0≤n₃) (e : E)
    (hW : ∀ τ q,q∈C.offers e→C.degreeGateParameterWeight τ e q=DegreeGateParameterJet.affine 1 (-k q τ))
    (hk : ∀ q∈C.offers e,∀ τ,0≤k q τ ∧ a*k q τ≤1)
    (hK : ∀ q∈C.offers e,∑ τ,k q τ≤K)
    (hBase : ∀ τ q,q∈C.offers e→
      |Real.exp ((C.degreeGateParameterFaceExponent (Z τ) (Y τ) e q).v a)|≤B ∧
      |Real.exp ((C.degreeGateParameterFaceExponent (Z τ) (Y τ) e q).v a)-1|≤D)
    (hZord : (∀ τ i,|(Z τ i).d a|≤m₁ ∧ |(Z τ i).dd a|≤m₂ ∧ |(Z τ i).ddd a|≤m₃)) (hZmix : ∀ i,(∑ τ,|(Z τ i).d a|)≤M₁ ∧ (∑ τ,|(Z τ i).dd a|)≤M₂ ∧ (∑ τ,|(Z τ i).ddd a|)≤M₃)
    (hYord : ∀ q∈C.offers e,∀ i∈[e,C.left e q,C.right e q],∀ τ,(Y τ i q).v a≤1/2 ∧ |(Y τ i q).d a|≤n₁ ∧ |(Y τ i q).dd a|≤n₂ ∧ |(Y τ i q).ddd a|≤n₃)
    (hYmix : ∀ q∈C.offers e, ∀ i∈[e,C.left e q,C.right e q], (∑ τ,|(Y τ i q).d a|)≤N₁ ∧ (∑ τ,|(Y τ i q).dd a|)≤N₂ ∧ (∑ τ,|(Y τ i q).ddd a|)≤N₃) :
    (∑ τ,|(C.degreeGateParameterLogForce τ (Z τ) (Y τ) h e).ddd a+
      ((∑ q∈C.offers e,((Z τ (C.left e q)).ddd a+(Z τ (C.right e q)).ddd a))/h)|) ≤
    (((C.offers e).card:ℝ)/h)*(2*D*M₃+2*m₃*a*B*K+6*B*N₃+B*(3*(12*n₁*N₂+16*n₁^2*N₁)+(3*(2*m₁+6*n₁)*(2*M₂+6*N₂+12*n₁*N₁)+(2*m₁+6*n₁)^2*(2*M₁+6*N₁)+3*((2*m₂+6*n₂+12*n₁^2)+(2*m₁+6*n₁)^2)*K))) := by
  let top := fun τ i=>(Z τ i).ddd a
  let b := fun q τ=>Real.exp ((C.degreeGateParameterFaceExponent (Z τ) (Y τ) e q).v a)
  let l := fun q τ=>top τ (C.left e q)
  let r := fun q τ=>top τ (C.right e q)
  let p := fun i q τ=>degreeGateJetLinearDDD (Y τ i q) a
  let c := fun i q τ=>degreeGateJetCorrDDD (Y τ i q) a
  let cSum := fun q τ=>c (C.left e q) q τ+c (C.right e q) q τ+c e q τ
  let x := fun q τ=>(C.degreeGateParameterFaceExponent (Z τ) (Y τ) e q).d a
  let x₂ := fun q τ=>(C.degreeGateParameterFaceExponent (Z τ) (Y τ) e q).dd a
  let raw := fun q τ=>b q τ*((1-a*k q τ)*(l q τ+r q τ+p (C.left e q) q τ+p (C.right e q) q τ+p e q τ+cSum q τ+3*x q τ*x₂ q τ+x q τ^3)-3*k q τ*(x₂ q τ+x q τ^2))
  apply degree_gate_signed_mixed_catalog_higher_resource C top _ raw h _ hh e
  · intro τ
    rw [degree_gate_signed_face_third_exact C τ (Z τ) (Y τ) (fun q=>k q τ) h a e (hW τ)]
    congr 2
    apply sum_congr rfl
    intro q _
    rw [degree_gate_signed_face_third_profile]
  · intro q hq
    have hp (i : E) (hi : i∈[e,C.left e q,C.right e q]) : ∑ τ,|p i q τ|≤2*N₃ :=
      (degree_gate_mixed_bounded_divisor (univ:Finset T) (fun τ=>(Y τ i q).ddd a)
        (fun τ=>1-(Y τ i q).v a) N₃ n₃ hn₃
        (fun τ _=>by linarith [(hYord q hq i hi τ).1])
        (hYmix q hq i hi).2.2 (fun τ _=>(hYord q hq i hi τ).2.2.2)).1
    have hc (i : E) (hi : i∈[e,C.left e q,C.right e q]) : ∑ τ,|c i q τ|≤12*n₁*N₂+16*n₁^2*N₁ :=
      degree_gate_mixed_denom_third_correction (univ:Finset T) (fun τ=>Y τ i q) a N₁ N₂ n₁ n₂ hn₁ hn₂
        (fun τ _=>(hYord q hq i hi τ).1) (hYmix q hq i hi).1 (hYmix q hq i hi).2.1 (fun τ _=>(hYord q hq i hi τ).2.1) (fun τ _=>(hYord q hq i hi τ).2.2.1)
    have hcS : ∑ τ,|cSum q τ|≤3*(12*n₁*N₂+16*n₁^2*N₁) :=
      (degree_gate_finite_sum_abs_add univ _ _ (degree_gate_finite_sum_abs_add univ _ _
        (hc (C.left e q) (by simp)) (hc (C.right e q) (by simp))) (hc e (by simp))).trans_eq (by ring)
    have hx (τ : T) : |x q τ|≤2*m₁+6*n₁ :=
      degree_gate_signed_face_first_bound C (Z τ) (Y τ) e q a m₁ n₁ hn₁ (fun i=>(hZord τ i).1)
        (fun i hi=>⟨(hYord q hq i hi τ).2.1,(hYord q hq i hi τ).1⟩)
    have hxM : ∑ τ,|x q τ|≤2*M₁+6*N₁ := by
      let d := fun i τ=>degreeGateLogDenomD (Y τ i q).v (Y τ i q).d a
      have hd (i : E) (hi : i∈[e,C.left e q,C.right e q]) : ∑ τ,|d i τ|≤2*N₁ :=
        degree_gate_finite_mixed_denom_first univ (fun τ=>Y τ i q) a n₁ N₁ hn₁ (fun τ _=>(hYord q hq i hi τ).1)
          (fun τ _=>(hYord q hq i hi τ).2.1) (hYmix q hq i hi).1
      have he (τ : T) : x q τ=(Z τ (C.left e q)).d a+(Z τ (C.right e q)).d a+d (C.left e q) τ+d (C.right e q) τ+d e τ :=
        degree_gate_signed_face_first_profile C (Z τ) (Y τ) e q a
      simp_rw [he]
      exact (degree_gate_finite_mixed_profile_five univ _ _ _ _ _ M₁ (2*N₁)
        (hZmix _).1 (hZmix _).1 (hd _ (by simp)) (hd _ (by simp)) (hd _ (by simp))).trans_eq (by ring)

    have hx₂ (τ : T) : |x₂ q τ|≤2*m₂+6*n₂+12*n₁^2 :=
      degree_gate_signed_face_second_bound C (Z τ) (Y τ) e q a m₂ n₂ n₁ hn₂ hn₁ (fun i=>(hZord τ i).2.1)
        (fun i hi=>⟨(hYord q hq i hi τ).2.2.1,(hYord q hq i hi τ).2.1,(hYord q hq i hi τ).1⟩)
    have hx₂M : ∑ τ,|x₂ q τ|≤2*M₂+6*N₂+12*n₁*N₁ := by
      let d := fun i τ=>degreeGateLogDenomDD (Y τ i q).v (Y τ i q).d (Y τ i q).dd a
      have hd (i : E) (hi : i∈[e,C.left e q,C.right e q]) : ∑ τ,|d i τ|≤2*N₂+4*n₁*N₁ :=
        degree_gate_finite_mixed_denom_second univ (fun τ=>Y τ i q) a n₁ n₂ N₁ N₂ hn₁ hn₂
          (fun τ _=>(hYord q hq i hi τ).1) (fun τ _=>(hYord q hq i hi τ).2.1)
          (fun τ _=>(hYord q hq i hi τ).2.2.1) (hYmix q hq i hi).1 (hYmix q hq i hi).2.1
      have he (τ : T) : x₂ q τ=(Z τ (C.left e q)).dd a+(Z τ (C.right e q)).dd a+d (C.left e q) τ+d (C.right e q) τ+d e τ := by
        dsimp [x₂]
        rw [degree_gate_signed_face_second_profile]
        simp only [d,degreeGateJetCorrDD]
        ring
      simp_rw [he]
      exact (degree_gate_finite_mixed_profile_five univ _ _ _ _ _ M₂ (2*N₂+4*n₁*N₁)
        (hZmix _).2.1 (hZmix _).2.1 (hd _ (by simp)) (hd _ (by simp)) (hd _ (by simp))).trans_eq (by ring)

    have H := degree_gate_signed_mixed_third_candidate (univ:Finset T) (b q) (k q) (l q) (r q)
      (p (C.left e q) q) (p (C.right e q) q) (p e q) (x q) (x₂ q) (cSum q)
      a B D K M₃ (2*N₃) m₃ (2*m₁+6*n₁) (2*M₁+6*N₁) (2*m₂+6*n₂+12*n₁^2) (2*M₂+6*N₂+12*n₁*N₁) (3*(12*n₁*N₂+16*n₁^2*N₁))
      ha hB hD hm₃ (by positivity) (by positivity) (fun τ _=>hBase τ q hq) (fun τ _=>hk q hq τ) (hK q hq)
      ((hZmix _).2.2) ((hZmix _).2.2) (fun τ _=>(hZord τ _).2.2) (fun τ _=>(hZord τ _).2.2)
      (hp _ (by simp)) (hp _ (by simp)) (hp _ (by simp)) (fun τ _=>hx τ) hxM (fun τ _=>hx₂ τ) hx₂M hcS
    exact H.trans_eq (by ring)

end
end JSP960.BookPrivateCavity
