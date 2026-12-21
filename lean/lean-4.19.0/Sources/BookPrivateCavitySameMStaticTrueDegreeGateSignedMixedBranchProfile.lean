module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedMixedProfiles
@[expose] public section

namespace JSP960.BookPrivateCavity
open Finset JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical BigOperators
noncomputable section
variable {E T : Type} [Fintype T]

theorem degree_gate_finite_mixed_denom_third {T : Type*} (A : Finset T)
    (Y : T→DegreeGateParameterJet) (a P₁ P₂ P₃ M₁ M₂ M₃ : ℝ)
    (hP₁ : 0≤P₁) (hP₂ : 0≤P₂) (hP₃ : 0≤P₃)
    (hBase : ∀ t∈A,(Y t).v a≤1/2)
    (hOrd₁ : ∀ t∈A,|(Y t).d a|≤P₁) (hOrd₂ : ∀ t∈A,|(Y t).dd a|≤P₂) (hOrd₃ : ∀ t∈A,|(Y t).ddd a|≤P₃)
    (hMix₁ : ∑ t∈A,|(Y t).d a|≤M₁) (hMix₂ : ∑ t∈A,|(Y t).dd a|≤M₂) (hMix₃ : ∑ t∈A,|(Y t).ddd a|≤M₃) :
    ∑ t∈A,|degreeGateLogDenomDDD (Y t).v (Y t).d (Y t).dd (Y t).ddd a|≤2*M₃+(12*P₁*M₂+16*P₁^2*M₁) := by
  let l := fun t=>(Y t).ddd a/(1-(Y t).v a)
  let c := fun t=>degreeGateLogDenomDDD (Y t).v (Y t).d (Y t).dd (Y t).ddd a-l t
  have hl : ∑ t∈A,|l t|≤2*M₃ :=
    (degree_gate_mixed_bounded_divisor A (fun t=>(Y t).ddd a) (fun t=>1-(Y t).v a) M₃ P₃ hP₃
      (fun t ht=>by linarith [hBase t ht]) hMix₃ hOrd₃).1
  have hc := degree_gate_mixed_denom_third_correction A Y a M₁ M₂ P₁ P₂ hP₁ hP₂ hBase hMix₁ hMix₂ hOrd₁ hOrd₂
  have h := degree_gate_finite_sum_abs_add A l c hl hc
  simpa only [c,add_sub_cancel] using h

set_option maxHeartbeats 550000 in
theorem degree_gate_mixed_branch_profiles (C : Catalog (E:=E) (T:=T))
    (Z : T→E→DegreeGateParameterJet) (Y : T→E→T→DegreeGateParameterJet)
    (e : E) (q : T) (a n₁ n₂ n₃ M₁ M₂ M₃ N₁ N₂ N₃ : ℝ)
    (hn₁ : 0≤n₁) (hn₂ : 0≤n₂) (hn₃ : 0≤n₃)
    (hZ : ∀ i,(∑ τ,|(Z τ i).d a|)≤M₁ ∧ (∑ τ,|(Z τ i).dd a|)≤M₂ ∧ (∑ τ,|(Z τ i).ddd a|)≤M₃)
    (hY : ∀ i∈[C.left e q,C.right e q], (∑ τ,|(Y τ i q).d a|)≤N₁ ∧
      (∑ τ,|(Y τ i q).dd a|)≤N₂ ∧ (∑ τ,|(Y τ i q).ddd a|)≤N₃ ∧
      ∀ τ, (Y τ i q).v a≤1/2 ∧ |(Y τ i q).d a|≤n₁ ∧ |(Y τ i q).dd a|≤n₂ ∧ |(Y τ i q).ddd a|≤n₃) :
    let X := fun τ=>C.degreeGateParameterBranchExponent (Z τ) (Y τ) e q
    (∑ τ,|(X τ).d a|)≤2*M₁+4*N₁ ∧
      (∑ τ,|(X τ).dd a|)≤2*M₂+4*N₂+8*n₁*N₁ ∧
      (∑ τ,|(X τ).ddd a|)≤2*M₃+4*N₃+24*n₁*N₂+32*n₁^2*N₁ := by
  intro X
  let d₁ := fun i τ=>degreeGateLogDenomD (Y τ i q).v (Y τ i q).d a
  let d₂ := fun i τ=>degreeGateLogDenomDD (Y τ i q).v (Y τ i q).d (Y τ i q).dd a
  let d₃ := fun i τ=>degreeGateLogDenomDDD (Y τ i q).v (Y τ i q).d (Y τ i q).dd (Y τ i q).ddd a
  have hd₁ (i : E) (hi : i∈[C.left e q,C.right e q]) : ∑ τ,|d₁ i τ|≤2*N₁ :=
    degree_gate_finite_mixed_denom_first univ (fun τ=>Y τ i q) a n₁ N₁ hn₁
      (fun τ _=>((hY i hi).2.2.2 τ).1) (fun τ _=>((hY i hi).2.2.2 τ).2.1) (hY i hi).1
  have hd₂ (i : E) (hi : i∈[C.left e q,C.right e q]) : ∑ τ,|d₂ i τ|≤2*N₂+4*n₁*N₁ :=
    degree_gate_finite_mixed_denom_second univ (fun τ=>Y τ i q) a n₁ n₂ N₁ N₂ hn₁ hn₂
      (fun τ _=>((hY i hi).2.2.2 τ).1) (fun τ _=>((hY i hi).2.2.2 τ).2.1)
      (fun τ _=>((hY i hi).2.2.2 τ).2.2.1) (hY i hi).1 (hY i hi).2.1
  have hd₃ (i : E) (hi : i∈[C.left e q,C.right e q]) : ∑ τ,|d₃ i τ|≤2*N₃+(12*n₁*N₂+16*n₁^2*N₁) :=
    degree_gate_finite_mixed_denom_third univ (fun τ=>Y τ i q) a n₁ n₂ n₃ N₁ N₂ N₃ hn₁ hn₂ hn₃
      (fun τ _=>((hY i hi).2.2.2 τ).1) (fun τ _=>((hY i hi).2.2.2 τ).2.1)
      (fun τ _=>((hY i hi).2.2.2 τ).2.2.1) (fun τ _=>((hY i hi).2.2.2 τ).2.2.2)
      (hY i hi).1 (hY i hi).2.1 (hY i hi).2.2.1
  refine ⟨?_,?_,?_⟩
  · have he (τ : T) : (X τ).d a=(Z τ (C.left e q)).d a+(Z τ (C.right e q)).d a+d₁ (C.left e q) τ+d₁ (C.right e q) τ :=
      degree_gate_signed_branch_first_profile C (Z τ) (Y τ) e q a
    simp_rw [he]
    exact (degree_gate_finite_mixed_profile_four univ _ _ _ _ M₁ (2*N₁) (hZ _).1 (hZ _).1
      (hd₁ _ (by simp)) (hd₁ _ (by simp))).trans_eq (by ring)
  · have he (τ : T) : (X τ).dd a=(Z τ (C.left e q)).dd a+(Z τ (C.right e q)).dd a+d₂ (C.left e q) τ+d₂ (C.right e q) τ := by
      dsimp [X]
      rw [degree_gate_signed_branch_second_profile]
      simp only [d₂,degreeGateJetCorrDD]
      ring
    simp_rw [he]
    exact (degree_gate_finite_mixed_profile_four univ _ _ _ _ M₂ (2*N₂+4*n₁*N₁) (hZ _).2.1 (hZ _).2.1
      (hd₂ _ (by simp)) (hd₂ _ (by simp))).trans_eq (by ring)
  · have he (τ : T) : (X τ).ddd a=(Z τ (C.left e q)).ddd a+(Z τ (C.right e q)).ddd a+d₃ (C.left e q) τ+d₃ (C.right e q) τ := by
      dsimp [X]
      rw [degree_gate_signed_branch_third_profile]
      simp only [d₃,degreeGateJetCorrDDD]
      ring
    simp_rw [he]
    exact (degree_gate_finite_mixed_profile_four univ _ _ _ _ M₃ (2*N₃+(12*n₁*N₂+16*n₁^2*N₁)) (hZ _).2.2 (hZ _).2.2
      (hd₃ _ (by simp)) (hd₃ _ (by simp))).trans_eq (by ring)

set_option maxHeartbeats 550000 in
theorem degree_gate_mixed_branch_profiles_two (C : Catalog (E:=E) (T:=T))
    (Z : T→E→DegreeGateParameterJet) (Y : T→E→T→DegreeGateParameterJet)
    (e : E) (q : T) (a n₁ n₂ M₁ M₂ N₁ N₂ : ℝ)
    (hn₁ : 0≤n₁) (hn₂ : 0≤n₂)
    (hZ : ∀ i,(∑ τ,|(Z τ i).d a|)≤M₁ ∧ (∑ τ,|(Z τ i).dd a|)≤M₂)
    (hY : ∀ i∈[C.left e q,C.right e q], (∑ τ,|(Y τ i q).d a|)≤N₁ ∧
      (∑ τ,|(Y τ i q).dd a|)≤N₂ ∧
      ∀ τ, (Y τ i q).v a≤1/2 ∧ |(Y τ i q).d a|≤n₁ ∧ |(Y τ i q).dd a|≤n₂) :
    let X := fun τ=>C.degreeGateParameterBranchExponent (Z τ) (Y τ) e q
    (∑ τ,|(X τ).d a|)≤2*M₁+4*N₁ ∧
      (∑ τ,|(X τ).dd a|)≤2*M₂+4*N₂+8*n₁*N₁ := by
  intro X
  let d₁ := fun i τ=>degreeGateLogDenomD (Y τ i q).v (Y τ i q).d a
  let d₂ := fun i τ=>degreeGateLogDenomDD (Y τ i q).v (Y τ i q).d (Y τ i q).dd a
  have hd₁ (i : E) (hi : i∈[C.left e q,C.right e q]) : ∑ τ,|d₁ i τ|≤2*N₁ :=
    degree_gate_finite_mixed_denom_first univ (fun τ=>Y τ i q) a n₁ N₁ hn₁
      (fun τ _=>((hY i hi).2.2 τ).1) (fun τ _=>((hY i hi).2.2 τ).2.1) (hY i hi).1
  have hd₂ (i : E) (hi : i∈[C.left e q,C.right e q]) : ∑ τ,|d₂ i τ|≤2*N₂+4*n₁*N₁ :=
    degree_gate_finite_mixed_denom_second univ (fun τ=>Y τ i q) a n₁ n₂ N₁ N₂ hn₁ hn₂
      (fun τ _=>((hY i hi).2.2 τ).1) (fun τ _=>((hY i hi).2.2 τ).2.1)
      (fun τ _=>((hY i hi).2.2 τ).2.2) (hY i hi).1 (hY i hi).2.1
  refine ⟨?_,?_⟩
  · have he (τ : T) : (X τ).d a=(Z τ (C.left e q)).d a+(Z τ (C.right e q)).d a+d₁ (C.left e q) τ+d₁ (C.right e q) τ :=
      degree_gate_signed_branch_first_profile C (Z τ) (Y τ) e q a
    simp_rw [he]
    exact (degree_gate_finite_mixed_profile_four univ _ _ _ _ M₁ (2*N₁) (hZ _).1 (hZ _).1
      (hd₁ _ (by simp)) (hd₁ _ (by simp))).trans_eq (by ring)
  · have he (τ : T) : (X τ).dd a=(Z τ (C.left e q)).dd a+(Z τ (C.right e q)).dd a+d₂ (C.left e q) τ+d₂ (C.right e q) τ := by
      dsimp [X]
      rw [degree_gate_signed_branch_second_profile]
      simp only [d₂,degreeGateJetCorrDD]
      ring
    simp_rw [he]
    exact (degree_gate_finite_mixed_profile_four univ _ _ _ _ M₂ (2*N₂+4*n₁*N₁) (hZ _).2 (hZ _).2
      (hd₂ _ (by simp)) (hd₂ _ (by simp))).trans_eq (by ring)

end
end JSP960.BookPrivateCavity
