module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedHigherIncidence
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedBranchSecond
@[expose] public section

namespace JSP960.BookPrivateCavity
open Set Finset JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical BigOperators
noncomputable section
variable {E T : Type} [DecidableEq T]

theorem degree_gate_signed_catalog_second_hit (C : Catalog (E:=E) (T:=T)) (τ : T)
    (Z : E→DegreeGateParameterJet) (Y : E→T→DegreeGateParameterJet) (k : T→ℝ)
    (a h M N B P Q : ℝ) (ha : 0≤a) (hh : 0<h) (hN : 0≤N) (hB : 0≤B)
    (hP : 0≤P) (hQ : 0≤Q) (e : E) (q : T)
    (hW : C.degreeGateParameterWeight τ e q=DegreeGateParameterJet.affine 1 (-k q))
    (hk : 0≤k q) (hk' : a*k q≤1)
    (hBase : |Real.exp ((C.degreeGateParameterBranchExponent Z Y e q).v a)|≤B)
    (hZ : ∀ g,|(Z g).dd a|≤M ∧ |(Z g).d a|≤P)
    (hY : ∀ g∈[C.left e q,C.right e q],|(Y g q).dd a|≤N ∧ |(Y g q).d a|≤Q ∧ (Y g q).v a≤1/2) :
    let W₁ := 2*P+4*Q
    |(C.degreeGateParameterBody τ Z Y h e q).dd a|≤
      (B*(2*M+4*N)+B*(8*Q^2+W₁^2+2*W₁*k q))/h := by
  intro W₁
  let X := C.degreeGateParameterBranchExponent Z Y e
  let v := Real.exp ((X q).v a)
  let l := C.left e q
  let r := C.right e q
  let p := fun g=>degreeGateJetLinearDD (Y g q) a
  let c := fun g=>degreeGateJetCorrDD (Y g q) a
  let corr := c l+c r
  have hp (g : E) (hg : g∈[l,r]) : |p g|≤2*N :=
    degree_gate_jet_denom_linear_bound _ _ _ _ hN (hY g hg).1 (hY g hg).2.2
  have hc (g : E) (hg : g∈[l,r]) : |c g|≤4*Q^2 :=
    degree_gate_jet_denom_second_correction _ _ _ hQ (hY g hg).2.1 (hY g hg).2.2
  have hC : |corr|≤8*Q^2 :=
    ((abs_add_le _ _).trans (add_le_add (hc l (by simp)) (hc r (by simp)))).trans_eq (by ring)
  have hW₁ : 0≤W₁ := by dsimp [W₁]; positivity
  have hX : |(X q).d a|≤W₁ :=
    degree_gate_signed_branch_first_bound C Z Y e q a P Q hQ (fun g=>(hZ g).2)
      (fun g hg=>(hY g hg).2)
  let F := v*((1-a*k q)*(corr+((X q).d a)^2)-2*k q*(X q).d a)
  have hF : |F|≤B*(8*Q^2+W₁^2+2*W₁*k q) :=
    degree_gate_signed_second_incidence_source v (k q) ((X q).d a) corr a B W₁ _ ha hB hW₁ hk hk'
      hBase hX hC
  have hEst := degree_gate_signed_incidence_with_source v (k q) ((Z l).dd a) ((Z r).dd a) (p l) (p r) F
    a h M (2*N) B _ ha hh hB hk hk' hBase (hZ l).1 (hZ r).1 (hp l (by simp)) (hp r (by simp)) hF
  rw [degree_gate_signed_child_second_exact C τ Z Y k h a e q hW]
  have hProfile : (X q).dd a=(Z l).dd a+(Z r).dd a+p l+p r+corr :=
    degree_gate_signed_branch_second_profile C Z Y e q a
  rw [hProfile]
  convert hEst using 1
  · congr 1
    dsimp only [F,v]
    ring
  · ring

theorem degree_gate_signed_catalog_third_hit (C : Catalog (E:=E) (T:=T)) (τ : T)
    (Z : E→DegreeGateParameterJet) (Y : E→T→DegreeGateParameterJet) (k : T→ℝ)
    (a h M N B P Q P₂ Q₂ : ℝ) (ha : 0≤a) (hh : 0<h) (hN : 0≤N) (hB : 0≤B)
    (hP : 0≤P) (hQ : 0≤Q) (hP₂ : 0≤P₂) (hQ₂ : 0≤Q₂) (e : E) (q : T)
    (hW : C.degreeGateParameterWeight τ e q=DegreeGateParameterJet.affine 1 (-k q))
    (hk : 0≤k q) (hk' : a*k q≤1)
    (hBase : |Real.exp ((C.degreeGateParameterBranchExponent Z Y e q).v a)|≤B)
    (hZ : ∀ g,|(Z g).ddd a|≤M ∧ |(Z g).dd a|≤P₂ ∧ |(Z g).d a|≤P)
    (hY : ∀ g∈[C.left e q,C.right e q],|(Y g q).ddd a|≤N ∧ |(Y g q).dd a|≤Q₂ ∧ |(Y g q).d a|≤Q ∧ (Y g q).v a≤1/2) :
    let W₁ := 2*P+4*Q
    let W₂ := 2*P₂+4*Q₂+8*Q^2
    |(C.degreeGateParameterBody τ Z Y h e q).ddd a|≤
      (B*(2*M+4*N)+B*(24*Q*Q₂+32*Q^3+3*W₁*W₂+W₁^3+3*(W₂+W₁^2)*k q))/h := by
  intro W₁ W₂
  let X := C.degreeGateParameterBranchExponent Z Y e
  let v := Real.exp ((X q).v a)
  let l := C.left e q
  let r := C.right e q
  let p := fun g=>degreeGateJetLinearDDD (Y g q) a
  let c := fun g=>degreeGateJetCorrDDD (Y g q) a
  let corr := c l+c r
  have hp (g : E) (hg : g∈[l,r]) : |p g|≤2*N :=
    degree_gate_jet_denom_linear_bound _ _ _ _ hN (hY g hg).1 (hY g hg).2.2.2
  have hc (g : E) (hg : g∈[l,r]) : |c g|≤12*Q*Q₂+16*Q^3 :=
    degree_gate_jet_denom_third_correction _ _ _ _ hQ hQ₂ (hY g hg).2.2.1 (hY g hg).2.1 (hY g hg).2.2.2
  have hC : |corr|≤24*Q*Q₂+32*Q^3 :=
    ((abs_add_le _ _).trans (add_le_add (hc l (by simp)) (hc r (by simp)))).trans_eq (by ring)
  have hW₁ : 0≤W₁ := by dsimp [W₁]; positivity
  have hX : |(X q).d a|≤W₁ :=
    degree_gate_signed_branch_first_bound C Z Y e q a P Q hQ (fun g=>(hZ g).2.2)
      (fun g hg=>(hY g hg).2.2)
  have hW₂ : 0≤W₂ := by dsimp [W₂]; positivity
  have hX₂ : |(X q).dd a|≤W₂ :=
    degree_gate_signed_branch_second_bound C Z Y e q a P₂ Q₂ Q hQ₂ hQ (fun g=>(hZ g).2.1)
      (fun g hg=>(hY g hg).2)
  let F := v*((1-a*k q)*(corr+3*(X q).d a*(X q).dd a+((X q).d a)^3)-3*k q*((X q).dd a+((X q).d a)^2))
  have hF : |F|≤B*(24*Q*Q₂+32*Q^3+3*W₁*W₂+W₁^3+3*(W₂+W₁^2)*k q) :=
    degree_gate_signed_third_incidence_source v (k q) ((X q).d a) ((X q).dd a) corr a B W₁ W₂ _ ha hB hW₁ hW₂ hk hk'
      hBase hX hX₂ hC
  have hEst := degree_gate_signed_incidence_with_source v (k q) ((Z l).ddd a) ((Z r).ddd a) (p l) (p r) F
    a h M (2*N) B _ ha hh hB hk hk' hBase (hZ l).1 (hZ r).1 (hp l (by simp)) (hp r (by simp)) hF
  rw [degree_gate_signed_child_third_exact C τ Z Y k h a e q hW]
  have hProfile : (X q).ddd a=(Z l).ddd a+(Z r).ddd a+p l+p r+corr :=
    degree_gate_signed_branch_third_profile C Z Y e q a
  rw [hProfile]
  convert hEst using 1
  · congr 1
    dsimp only [F,v]
    ring
  · ring

end
end JSP960.BookPrivateCavity
