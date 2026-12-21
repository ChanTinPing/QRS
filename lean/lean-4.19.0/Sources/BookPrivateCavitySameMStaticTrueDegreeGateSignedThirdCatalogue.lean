module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedHigherRow
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedFaceBounds
@[expose] public section

namespace JSP960.BookPrivateCavity
open Set Finset JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical BigOperators
noncomputable section
variable {E T : Type} [DecidableEq T]

theorem degree_gate_signed_catalog_third_resource (C : Catalog (E:=E) (T:=T)) (τ : T)
    (Z : E→DegreeGateParameterJet) (Y : E→T→DegreeGateParameterJet) (k : T→ℝ)
    (a h M N B D K P Q P₂ Q₂ : ℝ) (ha : 0≤a) (hh : 0<h)
    (hM : 0≤M) (hN : 0≤N) (hB : 0≤B) (hP : 0≤P) (hQ : 0≤Q) (hP₂ : 0≤P₂) (hQ₂ : 0≤Q₂) (e : E)
    (hW : ∀ q∈C.offers e,C.degreeGateParameterWeight τ e q=DegreeGateParameterJet.affine 1 (-k q))
    (hk : ∀ q∈C.offers e,0≤k q ∧ a*k q≤1) (hK : ∑ q∈C.offers e,k q≤K)
    (hBase : ∀ q∈C.offers e,
      |Real.exp ((C.degreeGateParameterFaceExponent Z Y e q).v a)|≤B ∧
      |Real.exp ((C.degreeGateParameterFaceExponent Z Y e q).v a)-1|≤D)
    (hZ : ∀ g,|(Z g).ddd a|≤M ∧ |(Z g).dd a|≤P₂ ∧ |(Z g).d a|≤P)
    (hY : ∀ q∈C.offers e,∀ g∈[e,C.left e q,C.right e q],
        |(Y g q).ddd a|≤N ∧ |(Y g q).dd a|≤Q₂ ∧ |(Y g q).d a|≤Q ∧ (Y g q).v a≤1/2) :
    let W := 2*P+6*Q
    let W₂ := 2*P₂+6*Q₂+12*Q^2
    |(C.degreeGateParameterLogForce τ Z Y h e).ddd a+
      ((∑ q∈C.offers e,((Z (C.left e q)).ddd a+(Z (C.right e q)).ddd a))/h)| ≤
      ((2*M)*(((C.offers e).card:ℝ)*D+a*K)+6*N*B*((C.offers e).card:ℝ)+
        B*(((C.offers e).card:ℝ)*(36*Q*Q₂+48*Q^3+3*W*W₂+W^3)+3*(W₂+W^2)*K))/h := by
  intro W W₂
  let X := C.degreeGateParameterFaceExponent Z Y e
  let b := fun q=>Real.exp ((X q).v a)
  let l := fun q=>(Z (C.left e q)).ddd a
  let r := fun q=>(Z (C.right e q)).ddd a
  let p := fun g q=>degreeGateJetLinearDDD (Y g q) a
  let c := fun g q=>degreeGateJetCorrDDD (Y g q) a
  have hp (q : T) (hq : q∈C.offers e) (g : E) (hg : g∈[e,C.left e q,C.right e q]) : |p g q|≤2*N :=
    degree_gate_jet_denom_linear_bound _ _ _ _ hN (hY q hq g hg).1 (hY q hq g hg).2.2.2
  have hc (q : T) (hq : q∈C.offers e) (g : E) (hg : g∈[e,C.left e q,C.right e q]) : |c g q|≤12*Q*Q₂+16*Q^3 :=
    degree_gate_jet_denom_third_correction _ _ _ _ hQ hQ₂ (hY q hq g hg).2.2.1 (hY q hq g hg).2.1 (hY q hq g hg).2.2.2
  let corr := fun q=>c (C.left e q) q+c (C.right e q) q+c e q
  have hC (q : T) (hq : q∈C.offers e) : |corr q|≤36*Q*Q₂+48*Q^3 := by
    unfold corr
    exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add (hc q hq _ (by simp)) (hc q hq _ (by simp)))) (hc q hq _ (by simp)))).trans_eq (by ring)
  have hX (q : T) (hq : q∈C.offers e) : |(X q).d a|≤W :=
    degree_gate_signed_face_first_bound C Z Y e q a P Q hQ (fun g=>(hZ g).2.2)
      (fun g hg=>(hY q hq g hg).2.2)
  have hX₂ (q : T) (hq : q∈C.offers e) : |(X q).dd a|≤W₂ :=
    degree_gate_signed_face_second_bound C Z Y e q a P₂ Q₂ Q hQ₂ hQ (fun g=>(hZ g).2.1)
      (fun g hg=>(hY q hq g hg).2)
  have Hrow := degree_gate_signed_third_row (C.offers e) k b l r (fun q=>p (C.left e q) q)
    (fun q=>p (C.right e q) q) (fun q=>p e q) (fun q=>(X q).d a) (fun q=>(X q).dd a) corr
    a h M (2*N) B D K W W₂ (36*Q*Q₂+48*Q^3) ha hh hM (by positivity) hB (by dsimp [W]; positivity)
    (by dsimp [W₂]; positivity)
    hk hBase hK (fun q _=>(hZ _).1) (fun q _=>(hZ _).1)
    (fun q hq=>hp q hq _ (by simp)) (fun q hq=>hp q hq _ (by simp))
    (fun q hq=>hp q hq _ (by simp)) hX hX₂ hC
  have hProfile (q : T) : (X q).ddd a = l q+r q+p (C.left e q) q+p (C.right e q) q+p e q+corr q :=
    degree_gate_signed_face_third_profile C Z Y e q a
  rw [degree_gate_signed_face_third_exact C τ Z Y k h a e hW]
  dsimp only at Hrow
  simp_rw [←hProfile] at Hrow
  rw [←add_div]
  convert Hrow using 1
  · congr 2
    ring
  · ring

end
end JSP960.BookPrivateCavity
