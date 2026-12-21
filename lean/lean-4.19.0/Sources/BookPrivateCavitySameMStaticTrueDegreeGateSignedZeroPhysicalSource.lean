module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedZeroSourceAlgebra
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedTypedFirstDirect
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedFirstExact
@[expose] public section

namespace JSP960.BookPrivateCavity
open Finset JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

set_option maxHeartbeats 700000 in
theorem degree_gate_physical_zero_first_source (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) (τ : CutFace T)
    (Z : CutEdge g→DegreeGateParameterJet) (Y : CutEdge g→CutFace T→DegreeGateParameterJet)
    (h s D δ M N J R : ℝ) (hh : 0<h) (hD : 0≤D) (hδ : 0≤δ) (hN : 0≤N) (e : CutEdge g) :
    let C := physicalCatalog g T hw
    let H := degree_gate_physical_catalog_incident g T hw
    let A := (C.degreeGateIncidence H).transition h
    let w : CutEdge g→ℝ := fun e=>degreeGateIncWeight τ.1 e.1
    let k : CutEdge g→CutFace T→ℝ := fun i q=>if degreeGateAttenuated i.1 q.1 τ.1 then 1 else 0
    (∀ q∈C.offers e,|Real.exp ((C.degreeGateParameterFaceExponent Z Y e q).v 0)-1|≤D)→
    (∀ i,|(Z i).d 0|≤M)→
    (∀ i q,q∈C.offers i→|(Y i q).d 0|≤N ∧ |(Y i q).v 0|≤δ ∧ (Y i q).v 0 ≤1/2)→
    (∀ i q,q∈C.offers i→|(Y i q).d 0+s*k i q/h|≤J)→
    |(∑ q∈C.offers e,(s/h)*(k e q+k (C.left e q) q+k (C.right e q) q))-2*s*w e|≤R →
    |(C.degreeGateParameterLogForce τ Z Y h e).d 0+
        A (fun i=>(Z i).d 0) e-(A w e+((2/h)*(s-1))*w e)| ≤
      (D*3+((C.offers e).card:ℝ)*(D*(2*M+6*N)+6*N*δ+3*J)+R)/h := by
  intro C H A w k hBase hZ hY hJ hRow
  let v := fun q=>Real.exp ((C.degreeGateParameterFaceExponent Z Y e q).v 0)
  let x := fun q=>(Z (C.left e q)).d 0+(Z (C.right e q)).d 0
  let u := fun i q=>degreeGateLogDenomD (Y i q).v (Y i q).d 0
  let p := fun q=>u (C.left e q) q+u (C.right e q) q+u e q
  let y := fun q=>(Y (C.left e q) q).d 0+(Y (C.right e q) q).d 0+(Y e q).d 0
  let l := fun q=>k e q+k (C.left e q) q+k (C.right e q) q
  have hg (i : CutEdge g) (q : CutFace T) (hq : q∈C.offers i) : |u i q|≤2*N :=
    degree_gate_jet_denom_first_bound (Y i q) 0 N hN (hY i q hq).1 (hY i q hq).2.2
  have hδYZ (i : CutEdge g) (q : CutFace T) (hq : q∈C.offers i) : |(Y i q).d 0-u i q|≤2*N*δ :=
    degree_gate_zero_denom_delta (Y i q) 0 N δ hN hδ (hY i q hq).2.2 (hY i q hq).2.1 (hY i q hq).1
  have ht (a b c B : ℝ) (ha : |a|≤B) (hb : |b|≤B) (hc : |c|≤B) :
      |a+b+c|≤3*B :=
    ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ha hb)) hc)).trans_eq (by ring)
  have hp (q : CutFace T) (hq : q∈C.offers e) : |p q|≤6*N :=
    (ht _ _ _ (2*N) (hg _ q (H e q hq).1) (hg _ q (H e q hq).2) (hg e q hq)).trans_eq (by ring)
  have hDiff (q : CutFace T) (hq : q∈C.offers e) : |y q-p q|≤6*N*δ := by
    have he : y q-p q=
        ((Y (C.left e q) q).d 0-u (C.left e q) q)+
        ((Y (C.right e q) q).d 0-u (C.right e q) q)+((Y e q).d 0-u e q) := by dsimp [p,y]; ring
    rw [he]
    exact (ht _ _ _ (2*N*δ) (hδYZ _ q (H e q hq).1) (hδYZ _ q (H e q hq).2) (hδYZ e q hq)).trans_eq (by ring)
  have hy (q : CutFace T) (hq : q∈C.offers e) : |y q+(s/h)*l q|≤3*J := by
    have he : y q+(s/h)*l q=
        ((Y (C.left e q) q).d 0+s*k (C.left e q) q/h)+
        ((Y (C.right e q) q).d 0+s*k (C.right e q) q/h)+((Y e q).d 0+s*k e q/h) := by dsimp [l,y]; ring
    rw [he]
    exact ht _ _ _ J (hJ _ q (H e q hq).1) (hJ _ q (H e q hq).2) (hJ e q hq)
  have hk (q : CutFace T) : 0≤k e q := by dsimp [k]; split_ifs <;> norm_num
  have hX (q : CutFace T) : |x q|≤2*M :=
    ((abs_add_le _ _).trans (add_le_add (hZ _) (hZ _))).trans_eq (by ring)
  have hSum := degree_gate_zero_source_row_sum (C.offers e) v (k e) x p y l
    D (2*M) (6*N) (6*N*δ) (3*J) s h 3 (w e) R hh hD hBase (fun q _=>hk q)
    (degree_gate_physical_signed_gate_roster g T hw τ e) (fun q _=>hX q) hp hDiff hy hRow
  have hForce : (C.degreeGateParameterLogForce τ Z Y h e).d 0=
      (∑ q∈C.offers e,v q*(k e q-x q-p q))/h := by
    rw [degree_gate_signed_face_first_exact C τ Z Y (k e) h 0 e
      (fun q hq=>degree_gate_physical_weight_is_affine g T hw τ e q hq)]
    rw [←Finset.sum_neg_distrib]
    congr 2
    funext q
    rw [degree_gate_signed_face_first_profile]
    dsimp [v,x,p,u]
    ring
  have hLin : A (fun i=>(Z i).d 0) e=(∑ q∈C.offers e,x q)/h := by
    unfold A
    rw [PrivateIncidence.transition_apply,degree_gate_incidence_sum]
    change (∑ q∈(C.offers e).attach,x q.1)/h=_
    rw [sum_attach (C.offers e) x]
  have hDirect : (∑ q∈C.offers e,k e q)/h=A w e-(2/h)*w e :=
    degree_gate_signed_physical_direct_first g T hw τ e h
  rw [hForce,hLin]
  have hEq : (∑ q∈C.offers e,v q*(k e q-x q-p q))/h+(∑ q∈C.offers e,x q)/h-
      (A w e+((2/h)*(s-1))*w e) =
      (∑ q∈C.offers e,(v q*(k e q-x q-p q)+x q-k e q))/h-2*s*w e/h := by
    simp only [sum_sub_distrib,sum_add_distrib,sub_div,add_div]
    rw [hDirect]
    ring
  rw [hEq]
  exact hSum

end
end JSP960.BookPrivateCavity
