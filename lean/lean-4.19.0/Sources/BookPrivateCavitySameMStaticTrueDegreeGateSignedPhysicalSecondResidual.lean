module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedPhysicalSecondMain
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedZeroSecondActual
@[expose] public section

namespace JSP960.BookPrivateCavity
open Finset JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

theorem degree_gate_physical_second_candidate_finish (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) (Z : CutFace T→CutEdge g→DegreeGateParameterJet)
    (Y : CutFace T→CutEdge g→CutFace T→DegreeGateParameterJet)
    (e : CutEdge g) (q : CutFace T) (hq : q∈(physicalCatalog g T hw).offers e)
    (s P Q L R B D E M N : ℝ) (hP : 0≤P) (hB : 0≤B) (hD : 0≤D) (hM : 0≤M)
    (_hN : 0≤N) :
    let C := physicalCatalog g T hw
    let l := C.left e q
    let r := C.right e q
    let k := fun τ : CutFace T=>if degreeGateAttenuated e.1 q.1 τ.1 then (1:ℝ) else 0
    let X := fun τ=>C.degreeGateParameterFaceExponent (Z τ) (Y τ) e q
    (∀ τ,|Real.exp ((X τ).v 0)|≤B ∧ |Real.exp ((X τ).v 0)-1|≤D)→
    (∀ τ,|(X τ).d 0|≤P)→(∑ τ,|(X τ).d 0|)≤Q→
    (∀ i∈[l,r],(∑ τ,|(Z τ i).dd 0|)≤L ∧ ((C.offers i).card:ℝ)≤R)→
    (∀ i∈[l,r,e],(∑ τ,|(Y τ i q).d 0|)≤N ∧ (∑ τ,|(Y τ i q).dd 0|)≤M ∧
      ∀ τ,(Y τ i q).v 0≤1/2 ∧ |(Y τ i q).d 0|≤P ∧ |(Y τ i q).dd 0|≤M)→
    |(∑ τ,(2*k τ*(X τ).d 0-((X τ).d 0)^2))+4*s+4*s^2|≤E→
    |(∑ τ,C.degreeGateZeroSecondCandidate (Z τ) (Y τ) e q (k τ))+4*s+4*s^2|≤
      E+D*(2*P*(2*R)+P*Q+2*L)+B*(6*M+12*P*N) := by
  intro C l r k X hBase hU hMix hZ hY hMain
  let y (i : CutEdge g) (τ : CutFace T) := Y τ i q
  let c (i : CutEdge g) (τ : CutFace T) := degreeGateLogDenomDD (y i τ).v (y i τ).d (y i τ).dd 0
  let p := fun τ=>c l τ+c r τ+c e τ
  have hDen (i : CutEdge g) (hi : i∈[l,r,e]) : ∑ τ,|c i τ|≤2*M+4*P*N := by
    exact degree_gate_finite_mixed_denom_second univ (y i) 0 P M N M hP hM
      (fun τ _=>((hY i hi).2.2 τ).1) (fun τ _=>((hY i hi).2.2 τ).2.1)
      (fun τ _=>((hY i hi).2.2 τ).2.2) (hY i hi).1 (hY i hi).2.1
  have hDen' : ∑ τ,|p τ|≤6*M+12*P*N := by
    exact (degree_gate_finite_sum_abs_add univ _ _
      (degree_gate_finite_sum_abs_add univ _ _ (hDen l (by simp)) (hDen r (by simp)))
      (hDen e (by simp))).trans_eq (by ring)
  have hk (τ : CutFace T) : 0≤k τ := by dsimp [k]; split_ifs <;> norm_num
  have hCap : ∑ τ,k τ≤2*R := (degree_gate_physical_signed_gate_column g T hw e q hq).trans
    ((add_le_add (hZ l (by simp)).2 (hZ r (by simp)).2).trans_eq (by ring))
  let v := fun τ=>Real.exp ((X τ).v 0)
  let x := fun τ=>(X τ).d 0
  let f := fun τ=>(Z τ l).dd 0
  let g' := fun τ=>(Z τ r).dd 0
  have H := degree_gate_signed_second_candidate_residual univ v k x f g' p B D P L Q (2*R)
    (6*M+12*P*N) E hD hB hP (fun τ _=>⟨(hBase τ).2,(hBase τ).1⟩)
    (fun τ _=>hk τ) hCap (fun τ _=>hU τ) hMix (hZ l (by simp)).1 (hZ r (by simp)).1 hDen' s hMain
  have hEq (τ : CutFace T) : C.degreeGateZeroSecondCandidate (Z τ) (Y τ) e q (k τ)=
      v τ*(2*k τ*x τ-(x τ)^2-f τ-g' τ-p τ)+f τ+g' τ := by
    unfold Catalog.degreeGateZeroSecondCandidate
    have hX : (X τ).dd 0=f τ+g' τ+p τ := by
      unfold X
      rw [degree_gate_signed_face_second_profile]
      dsimp [f,g',p,c,y,l,r,degreeGateJetCorrDD]
      ring
    change v τ*(2*k τ*x τ-(x τ)^2-(X τ).dd 0)+f τ+g' τ=_
    rw [hX]
    ring
  simp_rw [hEq]
  exact H

end
end JSP960.BookPrivateCavity
