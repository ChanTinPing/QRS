module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedSecondMain
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedSecondDenoms
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedKernelSubstitution
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedPhysicalColumnK
@[expose] public section

namespace JSP960.BookPrivateCavity
open Finset JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

theorem degree_gate_physical_second_main (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) (Z : CutFace T→CutEdge g→DegreeGateParameterJet)
    (Y : CutFace T→CutEdge g→CutFace T→DegreeGateParameterJet)
    (e : CutEdge g) (q : CutFace T) (hq : q∈(physicalCatalog g T hw).offers e)
    (h s W R η P N M E Elog : ℝ) (hh : 0<h) (hs : 0≤s)
    (hη : 0≤η) (_hN : 0≤N) (hJ : 0≤P) :
    let C := physicalCatalog g T hw
    let l := C.left e q
    let r := C.right e q
    let f := fun τ i=>(Z τ i).d 0
    let k := fun τ : CutFace T=>if degreeGateAttenuated e.1 q.1 τ.1 then (1:ℝ) else 0
    (∀ i, |((C.offers i).card:ℝ)/h-1|≤W ∧ ((C.offers i).card:ℝ)≤R)→
    (∀ i∈[l,r],∀ τ, |f τ i|≤P)→(∀ i∈[l,r],∑ τ,|f τ i|≤M)→
    (∀ i∈[l,r,e],(∑ τ,|(Y τ i q).d 0|)≤N)→
    (∀ i∈[l,r,e],∀ τ, |(Y τ i q).v 0|≤η ∧ (Y τ i q).v 0≤1/2 ∧
      |(Y τ i q).d 0|≤P ∧
      |(Y τ i q).d 0+(s/h)*(if degreeGateAttenuated i.1 q.1 τ.1 then 1 else 0)|≤P*η)→
    |(∑ τ,(f τ l)^2)-2*s^2|≤E→|(∑ τ,(f τ r)^2)-2*s^2|≤E→|∑ τ,f τ l*f τ r|≤E→
    |∑ τ,degreeGateIncWeight τ.1 l.1*f τ l|≤Elog→|∑ τ,degreeGateIncWeight τ.1 r.1*f τ r|≤Elog→
    |(∑ τ,degreeGateIncWeight τ.1 l.1*f τ r)-s|≤Elog→|(∑ τ,degreeGateIncWeight τ.1 r.1*f τ l)-s|≤Elog→
    let X := fun τ=>C.degreeGateParameterFaceExponent (Z τ) (Y τ) e q
    |(∑ τ,(2*k τ*(X τ).d 0-((X τ).d 0)^2))+4*s+4*s^2|≤
      2*((4*Elog+4*P)+(2*R*(3*(P*η))+4*s*(W+1/h))+(6*P*η)*(2*R))+
      (E+E+2*E)+(6*P)*(2*(2*M)+6*N) := by
  intro C l r f k hRow hF hFM hY hB hll hrr hlr hL hR hLR hRL X
  let d := fun τ=>degreeGateLogDenomD (Y τ l q).v (Y τ l q).d 0+
    degreeGateLogDenomD (Y τ r q).v (Y τ r q).d 0+degreeGateLogDenomD (Y τ e q).v (Y τ e q).d 0
  let z := fun τ=>(Y τ l q).d 0+(Y τ r q).d 0+(Y τ e q).d 0
  let a := fun (i : CutEdge g) (τ : CutFace T)=>if degreeGateAttenuated (Subtype.val i) q.1 (Subtype.val τ) then (1:ℝ) else 0
  let j := fun τ=>a l τ+a r τ+a e τ
  have hk (τ : CutFace T) : 0≤k τ := by dsimp [k]; split_ifs <;> norm_num
  have hCap : ∑ τ,k τ≤2*R := (degree_gate_physical_signed_gate_column g T hw e q hq).trans
    ((add_le_add (hRow l).2 (hRow r).2).trans_eq (by ring))
  have hkExact : (∑ τ,k τ*j τ)=2*(((C.offers l).card:ℝ)+(C.offers r).card-2) := by
    have H := degree_gate_physical_exact_parent_count g T hw e q hq
    refine (sum_congr rfl (fun τ _=>?_)).trans H
    dsimp [k,j,a]
    ring
  have hInd (τ : CutFace T) : |z τ+(s/h)*j τ|≤3*(P*η) := by
    have heq : z τ+(s/h)*j τ =
        ((Y τ l q).d 0+(s/h)*a l τ)+((Y τ r q).d 0+(s/h)*a r τ)+((Y τ e q).d 0+(s/h)*a e τ) := by
      dsimp [z,j]; ring
    rw [heq]
    exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      (hB l (by simp) τ).2.2.2 (hB r (by simp) τ).2.2.2)) (hB e (by simp) τ).2.2.2)).trans_eq (by ring)
  have hHit := degree_gate_signed_restricted_hit_profile univ k j z h s W (3*(P*η)) (2*R)
    ((C.offers l).card:ℝ) ((C.offers r).card:ℝ) hh hs (by positivity)
    (fun τ _=>hk τ) hCap hkExact (hRow l).1 (hRow r).1 (fun τ _=>hInd τ)
  have hLog := degree_gate_physical_first_log_signed_children g T hw e q hq f s Elog P hL hR hLR hRL
    (hF l (by simp) q) (hF r (by simp) q)
  have hDen := degree_gate_first_three_denom_profiles univ (fun τ=>Y τ l q) (fun τ=>Y τ r q)
    (fun τ=>Y τ e q) 0 P N η hJ hη
    (fun τ _=>⟨(hB l (by simp) τ).1,(hB r (by simp) τ).1,(hB e (by simp) τ).1,
      (hB l (by simp) τ).2.1,(hB r (by simp) τ).2.1,(hB e (by simp) τ).2.1⟩)
    (fun τ _=>⟨(hB l (by simp) τ).2.2.1,(hB r (by simp) τ).2.2.1,(hB e (by simp) τ).2.2.1⟩)
    (hY l (by simp)) (hY r (by simp)) (hY e (by simp))
  have hFM' : ∑ τ,|f τ l+f τ r|≤2*M :=
    (degree_gate_finite_sum_abs_add univ _ _ (hFM l (by simp)) (hFM r (by simp))).trans_eq (by ring)
  have h := degree_gate_signed_second_main_from_gram_and_hit univ k (fun τ=>f τ l)
    (fun τ=>f τ r) z d s E E E (4*Elog+4*P) (2*R*(3*(P*η))+4*s*(W+1/h))
    (6*P) (6*P*η) (2*R) (2*M) (6*N) (by positivity) (by positivity) (fun τ _=>hk τ) hCap
    hll hrr hlr hLog hHit (fun τ ht=>(hDen.1 τ ht).2) hFM' hDen.2 (fun τ ht=>(hDen.1 τ ht).1)
  have heq (τ : CutFace T) : (X τ).d 0=f τ l+f τ r+d τ := by
    rw [degree_gate_signed_face_first_profile]
    dsimp [f,d,l,r]
    ring
  simp_rw [heq]
  exact h

end
end JSP960.BookPrivateCavity
