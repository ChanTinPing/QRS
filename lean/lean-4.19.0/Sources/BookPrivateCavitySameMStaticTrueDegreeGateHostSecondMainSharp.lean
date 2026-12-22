module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedPhysicalSecondMain
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped Classical BigOperators
noncomputable section

/-- Put the pointwise bound on the larger-ℓ¹ child term, and sum
only over the smaller-mixed-ℓ¹ hit denominators. -/
theorem degree_gate_signed_incidence_square_replace_sharp {T : Type*}
    (A : Finset T) (u d : T→ℝ) (P J Q : ℝ) (hP : 0≤P) (hJ : 0≤J)
    (hu : ∀ t∈A,|u t|≤P) (hd : ∀ t∈A,|d t|≤J)
    (hQ : ∑ t∈A,|d t|≤Q) :
    |(∑ t∈A,(u t+d t)^2)-(∑ t∈A,(u t)^2)|≤(2*P+J)*Q := by
  rw [←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hPt (t : T) (ht : t∈A) :
      |(u t+d t)^2-(u t)^2|≤(2*P+J)*|d t| := by
    rw [show (u t+d t)^2-(u t)^2=(2*u t+d t)*d t by ring,abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    have h2 : |2*u t|≤2*P := by
      rw [abs_mul,abs_of_nonneg (show (0:ℝ)≤2 by norm_num)]
      exact mul_le_mul_of_nonneg_left (hu t ht) (by norm_num)
    exact (abs_add_le _ _).trans (add_le_add h2 (hd t ht))
  exact (sum_le_sum hPt).trans (by rw [←mul_sum]; exact mul_le_mul_of_nonneg_left hQ (by positivity))

theorem degree_gate_signed_second_main_from_gram_and_hit_sharp {T : Type*}
    (A : Finset T) (k x y z d : T→ℝ)
    (s Ex Ey Exy L H J Jrep K P Q : ℝ) (hJ : 0≤J) (hJrep : 0≤Jrep) (hP : 0≤P)
    (hk : ∀ t∈A,0≤k t) (hK : ∑ t∈A,k t≤K)
    (hdiagx : |(∑ t∈A,(x t)^2)-2*s^2|≤Ex)
    (hdiagy : |(∑ t∈A,(y t)^2)-2*s^2|≤Ey)
    (hcross : |∑ t∈A,x t*y t|≤Exy)
    (hlog : |(∑ t∈A,k t*(x t+y t))-2*s|≤L)
    (hhit : |(∑ t∈A,k t*z t)+4*s|≤H)
    (hdenom : ∀ t∈A,|d t-z t|≤Jrep)
    (hchildren : ∀ t∈A,|x t+y t|≤P)
    (hfull : ∑ t∈A,|d t|≤Q)
    (hpoint : ∀ t∈A,|d t|≤J) :
    |(∑ t∈A,(2*k t*(x t+y t+d t)-(x t+y t+d t)^2))+4*s+4*s^2|≤
      2*(L+H+Jrep*K)+(Ex+Ey+2*Exy)+(2*P+J)*Q := by
  let u := fun t=>x t+y t
  have hRep : |(∑ t∈A,k t*d t)-(∑ t∈A,k t*z t)|≤Jrep*K := by
    rw [←sum_sub_distrib]
    simp_rw [←mul_sub]
    have h := degree_gate_signed_product_mixed_bound A (fun t=>d t-z t) k Jrep hdenom
    have hc : ∑ t∈A,|k t|≤K := (sum_congr rfl fun t ht=>abs_of_nonneg (hk t ht)).trans_le hK
    simpa only [mul_comm] using h.trans (mul_le_mul_of_nonneg_left hc hJrep)
  have hSQ₀ := degree_gate_signed_child_square_from_gram A x y s Ex Ey Exy hdiagx hdiagy hcross
  have hSQ₁ := degree_gate_signed_incidence_square_replace_sharp A u d P J Q hP hJ hchildren hpoint hfull
  let W := fun t=>u t+d t
  have hLin : |(∑ t∈A,k t*W t)+2*s|≤L+H+Jrep*K := by
    have hEq : (∑ t∈A,k t*W t)+2*s =
      ((∑ t∈A,k t*u t)-2*s)+((∑ t∈A,k t*z t)+4*s)+
      ((∑ t∈A,k t*d t)-(∑ t∈A,k t*z t)) := by
      simp only [W,mul_add,sum_add_distrib]
      ring
    rw [hEq]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hlog hhit)) hRep)
  have hSQ : |(∑ t∈A,(W t)^2)-4*s^2|≤(Ex+Ey+2*Exy)+(2*P+J)*Q := by
    rw [show (∑ t∈A,(W t)^2)-4*s^2=
      ((∑ t∈A,(u t)^2)-4*s^2)+((∑ t∈A,(W t)^2)-(∑ t∈A,(u t)^2)) by ring]
    exact (abs_add_le _ _).trans (add_le_add hSQ₀ hSQ₁)
  change |(∑ t∈A,(2*k t*W t-(W t)^2))+4*s+4*s^2|≤_
  rw [show (∑ t∈A,(2*k t*W t-(W t)^2))+4*s+4*s^2=
    2*((∑ t∈A,k t*W t)+2*s)-((∑ t∈A,(W t)^2)-4*s^2) by
    simp only [sum_sub_distrib,mul_assoc,←mul_sum]; ring]
  refine (abs_sub _ _).trans (add_le_add (show |2*((∑ t∈A,k t*W t)+2*s)|≤2*(L+H+Jrep*K) from ?_) hSQ) |>.trans_eq (by ring)
  rw [abs_mul,abs_of_nonneg (show (0:ℝ)≤2 by norm_num)]
  exact mul_le_mul_of_nonneg_left hLin (by norm_num)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

namespace JSP960.BookPrivateCavity
open Finset JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

theorem degree_gate_physical_second_main_sharp (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) (Z : CutFace T→CutEdge g→DegreeGateParameterJet)
    (Y : CutFace T→CutEdge g→CutFace T→DegreeGateParameterJet)
    (e : CutEdge g) (q : CutFace T) (hq : q∈(physicalCatalog g T hw).offers e)
    (h s W R η P N E Elog : ℝ) (hh : 0<h) (hs : 0≤s)
    (hη : 0≤η) (_hN : 0≤N) (hJ : 0≤P) :
    let C := physicalCatalog g T hw
    let l := C.left e q
    let r := C.right e q
    let f := fun τ i=>(Z τ i).d 0
    let k := fun τ : CutFace T=>if degreeGateAttenuated e.1 q.1 τ.1 then (1:ℝ) else 0
    (∀ i, |((C.offers i).card:ℝ)/h-1|≤W ∧ ((C.offers i).card:ℝ)≤R)→
    (∀ i∈[l,r],∀ τ, |f τ i|≤P)→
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
      (E+E+2*E)+(2*(2*P)+6*P)*(6*N) := by
  intro C l r f k hRow hF hY hB hll hrr hlr hL hR hLR hRL X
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
  have hFM' (τ : CutFace T) (_ : τ∈(univ:Finset (CutFace T))) : |f τ l+f τ r|≤2*P :=
    ((abs_add_le _ _).trans (add_le_add (hF l (by simp) τ) (hF r (by simp) τ))).trans_eq (by ring)
  have h := degree_gate_signed_second_main_from_gram_and_hit_sharp univ k (fun τ=>f τ l)
    (fun τ=>f τ r) z d s E E E (4*Elog+4*P) (2*R*(3*(P*η))+4*s*(W+1/h))
    (6*P) (6*P*η) (2*R) (2*P) (6*N) (by positivity) (by positivity) (by positivity) (fun τ _=>hk τ) hCap
    hll hrr hlr hLog hHit (fun τ ht=>(hDen.1 τ ht).2) hFM' hDen.2 (fun τ ht=>(hDen.1 τ ht).1)
  have heq (τ : CutFace T) : (X τ).d 0=f τ l+f τ r+d τ := by
    rw [degree_gate_signed_face_first_profile]
    dsimp [f,d,l,r]
    ring
  simp_rw [heq]
  exact h

end
end JSP960.BookPrivateCavity
