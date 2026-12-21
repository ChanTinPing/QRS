module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedMixedFirstRow
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedFirstExact
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedExponent
@[expose] public section

namespace JSP960.BookPrivateCavity
open Set Finset JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical BigOperators
noncomputable section
variable {E T : Type} [DecidableEq T] [Fintype T]

theorem degree_gate_signed_mixed_catalog_first_resource (C : Catalog (E:=E) (T:=T))
    (Z : T→E→DegreeGateParameterJet) (Y : T→E→T→DegreeGateParameterJet) (k : T→T→ℝ)
    (a h B D K M N m n : ℝ) (ha : 0≤a) (hh : 0<h)
    (hB : 0≤B) (hD : 0≤D) (hm : 0≤m) (hn : 0≤n) (e : E)
    (hW : ∀ τ q,q∈C.offers e→C.degreeGateParameterWeight τ e q=DegreeGateParameterJet.affine 1 (-k q τ))
    (hk : ∀ q∈C.offers e,∀ τ,0≤k q τ ∧ a*k q τ≤1)
    (hK : ∀ q∈C.offers e,∑ τ,k q τ≤K)
    (hBase : ∀ τ q,q∈C.offers e→
      |Real.exp ((C.degreeGateParameterFaceExponent (Z τ) (Y τ) e q).v a)|≤B ∧
      |Real.exp ((C.degreeGateParameterFaceExponent (Z τ) (Y τ) e q).v a)-1|≤D)
    (hZ : ∀ g,(∑ τ,|(Z τ g).d a|)≤M)
    (hZOrd : ∀ τ g,|(Z τ g).d a|≤m)
    (hY : ∀ q∈C.offers e,∀ g∈[e,C.left e q,C.right e q],
      (∑ τ,|(Y τ g q).d a|)≤N ∧
      ∀ τ,|(Y τ g q).d a|≤n ∧ (Y τ g q).v a≤1/2) :
    (∑ τ,|(C.degreeGateParameterLogForce τ (Z τ) (Y τ) h e).d a+
      ((∑ q∈C.offers e,((Z τ (C.left e q)).d a+(Z τ (C.right e q)).d a))/h)|) ≤
      (((C.offers e).card:ℝ)/h)*(2*D*M+2*m*a*B*K+6*B*N+B*K) := by
  let b := fun q τ=>Real.exp ((C.degreeGateParameterFaceExponent (Z τ) (Y τ) e q).v a)
  let l := fun q τ=>(Z τ (C.left e q)).d a
  let r := fun q τ=>(Z τ (C.right e q)).d a
  let p := fun g q τ=>degreeGateLogDenomD (Y τ g q).v (Y τ g q).d a
  have hp (q : T) (hq : q∈C.offers e) (g : E) (hg : g∈[e,C.left e q,C.right e q]) :
      ∑ τ,|p g q τ|≤2*N :=
    (degree_gate_mixed_bounded_divisor (univ:Finset T) (fun τ=>(Y τ g q).d a)
      (fun τ=>1-(Y τ g q).v a) N n hn (fun τ _=>by linarith [(hY q hq g hg).2 τ |>.2])
      (hY q hq g hg).1 (fun τ _=>(hY q hq g hg).2 τ |>.1)).1
  have H := degree_gate_signed_mixed_first_row (C.offers e) (univ:Finset T) k b l r
    (fun q τ=>p (C.left e q) q τ) (fun q τ=>p (C.right e q) q τ) (fun q τ=>p e q τ)
    a h B D K M (2*N) m ha hh hB hD hm (fun q hq τ _=>hk q hq τ)
    (fun q hq τ _=>hBase τ q hq) hK (fun q _=>hZ _) (fun q _=>hZ _)
    (fun q _ τ _=>hZOrd τ _) (fun q _ τ _=>hZOrd τ _)
    (fun q hq=>hp q hq _ (by simp)) (fun q hq=>hp q hq _ (by simp)) (fun q hq=>hp q hq _ (by simp))
  dsimp only at H
  have hE (τ : T) : (C.degreeGateParameterLogForce τ (Z τ) (Y τ) h e).d a =
    -(∑ q∈C.offers e,b q τ*((1-a*k q τ)*(l q τ+r q τ+p (C.left e q) q τ+p (C.right e q) q τ+p e q τ)-k q τ))/h :=
    by
      rw [degree_gate_signed_face_first_exact C τ (Z τ) (Y τ) (fun q=>k q τ) h a e (hW τ)]
      congr 2
      apply Finset.sum_congr rfl
      intro q _
      rw [degree_gate_signed_face_first_profile]
  simp_rw [hE,←add_div]
  convert H using 1
  · apply Finset.sum_congr rfl
    intro τ _
    congr 2
    dsimp [l,r]
    ring
  · ring

end
end JSP960.BookPrivateCavity
