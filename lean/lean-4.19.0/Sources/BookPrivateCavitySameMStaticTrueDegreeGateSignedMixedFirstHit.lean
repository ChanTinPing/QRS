module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedMixedFirstCatalogue
@[expose] public section

namespace JSP960.BookPrivateCavity
open Finset JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical BigOperators
noncomputable section
variable {E T : Type} [DecidableEq T] [Fintype T]

theorem degree_gate_signed_mixed_catalog_first_hit (C : Catalog (E:=E) (T:=T))
    (Z : T→E→DegreeGateParameterJet) (Y : T→E→T→DegreeGateParameterJet) (k : T→ℝ)
    (a h B K M N n : ℝ) (ha : 0≤a) (hh : 0<h) (hB : 0≤B) (hn : 0≤n)
    (e : E) (q : T)
    (hW : ∀ τ,C.degreeGateParameterWeight τ e q=DegreeGateParameterJet.affine 1 (-k τ))
    (hk : ∀ τ,0≤k τ ∧ a*k τ≤1)
    (hK : ∑ τ,k τ≤K)
    (hBase : ∀ τ,|Real.exp ((C.degreeGateParameterBranchExponent (Z τ) (Y τ) e q).v a)|≤B)
    (hZ : ∀ g,(∑ τ,|(Z τ g).d a|)≤M)
    (hY : ∀ g∈[C.left e q,C.right e q],
      (∑ τ,|(Y τ g q).d a|)≤N ∧
      ∀ τ,|(Y τ g q).d a|≤n ∧ (Y τ g q).v a≤1/2) :
    (∑ τ,|(C.degreeGateParameterBody τ (Z τ) (Y τ) h e q).d a|)≤(B/h)*(2*M+4*N+K) := by
  let v := fun τ=>Real.exp ((C.degreeGateParameterBranchExponent (Z τ) (Y τ) e q).v a)
  let l := fun τ=>(Z τ (C.left e q)).d a
  let r := fun τ=>(Z τ (C.right e q)).d a
  let p := fun g τ=>degreeGateLogDenomD (Y τ g q).v (Y τ g q).d a
  have hp (g : E) (hg : g∈[C.left e q,C.right e q]) : ∑ τ,|p g τ|≤2*N :=
    (degree_gate_mixed_bounded_divisor (univ:Finset T) (fun τ=>(Y τ g q).d a)
      (fun τ=>1-(Y τ g q).v a) N n hn (fun τ _=>by linarith [(hY g hg).2 τ |>.2])
      (hY g hg).1 (fun τ _=>(hY g hg).2 τ |>.1)).1
  have heq (τ : T) : (C.degreeGateParameterBody τ (Z τ) (Y τ) h e q).d a =
      v τ*((1-a*k τ)*(l τ+r τ+p (C.left e q) τ+p (C.right e q) τ)-k τ)/h := by
    rw [degree_gate_signed_child_first_exact C τ (Z τ) (Y τ) (fun _=>k τ) h a e q (hW τ)]
    rw [degree_gate_signed_branch_first_profile]
  simp_rw [heq]
  have H := degree_gate_signed_mixed_first_incidence (univ:Finset T) k v l r
    (p (C.left e q)) (p (C.right e q)) a h B K M (2*N) ha hh hB
    (fun τ _=>hk τ) (fun τ _=>hBase τ) hK (hZ _) (hZ _) (hp _ (by simp)) (hp _ (by simp))
  exact H.trans_eq (by ring)

end
end JSP960.BookPrivateCavity
