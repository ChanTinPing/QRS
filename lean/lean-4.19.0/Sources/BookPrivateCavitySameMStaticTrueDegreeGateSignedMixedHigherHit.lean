module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedMixedBranchProfile
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedMixedHigherHitBase
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedBranchSecond
@[expose] public section

namespace JSP960.BookPrivateCavity
open Finset JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical BigOperators
noncomputable section
variable {E T : Type} [DecidableEq T] [Fintype T]

set_option maxHeartbeats 500000 in
theorem degree_gate_signed_mixed_catalog_second_hit (C : Catalog (E:=E) (T:=T))
    (Z : T→E→DegreeGateParameterJet) (Y : T→E→T→DegreeGateParameterJet) (k : T→ℝ)
    (a h B K m₁ n₁ n₂ M₁ M₂ N₁ N₂ : ℝ) (ha : 0≤a) (hh : 0<h)
    (hB : 0≤B) (hm₁ : 0≤m₁) (hn₁ : 0≤n₁) (hn₂ : 0≤n₂) (e : E) (q : T)
    (hW : ∀ τ,C.degreeGateParameterWeight τ e q=DegreeGateParameterJet.affine 1 (-k τ))
    (hk : ∀ τ,0≤k τ ∧ a*k τ≤1) (hK : ∑ τ,k τ≤K)
    (hBase : ∀ τ,|Real.exp ((C.degreeGateParameterBranchExponent (Z τ) (Y τ) e q).v a)|≤B)
    (hZ₀ : ∀ τ i,|(Z τ i).d a|≤m₁)
    (hZ : ∀ i,(∑ τ,|(Z τ i).d a|)≤M₁ ∧ (∑ τ,|(Z τ i).dd a|)≤M₂)
    (hY : ∀ i∈[C.left e q,C.right e q], (∑ τ,|(Y τ i q).d a|)≤N₁ ∧
      (∑ τ,|(Y τ i q).dd a|)≤N₂ ∧
      ∀ τ, (Y τ i q).v a≤1/2 ∧ |(Y τ i q).d a|≤n₁ ∧ |(Y τ i q).dd a|≤n₂) :
    (∑ τ,|(C.degreeGateParameterBody τ (Z τ) (Y τ) h e q).dd a|)≤
      (B/h)*(2*M₂+4*N₂+8*n₁*N₁+(2*m₁+4*n₁)*(2*M₁+4*N₁)+2*(2*m₁+4*n₁)*K) := by
  let X := fun τ=>C.degreeGateParameterBranchExponent (Z τ) (Y τ) e q
  let b := fun τ=>Real.exp ((X τ).v a)
  let x := fun τ=>(X τ).d a
  let y := fun τ=>(X τ).dd a
  have hX := degree_gate_mixed_branch_profiles_two C Z Y e q a n₁ n₂ M₁ M₂ N₁ N₂ hn₁ hn₂ hZ hY
  have hx (τ : T) : |x τ|≤2*m₁+4*n₁ :=
    degree_gate_signed_branch_first_bound C (Z τ) (Y τ) e q a m₁ n₁ hn₁ (hZ₀ τ)
      (fun i hi=>⟨((hY i hi).2.2 τ).2.1,((hY i hi).2.2 τ).1⟩)
  have HE := degree_gate_signed_second_exp_mixed (univ:Finset T) b k x y a B (2*m₁+4*n₁)
    (2*M₁+4*N₁) (2*M₂+4*N₂+8*n₁*N₁) K hB (by positivity) ha
    (fun τ _=>hBase τ) (fun τ _=>hk τ) (fun τ _=>hx τ) hX.1 hX.2 hK
  have he (τ : T) : (C.degreeGateParameterBody τ (Z τ) (Y τ) h e q).dd a
      =b τ*((1-a*k τ)*(y τ+(x τ)^2)-2*k τ*x τ)/h :=
    degree_gate_signed_child_second_exact C τ (Z τ) (Y τ) (fun _=>k τ) h a e q (hW τ)
  simp_rw [he,abs_div,abs_of_nonneg hh.le]
  rw [←Finset.sum_div]
  exact (div_le_div_of_nonneg_right HE hh.le).trans_eq (by ring)

set_option maxHeartbeats 500000 in
theorem degree_gate_signed_mixed_catalog_third_hit (C : Catalog (E:=E) (T:=T))
    (Z : T→E→DegreeGateParameterJet) (Y : T→E→T→DegreeGateParameterJet) (k : T→ℝ)
    (a h B K m₁ m₂ n₁ n₂ n₃ M₁ M₂ M₃ N₁ N₂ N₃ : ℝ) (ha : 0≤a) (hh : 0<h)
    (hB : 0≤B) (hm₁ : 0≤m₁) (hm₂ : 0≤m₂) (hn₁ : 0≤n₁) (hn₂ : 0≤n₂) (hn₃ : 0≤n₃)
    (e : E) (q : T)
    (hW : ∀ τ,C.degreeGateParameterWeight τ e q=DegreeGateParameterJet.affine 1 (-k τ))
    (hk : ∀ τ,0≤k τ ∧ a*k τ≤1) (hK : ∑ τ,k τ≤K)
    (hBase : ∀ τ,|Real.exp ((C.degreeGateParameterBranchExponent (Z τ) (Y τ) e q).v a)|≤B)
    (hZ₀ : ∀ τ i,|(Z τ i).d a|≤m₁ ∧ |(Z τ i).dd a|≤m₂)
    (hZ : ∀ i,(∑ τ,|(Z τ i).d a|)≤M₁ ∧ (∑ τ,|(Z τ i).dd a|)≤M₂ ∧ (∑ τ,|(Z τ i).ddd a|)≤M₃)
    (hY : ∀ i∈[C.left e q,C.right e q], (∑ τ,|(Y τ i q).d a|)≤N₁ ∧
      (∑ τ,|(Y τ i q).dd a|)≤N₂ ∧ (∑ τ,|(Y τ i q).ddd a|)≤N₃ ∧
      ∀ τ, (Y τ i q).v a≤1/2 ∧ |(Y τ i q).d a|≤n₁ ∧ |(Y τ i q).dd a|≤n₂ ∧ |(Y τ i q).ddd a|≤n₃) :
    let p := 2*m₁+4*n₁
    let u := 2*m₂+4*n₂+8*n₁^2
    let L := 2*M₁+4*N₁
    let U := 2*M₂+4*N₂+8*n₁*N₁
    (∑ τ,|(C.degreeGateParameterBody τ (Z τ) (Y τ) h e q).ddd a|)≤
      (B/h)*(2*M₃+4*N₃+24*n₁*N₂+32*n₁^2*N₁+3*p*U+p^2*L+3*(u+p^2)*K) := by
  intro p u L U
  let X := fun τ=>C.degreeGateParameterBranchExponent (Z τ) (Y τ) e q
  let b := fun τ=>Real.exp ((X τ).v a)
  let x := fun τ=>(X τ).d a
  let y := fun τ=>(X τ).dd a
  let z := fun τ=>(X τ).ddd a
  have hX := degree_gate_mixed_branch_profiles C Z Y e q a n₁ n₂ n₃ M₁ M₂ M₃ N₁ N₂ N₃ hn₁ hn₂ hn₃ hZ hY
  have hx (τ : T) : |x τ|≤p :=
    degree_gate_signed_branch_first_bound C (Z τ) (Y τ) e q a m₁ n₁ hn₁ (fun i=>(hZ₀ τ i).1)
      (fun i hi=>⟨((hY i hi).2.2.2 τ).2.1,((hY i hi).2.2.2 τ).1⟩)
  have hy (τ : T) : |y τ|≤u :=
    degree_gate_signed_branch_second_bound C (Z τ) (Y τ) e q a m₂ n₂ n₁ hn₂ hn₁ (fun i=>(hZ₀ τ i).2)
      (fun i hi=>⟨((hY i hi).2.2.2 τ).2.2.1,((hY i hi).2.2.2 τ).2.1,((hY i hi).2.2.2 τ).1⟩)
  have HE := degree_gate_signed_third_exp_mixed (univ:Finset T) b k x y z a B p u L U
    (2*M₃+4*N₃+24*n₁*N₂+32*n₁^2*N₁) K hB (by dsimp [p]; positivity) (by dsimp [u]; positivity) ha
    (fun τ _=>hBase τ) (fun τ _=>hk τ) (fun τ _=>hx τ) (fun τ _=>hy τ) hX.1 hX.2.1 hX.2.2 hK
  have he (τ : T) : (C.degreeGateParameterBody τ (Z τ) (Y τ) h e q).ddd a
      =b τ*((1-a*k τ)*(z τ+3*x τ*y τ+(x τ)^3)-3*k τ*(y τ+(x τ)^2))/h :=
    degree_gate_signed_child_third_exact C τ (Z τ) (Y τ) (fun _=>k τ) h a e q (hW τ)
  simp_rw [he,abs_div,abs_of_nonneg hh.le]
  rw [←Finset.sum_div]
  exact (div_le_div_of_nonneg_right HE hh.le).trans_eq (by ring)

end
end JSP960.BookPrivateCavity
