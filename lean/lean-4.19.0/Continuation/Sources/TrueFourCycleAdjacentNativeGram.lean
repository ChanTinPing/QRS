module

public import TrueFourCyclePrefixSignedGradientWeighted
public import TrueFourCycleAdjacentGroupedBridge
@[expose] public section

/-! All passive C4 factors can use the actual prefix-centered
cavity field: an absolute two-step sum is bounded, but the signed
two-step sum is small. No lower bound on its mismatch exponent
relative to the physical handoff parameter is needed. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open Finset
open scoped BigOperators Classical
noncomputable section

theorem prefix_adjacent_weighted_passive_controls
    (G : Graph) {n : ℕ} (W : Fin n→Fin n→ℝ) {p δ ε D q : ℝ}
    (hp : 0≤p) (hp1 : p≤1) (hδ : 0≤δ) (hδ1 : δ≤1)
    (hD : D=(n:ℝ)*p^2) (hD0 : 0<D)
    (hq : 0≤q) (hqD : q^2*D≤1)
    (hW : ∀ u v,|W u v-signedCenter (prefixAdjacency (N:=n) G) p u v|≤δ*(prefixAdjacency (N:=n) G u v+p))
    (hRows : ∀ u,(∑ x,prefixAdjacency (N:=n) G u x)≤2*(n:ℝ)*p)
    (hCode : ∀ u v,u≠v→signedSquare (prefixAdjacency (N:=n) G) u v≤2*D)
    (hCent : ∀ u v,u≠v→|signedSquare (signedCenter (prefixAdjacency (N:=n) G) p) u v|≤3*ε*D+2*p) :
    let B := fun x y=>q*W x y
    (∀ u v,u≠v→(∑ x,|B u x*B x v|)≤28) ∧
    (∀ u v,u≠v→|∑ x,B u x*B x v|≤28*δ+3*ε+2*p/D) ∧
    (∀ u v z,|B u z*B z v|≤16/D) := by
  intro B
  let A := prefixAdjacency (N:=n) G
  let E (u v : Fin n) := A u v+p
  have hA0 (u v : Fin n) : 0≤A u v := by unfold A prefixAdjacency; split <;> norm_num
  have hA1 (u v : Fin n) : A u v≤1 := by unfold A prefixAdjacency; split <;> norm_num
  have hE0 (u v : Fin n) : 0≤E u v := add_nonneg (hA0 u v) hp
  have hEnv (u v : Fin n) : |W u v|≤2*E u v := by
    have hC : |signedCenter A p u v|≤E u v := by
      by_cases h : u=v
      · subst v
        unfold signedCenter
        rw [ite_eq_left rfl,sub_self,sub_zero,abs_of_nonneg (hA0 u u)]
        exact le_add_of_nonneg_right hp
      · simpa only [signedCenter,ite_eq_right h,sub_zero,abs_of_nonneg (hA0 u v),abs_of_nonneg hp,E] using
          abs_sub (A u v) p
    have h := abs_sub_le (W u v) (signedCenter A p u v) 0
    simp only [sub_zero] at h
    exact h.trans ((add_le_add ((hW u v).trans (mul_le_of_le_one_left (hE0 u v) hδ1)) hC).trans_eq (two_mul _).symm)
  have hCols (v : Fin n) : (∑ x,A x v)≤2*(n:ℝ)*p := by
    unfold A
    simp_rw [fun x => prefixAdjacency_symm G x v]
    exact hRows v
  have hS (u v : Fin n) (hne : u≠v) :
      (∑ x,E u x*E x v)≤7*D := by
    have hE (x : Fin n) : E u x*E x v=A u x*A x v+p*A u x+p*A x v+p^2 := by unfold E; ring
    simp_rw [hE,Finset.sum_add_distrib,←Finset.mul_sum]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_fin]
    have h1 := mul_le_mul_of_nonneg_left (hRows u) hp
    have h2 := mul_le_mul_of_nonneg_left (hCols v) hp
    have h3 := hCode u v hne
    unfold signedSquare at h3
    unfold A at h2 ⊢
    nlinarith only [hD,h1,h2,h3]
  have hScale (u v x : Fin n) : B u x*B x v=q^2*(W u x*W x v) := by unfold B; ring
  have hq2 : 0 ≤ q^2 := pow_nonneg hq 2
  have hInv : q^2≤1/D := (le_div_iff₀ hD0).2 hqD
  refine ⟨?_,?_,?_⟩
  · intro u v hne
    simp_rw [hScale,abs_mul,abs_of_nonneg hq2,←Finset.mul_sum]
    have hb : (∑ x,|W u x| * |W x v|)≤4*(∑ x,E u x*E x v) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro x _
      calc
        _ ≤ (2*E u x)*(2*E x v) :=
          mul_le_mul (hEnv u x) (hEnv x v) (abs_nonneg _) (mul_nonneg (by norm_num) (hE0 u x))
        _=_ := by ring
    have hB := mul_le_mul_of_nonneg_left
      (hb.trans (mul_le_mul_of_nonneg_left (hS u v hne) (by norm_num))) hq2
    nlinarith only [hB,hqD]
  · intro u v hne
    simp_rw [hScale,←Finset.mul_sum,abs_mul,abs_of_nonneg hq2]
    have hSq := prefixAdjacency_perturbed_square G W hp hδ hδ1 hW
      (hCode u v hne) (hRows u) (hCols v)
    have hCent' : |signedSquare W u v|≤(28*δ+3*ε)*D+2*p := by
      have hs := (abs_sub_le (signedSquare W u v)
        (signedSquare (signedCenter A p) u v) 0)
      simp only [sub_zero] at hs
      have hh : 4*δ*(2*D+2*p*(2*(n:ℝ)*p)+(n:ℝ)*p^2)=28*δ*D := by rw [hD]; ring
      rw [hh] at hSq
      exact hs.trans ((add_le_add hSq (hCent u v hne)).trans_eq (by ring))
    change q^2*|signedSquare W u v|≤_
    refine (mul_le_mul_of_nonneg_right hInv (abs_nonneg _)).trans ?_
    refine (mul_le_mul_of_nonneg_left hCent' (by positivity)).trans_eq ?_
    field_simp
  · intro u v z
    rw [hScale,abs_mul,abs_of_nonneg hq2,abs_mul]
    have hB (x y : Fin n) : |W x y|≤4 :=
      (hEnv x y).trans (by unfold E; linarith only [hA1 x y,hp1])
    have h16 := mul_le_mul (hB u z) (hB z v) (abs_nonneg _) (by norm_num : (0:ℝ)≤4)
    have hF := mul_le_mul hInv h16 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
    exact hF.trans_eq (by ring)

end
end JSP960.TrueFourCycle
