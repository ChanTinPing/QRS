module

public import Response.SATSign.SignedPolynomial
@[expose] public section

/-! The signed mesh error is paid *after* summing all mesh evaluations.
This explicit lemma is the interval analogue of keeping the same
unknown moment vector in every term of a response computation. -/
namespace Response.SATSign
open Finset

theorem signed_affine_sum_offset {ι κ : Type*} [Fintype ι] [Fintype κ]
    (c l b eps rem E R : ι → ℝ) (p : ι → κ → ℝ) (v r : κ → ℝ)
    (hv : ∀ j, |v j| ≤ r j) (he : ∀ i, |eps i| ≤ E i)
    (hr : ∀ i, 0 ≤ rem i ∧ rem i ≤ R i) :
    let w := fun i => c i*l i;
    let budget := (∑ j, |∑ i, w i*p i j| * r j) + ∑ i, |c i| * E i;
    let total := ∑ i, c i*(l i*(b i+∑ j,p i j*v j)+eps i+rem i);
    (∑ i,w i*b i) - budget + (∑ i,min (c i) 0*R i) ≤ total ∧
    total ≤ (∑ i,w i*b i) + budget + (∑ i,max (c i) 0*R i) := by
  dsimp
  have hh := signed_affine_sum c l eps rem E R p v r hv he hr
  dsimp at hh
  have hi :
      (∑ i,c i*(l i*(b i+∑ j,p i j*v j)+eps i+rem i)) =
      (∑ i,c i*l i*(b i-1))+(∑ i,c i*(l i*(1+∑ j,p i j*v j)+eps i+rem i)) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  have hBase : (∑ i,c i*l i*b i) = (∑ i,c i*l i*(b i-1))+(∑ i,c i*l i) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [hi,hBase]
  exact ⟨by linarith [hh.1],by linarith [hh.2]⟩

theorem mesh_exponential_enclosure {ι κ : Type*} [Fintype ι] [Fintype κ]
    (weight center t z g G ρ M R : ι → ℝ) (p : ι → κ → ℝ) (v r : κ → ℝ)
    (hv : ∀ j, |v j| ≤ r j)
    (hg : ∀ i, 0 ≤ g i ∧ g i ≤ Real.exp (t i) ∧ Real.exp (t i) ≤ G i)
    (hlinear : ∀ i, |z i-(center i+∑ j,p i j*v j)| ≤ ρ i)
    (hM : ∀ i, |1+z i-t i| ≤ M i)
    (hrem : ∀ i, expResid (t i) (z i) ≤ R i) :
    let b := fun i => weight i*g i;
    let k := fun i => 1+center i-t i;
    let E := fun i => g i*ρ i+(G i-g i)*M i;
    let Eall := (∑ j, |∑ i, b i*p i j| * r j) + ∑ i, |weight i| * E i;
    (∑ i,b i*k i)-Eall+(∑ i,min (weight i) 0*R i) ≤ ∑ i,weight i*Real.exp (z i) ∧
    (∑ i,weight i*Real.exp (z i)) ≤ (∑ i,b i*k i)+Eall+(∑ i,max (weight i) 0*R i) := by
  let eps := fun i => g i*(z i-(center i+∑ j,p i j*v j))+(Real.exp (t i)-g i)*(1+z i-t i)
  let R0 := fun i => expResid (t i) (z i)
  have hp i : 0 ≤ Real.exp (t i)-g i := sub_nonneg.mpr (hg i).2.1
  have hu i : 0 ≤ G i-g i := sub_nonneg.mpr ((hg i).2.1.trans (hg i).2.2)
  have he i : |eps i| ≤ g i*ρ i+(G i-g i)*M i := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (hg i).1,abs_of_nonneg (hp i)]
    exact add_le_add (mul_le_mul_of_nonneg_left (hlinear i) (hg i).1)
      (mul_le_mul (sub_le_sub_right (hg i).2.2 _) (hM i) (abs_nonneg _) (hu i))
  have hh := signed_affine_sum_offset weight g (fun i => 1+center i-t i) eps R0
    (fun i => g i*ρ i+(G i-g i)*M i) R p v r hv he
    (fun i => ⟨expResid_nonneg _ _,hrem i⟩)
  dsimp only at hh ⊢
  have hv' i : g i*(1+center i-t i+∑ j,p i j*v j)+eps i+R0 i = Real.exp (z i) := by
    unfold eps R0 expResid
    ring
  simpa only [hv'] using hh

theorem shared_product_rounding {x y x' y' e : ℝ} (hx : |x| ≤ 1) (hy : |y'| ≤ 1)
    (hx' : |x-x'| ≤ e) (hy' : |y-y'| ≤ e) :
    |x*y-x'*y'| ≤ 2*e := by
  rw [show x*y-x'*y' = x*(y-y')+(x-x')*y' by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  have h0 : 0 ≤ e := (abs_nonneg _).trans hx'
  have h1 := mul_le_mul hx hy' (abs_nonneg _) zero_le_one
  have h2 := mul_le_mul hx' hy (abs_nonneg _) h0
  linarith

end Response.SATSign
