module

public import Response.Regular.FirstCancellation
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
@[expose] public section

noncomputable section
namespace Response.Regular

/-- A single interpolation parameter for the whole finite expansion. -/
theorem second_remainder {F G H : ℝ → ℝ}
    (g : ∀ x, HasDerivAt F (G x) x) (h : ∀ x, HasDerivAt G (H x) x) :
    ∃ y ∈ Set.Ioo (0:ℝ) 1, 2*(F 1 - F 0 - deriv F 0) = H y := by
  let R := F 1 - F 0 - G 0
  let U := fun x : ℝ => F x - x*G 0 - x^2*R
  let V := fun x : ℝ => G x - G 0 - 2*x*R
  let W := fun x : ℝ => H x - 2*R
  have u (x) : HasDerivAt U (V x) x := by
    have m := hasDerivAt_id' x
    simpa [U,V,sq,two_mul] using! ((g x).fun_sub (m.mul_const (G 0))).fun_sub ((m.mul m).mul_const R)
  have v (x) : HasDerivAt V (W x) x := by
    simpa [V,W] using! ((h x).sub_const (G 0)).fun_sub (((hasDerivAt_id' x).const_mul 2).mul_const R)
  have e : U 0 = U 1 := by unfold U R; ring
  obtain ⟨x,hx,a⟩ := exists_hasDerivAt_eq_zero zero_lt_one
    (fun x _ => (u x).continuousAt.continuousWithinAt) e (fun x _ => u x)
  have l : V 0 = V x := by rw [a]; simp [V]
  obtain ⟨y,hy,b⟩ := exists_hasDerivAt_eq_zero hx.1
    (fun x _ => (v x).continuousAt.continuousWithinAt) l (fun x _ => v x)
  refine ⟨y,⟨hy.1,hy.2.trans hx.2⟩,?_⟩
  rw [(g 0).deriv]
  exact (sub_eq_zero.mp b).symm

variable {ι : Type*} [DecidableEq ι]

def onceMarked (S : Finset ι) (A B : ι → ℝ) (x : ℝ) :=
  ∑ i ∈ S, (∏ j ∈ S.erase i, (A j + x*B j)) * B i

def twiceMarked (S : Finset ι) (A B : ι → ℝ) (x : ℝ) :=
  ∑ i ∈ S, onceMarked (S.erase i) A B x * B i

theorem mark_product (S : Finset ι) (A B : ι → ℝ) (x : ℝ) :
    HasDerivAt (fun z => ∏ i ∈ S, (A i + z*B i)) (onceMarked S A B x) x := by
  have m (i) : HasDerivAt (fun z : ℝ => A i + z*B i) (B i) x := by
    simpa using (((hasDerivAt_id' x).mul_const (B i)).const_add (A i))
  exact HasDerivAt.fun_finsetProd (u:=S) (fun i _ => m i)

theorem mark_twice (S : Finset ι) (A B : ι → ℝ) (x : ℝ) :
    HasDerivAt (onceMarked S A B) (twiceMarked S A B x) x :=
  HasDerivAt.fun_sum (u:=S) fun i _ => (mark_product (S.erase i) A B x).mul_const (B i)

end Response.Regular
