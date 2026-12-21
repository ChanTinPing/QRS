module

public import Response.QRS.Transfer.Replica
@[expose] public section

/-!
# Linear rather than quadratic cost in the number of completions

The derivative of a product is not treated coordinate by coordinate
in total variation. Expand its square root first, sum the squared
error by orthogonality, and only then return to mass coordinates.
-/
open scoped Classical
open Finset
noncomputable section
namespace Response.QRS.Transfer

variable {A : Type} [Fintype A] {r : ℕ}

def gap (a b : A → ℝ) : ℝ := ∑ x, (a x - b x)^2

theorem gap_formula {a b : A → ℝ}
    (ha : ∑ x, a x*a x = 1) (hb : ∑ x, b x*b x = 1) :
    gap a b = 2*(1 - ∑ x, a x*b x) := by
  simp only [gap,sub_sq]
  simp only [pow_two,mul_assoc,sum_add_distrib,sum_sub_distrib,← mul_sum]
  rw [ha,hb]
  ring

theorem gap_nn (a b : A → ℝ) : 0 ≤ gap a b :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem full_gap {a b : A → ℝ} (r : ℕ)
    (ha : ∑ x, a x*a x = 1) (hb : ∑ x, b x*b x = 1)
    {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1) (he : ∑ x, a x*b x = z) :
    (∑ u : Fin r → A, (full a u - full b u)^2) ≤ 2*(r*(1-z)) := by
  have x := inner_full r a a
  have y := inner_full r b b
  rw [ha,one_pow] at x
  rw [hb,one_pow] at y
  change gap (full (r:=r) a) (full b) ≤ _
  rw [gap_formula x y,inner_full,he]
  linarith only [power_linear r hz hu]

theorem marked_gap {a b : A → ℝ} (i : Fin r)
    (hb : ∑ x, b x*b x = 1) :
    (∑ u, (mark i a b u - full b u)^2) = gap a b := by
  have e : (∑ u, mark i a b u * mark i a b u) = ∑ x, a x*a x := by
    have f := inner_prod (r:=r) (fun k x => if k = i then a x else b x)
      (fun k x => if k = i then a x else b x)
    unfold mark
    rw [f,← mul_prod_erase _ _ (mem_univ i),prod_eq_one (s:=univ.erase i)]
    · simp
    · intro j hj
      simp only [(mem_erase.mp hj).1,ite_false,hb]
  simp only [gap,sub_sq]
  simp only [pow_two,mul_assoc,sum_add_distrib,sum_sub_distrib,← mul_sum]
  rw [e,inner_mark,inner_full,hb,one_pow,one_pow,mul_one]

omit [Fintype A] in
theorem marked_square (i : Fin r) (a b : A → ℝ) (u : Fin r → A) :
    mark i (fun x => a x ^ 2) (fun x => b x ^ 2) u = mark i a b u ^ 2 := by
  rw [mark,mark,← prod_pow]
  apply prod_congr rfl
  intro j _
  split <;> rfl

omit [Fintype A] in
theorem full_square (a : A → ℝ) (u : Fin r → A) :
    full (fun x => a x ^ 2) u = full a u ^ 2 := by
  rw [full,full,prod_pow]

omit [Fintype A] in
theorem mass_rem (a b : A → ℝ) (u : Fin r → A) :
    rem r (fun x => a x ^ 2) (fun x => b x ^ 2) u =
      (full a u - full b u)^2 - (∑ i, (mark i a b u - full b u)^2) +
        2 * (full b u * rem r a b u) := by
  simp only [rem,picked,full_square,marked_square,sub_sq,sum_add_distrib,sum_sub_distrib,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← sum_mul,← mul_sum]
  ring

theorem sum_root_rem {a b : A → ℝ} (r : ℕ)
    (ha : ∑ x, a x*a x = 1) (hb : ∑ x, b x*b x = 1)
    {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1) (he : ∑ x, a x*b x = z) :
    (∑ u, |full b u * rem r a b u|) ≤ 2*(r*(1-z)) := by
  have cs := sum_mul_sq_le_sq_mul_sq univ
    (fun u : Fin r → A => |full b u|) (fun u => |rem r a b u|)
  have bb : (∑ u : Fin r → A, full b u ^ 2) = 1 := by
    simp only [pow_two,inner_full,hb,one_pow]
  simp only [sq_abs,← abs_mul,bb,one_mul] at cs
  have du : 0 ≤ (r:ℝ)*(1-z) := mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hu)
  nlinarith only [cs,squared_rem r a b ha hb hz hu he,du]

theorem copy_error {a b : A → ℝ} (r : ℕ)
    (ha : ∑ x, a x*a x = 1) (hb : ∑ x, b x*b x = 1)
    (hp : ∀ i, 0 ≤ a i) (hq : ∀ i, 0 ≤ b i) :
    (∑ u, |rem r (fun x => a x ^ 2) (fun x => b x ^ 2) u|) ≤ 4*r*gap a b := by
  let z := ∑ x, a x * b x
  have hz : 0 ≤ z := sum_nonneg (fun i _ => mul_nonneg (hp i) (hq i))
  have he : gap a b = 2*(1-z) := gap_formula ha hb
  have hu : z ≤ 1 := by linarith only [he,gap_nn a b]
  have ht (u : Fin r → A) :
      |rem r (fun x => a x^2) (fun x => b x^2) u| ≤
      (full a u - full b u)^2 + (∑ i, (mark i a b u - full b u)^2) +
        2 * |full b u * rem r a b u| := by
    rw [mass_rem]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)]
    refine add_le_add ?_ le_rfl
    have h := abs_sub ((full a u - full b u)^2) (∑ i, (mark i a b u - full b u)^2)
    rw [abs_of_nonneg (sq_nonneg (full a u - full b u)),
      abs_of_nonneg (sum_nonneg (s:=univ) (fun i _ => sq_nonneg (mark i a b u - full b u)))] at h
    exact h
  have h := sum_le_sum (s:=univ) (fun u _ => ht u)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_comm (s:=univ) (t:=univ (α:=Fin r))] at h
  simp only [marked_gap _ hb,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  linarith only [h, full_gap r ha hb hz hu rfl, sum_root_rem r ha hb hz hu rfl,congrArg (fun x => (r:ℝ)*x) he]


end Response.QRS.Transfer
