module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
@[expose] public section

open Real
noncomputable section
namespace Response.Regular

theorem geometric_shift (S : Finset ℤ) (u : ℤ) {r : ℝ} (hr : 0 ≤ r) (lt : r < 1) :
    (∑ i ∈ S, r^(i+u).natAbs) ≤ 2 * (1-r)⁻¹ := by
  have bound (T : Finset ℤ) (inj : Set.InjOn (fun i => (i+u).natAbs) (T : Set ℤ)) :
      (∑ i ∈ T, r^(i+u).natAbs) ≤ (1-r)⁻¹ := by
    have h := hasSum_geometric_of_lt_one hr lt
    rw [← Finset.sum_image (f := fun n => r^n) inj]
    exact (h.summable.sum_le_tsum _ (fun i _ => pow_nonneg hr _)).trans_eq h.tsum_eq
  rw [← Finset.sum_filter_add_sum_filter_not S (fun i => 0 ≤ i+u),two_mul]
  apply add_le_add <;> apply bound
  · intro i hi j hj e
    simp only [Finset.mem_coe,Finset.mem_filter] at hi hj
    dsimp only at e
    omega
  · intro i hi j hj e
    simp only [Finset.mem_coe,Finset.mem_filter] at hi hj
    dsimp only at e
    omega

theorem geometric_scale {L c : ℝ} (hl : 1 ≤ L) (hc : 0 < c) :
    (1-exp (-(c/L)))⁻¹ ≤ L * (1+1/c) := by
  have h : 0 < L := by linarith
  have z : 0 < c/L := div_pos hc h
  have e := add_one_le_exp (c/L)
  have p : 0 < exp (c/L) - 1 := by linarith
  rw [exp_neg]
  calc
    _ = 1 + (exp (c/L)-1)⁻¹ := by
      have := exp_pos (c/L)
      field_simp
      ring
    _ ≤ 1 + (c/L)⁻¹ := by
      have hb : c/L ≤ exp (c/L)-1 := by linarith
      exact add_le_add_right (by simpa using one_div_le_one_div_of_le z hb) _
    _ ≤ _ := by field_simp; nlinarith

def gaussConst (c : ℝ) := exp (2*c)*2*(1+1/c)

theorem lattice_line (S : Finset ℤ) (u : ℝ) {L c : ℝ} (hl : 1 ≤ L) (hc : 0 < c) :
    (∑ i ∈ S, exp (-c*((i+u)/L)^2)) ≤ L * gaussConst c := by
  have h : 0 < L := by linarith
  have lt : exp (-(c/L)) < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos hc h))
  calc
    _ ≤ ∑ i ∈ S, exp (2*c) * exp (-(c/L)) ^ (i+⌊u⌋).natAbs := by
      apply Finset.sum_le_sum
      intro i _
      have conv : ((i+⌊u⌋).natAbs : ℝ) = |(i:ℝ)+⌊u⌋| := by
        have e := congrArg (Int.cast : ℤ → ℝ) (Int.natCast_natAbs (i+⌊u⌋))
        simpa only [Int.cast_natCast, Int.cast_abs, Int.cast_add] using e
      have b : |(i:ℝ)+⌊u⌋| ≤ |(i:ℝ)+u| + 1 := by
        have := Int.floor_le u
        have := Int.lt_floor_add_one u
        exact abs_le.mpr ⟨by linarith [neg_le_abs ((i:ℝ)+u)],by linarith [le_abs_self ((i:ℝ)+u)]⟩
      have q : |(i:ℝ)+u|/L ≤ ((i+u)/L)^2 + 1 := by
        rw [← abs_of_pos h, ← abs_div,abs_of_pos h]
        nlinarith [sq_abs (((i:ℝ)+u)/L), sq_nonneg (|((i:ℝ)+u)/L|-1)]
      have k : |(i:ℝ)+⌊u⌋|/L ≤ ((i+u)/L)^2 + 2 := by
        have t := div_le_div_of_nonneg_right b h.le
        rw [add_div] at t
        linarith [one_div_le_one_div_of_le zero_lt_one hl]
      rw [← exp_natCast_mul,← exp_add,exp_le_exp,conv]
      have e := mul_le_mul_of_nonneg_left k hc.le
      field_simp at e ⊢
      linarith
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left (geometric_shift S ⌊u⌋ (exp_pos _).le lt)
        (exp_pos _).le).trans ?_
      unfold gaussConst
      linarith only [mul_le_mul_of_nonneg_left (geometric_scale hl hc) (exp_pos (2*c)).le]


variable {I : Type*} [Fintype I]

def scaledRadius (L : ℝ) (u : I → ℝ) (x : I → ℤ) :=
  ∑ i, (((x i : ℝ)+u i)/L)^2

theorem lattice_mass (S : Finset (I → ℤ)) (u : I → ℝ) {L c : ℝ}
    (hl : 1 ≤ L) (hc : 0 < c) :
    (∑ x ∈ S, exp (-c * scaledRadius L u x)) ≤ (L * gaussConst c)^Fintype.card I := by
  classical
  let B := fun i : I => S.image (fun x => x i)
  have sub : S ⊆ Fintype.piFinset B := fun x hx => Fintype.mem_piFinset.mpr
    (fun i => Finset.mem_image.mpr ⟨x,hx,rfl⟩)
  refine (Finset.sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => (exp_pos _).le)).trans ?_
  simp only [scaledRadius,Finset.mul_sum,exp_sum]
  rw [← Finset.prod_univ_sum (κ := fun _ : I => ℤ) B
    (fun i z => exp (-c * (((z:ℝ) + u i) / L)^2))]
  refine (Finset.prod_le_prod₀ (s:=Finset.univ) (fun i _ => Finset.sum_nonneg fun z _ => (exp_pos _).le)
    (fun i _ => lattice_line (B i) (u i) hl hc)).trans ?_
  simp

/-- Uniform integrability on arbitrary translates and arbitrary subsets
of a lattice in its actual rank. Q may dominate the coordinate norm. -/
theorem lattice_tail (S : Finset (I → ℤ)) (u : I → ℝ) (Q w : (I → ℤ) → ℝ)
    {L c R : ℝ} (hl : 1 ≤ L) (hc : 0 < c)
    (lower : ∀ x ∈ S, scaledRadius L u x ≤ Q x)
    (upper : ∀ x ∈ S, w x * L^Fintype.card I ≤ exp (-(2*c) * Q x)) :
    (∑ x ∈ S with R ≤ Q x, w x) ≤ exp (-c*R) * (gaussConst c)^Fintype.card I := by
  classical
  have hl' : 0 < L := by linarith
  apply le_of_mul_le_mul_right _ (pow_pos hl' (Fintype.card I))
  rw [Finset.sum_mul]
  have main := mul_le_mul_of_nonneg_left
    (lattice_mass (S.filter (fun x => R ≤ Q x)) u hl hc) (exp_pos (-c*R)).le
  rw [mul_pow,mul_comm (L^Fintype.card I),← mul_assoc] at main
  refine le_trans ?_ main
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x hx
  obtain ⟨hS,hQ⟩ := Finset.mem_filter.mp hx
  refine (upper x hS).trans ?_
  rw [← exp_add, exp_le_exp]
  nlinarith [lower x hS]

end Response.Regular
