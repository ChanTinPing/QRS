module

public import ZigzagPlacementEndpoints
@[expose] public section

/-! Quantitative estimates for the two activity endpoints when the
candidate has size (b), the class cap is (b-1), and the residual
vertex set has lost at most five percent of the vertices. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue

variable {n b k : ℕ} {V : Block n} {P : Finset (Block n)}

theorem placementActivity_le_endpoints (U : Block n) (hp : P ∈ parts V b k)
    {c : ℕ} (hcap : ∀ D ∈ P, D.card ≤ c) (hV : U.card < V.card) (hcU : c ≤ U.card)
    (boost : ((V.card-U.card:ℕ):ℝ) * ((c+1:ℕ):ℝ) ≤ (2:ℝ)^(c-6)) :
    placementActivity V U P ≤ (U.card:ℝ) *
      (placementTerm V.card U.card c 2 + placementTerm V.card U.card c c) := by
  let t := placementTerm V.card U.card c
  have nn (i) : 0 ≤ t i := by unfold t placementTerm; positivity
  refine (placementActivity_le_terms U hp hcap).trans ?_
  change (∑ i ∈ Icc 2 (min U.card c), t i) ≤ _
  rw [min_eq_right hcU]
  refine (sum_le_sum (g:=fun _ => t 2 + t c) fun i hi => ?_).trans ?_
  · have h := mem_Icc.mp hi
    exact (placementTerm_le_endpoints hV hcU boost h.1 h.2).trans
      (max_le (le_add_of_nonneg_right (nn _)) (le_add_of_nonneg_left (nn _)))
  rw [sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (add_nonneg (nn _) (nn _))
  rw [Nat.card_Icc]
  exact_mod_cast (show c+1-2 ≤ U.card by omega)

theorem placementTerm_two_le {n x b : ℕ} (hn : 0 < n) (hx : x ≤ n)
    (room : (n:ℝ)/2 ≤ ((x-b:ℕ):ℝ)) :
    placementTerm x b (b-1) 2 ≤ 8*(b:ℝ)^3/n := by
  have npos : (0:ℝ) < n := by exact_mod_cast hn
  have dpos : (0:ℝ) < ((x-b:ℕ):ℝ) := by linarith
  have xle : (x:ℝ) ≤ n := by exact_mod_cast hx
  have a : (b.choose 2:ℝ) ≤ (b:ℝ)^2 := by exact_mod_cast Nat.choose_le_pow b 2
  have c : ((b-1-1:ℕ):ℝ) ≤ b := by exact_mod_cast (show b-1-1 ≤ b by omega)
  have inv : 1 / ((x-b:ℕ):ℝ) ≤ 2/n := by
    apply (div_le_div_iff₀ dpos npos).mpr
    linarith
  unfold placementTerm
  norm_num only [Nat.reduceSub, Nat.descFactorial_one, show (2:ℕ).choose 2 = 1 from rfl, pow_one]
  calc
    _ ≤ (b:ℝ)^2 * n * b * 2 * (2/n)^2 := by
      gcongr
    _ = _ := by field_simp; ring

theorem placementTerm_top_le {x b : ℕ} (hb : 2 ≤ b) (hxb : b < x)
    (small : 2*(b:ℝ)^2 ≤ ((x-b:ℕ):ℝ)) :
    placementTerm x b (b-1) (b-1) ≤ 4*x/expected x (b-1) := by
  let c := b-1
  let D : ℝ := ((x-b:ℕ):ℝ)
  have hc : 0 < c := by unfold c; omega
  have hc' : c ≤ x := by unfold c; omega
  have pos : 0 < D := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hxb)
  have Epos : 0 < expected x c := by
    unfold expected
    exact div_pos (by exact_mod_cast Nat.choose_pos hc') (by positivity)
  have e : placementTerm x b c c * expected x c =
      (b:ℝ)*x/c * (x.descFactorial c:ℝ) / D^c := by
    have hbinom : b.choose c = b := by
      obtain ⟨j,rfl⟩ : ∃ j, b = j+1 := ⟨b-1, by omega⟩
      simpa only [c, Nat.add_sub_cancel] using Nat.choose_succ_self_right j
    have hfac : (c-1).descFactorial (c-1) = (c-1).factorial := Nat.descFactorial_self _
    have binom : (x.choose c:ℝ) * ((c-1).factorial:ℝ) * (c:ℝ) = x.descFactorial c := by
      have s : c-1+1 = c := by omega
      have f := Nat.factorial_succ (c-1)
      rw [s] at f
      have z := Nat.descFactorial_eq_factorial_mul_choose x c
      rw [f] at z
      have h : x.choose c * (c-1).factorial * c = x.descFactorial c := by
        rw [z]
        ac_rfl
      exact_mod_cast h
    unfold placementTerm expected
    rw [hbinom, hfac, one_div_pow]
    have cpos : (0:ℝ) < c := by exact_mod_cast hc
    change (b:ℝ) * x * ((c-1).factorial:ℝ) * 2^c.choose 2 * (1/D^c) *
        ((x.choose c:ℝ) / 2^c.choose 2) =
      (b:ℝ) * x / c * (x.descFactorial c:ℝ) / D^c
    rw [← binom]
    field_simp [cpos.ne', pos.ne']
  have ratio : (x:ℝ)/D = 1 + b/D := by
    unfold D
    rw [Nat.cast_sub hxb.le]
    field_simp [show (x:ℝ) - b ≠ 0 by exact sub_ne_zero.mpr (by exact_mod_cast hxb.ne')]
    ring
  have c_le : (c:ℝ) ≤ b := by exact_mod_cast Nat.sub_le b 1
  have z : ((c:ℝ)*b)/D ≤ 1/2 := by
    apply (div_le_iff₀ pos).mpr
    change 2*(b:ℝ)^2 ≤ D at small
    nlinarith [mul_le_mul_of_nonneg_right c_le (Nat.cast_nonneg b)]
  have ex : ((x:ℝ)/D)^c ≤ 2 := by
    rw [ratio]
    refine (pow_le_pow_left₀ (b := exp ((b:ℝ)/D)) (by positivity) ?_ c).trans ?_
    · linarith [add_one_le_exp ((b:ℝ)/D)]
    rw [← exp_natCast_mul, ← mul_div_assoc]
    have h : exp ((1:ℝ)/2) ≤ 2 := by
      rw [← inv_le_inv₀ (by norm_num : (0:ℝ) < 2) (exp_pos _), ← exp_neg]
      have h := add_one_le_exp (-(1:ℝ)/2)
      linarith
    exact (exp_le_exp.mpr z).trans h
  have dom : (x.descFactorial c:ℝ) ≤ (x:ℝ)^c := by exact_mod_cast Nat.descFactorial_le_pow x c
  have tail : (x.descFactorial c:ℝ) / D^c ≤ 2 :=
    (div_le_div_of_nonneg_right dom (by positivity)).trans (by rwa [← div_pow])
  have head : (b:ℝ)*x/c ≤ 2*x := by
    have cpos : (0:ℝ) < c := by exact_mod_cast hc
    apply (div_le_iff₀ cpos).mpr
    have b_le : (b:ℝ) ≤ 2*c := by exact_mod_cast (show b ≤ 2*c by unfold c; omega)
    nlinarith [mul_le_mul_of_nonneg_right b_le (Nat.cast_nonneg x)]
  apply (le_div_iff₀ Epos).mpr
  rw [e, mul_div_assoc]
  calc
    _ ≤ (2*(x:ℝ)) * 2 := mul_le_mul head tail (by positivity) (by positivity)
    _ = _ := by ring

end Response.Zigzag.Replica.FibreRepair
