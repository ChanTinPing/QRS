module

public import Response.Regular.Poisson
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.Positivity
@[expose] public section

open Real Filter
noncomputable section
namespace Response.Regular

def mobius (j m n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (m+1), ((-1:ℝ)^k * (k+j).choose j) * n.choose (k+j)

theorem sieve (j m n : ℕ) :
    mobius j (2*m+1) n ≤ (if n = j then (1:ℝ) else 0) ∧
    (if n = j then (1:ℝ) else 0) ≤ mobius j (2*m) n := by
  have fact (b : ℕ) : mobius j b n =
      (n.choose j : ℝ) * ∑ k ∈ Finset.range (b+1), (-1:ℝ)^k * (n-j).choose k := by
    unfold mobius
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have eq := Nat.choose_mul (n:=n) (Nat.le_add_left j k)
    rw [Nat.add_sub_cancel] at eq
    have cast := congrArg (Nat.cast : ℕ → ℝ) eq
    simp only [Nat.cast_mul] at cast
    linear_combination (-1:ℝ)^k * cast
  rw [fact, fact]
  rcases lt_trichotomy n j with h|h|h
  · simp [Nat.choose_eq_zero_of_lt h,h.ne]
  · subst n
    have z (i : ℕ) : Nat.choose 0 i = if i = 0 then 1 else 0 := by
      cases i <;> simp [Nat.choose]
    simp [z, mul_ite]
  · rw [ite_eq_right (Ne.symm h.ne)]
    obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero (show n-j ≠ 0 by omega)
    have alt (b : ℕ) :
        (∑ k ∈ Finset.range (b+1), (-1:ℝ)^k * (l+1).choose k) =
        (-1:ℝ)^b * l.choose b := by
      exact_mod_cast (Int.alternating_sum_range_choose_eq_choose (n:=l) (m:=b))
    rw [hl,alt,alt,pow_succ,pow_mul,neg_one_sq,one_pow]
    constructor <;> simp <;> positivity

def factMean (r : ℝ) (i : ℕ) := r^i / i.factorial

theorem sieve_limit (j : ℕ) (r c : ℝ) :
    Tendsto (fun m => ∑ k ∈ Finset.range (m+1),
      ((-1:ℝ)^k * (k+j).choose j) * (c * factMean r (k+j)))
      atTop (nhds (c * poissonAtom r j)) := by
  have he := (NormedSpace.expSeries_div_hasSum_exp (-r)).tendsto_sum_nat
  rw [← exp_eq_exp_ℝ] at he
  have h := (he.comp (tendsto_add_atTop_nat 1)).const_mul (c * factMean r j)
  rw [show c * poissonAtom r j = c * factMean r j * exp (-r) by
    unfold poissonAtom factMean; ring]
  refine h.congr fun m => ?_
  simp only [Function.comp_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have id := congrArg (Nat.cast : ℕ → ℝ) (Nat.add_choose_mul_factorial_mul_factorial k j)
  simp only [Nat.cast_mul] at id
  unfold factMean
  rw [pow_add,neg_pow]
  have h₁ : (0:ℝ) < k.factorial := by positivity
  have h₂ : (0:ℝ) < j.factorial := by positivity
  have h₃ : (0:ℝ) < (k+j).factorial := by positivity
  field_simp
  rw [← id]
  ring


variable {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)] {l : Filter ℕ}

theorem point_from_factorials (w : (n : ℕ) → Ω n → ℝ) (X : (n : ℕ) → Ω n → ℕ)
    (hw : ∀ n ω, 0 ≤ w n ω) (r c : ℝ)
    (mom : ∀ k, Tendsto (fun n => ∑ ω, w n ω * (X n ω).choose k) l (nhds (c * factMean r k)))
    (j : ℕ) :
    Tendsto (fun n => ∑ ω, w n ω * (if X n ω = j then (1:ℝ) else 0))
      l (nhds (c * poissonAtom r j)) := by
  let B := fun m => ∑ k ∈ Finset.range (m+1),
    ((-1:ℝ)^k * (k+j).choose j) * (c * factMean r (k+j))
  have step (m : ℕ) : Tendsto (fun n => ∑ ω, w n ω * mobius j m (X n ω)) l (nhds (B m)) := by
    have aux := tendsto_finsetSum (Finset.range (m+1))
      (fun k _ => (mom (k+j)).const_mul ((-1:ℝ)^k * (k+j).choose j))
    refine aux.congr fun n => ?_
    simp only [mobius, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun k _ => by ring
  apply tendsto_order.mpr
  constructor
  · intro u hu
    obtain ⟨M,hM⟩ := eventually_atTop.1 ((sieve_limit j r c).eventually (lt_mem_nhds hu))
    have b : u < B (2*M+1) := hM _ (by omega)
    filter_upwards [(step _).eventually (lt_mem_nhds b)] with n hn
    exact lt_of_lt_of_le hn (Finset.sum_le_sum fun ω _ =>
      mul_le_mul_of_nonneg_left (sieve j M (X n ω)).1 (hw n ω))
  · intro u hu
    obtain ⟨M,hM⟩ := eventually_atTop.1 ((sieve_limit j r c).eventually (gt_mem_nhds hu))
    have b : B (2*M) < u := hM _ (by omega)
    filter_upwards [(step _).eventually (gt_mem_nhds b)] with n hn
    exact lt_of_le_of_lt (Finset.sum_le_sum fun ω _ =>
      mul_le_mul_of_nonneg_left (sieve j M (X n ω)).2 (hw n ω)) hn

end Response.Regular
