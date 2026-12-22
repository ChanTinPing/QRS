module

public import CriticalQueryLiftedReferenceTruncation
public import CriticalQueryOrderedLiftSignedDrive
@[expose] public section

/-! Exact cardinality and exponential tail of the iid reference row
before the small-count conditioning. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section

def rawIidCount : (n : ℕ)→Path Bool n→ℕ
  | 0,_ => 0
  | n+1,w => (if w.1 then 1 else 0)+rawIidCount n w.2

theorem raw_iid_count_eq_coordinates (n : ℕ) (w : Path Bool n) :
    rawIidCount n w=∑ i : Fin n,if pathEquiv Bool n w i then 1 else 0 := by
  induction n with
  | zero => simp [rawIidCount]
  | succ n ih =>
    rw [Fin.sum_univ_succ,rawIidCount,ih w.2]
    congr 1

theorem raw_iid_count_upper (n : ℕ) (w : Path Bool n) : rawIidCount n w≤n := by
  rw [raw_iid_count_eq_coordinates]
  exact (sum_le_sum (fun i _=>show (if pathEquiv Bool n w i then (1:ℕ) else 0)≤1 by split <;> omega)).trans_eq
    (by simp)

theorem raw_iid_count_mean (p : ℝ) (hp : 0≤p) (hp1 : p≤1) (n : ℕ) :
    pathMean (iid p hp hp1 n) (fun w=>(rawIidCount n w:ℝ))=(n:ℝ)*p := by
  induction n with
  | zero =>
    simp [rawIidCount,pathMean]
  | succ n ih =>
    erw [iid_succ,pathMean_join_exact,Fintype.sum_bool]
    have ht (b : Bool) : pathMean (iid p hp hp1 n)
        (fun w=>(rawIidCount (n+1) (b,w):ℝ))=(if b then 1 else 0)+(n:ℝ)*p := by
      cases b <;> simp only [rawIidCount,Bool.false_eq_true,ite_false,ite_true,Nat.cast_add,Nat.cast_one,Nat.cast_zero]
      all_goals
        unfold pathMean at *
        simp only [mul_add,sum_add_distrib,←sum_mul,FiniteLaw.total,one_mul,ih]
    rw [ht,ht]
    simp only [bern,Bool.false_eq_true,ite_false,ite_true,Nat.cast_succ]
    ring

theorem raw_iid_count_mgf (p : ℝ) (hp : 0≤p) (hp1 : p≤1) (n : ℕ) (t : ℝ) :
    pathMean (iid p hp hp1 n) (fun w=>Real.exp (t*(rawIidCount n w:ℝ)))=
      (1-p+p*Real.exp t)^n := by
  induction n with
  | zero =>
    simp only [rawIidCount,Nat.cast_zero,mul_zero,Real.exp_zero,pow_zero,pathMean,mul_one,FiniteLaw.total]
  | succ n ih =>
    erw [iid_succ,pathMean_join_exact,Fintype.sum_bool]
    have ht (b : Bool) : pathMean (iid p hp hp1 n)
        (fun w=>Real.exp (t*(rawIidCount (n+1) (b,w):ℝ)))=
        Real.exp (t*(if b then 1 else 0))*(1-p+p*Real.exp t)^n := by
      have hh (w : Path Bool n) :
          Real.exp (t*(rawIidCount (n+1) (b,w):ℝ))=
            Real.exp (t*(if b then 1 else 0))*Real.exp (t*(rawIidCount n w:ℝ)) := by
        rw [←Real.exp_add]
        congr 1
        cases b <;> simp [rawIidCount,mul_add]
      unfold pathMean at ih ⊢
      simp only [hh]
      conv_lhs => arg 2; intro w; rw [mul_left_comm]
      rw [←mul_sum,ih]
    rw [ht,ht]
    simp only [bern,Bool.false_eq_true,ite_false,ite_true,mul_zero,mul_one,Real.exp_zero,pow_succ]
    ring

theorem raw_iid_count_tail (p : ℝ) (hp : 0≤p) (hp1 : p≤1) (n C : ℕ)
    (t : ℝ) (ht : 0≤t) :
    probability (iid p hp hp1 n) (fun w=>C<rawIidCount n w)≤
      Real.exp ((n:ℝ)*p*(Real.exp t-1)-t*C) := by
  let P := iid p hp hp1 n
  have h' : probability P (fun w=>C<rawIidCount n w)≤
      Real.exp (-t*C)*pathMean P (fun w=>Real.exp (t*(rawIidCount n w:ℝ))) := by
    classical
    unfold probability pathMean
    rw [mul_sum]
    apply sum_le_sum
    intro w _
    by_cases h : C<rawIidCount n w
    · rw [ite_eq_left h]
      rw [mul_left_comm,←Real.exp_add]
      have he : 1≤Real.exp (-t*C+t*(rawIidCount n w:ℝ)) := by
        apply Real.one_le_exp
        have hR : (C:ℝ)≤rawIidCount n w := by exact_mod_cast h.le
        nlinarith [mul_nonneg ht (sub_nonneg.mpr hR)]
      nlinarith [mul_le_mul_of_nonneg_left he (P.nonneg w)]
    · simp only [ite_eq_right h]
      exact mul_nonneg (Real.exp_nonneg _) (mul_nonneg (P.nonneg w) (Real.exp_nonneg _))
  apply h'.trans
  rw [raw_iid_count_mgf]
  have hBase : 1-p+p*Real.exp t≤Real.exp (p*(Real.exp t-1)) := by
    linarith [Real.add_one_le_exp (p*(Real.exp t-1))]
  have h0 : 0≤1-p+p*Real.exp t := add_nonneg (sub_nonneg.mpr hp1) (mul_nonneg hp (Real.exp_nonneg _))
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hBase n) (Real.exp_nonneg _)).trans_eq
  rw [←Real.exp_natCast_mul,←Real.exp_add]
  congr 1
  ring

#print axioms raw_iid_count_mean
#print axioms raw_iid_count_tail
end
end JSP960.CriticalQuery.FixedSample

