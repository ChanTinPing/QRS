module

public import Response.SATModel.RealEnd
public import Response.SATSign.PriorPowers
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
@[expose] public section

/-! The two signed survival probabilities on a selected variable share
one clock. Mixed monomials diagonalize one tick. Independence of the two
limiting arms appears only *after* taking the count limit. -/

noncomputable section
namespace Response.SATModel.Upper
open Real Finset MeasureTheory Filter
open scoped BigOperators Topology
open ER (Law UnitInterval)
open SAT (Input independent armPrior)
open SATSign (pairMoment armPrior_power)

variable {n : ℕ}

def duo (i : Fin n) (j k : ℕ) (A : Priors n) :=
  (A (i,true)).val^j * (A (i,false)).val^k

def delta (P : Law) (j k : ℕ) := (pairMoment P j + pairMoment P k - 2)/2

theorem duo_step [NeZero n] (P : Law) (i : Fin n) (j k : ℕ) (A : Priors n) :
    armStep P (duo i j k) A = (1 + delta P j k / n) * duo i j k A := by
  let a := duo i j k A
  let b := pairMoment P j
  let d := pairMoment P k
  have he (l : Lit n) :
      (∫ p, duo i j k (mark A l (pair p)) ∂independent P P) =
        a + ((if l = (i,true) then (b-1)*a else 0) +
            (if l = (i,false) then (d-1)*a else 0)) := by
    by_cases hl : l = (i,true)
    · subst l
      have h (p : Input) : duo i j k (mark A (i,true) (pair p)) = (SAT.stay p)^j * a := by
        simp [a,duo,mark,pair,SAT.stay,mul_pow]
        ring
      simp_rw [h]
      rw [integral_mul_const]
      change b * a = _
      simp
      ring
    by_cases hl' : l = (i,false)
    · subst l
      have h (p : Input) : duo i j k (mark A (i,false) (pair p)) = (SAT.stay p)^k * a := by
        simp [a,duo,mark,pair,SAT.stay,mul_pow]
        ring
      simp_rw [h]
      rw [integral_mul_const]
      change d * a = _
      simp
      ring
    simp [a,duo,mark,hl,hl',Ne.symm hl,Ne.symm hl']
  unfold armStep
  simp_rw [he]
  rw [expect_add_distrib,Fintype.expect_const,expect_eq_sum_div_card,sum_add_distrib]
  simp only [sum_ite_eq',mem_univ,ite_true,card_univ,Lit,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
  change a + ((b-1)*a+(d-1)*a)/(n*2:ℝ) = (1+((b+d-2)/2)/n)*a
  ring

theorem duo_roll [NeZero n] (P : Law) (i : Fin n) (j k s : ℕ) (A : Priors n) :
    roll P s (duo i j k) A = (1 + delta P j k / n)^s * duo i j k A := by
  induction s with
  | zero => simp [roll]
  | succ s ih =>
    rw [roll_succ,show armStep P (duo i j k) = _ from funext (duo_step P i j k),
      roll_mul,ih,pow_succ',mul_assoc]

def coeff2 (j k : ℕ) : ℝ := (-1)^k*(j.choose k:ℝ)

theorem complement_pow (j : ℕ) (x : ℝ) :
    (1-x)^j = ∑ k ∈ range (j+1), coeff2 j k * x^k := by
  rw [sub_eq_neg_add,add_pow]
  apply sum_congr rfl
  intro k _
  rw [neg_eq_neg_one_mul x,mul_pow,one_pow,coeff2]; ring

def atom (P : Law) (j k n M : ℕ) := (1 + delta P j k / n)^(3*M)
def joint (P : Law) (s n M : ℕ) :=
  ∑ j ∈ range (s+1), ∑ k ∈ range (s+1), coeff2 s j * coeff2 s k * atom P j k n M

theorem joint_roll [NeZero n] (P : Law) (i : Fin n) (s M : ℕ) :
    roll P (3*M) (fun A => conflict A i ^ s) (clear _) = joint P s n M := by
  have h (A : Priors n) : conflict A i ^ s =
      ∑ j ∈ range (s+1), ∑ k ∈ range (s+1), coeff2 s j * coeff2 s k * duo i j k A := by
    rw [conflict,mul_pow,complement_pow,complement_pow,sum_mul_sum]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro k _
    unfold duo
    ring
  let f := fun j k (A : Priors n) => coeff2 s j * coeff2 s k * duo i j k A
  have hf (j k : ℕ) : Continuous (f j k) := by unfold f duo; fun_prop
  have hc (j : ℕ) : Continuous fun A => ∑ k ∈ range (s+1), f j k A :=
    continuous_finsetSum _ (fun k _ => hf j k)
  simp_rw [h]
  rw [roll_sum _ _ _ hc]
  apply sum_congr rfl
  intro j _
  rw [roll_sum _ _ _ (hf j)]
  apply sum_congr rfl
  intro k _
  unfold f
  rw [roll_mul,duo_roll]
  simp [duo,clear,atom]

theorem atom_limit {α : ℝ} (hα : 0 ≤ α) {M : ℕ → ℕ}
    (hM : Tendsto (fun n => (M n:ℝ)/n) atTop (𝓝 α)) (P : Law) (j k : ℕ) :
    Tendsto (fun n => atom P j k n (M n)) atTop
      (𝓝 (moment (armPrior (3*α/2) P) j * moment (armPrior (3*α/2) P) k)) := by
  let d := delta P j k
  have h (i : ℕ) : moment (armPrior (3*α/2) P) i = exp (3*α/2 * (pairMoment P i - 1)) :=
    armPrior_power (by positivity) P i
  rw [h,h,← exp_add,show (3*α/2*(pairMoment P j-1)+3*α/2*(pairMoment P k-1)) =
    3*α*d by unfold d delta; ring]
  have hN : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine ((Real.continuous_exp.tendsto _).comp
    ((hM.const_mul 3).mul ((tendsto_mul_log_one_add_div_atTop d).comp hN))).congr' ?_
  filter_upwards [hN.eventually (eventually_gt_atTop (-d)),eventually_gt_atTop 0] with n hdn hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hl : 0 < 1 + d/n := by
    have h' : -1 < d/n := (lt_div_iff₀ hp).mpr (by linarith)
    linarith
  change exp (3*((M n:ℝ)/n) * (n*log (1+d/n))) = (1+d/n)^(3*M n)
  rw [show 3*((M n:ℝ)/n) * (n*log (1+d/n)) = ((3*M n:ℕ):ℝ)*log (1+d/n) by
    push_cast; field_simp,exp_natCast_mul,exp_log hl]

def miss (d : ℝ) (P : Law) (s : ℕ) :=
  ∫ x, (1-x.val)^s ∂(armPrior d P).toMeasure

theorem miss_formula (d : ℝ) (P : Law) (s : ℕ) :
    miss d P s = ∑ j ∈ range (s+1), coeff2 s j * moment (armPrior d P) j := by
  unfold miss
  simp_rw [complement_pow]
  rw [integral_finsetSum _ (fun j _ => SAT.compact_int (by fun_prop))]
  simp only [integral_const_mul,moment]

theorem joint_limit {α : ℝ} (hα : 0 ≤ α) {M : ℕ → ℕ}
    (hM : Tendsto (fun n => (M n:ℝ)/n) atTop (𝓝 α)) (P : Law) (s : ℕ) :
    Tendsto (fun n => joint P s n (M n)) atTop (𝓝 (miss (3*α/2) P s ^ 2)) := by
  rw [miss_formula,sq,sum_mul_sum]
  unfold joint
  apply tendsto_finsetSum
  intro j _
  apply tendsto_finsetSum
  intro k _
  have h := (atom_limit hα hM P j k).const_mul (coeff2 s j * coeff2 s k)
  convert h using 2
  ring

#print axioms joint_roll
#print axioms joint_limit
end Response.SATModel.Upper
