module

public import ZigzagLowSingleExponent
public import Mathlib.Analysis.SpecialFunctions.Exp
@[expose] public section

/-! The explicit error of the lower single expectation (VII, equation 2). -/
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue

theorem topTilt_mul_expected {x k b : ℕ} (hk : 0 < k) (hb : b ≤ x) :
    topTilt x k b*expected x b = (k:ℝ) := by
  have μ : 0 < expected x b := by unfold expected; exact div_pos (by exact_mod_cast Nat.choose_pos hb) (by positivity)
  have K : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  unfold topTilt
  rw [topPoissonMean_expected]
  field_simp [K,μ.ne']

theorem exp_quadratic_error : ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in 𝓝 0,
    |exp t-(1+t+t^2/2)| ≤ C*|t|^3 := by
  obtain ⟨c,hc⟩ := Asymptotics.isBigO_iff.mp (Real.exp_sub_sum_range_isBigO_pow 3)
  refine ⟨max c 1,zero_lt_one.trans_le (le_max_right ..),?_⟩
  filter_upwards [hc] with t err
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.factorial,Real.norm_eq_abs,abs_pow] at err
  norm_num at err
  exact err.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))

theorem lowSingleContact_abs {x b k : ℕ} {v C : ℝ} (hb : 2 ≤ b) (hx : b ≤ x) (hk : 0 < k)
    (vn : 0 ≤ v) (cp : 0 ≤ C) (small : topTilt x k b ≤ 1)
    (rem : |exp (-(v*topTilt x k b))-(1+(-(v*topTilt x k b))+(v*topTilt x k b)^2/2)| ≤
      C*(v*topTilt x k b)^3) :
    |lowSingleContact x k b v| ≤
      4*(v^2/2+C*v^3)*(topTilt x k b)^2*expected x b*(b:ℝ)^2/(x:ℝ)^2 := by
  let β := topTilt x k b
  let μ := expected x b
  let J := (1-exp (-(v*β)))*μ
  have bpos : 0 ≤ β := by unfold β topTilt topPoissonMean; positivity
  have μn : 0 ≤ μ := by unfold μ expected; positivity
  have beta_mul := topTilt_mul_expected hk hx
  change β*μ = _ at beta_mul
  have e : J-v*k = -(exp (-(v*β))-(1+(-(v*β))+(v*β)^2/2))*μ-(v*β)^2/2*μ := by
    unfold J
    rw [← beta_mul]
    ring
  have err : |J-v*k| ≤ (v^2/2+C*v^3)*β^2*μ := by
    rw [e]
    refine (abs_sub ..).trans ?_
    rw [abs_mul,abs_neg,abs_of_nonneg μn,abs_of_nonneg (by positivity : 0 ≤ (v*β)^2/2*μ)]
    have a := mul_le_mul_of_nonneg_right rem μn
    change |exp (-(v*β))-(1+(-(v*β))+(v*β)^2/2)| *μ ≤ C*(v*β)^3*μ at a
    have d : C*(v*β)^3*μ ≤ C*v^3*β^2*μ := by
      change β ≤ 1 at small
      have h := mul_le_mul_of_nonneg_left small (show 0 ≤ C*v^3*β^2*μ by positivity)
      nlinarith only [h]
    nlinarith only [a,d]
  let N := ((ER.pairs x).card:ℝ)
  have xp : 0 < (x:ℝ) := by exact_mod_cast (show 0 < x by omega)
  have Nge : (x:ℝ)^2/4 ≤ N := pair_count_lower (hb.trans hx)
  have Np : 0 < N := (by positivity : 0 < (x:ℝ)^2/4).trans_le Nge
  have Qb : (b.choose 2:ℝ) ≤ (b:ℝ)^2 := by exact_mod_cast Nat.choose_le_pow b 2
  unfold lowSingleContact
  change |(J-v*k)*(b.choose 2:ℝ)/N| ≤ _
  rw [abs_div,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (b.choose 2)),abs_of_nonneg Np.le]
  have n : 0 ≤ (v^2/2+C*v^3)*β^2*μ*(b:ℝ)^2 := by positivity
  refine (div_le_div_of_nonneg_right (mul_le_mul err Qb (by positivity) (by positivity)) Np.le).trans ?_
  exact (div_le_div_of_nonneg_left n (by positivity : 0 < (x:ℝ)^2/4) Nge).trans_eq (by unfold β μ; ring)

def lowSingleLeading (x k b f : ℕ) (v : ℝ) : ℝ :=
  -(f:ℝ)*log 2+(v^2/2-v)*((f:ℝ)^2/(ER.pairs x).card+topPoissonMean x k b)

set_option maxHeartbeats 800000 in
theorem lowSingle_effective_error {x b k : ℕ} (P : Finset (Block x)) {v C : ℝ}
    (hb : 2 ≤ b) (hx : b ≤ x) (hk : 0 < k) (vn : 0 ≤ v) (cp : 0 ≤ C)
    (pd : (P : Set (Block x)).PairwiseDisjoint id) (pc : ∀ D ∈ P, D.card ≤ b) (top : (topBlocks P b).card = k)
    (small : topTilt x k b ≤ 1)
    (rem : |exp (-(v*topTilt x k b))-(1+(-(v*topTilt x k b))+(v*topTilt x k b)^2/2)| ≤
      C*(v*topTilt x k b)^3) :
    let β := topTilt x k b
    let f := (internal P).card
    let θ := lowSingleField x k b f v
    let H := 4*(v^2/2+C*v^3)*β^2*expected x b*(b:ℝ)^2/(x:ℝ)^2
    |taggedEffectiveExponent (internal P) (fun _ => θ) (fun _ : Label x b => v*β)+v*β*expected x b-
      lowSingleLeading x k b f v| ≤ C*(v*β)^3*expected x b+|v-1| *((x:ℝ)*b)*H+(x:ℝ)^2*H^2/4 := by
  intro β f θ H
  let μ := expected x b
  let W := lowSingleContact x k b v
  let R := exp (-(v*β))-(1+(-(v*β))+(v*β)^2/2)
  have s : topPoissonMean x k b = β*k := by
    unfold β topTilt
    rw [div_mul_cancel₀ _ (by exact_mod_cast hk.ne')]
  have e := lowSingleEffectiveExponent P v hb hx pd pc top
  rw [e,lowSingleLeading,s]
  have beta_mul := topTilt_mul_expected hk hx
  change β*μ = _ at beta_mul
  have alg : -(f:ℝ)*log 2+(v^2/2-v)*((f:ℝ)^2/(ER.pairs x).card)-v*β*k-(1-exp (-(v*β)))*μ+v*β*μ+
      (v-1)*f*W+((ER.pairs x).card:ℝ)*W^2/2 -
      (-(f:ℝ)*log 2+(v^2/2-v)*((f:ℝ)^2/(ER.pairs x).card+β*k)) =
      R*μ+(v-1)*f*W+((ER.pairs x).card:ℝ)*W^2/2 := by
    unfold R
    rw [← beta_mul]
    ring
  change |(_ : ℝ)| ≤ _
  rw [alg]
  have Hw : |W| ≤ H := lowSingleContact_abs hb hx hk vn cp small rem
  have μn : 0 ≤ μ := by unfold μ expected; positivity
  have first : |R*μ| ≤ C*(v*β)^3*μ := by
    rw [abs_mul,abs_of_nonneg μn]
    exact mul_le_mul_of_nonneg_right rem μn
  have second : |(v-1)*(f:ℝ)*W| ≤ |v-1| *((x:ℝ)*b)*H := by
    rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) f)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (internal_card_bound pd pc) (abs_nonneg _)) Hw
      (abs_nonneg _) (by positivity)
  have third : |((ER.pairs x).card:ℝ)*W^2/2| ≤ (x:ℝ)^2*H^2/4 := by
    rw [abs_of_nonneg (by positivity),← sq_abs]
    refine (div_le_div_of_nonneg_right (mul_le_mul (pair_count_upper x) (pow_le_pow_left₀ (abs_nonneg _) Hw 2)
      (sq_nonneg _) (by positivity)) (by norm_num)).trans_eq ?_
    ring
  exact (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add first second)) third)

end Response.Zigzag.Replica.FibreRepair
