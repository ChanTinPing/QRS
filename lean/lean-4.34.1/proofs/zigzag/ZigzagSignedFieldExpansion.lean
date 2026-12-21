module

public import ZigzagRetainedPair
public import ZigzagMarkCubic
@[expose] public section

/-! The even expansion of the centered signed edge field, with a
quartic error uniform on free edges. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

def centeredEdgeFactor (x : ℝ) : ℝ := (exp (x/2)+exp (-(x/2)))/2

private theorem exp_taylor₃ {x : ℝ} (h : |x| ≤ 1) : |exp x-(1+x+x^2/2+x^3/6)| ≤ |x|^4 := by
  have err := Real.exp_bound (n:=4) h (by norm_num)
  norm_num [Finset.sum_range_succ] at err
  refine (le_trans ?_ (mul_le_of_le_one_right (by positivity) (show (5:ℝ)/(24*4) ≤ 1 by norm_num)))
  convert err using 1; ring

theorem centeredEdgeFactor_error {x : ℝ} (h : |x| ≤ 1) :
    |log (centeredEdgeFactor x)-x^2/8| ≤ x^4 := by
  let d := x/2
  let a := centeredEdgeFactor x
  have hd : |d| ≤ 1 := by
    unfold d
    rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    linarith
  have low : 1 ≤ a := by
    unfold a centeredEdgeFactor
    change 1 ≤ (exp d+exp (-d))/2
    linarith [add_one_le_exp d,add_one_le_exp (-d)]
  have sym : |a-1-d^2/2| ≤ d^4 := by
    have a₀ := exp_taylor₃ hd
    have eq : a-1-d^2/2 = ((exp d-(1+d+d^2/2+d^3/6))+(exp (-d)-(1-d+d^2/2-d^3/6)))/2 := by
      unfold a centeredEdgeFactor d
      ring
    rw [eq,abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    apply (div_le_iff₀ (by norm_num)).mpr
    refine (abs_add_le ..).trans ?_
    have p : |d|^4 = d^4 := by rw [show (4:ℕ)=2*2 by norm_num,pow_mul,sq_abs,←pow_mul]
    rw [p] at a₀
    have a₂ := exp_taylor₃ (by simpa only [abs_neg] using hd : |-d| ≤ 1)
    rw [abs_neg,p,show 1+(-d)+(-d)^2/2+(-d)^3/6 = 1-d+d^2/2-d^3/6 by ring] at a₂
    exact (add_le_add a₀ a₂).trans_eq (by ring)
  have d2 : d^2 ≤ 1 := by rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hd 2).trans_eq (by norm_num)
  have hhigh : a-1 ≤ (3/2)*d^2 := by
    have q := (le_abs_self (a-1-d^2/2)).trans sym
    nlinarith only [q,mul_nonneg (sq_nonneg d) (sub_nonneg.mpr d2)]
  have sq : (a-1)^2 ≤ (9/4)*d^4 := by
    have sq := pow_le_pow_left₀ (sub_nonneg.mpr low) hhigh 2
    nlinarith only [sq]
  have sum := add_le_add (log_near_one low) sym
  have hx : x^2/8 = d^2/2 := by unfold d; ring
  rw [hx,show log (centeredEdgeFactor x)-d^2/2 = (log a-(a-1))+(a-1-d^2/2) by unfold a; ring]
  refine (abs_add_le ..).trans (sum.trans ?_)
  have q : x^4 = 16*d^4 := by unfold d; ring
  rw [q]
  nlinarith only [sq,sq_nonneg (d^2)]

def centeredFieldMass (R : ER.Edges n) (θ : EdgeField n) : ℝ :=
  exp (-(∑ e ∈ ER.pairs n, θ e)/2)*fieldNormaliser R θ / (Fintype.card (Graph n):ℝ)

theorem centeredFieldMass_log (R : ER.Edges n) (θ : EdgeField n) (hR : R ⊆ ER.pairs n) :
    log (centeredFieldMass R θ) = -(R.card:ℝ)*log 2-(∑ e ∈ R, θ e)/2+
      ∑ e ∈ ER.pairs n\R, log (centeredEdgeFactor (θ e)) := by
  have card : (Fintype.card (Graph n):ℝ) = (2:ℝ)^(ER.pairs n).card := by
    rw [Fintype.card_coe,card_powerset,Nat.cast_pow,Nat.cast_ofNat]
  have norm : 0 < fieldNormaliser R θ := by unfold fieldNormaliser; exact prod_pos fun _ _ => by positivity
  have one (x : ℝ) : log (1+exp x) = log 2+x/2+log (centeredEdgeFactor x) := by
    have he : 1+exp x = 2*exp (x/2)*centeredEdgeFactor x := by
      unfold centeredEdgeFactor
      calc
        _ = exp (x/2+x/2)+exp (x/2+-(x/2)) := by rw [show x/2+x/2=x by ring,add_neg_cancel,exp_zero,add_comm]
        _ = _ := by rw [exp_add,exp_add]; ring
    rw [he,log_mul (by positivity) (by unfold centeredEdgeFactor; positivity),log_mul (by norm_num) (exp_pos _).ne',log_exp]
  unfold centeredFieldMass
  rw [log_div (mul_pos (exp_pos _) norm).ne' (by positivity),log_mul (exp_pos _).ne' norm.ne',log_exp,card,log_pow]
  unfold fieldNormaliser
  rw [log_prod (fun _ _ => by positivity)]
  simp_rw [one,sum_add_distrib,sum_const,nsmul_eq_mul]
  have sum := sum_sdiff (f:=θ) hR
  have hd : (ER.pairs n\R).card + R.card = (ER.pairs n).card := by
    rw [card_sdiff_of_subset hR,Nat.sub_add_cancel (card_le_card hR)]
  have sumdiv : (∑ e ∈ ER.pairs n \ R, θ e/2) = (∑ e ∈ ER.pairs n \ R, θ e)/2 := by
    simp only [div_eq_mul_inv,← sum_mul]
  rw [sumdiv,← sum,← hd,Nat.cast_add]
  ring

theorem centeredFieldMass_expansion (R : ER.Edges n) (θ : EdgeField n) (hR : R ⊆ ER.pairs n)
    (small : ∀ e ∈ ER.pairs n\R, |θ e| ≤ 1) :
    |log (centeredFieldMass R θ) - (-(R.card:ℝ)*log 2-(∑ e ∈ R, θ e)/2+
      ∑ e ∈ ER.pairs n\R, ((θ e)^2/8))| ≤ ∑ e ∈ ER.pairs n\R, (θ e)^4 := by
  rw [centeredFieldMass_log R θ hR,add_sub_add_left_eq_sub,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e he => centeredEdgeFactor_error (small e he))

end Response.Zigzag.Replica.FibreRepair
