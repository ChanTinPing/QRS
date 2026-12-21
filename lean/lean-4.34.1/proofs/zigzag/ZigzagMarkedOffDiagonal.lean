module

public import ZigzagTiltedMarkLaw
@[expose] public section

/-! Exponential control of the off-diagonal line of high-side equation (7). -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {Ω V : Type*} [Fintype Ω] [Fintype V]

def offDiagonalMark (f g : V → Ω → ℝ) (bits : V → Ω) : ℝ :=
  (∑ v, f v (bits v))*(∑ v, g v (bits v)) - ∑ v, f v (bits v)*g v (bits v)

set_option maxHeartbeats 600000 in
private theorem tiltedMark_exp_midpoint (x y ρ : ℝ) :
    exp (ρ*(x^2+y^2)) ≤ (exp (2*ρ*x^2)+exp (2*ρ*y^2))/2 := by
  let u := 2*ρ*x^2
  let v := 2*ρ*y^2
  have h := convexOn_exp.2 (Set.mem_univ u) (Set.mem_univ v)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (show (1/2:ℝ)+1/2=1 by norm_num)
  have h' : exp ((1/2:ℝ)*u+(1/2:ℝ)*v) ≤ (1/2:ℝ)*exp u+(1/2:ℝ)*exp v := h
  have eq₁ : (1/2:ℝ)*u+(1/2:ℝ)*v = ρ*(x^2+y^2) := by
    unfold u v
    ring
  have eq₂ (a b : ℝ) : (1/2:ℝ)*a+(1/2:ℝ)*b = (a+b)/2 := by ring
  rw [eq₁, eq₂] at h'
  exact h'

private theorem tiltedMark_abs_sub_bound (a b x y z : ℝ)
    (ha : |a| ≤ y + z) (hb : |b| ≤ x) : |a - b| ≤ (x + z) + y :=
  (show |a - b| ≤ |a| + |b| by
    simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le a 0 b).trans
      ((add_le_add ha hb).trans_eq (by ring))

set_option maxHeartbeats 1000000 in
theorem tiltedMark_offDiagonal_le (μ L f g : V → Ω → ℝ) (nn : ∀ v a, 0 ≤ μ v a)
    (total : ∀ v, ∑ a, μ v a = 1)
    (hf : ∀ v, markMean (μ v) (f v) = 0) (hg : ∀ v, markMean (μ v) (g v) = 0)
    {B r ρ : ℝ} (Bpos : 0 ≤ B) (rp : 0 < r) (ρn : 0 ≤ ρ) (hV : 0 < Fintype.card V)
    (bound : ∀ v a, |L v a| ≤ B) (fb : ∀ v a, |f v a| ≤ r) (gb : ∀ v a, |g v a| ≤ r)
    (small : exp 1*(2*ρ)*((Fintype.card V:ℝ)*(2*r)^2) < 1) :
    let x := (Fintype.card V:ℝ)
    let d := x*r*(exp (2*B)-1)
    let z := exp 1*(2*ρ)*(x*(2*r)^2)
    markMean (markProductMass (fun v => markTilt (μ v) (L v)))
        (fun bits => exp (ρ*|offDiagonalMark f g bits|)) ≤
      exp (ρ*(x*r^2+2*d^2))*(1+2*z/(1-z)) := by
  intro x d z
  let ν (v : V) := markTilt (μ v) (L v)
  let full := markProductMass ν
  let f₀ (v : V) := markMean (ν v) (f v)
  let g₀ (v : V) := markMean (ν v) (g v)
  let F (v : V) (a : Ω) := f v a-f₀ v
  let G (v : V) (a : Ω) := g v a-g₀ v
  have νn (v : V) (a : Ω) : 0 ≤ ν v a := markTilt_nonneg (μ v) (L v) (nn v) (total v) a
  have νt (v : V) : ∑ a, ν v a = 1 := markTilt_total (μ v) (L v) (nn v) (total v)
  have fulln (a : V → Ω) : 0 ≤ full a := prod_nonneg fun v _ => νn v (a v)
  have fullt : ∑ a, full a = 1 := markProductMass_total ν νt
  have db : 0 ≤ d := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) rp.le)
    (sub_nonneg.mpr (one_le_exp_iff.mpr (mul_nonneg (by norm_num) Bpos)))
  have cent (w : V → Ω → ℝ) (v : V) :
      markMean (ν v) (fun a => w v a-markMean (ν v) (w v)) = 0 := by
    conv_lhs => unfold markMean; simp only [mul_sub,sum_sub_distrib,← sum_mul,νt,one_mul]
    exact sub_self _
  have mb (w : V → Ω → ℝ) (wb : ∀ v a, |w v a| ≤ r) (v : V) :
      |markMean (ν v) (w v)| ≤ r := by
    unfold markMean
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g:=fun a => ν v a*r) (fun a _ => ?_)).trans_eq ?_)
    · rw [abs_mul,abs_of_nonneg (νn v a)]
      exact mul_le_mul_of_nonneg_left (wb v a) (νn v a)
    · rw [← sum_mul,νt,one_mul]
  have ms (w : V → Ω → ℝ) (wb : ∀ v a, |w v a| ≤ r) (wz : ∀ v, markMean (μ v) (w v) = 0) :
      |∑ v, markMean (ν v) (w v)| ≤ d := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g:=fun _ => r*(exp (2*B)-1)) (fun v _ => ?_)).trans_eq ?_)
    · have e := markTilt_mean_change (μ v) (L v) (w v) (nn v) (total v) (bound v) (wb v)
      rwa [wz v,sub_zero] at e
    · rw [sum_const,nsmul_eq_mul,card_univ]
      unfold d x
      ring
  have mgf (w : V → Ω → ℝ) (wb : ∀ v a, |w v a| ≤ r) (t : ℝ) :
      markMean full (fun a => exp (t*(∑ v, (w v (a v)-markMean (ν v) (w v))))) ≤
        exp ((x*(2*r)^2)*t^2/2) :=
    markProduct_exp_le ν _ νn νt (cent w) (by positivity) (fun v a =>
      ((abs_sub_le _ 0 _).trans (by simpa only [zero_sub,sub_zero,abs_neg,two_mul] using add_le_add (wb v a) (mb w wb v)))) t
  have xp : 0 < x := by unfold x; exact_mod_cast hV
  have fe := squareExponential_le full (fun a => ∑ v, F v (a v)) fulln fullt (show 0 < x*(2*r)^2 by positivity)
    (show 0 ≤ 2*ρ by positivity) small (mgf f fb)
  have ge := squareExponential_le full (fun a => ∑ v, G v (a v)) fulln fullt (show 0 < x*(2*r)^2 by positivity)
    (show 0 ≤ 2*ρ by positivity) small (mgf g gb)
  let K := exp (ρ*(x*r^2+2*d^2))
  have point (a : V → Ω) : exp (ρ*|offDiagonalMark f g a|) ≤
      K*((exp (2*ρ*(∑ v, F v (a v))^2)+exp (2*ρ*(∑ v, G v (a v))^2))/2) := by
    let A := ∑ v, F v (a v)
    let C := ∑ v, G v (a v)
    have diag : |∑ v, f v (a v)*g v (a v)| ≤ x*r^2 := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g:=fun _ => r^2) (fun v _ => ?_)).trans_eq ?_)
      · rw [abs_mul,pow_two]
        exact mul_le_mul (fb v (a v)) (gb v (a v)) (abs_nonneg _) rp.le
      · rw [sum_const,nsmul_eq_mul,card_univ]
    have one (w : V → Ω → ℝ) (wb : ∀ v a, |w v a| ≤ r) (wz : ∀ v, markMean (μ v) (w v) = 0) :
        (∑ v, w v (a v))^2 ≤ 2*((∑ v, (w v (a v)-markMean (ν v) (w v)))^2+d^2) := by
      let m := ∑ v, markMean (ν v) (w v)
      let y := ∑ v, (w v (a v)-markMean (ν v) (w v))
      have w' : (∑ v, w v (a v)) = y+m := by unfold y m; rw [sum_sub_distrib]; ring
      rw [w']
      change (y+m)^2 ≤ 2*(y^2+d^2)
      have p : m^2 ≤ d^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (ms w wb wz) _
      nlinarith only [p,sq_nonneg (y-m)]
    have ab : |(∑ v, f v (a v))*(∑ v, g v (a v))| ≤ A^2+C^2+2*d^2 := by
      rw [abs_mul]
      have ef := one f fb hf
      have eg := one g gb hg
      change (∑ v, f v (a v))^2 ≤ 2*(A^2+d^2) at ef
      change (∑ v, g v (a v))^2 ≤ 2*(C^2+d^2) at eg
      nlinarith only [ef,eg,sq_nonneg (|∑ v, f v (a v)|-|∑ v, g v (a v)|),sq_abs (∑ v, f v (a v)),sq_abs (∑ v, g v (a v))]
    have hab : |(∑ v, f v (a v))*(∑ v, g v (a v))| ≤ (A^2+C^2)+2*d^2 := ab
    have h : |offDiagonalMark f g a| ≤ (x*r^2+2*d^2)+(A^2+C^2) :=
      tiltedMark_abs_sub_bound _ _ _ _ _ hab diag
    have midpoint := tiltedMark_exp_midpoint A C ρ
    refine (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h ρn)).trans ?_
    rw [mul_add,exp_add]
    exact mul_le_mul_of_nonneg_left midpoint (exp_pos _).le
  refine (sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (point a) (fulln a))).trans ?_
  change (∑ a, full a*(K*((exp (2*ρ*(∑ v, F v (a v))^2)+exp (2*ρ*(∑ v, G v (a v))^2))/2))) ≤ _
  have eq (a : V → Ω) : full a*(K*((exp (2*ρ*(∑ v, F v (a v))^2)+exp (2*ρ*(∑ v, G v (a v))^2))/2)) =
      K/2*(full a*exp (2*ρ*(∑ v, F v (a v))^2)+full a*exp (2*ρ*(∑ v, G v (a v))^2)) := by ring
  simp_rw [eq,← mul_sum,sum_add_distrib]
  change K/2*(markMean full (fun a => exp (2*ρ*(∑ v, F v (a v))^2))+
    markMean full (fun a => exp (2*ρ*(∑ v, G v (a v))^2))) ≤ _
  refine (mul_le_mul_of_nonneg_left (add_le_add fe ge) (show 0 ≤ K/2 by unfold K; positivity)).trans_eq ?_
  change K/2*((1+2*z/(1-z))+(1+2*z/(1-z))) = K*(1+2*z/(1-z))
  ring

end Response.Zigzag.Replica.FibreRepair
