module

public import Response.SATGraph.PowerReady
@[expose] public section

/-! Existence of an ample integer window along every sufficiently
large value of the common scale. -/
open scoped Classical Topology
open Finset Filter Real Response.ER Response.ER.Probe
noncomputable section
namespace Response.SATGraph
open Powers
namespace Slate.Garden
open Bipartite


namespace Window
variable {R : ℝ} [large : Fact (2 ≤ R)]

private theorem tolerance (hb : 32 ≤ R) (x : ℝ) (h : 1 ≤ x) (hu : log x ≤ R^3) :
    Hi R (Response.SATGraph.price x (R^(-32:ℤ))) 5 := by
  have hp := r0 R
  have hl : Hi R |log x| 3 := ⟨abs_nonneg _,by
    rw [abs_of_nonneg (log_nonneg h),show (3:ℤ)= ↑(3:ℕ) by rfl,zpow_natCast]
    exact hu⟩
  have hm : Hi R |log (R^(-32:ℤ))| 2 := by
    rw [log_zpow,abs_mul,abs_of_nonneg (log_nonneg (r1 R).le)]
    exact ((base_hi R).relax (abs_nonneg _) (by norm_num; exact hb)).mul
      ((base_hi R).relax (log_nonneg (r1 R).le)
        ((log_le_sub_one_of_pos hp).trans (sub_le_self _ zero_le_one)))
  exact ((uni R).add hl).add hm

private theorem under_exp (x : ℝ) : x ≤ exp x :=
  (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp x)

private theorem coverage {b h : ℕ} (bh : 301*↑(b+b:ℕ) ≤ R)
    (hh : Hi R h 300) (hb : Hi R b 1) :
    (↑(h+b:ℕ):ℝ)^(b+b) ≤ exp (R^3) := by
  have hu : Hi R (↑(h+b:ℕ):ℝ) 301 := by rw [Nat.cast_add]; exact hh.add hb
  have pos := r0 R
  refine (pow_le_pow_left₀ hu.nn hu.bound (b+b)).trans ?_
  rw [show (301:ℤ) = ↑(301:ℕ) by rfl,zpow_natCast]
  refine (pow_le_pow_left₀ (pow_nonneg pos.le _)
    (pow_le_pow_left₀ pos.le (under_exp R) 301) (b+b)).trans ?_
  rw [← Real.exp_natCast_mul,← Real.exp_natCast_mul,exp_le_exp]
  calc
    _ = (301*↑(b+b:ℕ))*R := by push_cast; ring
    _ ≤ R*R := mul_le_mul_of_nonneg_right bh pos.le
    _ ≤ R^3 := by rw [← sq]; exact pow_le_pow_right₀ (r1 R).le (by decide)

private theorem full {x : ℝ} (hx : 0 ≤ x) (ht : x ≤ R) : Hi R x 1 :=
  (base_hi R).relax hx ht

set_option maxRecDepth 8192 in
private theorem eventual_thin :
    ∀ᶠ t : ℕ in atTop, Hi (t:ℝ) (exp (-(t:ℝ))) (-1000) := by
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1000).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [h,eventually_gt_atTop (0:ℕ)] with t ht hp
  refine ⟨(exp_pos _).le,?_⟩
  have he : (t:ℝ)^1000 * exp (-(t:ℝ)) < 1 := ht
  rw [zpow_neg,show (1000:ℤ) = ↑(1000:ℕ) by rfl,zpow_natCast,← one_div,le_div_iff₀ (by positivity),mul_comm]
  exact he.le

private theorem eventual_all_upper {I : Type} [Finite I] (f : I → ℝ) :
    ∀ᶠ t : ℕ in atTop, ∀ i, f i ≤ (t:ℝ) :=
  Filter.eventually_all.mpr fun _ => tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)

variable {A X D : Type} [Fintype A] [Fintype X] [Fintype D] {b : ℕ}

def Natural (M : Garden A X D b) (t : ℕ) :=
  Window M t (t^400) (t^350) (t^300) (t^270)
    ((t:ℝ)^(205:ℤ)) ((t:ℝ)^(-32:ℤ)) ((t:ℝ)^(-60:ℤ))
    ((t:ℝ)^(-50:ℤ)) ((t:ℝ)^(-1:ℤ)) (exp ((t:ℝ)^3))

theorem ample (M : Garden A X D b) : ∀ᶠ t : ℕ in atTop, Natural M t := by
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [eventual_thin,ht.eventually (eventually_ge_atTop 32),
    ht.eventually (eventually_ge_atTop (Fintype.card A:ℝ)),
    ht.eventually (eventually_ge_atTop (Fintype.card D:ℝ)),
    ht.eventually (eventually_ge_atTop (b:ℝ)),
    ht.eventually (eventually_ge_atTop ((301:ℝ)*↑(b+b:ℕ))),
    eventual_all_upper (fun a => (M.p.w a)⁻¹),
    eventual_all_upper (fun w : Fin (b+b) → Bool × A => normalizer (fun a => M.p.w a.2) w),
    eventual_all_upper (fun w : Fin (b+b-1) → Bool × A => normalizer (fun a => M.p.w a.2) w)]
    with t thin big ca cd sz mul floor n₁ n₂
  have : Fact (2 ≤ (t:ℝ)) := ⟨le_trans (by norm_num) big⟩
  have hcast (n : ℕ) : Scale t ((t^n:ℕ):ℝ) n := ⟨cast_hi t n,cast_lo t n⟩
  have hpow (n : ℤ) : Scale t ((t:ℝ)^n) n := ⟨power_hi _ _,power_lo _ _⟩
  have u : (t:ℝ) ≤ (t:ℝ)^3 := by
    simpa using pow_le_pow_right₀ (r1 (t:ℝ)).le (show (1:ℕ) ≤ 3 by decide)
  have e := u.trans (under_exp _)
  refine ⟨big,thin,hcast 400,hcast 350,hcast 300,hcast 270,hpow _,hpow _,hpow _,hpow _,hpow _,
    full (by positivity) ca,full (by positivity) cd,full (by positivity) sz,
    ?_,n₁,n₂,e,coverage mul (cast_hi t _) (full (by positivity) sz),
    tolerance big _ ((r1 _).le.trans e) (log_exp _).le,
    tolerance big _ (r1 _).le ((log_le_sub_one_of_pos (r0 (t:ℝ))).trans
      ((sub_le_self _ zero_le_one).trans u))⟩
  intro a
  rw [zpow_neg_one]
  exact (inv_le_inv₀ (r0 _) (inv_pos.mpr (M.hp a))).mpr (floor a) |>.trans_eq (inv_inv _)

end Window
end Slate.Garden
end Response.SATGraph
