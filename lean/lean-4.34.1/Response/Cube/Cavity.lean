module

public import Response.Cube.Parameters
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
@[expose] public section

noncomputable section
open Set
namespace Response.Cube

variable {d : ℕ} {A R : ℝ → ℝ} {τ : ℝ}

/-- Use unscaled clocks. A is cavity cumulative acceptance, R is root
cumulative acceptance, so the conditional probability at τ is R τ / τ. -/
structure Cavity (d : ℕ) (τ : ℝ) (A R : ℝ → ℝ) : Prop where
  initial : A 0 = 0
  rootInitial : R 0 = 0
  range : ∀ s ∈ Icc 0 τ, 0 ≤ A s ∧ A s ≤ s
  derivative : ∀ s ∈ Icc 0 τ, HasDerivAt A ((1-A s^3)^(d-2)) s
  rootDerivative : ∀ s ∈ Icc 0 τ, HasDerivAt R ((1-A s^3)^(d-1)) s

theorem log_survival {y : ℝ} (hy : 0 ≤ y) (hu : y ≤ 1/2) :
    -2*y ≤ Real.log (1-y) ∧ Real.log (1-y) ≤ -y := by
  have p : 0 < 1-y := by linarith
  have l := Real.log_le_sub_one_of_pos (inv_pos.mpr p)
  rw [Real.log_inv] at l
  have r : (1-y)⁻¹ ≤ 1 + 2*y := by
    rw [inv_le_iff_one_le_mul₀ p]
    nlinarith
  constructor <;> linarith [Real.log_le_sub_one_of_pos p]

theorem power_sandwich {y : ℝ} {n : ℕ} (hy : 0 ≤ y) (hu : y ≤ 1/2)
    (h1 : n ≤ d) (h2 : d ≤ 2*n) :
    Real.exp (-2*d*y) ≤ (1-y)^n ∧ (1-y)^n ≤ Real.exp (-(d:ℝ)*y/2) := by
  have p : 0 < 1-y := by linarith
  have u : (n:ℝ) ≤ d := by exact_mod_cast h1
  have l : (d:ℝ) ≤ 2*n := by exact_mod_cast h2
  have eq : (1-y)^n = Real.exp (n*Real.log (1-y)) := by
    rw [Real.exp_natCast_mul,Real.exp_log p]
  rw [eq,Real.exp_le_exp,Real.exp_le_exp]
  obtain ⟨a,b⟩ := log_survival hy hu
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left a (Nat.cast_nonneg n : (0:ℝ) ≤ n),
    mul_le_mul_of_nonneg_left b (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

theorem Cavity.cumulative (h : Cavity d τ A R) (small : τ^3 ≤ 1/2) :
    MonotoneOn A (Icc 0 τ) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (fun s hs => (h.derivative s hs).continuousAt.continuousWithinAt)
    (fun s hs => (h.derivative s (interior_subset hs)).hasDerivWithinAt)
  intro s hs
  have y := h.range s (interior_subset hs)
  have e : A s ^ 3 ≤ τ^3 := by
    have r := y.2.trans (interior_subset hs).2
    have := y.1
    gcongr
  exact pow_nonneg (by linarith) _

theorem Cavity.lower (h : Cavity d τ A R) (hd : 4 ≤ d) (ht : 0 < τ) (small : τ^3 ≤ 1/2) :
    Real.log ((d:ℝ)*τ^3) ≤ 7*d*(A τ)^3 := by
  have p : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  obtain ⟨s,hs,eq⟩ := exists_hasDerivAt_eq_slope A (fun s => (1-A s^3)^(d-2)) ht
    (fun s hs => (h.derivative s hs).continuousAt.continuousWithinAt)
    (fun s hs => h.derivative _ (Ioo_subset_Icc_self hs))
  rw [h.initial,sub_zero,sub_zero] at eq
  have y := (h.range s (Ioo_subset_Icc_self hs)).1
  have le := h.cumulative small (Ioo_subset_Icc_self hs) (right_mem_Icc.mpr ht.le) hs.2.le
  have le' : A s ^ 3 ≤ A τ ^ 3 := by gcongr
  have atτ := h.range τ (right_mem_Icc.mpr ht.le)
  have bound : A s^3 ≤ 1/2 := le'.trans ((pow_le_pow_left₀ atτ.1 atτ.2 _).trans small)
  have e := (power_sandwich (d:=d) (n:=d-2) (pow_nonneg y 3) bound (by omega) (by omega)).1
  rw [eq] at e
  have a : τ * Real.exp (-2*d*A τ^3) ≤ A τ := by
    rw [mul_comm,← le_div_iff₀ ht]
    exact le_trans (Real.exp_le_exp.mpr (by nlinarith)) e
  have z : 0 < A τ := lt_of_lt_of_le (by positivity) a
  have m := Real.log_le_log (by positivity : 0 < (d:ℝ)*(τ*Real.exp (-2*d*A τ^3))^3)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) a 3) p.le)
  rw [mul_pow,← mul_assoc,Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_exp] at m
  push_cast at m
  linarith [Real.log_le_self (by positivity : 0 ≤ (d:ℝ)*(A τ)^3)]

theorem Cavity.exp_upper (h : Cavity d τ A R) (hd : 4 ≤ d) (ht : 0 < τ) (small : τ^3 ≤ 1/2) :
    Real.exp ((d:ℝ)*A τ^3/2) ≤ 1+3*(d:ℝ)*τ^3/2 := by
  let G := fun s => Real.exp ((d:ℝ)*A s^3/2)
  let D := fun s => G s * (d * (3 * A s^2 * (1-A s^3)^(d-2))/2)
  have der : ∀ s ∈ Icc 0 τ, HasDerivAt G (D s) s := by
    intro s hs
    convert ((((h.derivative s hs).pow 3).const_mul (d:ℝ)).div_const 2).exp using 1
  obtain ⟨s,hs,e⟩ := exists_hasDerivAt_eq_slope G D ht
    (fun s hs => (der _ hs).continuousAt.continuousWithinAt)
    (fun s hs => der _ (Ioo_subset_Icc_self hs))
  have g0 : G 0 = 1 := by simp [G,h.initial]
  rw [g0,sub_zero] at e
  have p : 4 ≤ (d:ℝ) := by exact_mod_cast hd
  obtain ⟨a,b⟩ := h.range s (Ioo_subset_Icc_self hs)
  have l := b.trans hs.2.le
  have y := (pow_le_pow_left₀ a l 3).trans small
  have surv := (power_sandwich (d:=d) (n:=d-2) (pow_nonneg a 3) y (by omega) (by omega)).2
  rw [neg_mul,neg_div,Real.exp_neg] at surv
  have paid : G s * (1-A s^3)^(d-2) ≤ 1 := by
    have p0 : 0 < G s := Real.exp_pos _
    exact (mul_le_mul_of_nonneg_left surv p0.le).trans_eq (mul_inv_cancel₀ p0.ne')
  have up : D s ≤ (d:ℝ) * 3 * τ^2 / 2 := by
    calc
      _ = (d:ℝ) * 3 * (A s)^2 / 2 * (G s * (1-A s^3)^(d-2)) := by unfold D; ring
      _ ≤ (d:ℝ) * 3 * (A s)^2 / 2 := mul_le_of_le_one_right (by positivity) paid
      _ ≤ _ := by gcongr
  rw [e,div_le_iff₀ ht] at up
  change G τ ≤ _
  linarith

theorem Cavity.upper (h : Cavity d τ A R) (hd : 4 ≤ d) (ht : 0 < τ) (small : τ^3 ≤ 1/2) :
    (d:ℝ)*(A τ)^3 ≤ 4 * Real.log d := by
  let G := fun s => Real.exp ((d:ℝ)*A s^3/2)
  have up : G τ ≤ 1 + 3*(d:ℝ)*τ^3/2 := h.exp_upper hd ht small
  have p : 4 ≤ (d:ℝ) := by exact_mod_cast hd
  have final : G τ ≤ (d:ℝ)^2 := by
    nlinarith [mul_le_mul_of_nonneg_left small (show 0 ≤ (d:ℝ) by positivity)]
  have hh := Real.log_le_log (by unfold G; positivity : 0 < G τ) final
  unfold G at hh
  rw [Real.log_exp,Real.log_pow] at hh
  push_cast at hh
  linarith

theorem Cavity.root_comparison (h : Cavity d τ A R) (hd : 4 ≤ d) (ht : 0 < τ)
    (small : τ^3 ≤ 1/2) : A τ/2 ≤ R τ ∧ R τ ≤ A τ := by
  have diff : ∀ c : ℝ, ∃ s ∈ Ioo 0 τ,
      (1-A s^3)^(d-1) - c * (1-A s^3)^(d-2) = (R τ - c*A τ)/τ := by
    intro c
    have der : ∀ s ∈ Icc 0 τ, HasDerivAt (fun x => R x - c*A x)
        ((1-A s^3)^(d-1) - c*(1-A s^3)^(d-2)) s :=
      fun s hs => (h.rootDerivative s hs).sub ((h.derivative s hs).const_mul c)
    simpa [h.initial,h.rootInitial] using exists_hasDerivAt_eq_slope _ _ ht
      (fun s hs => (der s hs).continuousAt.continuousWithinAt)
      (fun s hs => der s (Ioo_subset_Icc_self hs))
  have e : ∀ s ∈ Ioo 0 τ, (1-A s^3)^(d-2)/2 ≤ (1-A s^3)^(d-1) ∧
      (1-A s^3)^(d-1) ≤ (1-A s^3)^(d-2) := by
    intro s hs
    obtain ⟨a,b⟩ := h.range s (Ioo_subset_Icc_self hs)
    have l := (pow_le_pow_left₀ a (b.trans hs.2.le) 3).trans small
    rw [show d-1 = d-2+1 by omega,pow_succ (1-A s^3) (d-2)]
    have p : 0 ≤ (1-A s^3)^(d-2) := pow_nonneg (by linarith) _
    constructor <;> nlinarith [pow_nonneg a 3]
  obtain ⟨s,hs,es⟩ := diff (1/2)
  obtain ⟨t,ht',et⟩ := diff 1
  rw [eq_div_iff ht.ne'] at es et
  constructor
  · linarith [mul_le_mul_of_nonneg_right (e s hs).1 ht.le]
  · linarith [mul_le_mul_of_nonneg_right (e t ht').2 ht.le]

theorem Cavity.coarse (h : Cavity d τ A R) (hd : 4 ≤ d) (ht : 0 < τ)
    (small : τ^3 ≤ 1/2) (tiny : τ ≤ 1/(base d)^999) {c : ℝ}
    (speed : 56*c^3*Real.log d ≤ Real.log ((d:ℝ)*τ^3)) :
    TreeScale d c 2 τ (R τ / τ) := by
  have h0 : 1 < (d:ℝ) := by exact_mod_cast (show 1 < d by omega)
  have p : 0 < (d:ℝ) := by linarith
  have lp := Real.log_pos h0
  have r := radius_cube p lp
  have a := h.range τ (right_mem_Icc.mpr ht.le)
  obtain ⟨l,u⟩ := h.root_comparison hd ht small
  have g : 0 ≤ R τ := by linarith [a.1]
  refine ⟨tiny,div_nonneg g ht.le,(div_le_one ht).mpr (u.trans a.2),?_⟩
  rw [mul_div_cancel₀ _ ht.ne']
  have pos : 0 < radius d := Real.exp_pos _
  constructor
  · apply le_of_pow_le_pow_left₀ (n:=3) (by decide) (by positivity)
    have z := pow_le_pow_left₀ (by linarith [a.1] : 0 ≤ A τ/2) l 3
    have m : c^3*Real.log d ≤ d*(R τ)^3 := by
      linarith [h.lower hd ht small,mul_le_mul_of_nonneg_left z p.le]
    rw [mul_pow,r,mul_pow]
    linarith only [mul_le_mul_of_nonneg_left m (sq_nonneg (d:ℝ))]
  · apply le_of_pow_le_pow_left₀ (n:=3) (by decide) (by positivity)
    have m := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ g u 3) p.le).trans (h.upper hd ht small)
    rw [mul_pow,mul_pow,r]
    have y : (d:ℝ)*R τ^3 ≤ 8*Real.log d := by linarith
    linarith only [mul_le_mul_of_nonneg_left y (sq_nonneg (d:ℝ))]

def windowTime (γ : ℝ) (d : ℕ) :=
  Real.exp ((γ-1)*Real.log d/3)

theorem time_pos (γ : ℝ) (d : ℕ) : 0 < windowTime γ d := Real.exp_pos _

theorem time_small {γ : ℝ} (hg : γ ≤ 1/1000) (d : ℕ) :
    windowTime γ d ≤ 1 / (base d)^999 ∧ windowTime γ d ≤ 1 := by
  have l : 0 ≤ Real.log d := by
    by_cases hd : d = 0
    · simp [hd]
    · exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ d by omega))
  have e : windowTime γ d ≤ 1 / (base d)^999 := by
    unfold windowTime base
    rw [one_div,← Real.exp_natCast_mul,← Real.exp_neg,Real.exp_le_exp]
    push_cast
    nlinarith
  exact ⟨e,e.trans ((div_le_one (by unfold base; positivity)).mpr
    (one_le_pow₀ (Real.one_le_exp_iff.mpr (div_nonneg l (by norm_num)))))⟩

theorem time_log (γ : ℝ) (hd : 0 < (d:ℝ)) :
    Real.log ((d:ℝ)*(windowTime γ d)^3) = γ*Real.log d := by
  unfold windowTime
  rw [Real.log_mul hd.ne' (by positivity),Real.log_pow,Real.log_exp]
  push_cast
  ring

theorem Cavity.scale_at_window {γ : ℝ} (hp : 0 < γ) (hg : γ ≤ 1/1000)
    (hd : 4 ≤ d) (hx : 32 ≤ base d) (h : Cavity d (windowTime γ d) A R) :
    TreeScale d (γ/56) 2 (windowTime γ d) (R (windowTime γ d) / windowTime γ d) := by
  have tiny := (time_small hg d).1
  have p : 1 < (d:ℝ) := by exact_mod_cast (show 1 < d by omega)
  have pos := time_pos γ d
  have t : windowTime γ d ≤ 1/2 := by
    apply tiny.trans
    have hx' : 1 ≤ base d := by linarith
    have l : base d ≤ base d ^ 999 := by
      simpa using pow_le_pow_right₀ hx' (show (1:ℕ) ≤ 999 by decide)
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  apply h.coarse hd pos ((pow_le_of_le_one pos.le (time_small hg d).2 (by decide : 3 ≠ 0)).trans t) tiny
  rw [time_log γ (by linarith)]
  apply mul_le_mul_of_nonneg_right _ (Real.log_pos p).le
  have z := pow_le_of_le_one (by positivity : 0 ≤ γ/56) (by linarith) (by decide : 3 ≠ 0)
  linarith

end Response.Cube
