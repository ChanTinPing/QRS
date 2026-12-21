module

public import Response.SAT.GTailCap
@[expose] public section
open scoped BigOperators
open Finset
namespace Response.SAT.Frame.Horner
set_option maxRecDepth 2000
set_option maxHeartbeats 1000000

def unit : ℕ := 10000000000

def fl (a b : ℕ) : ℕ := (unit * a) / b

def ce (a b : ℕ) : ℕ := (unit * a + b - 1) / b

theorem unit_pos : 0 < (unit : ℝ) := by norm_num [unit]

theorem floor_sound (a b : ℕ) (hb : b ≠ 0) : (fl a b : ℝ) / unit ≤ (a : ℝ) / b := by
  apply (div_le_div_iff₀ unit_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb))).2
  rw [← Nat.cast_mul, ← Nat.cast_mul]
  have h : fl a b * b ≤ a * unit := by simpa only [fl, Nat.mul_comm a unit] using Nat.div_mul_le_self (unit*a) b
  exact_mod_cast h

theorem ceil_sound (a b : ℕ) (hb : b ≠ 0) : (a : ℝ) / b ≤ (ce a b : ℝ) / unit := by
  apply (div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb)) unit_pos).2
  rw [← Nat.cast_mul, ← Nat.cast_mul]
  have h := Nat.mod_add_div (unit*a+b-1) b
  have hr := Nat.mod_lt (unit*a+b-1) (Nat.pos_of_ne_zero hb)
  have : a*unit ≤ ce a b*b := by
    unfold ce
    rw [Nat.mul_comm a unit, Nat.mul_comm (_ / b) b]
    omega
  exact_mod_cast this

def lower (C : ℕ → ℕ) (Y : ℕ) : ℕ → ℕ → ℕ
  | _,0 => 0
  | t,n+1 => C t + fl (Y * lower C Y (t+1) n) (unit*unit)

def upper (C : ℕ → ℕ) (Y : ℕ) : ℕ → ℕ → ℕ
  | _,0 => 0
  | t,n+1 => C t + ce (Y * upper C Y (t+1) n) (unit*unit)

noncomputable def eval (A : ℕ → ℝ) (y : ℝ) : ℕ → ℕ → ℝ
  | _,0 => 0
  | t,n+1 => A t + y * eval A y (t+1) n

theorem eval_nn {A : ℕ → ℝ} {y : ℝ} (hy : 0 ≤ y) {t n : ℕ}
    (hA : ∀ i, t ≤ i → i < t+n → 0 ≤ A i) : 0 ≤ eval A y t n := by
  induction n generalizing t with
  | zero => simp [eval]
  | succ n ih =>
    rw [eval]
    exact add_nonneg (hA t (le_refl _) (by omega))
      (mul_nonneg hy (ih (fun i hl hu => hA i (by omega) (by omega))))

theorem lower_sound {A : ℕ → ℝ} {C : ℕ → ℕ} {Y t n : ℕ} {y : ℝ}
    (hy : (Y : ℝ)/unit ≤ y)
    (hC : ∀ i, t ≤ i → i < t+n → (C i : ℝ)/unit ≤ A i) :
    (lower C Y t n : ℝ)/unit ≤ eval A y t n := by
  induction n generalizing t with
  | zero => simp [lower, eval]
  | succ n ih =>
    rw [lower, eval, Nat.cast_add, add_div]
    refine add_le_add (hC t (le_refl _) (by omega)) ?_
    refine (floor_sound _ _ (by norm_num [unit])).trans ?_
    rw [Nat.cast_mul,Nat.cast_mul,mul_div_mul_comm]
    exact mul_le_mul hy (ih (fun i hl hu => hC i (by omega) (by omega)))
      (by positivity) (by linarith [show 0 ≤ (Y : ℝ)/unit from by positivity])

theorem upper_sound {A : ℕ → ℝ} {C : ℕ → ℕ} {Y t n : ℕ} {y : ℝ}
    (hy : 0 ≤ y) (hY : y ≤ (Y : ℝ)/unit)
    (hA : ∀ i, t ≤ i → i<t+n → 0 ≤ A i)
    (hC : ∀ i, t ≤ i → i<t+n → A i ≤ (C i : ℝ)/unit) :
    eval A y t n ≤ (upper C Y t n : ℝ)/unit := by
  induction n generalizing t with
  | zero => simp [upper, eval]
  | succ n ih =>
    rw [eval, upper, Nat.cast_add, add_div]
    refine add_le_add (hC t (le_refl _) (by omega)) ?_
    refine le_trans ?_ (ceil_sound _ _ (by norm_num [unit]))
    rw [Nat.cast_mul,Nat.cast_mul,mul_div_mul_comm]
    exact mul_le_mul hY
      (ih (fun i hl hu => hA i (by omega) (by omega))
          (fun i hl hu => hC i (by omega) (by omega)))
      (eval_nn hy (fun i hl hu => hA i (by omega) (by omega))) (by positivity)

theorem eval_sum (A : ℕ → ℝ) (y : ℝ) (t n : ℕ) :
    eval A y t n = ∑ j ∈ range n, A (t+j) * y^j := by
  induction n generalizing t with
  | zero => simp [eval]
  | succ n ih =>
    rw [eval, ih, sum_range_succ', mul_sum]
    simp only [Nat.add_zero, pow_zero, mul_one, add_comm (A t)]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [show t+(i+1) = t+1+i by omega, pow_succ]
    ring

def num (i : ℕ) : ℕ := coeffNum i * capDen i

def den (i : ℕ) : ℕ := 100000*100^i * capNum i

noncomputable def coef (i : ℕ) : ℝ := coeff i / exactCap i

theorem den_pos (i : ℕ) (hi : i < 400) : 0 < den i := by
  have hn := (cap_positions ⟨i,hi⟩).2.2.1
  unfold den
  positivity

theorem coef_exact (i : ℕ) (hi : i < 400) : coef i = (num i : ℝ) / den i := by
  obtain ⟨_,_,hn,hd⟩ := cap_positions ⟨i,hi⟩
  have hn' : (0:ℝ) < capNum i := Nat.cast_pos.mpr hn
  have hd' : (0:ℝ) < capDen i := Nat.cast_pos.mpr hd
  unfold coef num den
  rw [coeff_exact,exactCap]
  push_cast
  field_simp

theorem coef_nn (i : ℕ) : 0 ≤ coef i := by
  unfold coef exactCap
  exact div_nonneg (coeff_nn i) (by positivity)

def xNum (j : ℕ) : ℕ := 31^j

def xDen (j : ℕ) : ℕ := 32^j

noncomputable def rootNode (j : ℕ) : ℝ := (31/32:ℝ)^j

theorem xDen_pos (j : ℕ) : 0 < xDen j := by unfold xDen; positivity

theorem root_eq (j : ℕ) : rootNode j = (xNum j : ℝ) / xDen j := by
  unfold rootNode xNum xDen
  push_cast
  exact div_pow _ _ _

theorem root_pos (j : ℕ) : 0 < rootNode j := by unfold rootNode; positivity

theorem root_le_one (j : ℕ) : rootNode j ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

def yNum (j : ℕ) : ℕ := xDen j ^ 2 - xNum j ^ 2

def yDen (j : ℕ) : ℕ := xDen j ^ 2

noncomputable def point (j : ℕ) : ℝ := 1 - rootNode j ^ 2

theorem yDen_pos (j : ℕ) : 0 < yDen j := by unfold yDen; have := xDen_pos j; positivity

theorem point_nn (j : ℕ) : 0 ≤ point j := by
  unfold point
  have h := root_le_one j
  have hp := root_pos j
  nlinarith

theorem point_eq (j : ℕ) : point j = (yNum j : ℝ) / yDen j := by
  have h : xNum j ≤ xDen j := Nat.pow_le_pow_left (by decide : 31 ≤ 32) _
  have hd : (0:ℝ)<xDen j := Nat.cast_pos.mpr (xDen_pos j)
  unfold point yNum yDen
  rw [Nat.cast_sub (Nat.pow_le_pow_left h _), root_eq]
  push_cast
  field_simp

def lowH (j : ℕ) : ℕ :=
  lower (fun i => fl (num i) (den i)) (fl (yNum j) (yDen j)) 0 400

def upH (j : ℕ) : ℕ :=
  upper (fun i => ce (num i) (den i)) (ce (yNum j) (yDen j)) 0 400

def upH2 (j : ℕ) : ℕ :=
  upper (fun i => ce ((i+1)*(i+2)*num (i+2)) (den (i+2)))
    (ce (yNum j) (yDen j)) 0 398

noncomputable def h2 (y : ℝ) : ℝ :=
  ∑ i ∈ range 398, ((i:ℝ)+1)*((i:ℝ)+2)*coef (i+2)*y^i

theorem lowH_sound (j : ℕ) : (lowH j : ℝ) / unit ≤ poly exactCap 400 (point j) := by
  have he := lower_sound (t := 0) (n := 400) (A := coef)
    (C := fun i => fl (num i) (den i)) (y := point j)
    (by rw [point_eq]; exact floor_sound _ _ (yDen_pos j).ne')
    (fun i _ hi => by rw [coef_exact i (by omega)]; exact floor_sound _ _ (den_pos i (by omega)).ne')
  rw [eval_sum] at he
  simpa [coef, poly, lowH] using he

theorem upH_sound (j : ℕ) : poly exactCap 400 (point j) ≤ (upH j : ℝ) / unit := by
  have he := upper_sound (t := 0) (n := 400) (A := coef)
    (C := fun i => ce (num i) (den i)) (y := point j)
    (point_nn j) (by rw [point_eq]; exact ceil_sound _ _ (yDen_pos j).ne')
    (fun i _ _ => coef_nn i)
    (fun i _ hi => by rw [coef_exact i (by omega)]; exact ceil_sound _ _ (den_pos i (by omega)).ne')
  rw [eval_sum] at he
  simpa [coef, poly, upH] using he

theorem upH2_sound (j : ℕ) : h2 (point j) ≤ (upH2 j : ℝ) / unit := by
  have he := upper_sound (t := 0) (n := 398)
    (A := fun i => ((i:ℝ)+1)*((i:ℝ)+2)*coef (i+2))
    (C := fun i => ce ((i+1)*(i+2)*num (i+2)) (den (i+2))) (y := point j)
    (point_nn j) (by rw [point_eq]; exact ceil_sound _ _ (yDen_pos j).ne')
    (fun i _ _ => mul_nonneg (by positivity) (coef_nn (i+2)))
    (fun i _ hi => by
      rw [coef_exact (i+2) (by omega), ← mul_div_assoc]
      exact_mod_cast ceil_sound ((i+1)*(i+2)*num (i+2)) _ (den_pos (i+2) (by omega)).ne')
  rw [eval_sum] at he
  simpa [h2, upH2] using he

def charge (j : ℕ) : ℕ := fl (xNum j * lowH j) (unit * xDen j)

def lossNum (j : ℕ) : ℕ :=
  169 * (xNum j * xDen j ^ 4 * upH (j+1) + 4*xNum j^5*upH2 (j+1))

def lossDen (j : ℕ) : ℕ := 1280000 * xDen j ^ 5

def loss (j : ℕ) : ℕ := ce (lossNum j) (unit * lossDen j)

noncomputable def interpLoss (j : ℕ) : ℝ :=
  (169/320000:ℝ) * rootNode j *
    (poly exactCap 400 (point (j+1))/4 + rootNode j^4 * h2 (point (j+1)))

theorem charge_sound (j : ℕ) :
    (charge j : ℝ) / unit ≤ rootNode j * poly exactCap 400 (point j) := by
  have hd := xDen_pos j
  have hu : 0 < unit := by norm_num [unit]
  refine (floor_sound _ _ (Nat.mul_pos hu hd).ne').trans ?_
  rw [root_eq]
  push_cast
  rw [mul_comm (unit:ℝ), ← div_mul_div_comm]
  exact mul_le_mul_of_nonneg_left (lowH_sound j) (by positivity)

theorem lossDen_pos (j : ℕ) : 0 < lossDen j := by
  unfold lossDen
  have := xDen_pos j
  positivity

theorem loss_sound (j : ℕ) : interpLoss j ≤ (loss j : ℝ) / unit := by
  have hd := lossDen_pos j
  have hu : 0 < unit := by norm_num [unit]
  refine le_trans ?_ (ceil_sound _ _ (Nat.mul_pos hu hd).ne')
  have hr := root_pos j
  have e : (lossNum j : ℝ) / (unit * lossDen j : ℕ) =
      (169/320000:ℝ) * rootNode j *
        (((upH (j+1) : ℝ)/unit)/4 + rootNode j^4 * ((upH2 (j+1) : ℝ)/unit)) := by
    unfold lossNum lossDen
    rw [root_eq]
    push_cast
    have hx : (0:ℝ) < xDen j := Nat.cast_pos.mpr (xDen_pos j)
    field_simp [unit_pos.ne', hx.ne']
    ring
  rw [e, interpLoss]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (div_le_div_of_nonneg_right (upH_sound (j+1)) (by norm_num))
      (mul_le_mul_of_nonneg_left (upH2_sound (j+1)) (by positivity))) (by positivity)

noncomputable def first (n : ℕ) (v : ℝ) : ℝ := n*v^(n-1)
noncomputable def second (n : ℕ) (w : ℝ) : ℝ := n*(n-1:ℕ)*w^(n-2)

theorem power_taylor {z v w : ℝ} (hz : 0 ≤ z) (hv : 0 ≤ v)
    (hzw : z ≤ w) (hvw : v ≤ w) (n : ℕ) :
    z^n - v^n - first n v * (z-v) ≤ second n w / 2 * (z-v)^2 := by
  induction n with
  | zero => norm_num [first,second]
  | succ n ih =>
    cases n with
    | zero => norm_num [first,second]
    | succ n =>
      have hw : 0 ≤ w := hz.trans hzw
      have hmul := mul_le_mul_of_nonneg_left ih hz
      have hvw' := pow_le_pow_left₀ hv hvw n
      have hzpow (hn : n ≠ 0) : z * w^(n-1) ≤ w^n := by
        cases n with
        | zero => exact (hn rfl).elim
        | succ n =>
          simp only [Nat.add_sub_cancel, pow_succ]
          nlinarith [mul_le_mul_of_nonneg_right hzw (pow_nonneg hw n)]
      rw [first,second] at hmul
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hmul
      rw [first,second]
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      have heq : z^(n+1+1) - v^(n+1+1) - (↑n+1+1)*v^(n+1)*(z-v) =
          z*(z^(n+1)-v^(n+1)-(↑n+1)*v^n*(z-v)) + (↑n+1)*v^n*(z-v)^2 := by
        simp only [pow_succ z (n+1), pow_succ v (n+1), pow_succ v n]
        ring
      rw [heq]
      rw [show n+1+1-2 = n by omega]
      rw [show n+1-2 = n-1 by omega] at hmul
      by_cases hn : n = 0
      · subst n
        norm_num at hmul ⊢
      · have hb := mul_le_mul_of_nonneg_right (hzpow hn)
          (show 0 ≤ ((n:ℝ)+1)*n/2*(z-v)^2 by positivity)
        have hc := mul_le_mul_of_nonneg_right hvw'
          (show 0 ≤ ((n:ℝ)+1)*(z-v)^2 by positivity)
        nlinarith only [hmul,hb,hc]
noncomputable def h (z : ℝ) : ℝ := poly exactCap 400 z
noncomputable def h1 (v : ℝ) : ℝ := ∑ i ∈ range 400, coef i * first i v

theorem h_eq (z : ℝ) : h z = ∑ i ∈ range 400, coef i * z^i := rfl

theorem h_nn {z : ℝ} (hz : 0 ≤ z) : 0 ≤ h z := by
  rw [h_eq]
  exact sum_nonneg fun i _ => mul_nonneg (coef_nn i) (pow_nonneg hz i)

theorem h_mono {z w : ℝ} (hz : 0 ≤ z) (hzw : z ≤ w) : h z ≤ h w := by
  simp only [h_eq]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz hzw i) (coef_nn i)

theorem h1_nn {v : ℝ} (hv : 0 ≤ v) : 0 ≤ h1 v := by
  unfold h1 first
  exact sum_nonneg fun i _ => mul_nonneg (coef_nn i) (by positivity)

theorem h2_nn {w : ℝ} (hw : 0 ≤ w) : 0 ≤ h2 w := by
  unfold h2
  exact sum_nonneg fun i _ => mul_nonneg (by have := coef_nn (i+2); positivity)
    (pow_nonneg hw i)

theorem second_sum (w : ℝ) :
    (∑ i ∈ range 400, coef i * second i w) = h2 w := by
  change (∑ i ∈ range (399+1), coef i * second i w) = h2 w
  rw [sum_range_succ']
  change (∑ i ∈ range (398+1), coef (i+1) * second (i+1) w) + _ = _
  rw [sum_range_succ']
  simp only [second, show (0:ℕ)+1-1 = 0 by decide, Nat.cast_zero, zero_mul, mul_zero, add_zero]
  unfold h2
  apply sum_congr rfl
  intro i _
  have a : i+1+1-1 = i+1 := by omega
  have b : i+1+1-2 = i := by omega
  rw [a,b,show i+1+1 = i+2 by omega]
  push_cast
  ring

theorem h_taylor {z v w : ℝ} (hz : 0 ≤ z) (hv : 0 ≤ v)
    (hzw : z ≤ w) (hvw : v ≤ w) :
    h z ≤ h v + h1 v*(z-v) + h2 w/2*(z-v)^2 := by
  have hx := sum_le_sum (s := range 400) (fun (i : ℕ) _ =>
    mul_le_mul_of_nonneg_left (power_taylor hz hv hzw hvw i) (coef_nn i))
  have hl : (∑ i ∈ range 400, coef i * (z^i - v^i - first i v*(z-v))) =
      h z - h v - h1 v*(z-v) := by
    simp only [h_eq, h1, sum_mul, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [hl] at hx
  have hr : (∑ i ∈ range 400, coef i * (second i w / 2 * (z-v)^2)) =
      h2 w/2*(z-v)^2 := by
    simp only [← mul_assoc, ← mul_div_assoc, ← sum_mul, ← sum_div, second_sum]
  rw [hr] at hx
  linarith only [hx]

theorem root_step (j : ℕ) : rootNode (j+1) = (31/32:ℝ)*rootNode j := by
  rw [rootNode, pow_succ]
  exact mul_comm _ _

/-- Exact algebra of the square-root interpolation weights.
The upper bound on its loss uses no differentiability or transcendental
evaluation of the mesh. -/
theorem weighted_h {s t x₀ x₁ D x y : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s+t=1)
    (hx₁ : 0 < x₁) (hx₁' : x₁ ≤ 1)
    (hr : x₀=(31/32:ℝ)*x₁) (hD : D=s*x₀^2+t*x₁^2)
    (hx : x=Real.sqrt D) (hy : y=s*x₀+t*x₁) :
    (s*x₀^2*h (1-x₀^2)+t*x₁^2*h (1-x₁^2))/y ≤
      x*h (1-D) + (169/320000:ℝ)*x₁*(h (1-x₀^2)/4+x₁^4*h2 (1-x₀^2)) := by
  have hx₀ : 0 < x₀ := by rw [hr]; positivity
  have hlo : x₀ ≤ x₁ := by rw [hr]; linarith
  have lo2 : x₀^2 ≤ x₁^2 := pow_le_pow_left₀ hx₀.le hlo _
  have h₀ : x₀^2 ≤ D := by nlinarith [mul_nonneg ht (sub_nonneg.mpr lo2)]
  have h₁ : D ≤ x₁^2 := by nlinarith [mul_nonneg hs (sub_nonneg.mpr lo2)]
  have hD₀ : 0 ≤ D := (sq_nonneg x₀).trans h₀
  have hn : 0 ≤ x := hx ▸ Real.sqrt_nonneg _
  have hx2 : x^2=D := hx ▸ Real.sq_sqrt hD₀
  have hxlo : x₀ ≤ x := by nlinarith
  have hxhi : x ≤ x₁ := by nlinarith
  have hylo : x₀ ≤ y := by nlinarith [mul_nonneg ht (sub_nonneg.mpr hlo)]
  have hys : 0 < y := hx₀.trans_le hylo
  have hst4 : s*t ≤ 1/4 := by nlinarith [sq_nonneg (s-t)]
  have hvx : D-y^2 = s*t*(x₁-x₀)^2 := by
    calc
      D-y^2 = (s+t)*(s*x₀^2+t*x₁^2)-(s*x₀+t*x₁)^2 := by rw [hst,one_mul,hD,hy]
      _ = _ := by ring
  have hv : s*x₀^2*(x₀^2-D)+t*x₁^2*(x₁^2-D)=s*t*(x₁^2-x₀^2)^2 := by
    calc
      _ = (s+t)*(s*x₀^2*x₀^2+t*x₁^2*x₁^2)-(s*x₀^2+t*x₁^2)^2 := by
        rw [hst,one_mul,hD]; ring
      _ = _ := by ring
  have hvar : s*(x₀^2-D)^2+t*(x₁^2-D)^2=s*t*(x₁^2-x₀^2)^2 := by
    calc
      _ = s*x₀^2*(x₀^2-D)+t*x₁^2*(x₁^2-D) := by
        conv_rhs => skip
        ring_nf
        linear_combination (D^2)*hst + D*hD
      _ = _ := hv
  have hnon : y ≤ x := by nlinarith [mul_nonneg (mul_nonneg hs ht) (sq_nonneg (x₁-x₀))]
  have hv1 : (x-y) ≤ (169/1280000:ℝ)*y := by
    have hm := mul_le_mul_of_nonneg_right hst4 (sq_nonneg (x₁-x₀))
    have hm2 : (x₁-x₀)^2/4 ≤ (169/1280000:ℝ)*(y*(x+y)) := by
      rw [hr]
      have hy2 : (31/32:ℝ)*x₁ ≤ y := by linarith
      have hx3 : (31/32:ℝ)*x₁ ≤ x := by linarith
      have hb := mul_le_mul hy2 (show (31/16:ℝ)*x₁ ≤ x+y by linarith) (by positivity) hys.le
      nlinarith only [hb, sq_nonneg x₁]
    have hp : 0 < x+y := by positivity
    apply le_of_mul_le_mul_right ?_ hp
    nlinarith only [hm,hm2,hvx,hx2]
  have hW : 0 ≤ 1-x₀^2 := by nlinarith
  have hV : 0 ≤ 1-D := by nlinarith
  have hZ : 0 ≤ 1-x₁^2 := by nlinarith
  have hc0 := h_taylor hW hV (le_refl _) (show 1-D ≤ 1-x₀^2 by linarith)
  have hc1 := h_taylor hZ hV (show 1-x₁^2 ≤ 1-x₀^2 by linarith)
    (show 1-D ≤ 1-x₀^2 by linarith)
  have hh0 := h_mono hV (show 1-D ≤ 1-x₀^2 by linarith)
  have hh1 := h1_nn hV
  have hh2 := h2_nn hW
  have hM := h_nn hV
  have hB := h_nn hW
  let V := h2 (1-x₀^2)
  let Q := s*x₀^2*(x₀^2-D)^2+t*x₁^2*(x₁^2-D)^2
  have hend : s*x₀^2*h (1-x₀^2)+t*x₁^2*h (1-x₁^2) ≤ D*h (1-D)+ V/2*Q := by
    have e0 := mul_le_mul_of_nonneg_left hc0 (by positivity : 0 ≤ s*x₀^2)
    have e1 := mul_le_mul_of_nonneg_left hc1 (by positivity : 0 ≤ t*x₁^2)
    have ep := mul_nonneg hh1 (show 0 ≤ s*x₀^2*(x₀^2-D)+t*x₁^2*(x₁^2-D) by
      rw [hv]; positivity)
    unfold V Q
    nlinarith only [e0,e1,ep,show D*h (1-D) = (s*x₀^2+t*x₁^2)*h (1-D) by rw [← hD]]
  have hzer : D*h (1-D) ≤ y*(x*h (1-D)+(169/1280000:ℝ)*x₁*h (1-x₀^2)) := by
    have e := mul_le_mul_of_nonneg_right hv1
      (mul_nonneg hn hM)
    have f := mul_le_mul hxhi hh0 hM hx₁.le
    have g := mul_le_mul_of_nonneg_left f (show 0 ≤ (169/1280000:ℝ)*y by positivity)
    nlinarith only [e,g,show D*h (1-D) = x^2*h (1-D) by rw [hx2]]
  have hQ₀ : Q ≤ x₁^2*(s*(x₀^2-D)^2+t*(x₁^2-D)^2) := by
    have hq := mul_le_mul_of_nonneg_right lo2
      (show 0 ≤ s*(x₀^2-D)^2 by positivity)
    unfold Q
    nlinarith only [hq]
  have hQ₁ : V/2*Q ≤ y*((169/320000:ℝ)*x₁^5*V) := by
    have e := hQ₀.trans (mul_le_mul_of_nonneg_left
      (show s*(x₀^2-D)^2+t*(x₁^2-D)^2 ≤ (x₁^2-x₀^2)^2/4 by
        rw [hvar]
        nlinarith only [mul_le_mul_of_nonneg_right hst4 (sq_nonneg (x₁^2-x₀^2))])
      (sq_nonneg x₁))
    have e' : x₁^2*((x₁^2-x₀^2)^2/4) ≤ 2*y*((169/320000:ℝ)*x₁^5) := by
      rw [hr]
      have hb := mul_le_mul_of_nonneg_right hylo (pow_nonneg hx₁.le 5)
      rw [hr] at hb
      nlinarith only [hb, pow_nonneg hx₁.le 6]
    have he := mul_le_mul_of_nonneg_left (e.trans e') (show 0 ≤ V/2 by
      exact div_nonneg hh2 (by norm_num))
    nlinarith only [he]
  apply (div_le_iff₀ hys).2
  nlinarith only [hend,hzer,hQ₁]

theorem grid_h (j : ℕ) {s t D : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s+t=1)
    (hD : D=s*rootNode (j+1)^2+t*rootNode j^2) :
    (s*rootNode (j+1)*((charge (j+1):ℝ)/unit)+t*rootNode j*((charge j:ℝ)/unit)) /
      (s*rootNode (j+1)+t*rootNode j) - (loss j:ℝ)/unit ≤
      Real.sqrt D * poly exactCap 400 (1-D) := by
  let x₀ := rootNode (j+1)
  let x₁ := rootNode j
  let y := s*x₀+t*x₁
  have h₀ : 0 < x₀ := root_pos _
  have h₁ : 0 < x₁ := root_pos _
  have hy : 0 < y := by
    rcases lt_or_ge 0 s with hps | hn
    · exact add_pos_of_pos_of_nonneg (mul_pos hps h₀) (mul_nonneg ht h₁.le)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hs h₀.le)
        (mul_pos (show 0 < t by linarith) h₁)
  have hg := weighted_h hs ht hst h₁ (root_le_one _) (root_step j) hD rfl rfl
  have hc₀ := mul_le_mul_of_nonneg_left (charge_sound (j+1)) (mul_nonneg hs h₀.le)
  have hc₁ := mul_le_mul_of_nonneg_left (charge_sound j) (mul_nonneg ht h₁.le)
  have hc₂ : (s*x₀*((charge (j+1):ℝ)/unit)+t*x₁*((charge j:ℝ)/unit))/y ≤
    (s*x₀^2*h (1-x₀^2)+t*x₁^2*h (1-x₁^2))/y := by
    apply div_le_div_of_nonneg_right _ hy.le
    change s*x₀*((charge (j+1):ℝ)/unit)+t*x₁*((charge j:ℝ)/unit) ≤
      s*x₀^2*h (1-x₀^2)+t*x₁^2*h (1-x₁^2)
    exact add_le_add (by
      simpa only [point,h,pow_two,mul_assoc] using hc₀) (by
      simpa only [point,h,pow_two,mul_assoc] using hc₁)
  change _ - (loss j:ℝ)/unit ≤ Real.sqrt D * h (1-D)
  have hl : (169/320000:ℝ)*x₁*(h (1-x₀^2)/4+x₁^4*h2 (1-x₀^2)) ≤ (loss j:ℝ)/unit :=
    loss_sound j
  linarith only [hc₂,hg,hl]

end Response.SAT.Frame.Horner
#print axioms Response.SAT.Frame.Horner.charge_sound
#print axioms Response.SAT.Frame.Horner.loss_sound
#print axioms Response.SAT.Frame.Horner.grid_h
