module

public import Response.SAT.GFold
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.SAT.Frame
open ER (Law UnitInterval)
open SATModel.Field (Alive spectrum Box Rates)
open SATModel.Field.Mesh (surrogate)
variable {P Q : Law} {r D d E : ℝ}

def modal (R : ℝ → ℝ → ℝ) (E : ℝ) :=
  ∀ c ∈ Set.Ioc (0:ℝ) 1, ∀ e ∈ Set.Ioc (0:ℝ) 1, |R c e| ≤ E / √(c*e)

theorem modal.div_bound {R : ℝ → ℝ → ℝ} (h : modal R E) (he : 0 ≤ E)
    (c e m : ℝ) (hc : c ∈ Set.Ioc (0:ℝ) 1) (hd : e ∈ Set.Ioc (0:ℝ) 1)
    (hm : 0 ≤ m) (hb : 1 ≤ m^2*(c*e)) : |R c e| ≤ m*E := by
  have h0 := mul_pos hc.1 hd.1
  refine (h c hc e hd).trans ((div_le_iff₀ (sqrt_pos.mpr h0)).mpr ?_)
  have h1 : 1 ≤ m*√(c*e) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt h0.le,one_pow]
    exact hb
  rw [mul_comm m E,mul_assoc]
  exact le_mul_of_one_le_right he h1

def budgetZ (i : Bool) : ℝ := if i then 93 else 17

set_option maxHeartbeats 1200000 in
theorem modal.cost {R : ℝ → ℝ → ℝ} (h : modal R E) (he : 0 ≤ E) (i : Bool) :
    |12.80036*mixZ i R| ≤ budgetZ i*E := by
  have h0 := abs_le.mp (h.div_bound he 1 1 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num))
  have h1 := abs_le.mp (h.div_bound he 0.80 1 1.12 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num))
  have h2 := abs_le.mp (h.div_bound he 0.46 1 1.475 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num))
  have h3 := abs_le.mp (h.div_bound he 0.44 1 1.508 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num))
  have h4 := abs_le.mp (h.div_bound he 0.01 1 10 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num))
  have h5 := abs_le.mp (h.div_bound he 1 0.80 1.12 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num))
  have h6 := abs_le.mp (h.div_bound he 1 0.46 1.475 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num))
  have h7 := abs_le.mp (h.div_bound he 1 0.44 1.508 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num))
  have h8 := abs_le.mp (h.div_bound he 1 0.01 10 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num))
  have h9 := abs_le.mp (h.div_bound he 1 0.73 1.171 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num))
  have h10 := abs_le.mp (h.div_bound he 0.73 1 1.171 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num))
  have h11 := abs_le.mp (h.div_bound he squareScale squareScale 1.587 (by norm_num [squareScale]) (by norm_num [squareScale])
    (by norm_num) (by norm_num [squareScale]))
  cases i <;> simp only [mixZ,blend,ite_true,Bool.false_eq_true,ite_false,budgetZ]
  all_goals
    rw [abs_le]
    norm_num [β,squareScale] at *
    constructor <;> linarith only [he,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]

theorem mix_sub (i : Bool) (f g : ℝ → ℝ → ℝ) :
    mixZ i (fun c e => f c e-g c e) = mixZ i f-mixZ i g := by
  cases i <;> simp only [mixZ,blend,ite_true,Bool.false_eq_true,ite_false] <;> ring

def priceZ (P : Law) (i : Bool) (r D : ℝ) :=
  12.80036*mixZ i (panelZ P r D)

theorem price_compare (hp : Alive P) (hq : Alive Q) (hr : r ∈ Set.Ioc (0:ℝ) 1)
    (hD : D ∈ Set.Ioc (0:ℝ) 1) (i : Bool) :
    |priceZ P i r D-priceZ Q i r D| ≤ budgetZ i*(2*‖spectrum P-spectrum Q‖) := by
  have h : modal (fun c e => panelZ P r D c e-panelZ Q r D c e)
      (2*‖spectrum P-spectrum Q‖) := by
    intro c hc e he
    dsimp only [panelZ]
    rw [←sub_div,abs_div,abs_of_nonneg (sqrt_nonneg _)]
    exact div_le_div_of_nonneg_right (Z_near (prod_pos hc hr) (prod_pos he hD) hp hq)
      (sqrt_nonneg _)
  rw [priceZ,priceZ,←mul_sub,←mix_sub]
  exact h.cost (by positivity) i

theorem price_proxy (hr : r ∈ Set.Ioc (0:ℝ) 1) (hD : D ∈ Set.Ioc (0:ℝ) 1)
    (hd : d ∈ Rates) (hp : P ∈ Box) (hq : Alive Q)
    (hs : ‖spectrum surrogate-spectrum Q‖ ≤ 0.000008) (i : Bool) :
    |priceZ (armPrior d P) i r D-priceZ Q i r D| ≤ budgetZ i*0.0000302 := by
  have h : modal (fun c e => panelZ (armPrior d P) r D c e-panelZ Q r D c e)
      0.0000302 := by
    intro c hc e he
    dsimp only [panelZ]
    rw [←sub_div,abs_div,abs_of_nonneg (sqrt_nonneg _)]
    exact div_le_div_of_nonneg_right (Z_proxy (prod_pos hc hr) (prod_pos he hD) hd hp hq hs)
      (sqrt_nonneg _)
  rw [priceZ,priceZ,←mul_sub,←mix_sub]
  exact h.cost (by norm_num) i

theorem mix_affine (a b : ℝ) (F G : ℝ → ℝ → ℝ) (i : Bool) :
    mixZ i (fun c e => a*F c e + b*G c e) = a*mixZ i F + b*mixZ i G := by
  cases i <;> simp only [mixZ,blend,ite_true,Bool.false_eq_true,ite_false] <;> ring

theorem interp_Z {r₀ r₁ D₀ D₁ a b : ℝ} (he : 0 ≤ E) (i : Bool)
    (h : ∀ c ∈ Set.Ioc (0:ℝ) 1, ∀ e ∈ Set.Ioc (0:ℝ) 1,
      |Z P (c*r) (e*D)-(a*Z P (c*r₀) (e*D₀) + b*Z P (c*r₁) (e*D₁))| ≤ E) :
    |priceZ P i r D - (a*priceZ P i r₀ D₀ + b*priceZ P i r₁ D₁)| ≤ budgetZ i*E := by
  have h' : modal (fun c e => panelZ P r D c e-
      (a*panelZ P r₀ D₀ c e+b*panelZ P r₁ D₁ c e)) E := by
    intro c hc e hv
    dsimp only [panelZ]
    rw [←mul_div_assoc,←mul_div_assoc,←add_div,←sub_div,abs_div,abs_of_nonneg (sqrt_nonneg _)]
    exact div_le_div_of_nonneg_right (h c hc e hv) (sqrt_nonneg _)
  have ht := h'.cost he i
  rw [mix_sub i _ (fun c e => a*panelZ P r₀ D₀ c e + b*panelZ P r₁ D₁ c e),mix_affine] at ht
  unfold priceZ
  convert ht using 2
  ring

end Response.SAT.Frame
#print axioms Response.SAT.Frame.modal.cost
#print axioms Response.SAT.Frame.price_proxy
#print axioms Response.SAT.Frame.interp_Z
