module

public import Response.SATModel.Pulse
@[expose] public section

/-!
# Atomic probes and the two exact blocks

A probe with survival s represents all moments of hit 1−s. We use the
two possible orientations with coefficient one and subtract twice the
base point. Only the quadratic evaluation is halved, avoiding square roots.
-/

noncomputable section
namespace Response.SATModel.Field
open MeasureTheory Real Finset
open ER (Law UnitInterval)
open SAT (Input fullValue)

def weight : Fin 3 → ℝ := ![1,1,-2]

def axes (s : UnitInterval) : Fin 3 → Input :=
  ![(s,fullValue),(fullValue,s),(fullValue,fullValue)]

def stencil (K : Input → Input → ℝ) (s t : UnitInterval) : ℝ :=
  (∑ i, ∑ j, weight i * weight j * K (axes s i) (axes t j)) / 2

theorem axes_pos {s : UnitInterval} (hs : 0 < s.val) (i : Fin 3) : Pos (axes s i) := by
  fin_cases i <;> simp [Pos,axes,fullValue,hs]

def ratio (s : UnitInterval) := (1 - s.val)/(1 + s.val)
def hitCost (s t : UnitInterval) := -log (1 - (1-s.val)*(1-t.val))
def evenCost (s t : UnitInterval) := -log (1 - ratio s ^ 2 * ratio t ^ 2)
def linearCost (s t : UnitInterval) :=
  ((1-ratio s)*(1-ratio t))/(1-ratio s^2*ratio t^2) - (1-ratio s) - (1-ratio t) + 1

theorem stencil_one (s t : UnitInterval) : stencil (cost 1) s t = hitCost s t := by
  simp only [stencil,weight,axes,Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two, cost,join, fullValue, hitCost]
  ring_nf
  simp

theorem ratio_diff {s t : UnitInterval} (hs : 0 < s.val) (ht : 0 < t.val) :
    1 - ratio s ^ 2 * ratio t ^ 2 =
    4 * (s.val+t.val) * (1 + s.val*t.val) / ((1+s.val)^2*(1+t.val)^2) := by
  unfold ratio
  field_simp
  ring

theorem stencil_zero {s t : UnitInterval} (hs : 0 < s.val) (ht : 0 < t.val) :
    stencil (cost 0) s t = evenCost s t := by
  rw [evenCost,ratio_diff hs ht,log_div (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow,
    show (4:ℝ) = 2^2 by norm_num,log_pow]
  simp [stencil,weight,axes,Fin.sum_univ_three,cost,join,fullValue]
  ring_nf


theorem tap_value {p q : Input} (hp : Pos p) (hq : Pos q) :
    tap p q = (p.1.val * p.2.val) * (q.1.val * q.2.val) / join 0 p q := by
  have ht := join_factor 0 hp hq
  simp only [dot, mul_zero, zero_mul,add_zero] at ht
  unfold tap size
  rw [ht]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

theorem stencil_tap {s t : UnitInterval} (hs : 0 < s.val) (ht : 0 < t.val) :
    stencil tap s t = linearCost s t := by
  simp only [stencil, Fin.sum_univ_three,tap_value (axes_pos hs _) (axes_pos ht _)]
  rw [linearCost,ratio_diff hs ht]
  simp [weight,axes,fullValue,join,ratio]
  field_simp
  ring


variable {ι : Type} [Fintype ι]

def signed (v : ι → ℝ) (i : ι × Fin 3) : ℝ := v i.1 * weight i.2

def tests (s : ι → UnitInterval) (i : ι × Fin 3) : Input := axes (s i.1) i.2

theorem signed_zero (v : ι → ℝ) : ∑ i, signed v i = 0 := by
  simp [signed,Fintype.sum_prod_type,Fin.sum_univ_three,weight]
  exact sum_eq_zero fun i _ => by ring

theorem stencil_quad (v : ι → ℝ) (s : ι → UnitInterval) (K : Input → Input → ℝ) :
    quad (signed v) (fun i j => K (tests s i) (tests s j)) =
      2 * quad v (fun i j => stencil K (s i) (s j)) := by
  simp only [quad,signed,tests,stencil,Fintype.sum_prod_type,mul_sum,sum_div]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  ring

def response (u v : Input) :=
  stencil (fun p q => cost 1 (step u p) (step v q))

def ceiling (s t : UnitInterval) :=
  0.16 * hitCost s t + 0.84 * evenCost s t + 0.16 * linearCost s t

theorem probe_envelope (v : ι → ℝ) {s : ι → UnitInterval} (hs : ∀ i, 0 < (s i).val)
    {d : ℝ} {P : Law} (hp : ∀ᵐ z ∂P.toMeasure, 0 < z.val) (hd : 6.4 ≤ d)
    (h₁ : moment P 1 ≤ 0.82) (h₂ : moment P 2 ≤ 0.713) :
    (∫ u, ∫ w, quad v (fun i j => response u w (s i) (s j))
      ∂halfField d P ∂halfField d P) ≤ quad v (fun i j => ceiling (s i) (s j)) := by
  have hx : ∀ i, Pos (tests s i) := fun i => axes_pos (hs i.1) i.2
  have h := pulse_cut (signed_zero v) hx hp hd h₁ h₂
  have he (u w : Input) : cross (signed v) (tests s) u w =
      2 * quad v (fun i j => response u w (s i) (s j)) :=
    stencil_quad v s (fun p q => cost 1 (step u p) (step w q))
  simp only [he,integral_const_mul,energy,level,stencil_quad,stencil_one,
    stencil_zero (hs _) (hs _),stencil_tap (hs _) (hs _)] at h
  have hg : quad v (fun i j => ceiling (s i) (s j)) =
      0.16 * quad v (fun i j => hitCost (s i) (s j)) +
      0.84 * quad v (fun i j => evenCost (s i) (s j)) +
      0.16 * quad v (fun i j => linearCost (s i) (s j)) := by
    simp only [quad,ceiling,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  rw [hg]
  linarith only [h]

#print axioms probe_envelope
end Response.SATModel.Field
