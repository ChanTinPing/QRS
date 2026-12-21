module

public import Response.SATModel.Record
public import Response.QRS.Gram.Projection
@[expose] public section

/-!
# A real Gram kernel for a pair of survival probabilities

A pair of points is paired across opposite signs.  On signed tests of
total mass zero this kernel is positive and contracts when every point
is multiplied by the same pair of survivals.  The QRS projection test applies: in the same chart a common insertion
shrinks the size coordinate and leaves the contrast unchanged.
Expanding the powers also supplies the later quantitative responses.
-/
noncomputable section
namespace Response.SATModel.Field
open Real Finset
open SAT (Input)
open scoped BigOperators

def Pos (p : Input) := 0 < p.1.val ∧ 0 < p.2.val

def divi (p : Input) := p.1.val + p.2.val
def contrast (p : Input) := (p.1.val - p.2.val) / divi p
def size (p : Input) := p.1.val * p.2.val / divi p

def cost (r : ℝ) (p q : Input) := -log (join r p q)

def dot (r : ℝ) (p q : Input) :=
  contrast p * contrast q + 2*r*(size p * size q)

variable {r s : ℝ} {p q u : Input}

theorem Pos.step (hu : Pos u) (hp : Pos p) : Pos (step u p) :=
  ⟨mul_pos hu.1 hp.1,mul_pos hu.2 hp.2⟩

theorem Pos.divi (hp : Pos p) : 0 < divi p := add_pos hp.1 hp.2

theorem Pos.size (hp : Pos p) : 0 < size p := div_pos (mul_pos hp.1 hp.2) hp.divi

theorem Pos.contrast (hp : Pos p) : |contrast p| < 1 := by
  rw [Field.contrast,abs_div,abs_of_pos hp.divi,div_lt_one hp.divi,abs_lt]
  unfold Field.divi
  constructor <;> linarith [hp.1,hp.2]

theorem join_pos (hr : r ≤ 1) (hp : Pos p) (hq : Pos q) : 0 < join r p q := by
  have hpq := mul_pos hp.1 hq.2
  have hl := mul_le_of_le_one_right hpq.le
    ((mul_le_of_le_one_right hp.2.le q.1.property.2).trans p.2.property.2)
  have hr' := mul_le_of_le_one_left
    (mul_nonneg (mul_pos hp.1 hp.2).le (mul_pos hq.1 hq.2).le) hr
  unfold join
  linarith only [hr',hl,mul_pos hp.2 hq.1]

theorem join_factor (r : ℝ) (hp : Pos p) (hq : Pos q) :
    join r p q = (divi p * divi q / 2) * (1-dot r p q) := by
  have h1 := hp.divi.ne'
  have h2 := hq.divi.ne'
  unfold dot contrast size
  field_simp
  unfold divi join
  ring

theorem cost_step (hu : Pos u) (hp : Pos p) (hq : Pos q) :
    cost 1 (step u p) (step u q) = cost (u.1.val*u.2.val) p q - log (u.1.val*u.2.val) := by
  have h : join 1 (step u p) (step u q) = u.1.val*u.2.val*join (u.1.val*u.2.val) p q := by
    simp only [join,step,SAT.mult]
    ring
  have hm := (mul_le_of_le_one_right hu.1.le u.2.property.2).trans u.1.property.2
  rw [cost,h,log_mul (mul_pos hu.1 hu.2).ne' (join_pos hm hp hq).ne',cost]
  ring

variable {ι : Type} [Fintype ι]

def quad (c : ι → ℝ) (K : ι → ι → ℝ) := ∑ i, ∑ j, c i * c j * K i j

def powers (c : ι → ℝ) (x : ι → Input) (r : ℝ) (n : ℕ) :=
  quad c (fun i j => (dot r (x i) (x j))^n)

def energy (c : ι → ℝ) (x : ι → Input) (r : ℝ) :=
  quad c (fun i j => cost r (x i) (x j))

theorem powers_eq (c : ι → ℝ) (x : ι → Input) (r : ℝ) (n : ℕ) :
    powers c x r n = ∑ k ∈ range (n+1),
      ((2*r)^k * n.choose k) * (∑ i, c i * size (x i)^k * contrast (x i)^(n-k))^2 := by
  unfold powers quad dot
  simp_rw [add_comm (contrast _ * contrast _),add_pow,mul_sum]
  conv_lhs =>
    arg 2
    ext i
    rw [sum_comm]
  rw [sum_comm]
  conv_rhs =>
    arg 2
    ext k
    rw [sq,sum_mul_sum]
  simp_rw [mul_sum]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp only [mul_pow]
  ring

variable {c : ι → ℝ} {x : ι → Input}


namespace RealInsert
abbrev Good := {p : Input // Pos p}

def chart (r : ℝ) (p : Good) : Fin 2 → ℝ :=
  ![contrast p.val, √(2*r) * size p.val]

def scale (p : Good) := divi p.val / √2

def weight (r : ℝ) (p q : Good) := join r p.val q.val

theorem scale_pos (p : Good) : 0 < scale p :=
  div_pos p.property.divi (by positivity)

theorem chart_dot (hr : 0 ≤ r) (p q : Good) :
    QRS.Gram.dot (chart r) p q = dot r p.val q.val := by
  simp only [QRS.Gram.dot,chart,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,dot]
  linear_combination (size p.val * size q.val) * Real.sq_sqrt (by positivity : 0 ≤ 2*r)

theorem represented (hr : 0 ≤ r) (p q : Good) :
    weight r p q = scale p * scale q * (1-QRS.Gram.dot (chart r) p q) := by
  rw [weight,join_factor _ p.property q.property,chart_dot hr,scale,scale,
    div_mul_div_comm,← sq,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem interior (hr : r ∈ Set.Icc (0:ℝ) 1) (p : Good) :
    QRS.Gram.dot (chart r) p p < 1 := by
  have h : 0 < weight r p p := join_pos hr.2 p.property p.property
  rw [represented hr.1] at h
  exact sub_pos.mp (pos_of_mul_pos_right h (mul_self_nonneg _))

theorem compatible (hr : r ∈ Set.Icc (0:ℝ) 1) :
    QRS.Gram.Positive (QRS.Gram.logCost (weight r)) :=
  QRS.Gram.positive_chart scale (chart r) scale_pos (interior hr) (represented hr.1)

end RealInsert
open RealInsert

theorem energy_sum (hc : ∑ i, c i = 0) (hx : ∀ i, Pos (x i)) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    HasSum (fun n : ℕ => powers c x r (n+1) / (n+1)) (energy c x r) := by
  have h := QRS.Gram.log_series scale (chart r) scale_pos (interior hr) (represented hr.1)
    (fun i => (⟨x i,hx i⟩ : Good)) hc
  simp only [QRS.Gram.energy,QRS.Gram.cross,chart_dot hr.1] at h
  exact h

theorem energy_nonneg (hc : ∑ i, c i = 0) (hx : ∀ i, Pos (x i)) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ energy c x r :=
  compatible hr ι c (fun i => ⟨x i,hx i⟩) hc

/-- The lost bank is a single attenuated size coordinate. -/
theorem energy_project {r : ℝ} (hc : ∑ i, c i = 0) (hx : ∀ i, Pos (x i))
    (hr : r ∈ Set.Icc (0:ℝ) 1) : energy c x r ≤ energy c x 1 := by
  let v (p : Good) : Fin 1 → ℝ := fun _ => √(2*(1-r)) * size p.val
  have h (p q : Good) :
      QRS.Gram.dot (chart 1) p q = QRS.Gram.dot (chart r) p q + QRS.Gram.dot v p q := by
    rw [chart_dot zero_le_one, chart_dot hr.1]
    simp only [dot, QRS.Gram.dot, v, Fin.sum_univ_one]
    linear_combination -(size p.val * size q.val) *
      Real.sq_sqrt (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sub_nonneg.mpr hr.2))
  exact QRS.Gram.log_project scale scale (chart 1) (chart r) v scale_pos scale_pos
    (interior ⟨zero_le_one,le_rfl⟩) (interior hr) (represented zero_le_one)
    (represented hr.1) h (fun i => ⟨x i,hx i⟩) hc

theorem contraction (hc : ∑ i, c i = 0) (hx : ∀ i, Pos (x i)) (hu : Pos u) :
    energy c (fun i => step u (x i)) 1 ≤ energy c x 1 := by
  have hr : u.1.val*u.2.val ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(mul_pos hu.1 hu.2).le,
      (mul_le_of_le_one_right hu.1.le u.2.property.2).trans u.1.property.2⟩
  apply le_trans _ (energy_project hc hx hr)
  exact le_of_eq (by simp only [energy,quad,cost_step hu (hx _) (hx _),mul_sub,
    sum_sub_distrib, ← sum_mul, ← mul_sum, hc, mul_zero, zero_mul, sub_zero])

#print axioms energy_nonneg
#print axioms energy_project
#print axioms contraction
end Response.SATModel.Field
