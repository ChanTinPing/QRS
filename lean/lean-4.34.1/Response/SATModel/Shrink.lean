module

public import Response.SATModel.Diagonal
@[expose] public section

/-!
# Contracting the actual nonlinear map

The segment is between warning laws; generally it is *not* obtained by
squaring a segment of priors. The sole differential input is the paid
quadratic test along that segment.
-/
noncomputable section
namespace Response.SATModel.Field
open MeasureTheory Real
open ER (Law UnitInterval)
open scoped RealInnerProductSpace

variable {P Q : Law} {d ρ : ℝ} {w : Weight}

theorem response_at (hp : Alive P) (hq : Alive Q) (hd : 0 ≤ d) (z : Space)
    {b : ℝ} (h : ∀ t ∈ Set.Ioo (0:ℝ) 1,
      responseForm d (blend P Q t) z (movement P Q) ≤ b) :
    ⟪state d Q - state d P,z⟫ ≤ d*b := by
  let L (x : Space) := b + ‖x-z‖ * ‖movement P Q‖
  have he (t : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1) (x : Space) :
      responseForm d (blend P Q t) x (movement P Q) ≤ L x := by
    have hv : Passive (responseForm d (blend P Q t)) :=
      (response_tested (hp.blend_all hq t).1 hd).passive
    have hf := (le_abs_self _).trans (hv.abs (x-z) (movement P Q))
    rw [map_sub,sub_apply] at hf
    exact sub_le_iff_le_add'.mp hf |>.trans (add_le_add_left (h t ht) _)
  simpa only [L,blend_one,blend_zero,sub_self,norm_zero,zero_mul,add_zero,
    sub_zero,mul_one] using
    response_step hp hq hd (L := L) (by unfold L; fun_prop) he le_rfl le_rfl zero_le_one z

def Under (w : Weight) (x : Space) : Prop := ∀ i, 0 ≤ coord x i ∧ coord x i ≤ w i

theorem divided (hp : SAT.Regular P) (hq : SAT.Regular Q)
    (hw : ∀ i, 0 < w i) (hx : Under w (vector P)) (hy : Under w (vector Q)) :
    ∃ v, movement (warning P) (warning Q) = w.mul v ∧
      w.size v ≤ 2*w.size (vector Q - vector P) := by
  let x := vector P
  let y := vector Q
  let b (i : ℕ) := (coord y i + coord x i) / w i
  have hb (i : ℕ) : 0 ≤ b i ∧ b i ≤ 2 := by
    have hi := hx i
    have hj := hy i
    exact ⟨div_nonneg (add_nonneg hj.1 hi.1) (hw i).le,
      (div_le_iff₀ (hw i)).2 (by dsimp [x,y]; linarith)⟩
  let B : Weight := ⟨b,fun i => (hb i).1,⟨2,fun i => (hb i).2⟩⟩
  refine ⟨B.mul (y-x),?_,?_⟩
  · apply coord_ext
    intro i
    simp only [movement,coord_sub,warning_coord hp,warning_coord hq,Weight.coord_mul,B,b,x,y]
    field_simp [(hw i).ne']
    ring
  · apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (w.size_nonneg _))
    rw [mul_pow]
    refine hasSum_le (fun i => ?_) (w.size_sum _) ((w.size_sum (y-x)).mul_left (2^2))
    rw [Weight.mul_apply,mul_pow,mul_left_comm (w i)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hb i).1 (hb i).2 _)
      (mul_nonneg (w.nn _) (sq_nonneg _))

def Rated (d ρ : ℝ) (w : Weight) (P Q : Law) : Prop :=
  ∀ t ∈ Set.Ioo (0:ℝ) 1, ∀ x, 2*d * responseForm d (blend P Q t) (w.mul x) (w.mul x)
      ≤ ρ * w.size x^2

theorem rated_pair {K : Form} (hk : Passive K) (hd : 0 ≤ d) (hr : 0 ≤ ρ)
    (h : ∀ x, 2*d * K (w.mul x) (w.mul x) ≤ ρ * w.size x^2) (x v : Space) :
    2*d*K (w.mul x) (w.mul v) ≤ ρ*w.size x*w.size v := by
  apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg hr (w.size_nonneg _)) (w.size_nonneg _))
  have h₁ := mul_le_mul_of_nonneg_left (hk.cauchy (w.mul x) (w.mul v)) (sq_nonneg (2*d))
  have h₂ := mul_le_mul (h x) (h v)
    (mul_nonneg (by positivity) (hk.pos _)) (mul_nonneg hr (sq_nonneg _))
  rw [mul_pow]
  exact h₁.trans (by convert h₂ using 1 <;> ring)

theorem rated_step (hp : Alive P) (hq : Alive Q) (hd : 0 < d) (hr : 0 ≤ ρ)
    (h : Rated d ρ w P Q) {v : Space} (hv : movement P Q = w.mul v) :
    w.size (state d Q - state d P) ≤ (ρ/2) * w.size v := by
  let x := state d Q - state d P
  have h₁ (t : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
      responseForm d (blend P Q t) (w.mul x) (movement P Q) ≤
        ρ*w.size x*w.size v / (2*d) := by
    rw [hv,le_div_iff₀ (by positivity),mul_comm]
    exact rated_pair (response_tested (hp.blend_all hq t).1 hd.le).passive hd.le hr
      (h t ht) x v
  have h₂ := response_at hp hq hd.le (w.mul x) h₁
  change ⟪x,w.mul x⟫ ≤ _ at h₂
  rw [← w.size_sq] at h₂
  change w.size x ≤ _
  rcases (w.size_nonneg x).eq_or_lt with hb|hb
  · rw [← hb]; exact mul_nonneg (by positivity) (w.size_nonneg v)
  apply le_of_mul_le_mul_left _ hb
  rw [← sq]
  exact h₂.trans (by field_simp; exact le_rfl)

theorem square_contract (hp : SAT.Regular P) (hq : SAT.Regular Q)
    (hd : 0 < d) (hr : 0 ≤ ρ)
    (hw : ∀ i, 0 < w i) (hx : Under w (vector P)) (hy : Under w (vector Q))
    (h : Rated d ρ w (warning P) (warning Q)) :
    w.size (state d (warning Q) - state d (warning P)) ≤ ρ*w.size (vector Q - vector P) := by
  obtain ⟨v,hv,hc⟩ := divided hp hq hw hx hy
  exact (rated_step (alive_warning hp) (alive_warning hq) hd hr h hv).trans (by
    linarith only [mul_le_mul_of_nonneg_left hc hr])

#print axioms square_contract
end Response.SATModel.Field
