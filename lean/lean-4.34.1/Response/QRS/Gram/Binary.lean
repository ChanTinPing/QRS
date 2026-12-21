module

public import Response.QRS.Gram.Insertion
@[expose] public section

/-!
# The two-state insertion test: hard, free

A column is a raw record, with **hard first**. The compatibility table
rejects only hard/hard. The response acts by left multiplication; it need
not be symmetric or preserve mass. `test_iff` reduces the two PSD tests
to two scalar inequalities when the response has nonzero determinant.
-/
noncomputable section
namespace Response.QRS.Gram.Binary
open Matrix Real
abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ
abbrev Vec := Fin 2 → ℝ

def compat : Mat := !![0,1;1,1]
def e : Vec := ![0,1]
def table (a b c d : ℝ) : Mat := !![a,b;c,d]

/-- In coordinates X = free and Y = free + 2 hard,
the old diagonal pairing is X Y and the new response is [[l,p],[m,q]]. -/
def l (c d : ℝ) := d-c/2
def m (a b c d : ℝ) := d-c/2+2*b-a
def p (c : ℝ) := c/2
def q (a c : ℝ) := a+c/2

def rate (a b c d : ℝ) := l c d*q a c + m a b c d*p c
def pullback (M : Mat) (r : ℝ) := r⁻¹ • (Mᵀ * compat * M)

def Test (M : Mat) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∃ B : Mat, Mᵀ * compat * M = r • B ∧
    (vecMulVec (B *ᵥ e) (B *ᵥ e) - B).PosSemidef ∧ (B - compat).PosSemidef

variable {a b c d r : ℝ} {M B : Mat}

theorem factor (x y : ℝ) :
    form compat (![ (y-x)/2, x] : Vec) ![(y-x)/2,x] = x*y := by
  simp [form,compat,dotProduct,mulVec,Fin.sum_univ_two]
  ring

theorem pushed (a b c d x y : ℝ) :
    let w : Vec := table a b c d *ᵥ ![(y-x)/2,x]
    form compat w w = (l c d*x + p c*y)*(m a b c d*x + q a c*y) := by
  simp [form,compat,table,dotProduct,mulVec,Fin.sum_univ_two,l,m,p,q]
  ring

theorem forced (h : Test (table a b c d)) (x y : ℝ) (hxy : 0 < x*y) :
    0 < (l c d*x + p c*y)*(m a b c d*x + q a c*y) := by
  obtain ⟨r,hr,B,hp,_,hd⟩ := h
  let z : Vec := ![(y-x)/2,x]
  have ht := hd.dotProduct_mulVec_nonneg z
  rw [star_trivial,sub_mulVec,dotProduct_sub] at ht
  have hh : form compat z z ≤ form B z z := sub_nonneg.mp ht
  have hz : 0 < form compat z z := by rw [factor];exact hxy
  rw [←pushed,pull_form hp]
  exact mul_pos hr (hz.trans_le hh)

theorem necessary (hc : 0 ≤ c) (hd : 0 ≤ d) (ha : 0 ≤ a)
    (det : a*d ≠ b*c) (h : Test (table a b c d)) :
    c/2 ≤ d ∧ a+c/2 ≤ d+2*b := by
  have hq : 0 < q a c := by
    unfold q
    by_contra! hn
    have hx : a = 0 := by linarith
    have hy : c = 0 := by linarith
    exact det (by rw [hx,hy,zero_mul,mul_zero])
  constructor
  · by_contra! hn
    have hh := forced h (p c) (-l c d)
      (mul_pos (by unfold p;linarith) (by unfold l;linarith))
    rw [show l c d*p c+p c*(-l c d) = 0 by ring,zero_mul] at hh
    exact (lt_irrefl _ hh)
  by_contra! hn
  have hh := forced h (q a c) (-m a b c d) (mul_pos hq (by unfold m;linarith))
  rw [show m a b c d*q a c+q a c*(-m a b c d) = 0 by ring,mul_zero] at hh
  exact (lt_irrefl _ hh)

theorem symmetric (h : Mᵀ * compat * M = r • B) (hr : 0 < r) :
    B.IsHermitian := by
  have hs : (Mᵀ * compat * M)ᵀ = Mᵀ * compat * M := by
    rw [transpose_mul,transpose_mul,transpose_transpose,
      show compatᵀ = compat by ext i j;fin_cases i <;> fin_cases j <;> rfl,
      Matrix.mul_assoc]
  rw [h,transpose_smul] at hs
  apply IsHermitian.ext
  intro i j
  have hx := congrArg (fun A : Mat => A i j) hs
  simp only [Matrix.smul_apply,smul_eq_mul,transpose_apply] at hx
  rw [star_trivial]
  exact mul_left_cancel₀ hr.ne' hx

theorem reverse_cs (x y : Vec) : form compat x x * form compat y y ≤ (form compat x y)^2 := by
  simp [form,compat,dotProduct,mulVec,Fin.sum_univ_two]
  linarith only [sq_nonneg (x 0 * y 1 - x 1 * y 0)]

/-- No spectral calculation for the output: the second test forces
the free anchor to have diagonal at least one, and the output pairing
satisfies the reverse Cauchy inequality on all signed vectors. -/
theorem anchor (h : Mᵀ * compat * M = r • B) (hr : 0 < r)
    (loss : (B-compat).PosSemidef) :
    (vecMulVec (B *ᵥ e) (B *ᵥ e) - B).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · apply IsHermitian.sub _ (symmetric h hr)
    apply IsHermitian.ext
    intro i j
    rw [star_trivial,vecMulVec_apply,vecMulVec_apply,mul_comm]
  intro z
  rw [star_trivial,sub_mulVec,dotProduct_sub,vecMulVec_mulVec,dotProduct_smul,
    dotProduct_comm (B *ᵥ e),sub_nonneg]
  change form B z z ≤ form B z e * form B z e
  rw [←sq]
  rcases le_total (form B z z) 0 with hz|hz
  · exact hz.trans (sq_nonneg _)
  have hl := loss.dotProduct_mulVec_nonneg e
  rw [star_trivial,sub_mulVec,dotProduct_sub] at hl
  have he : form compat e e ≤ form B e e := sub_nonneg.mp hl
  rw [show form compat e e = 1 by simp [form,compat,e,dotProduct,mulVec,Fin.sum_univ_two]] at he
  have hk := reverse_cs (M *ᵥ z) (M *ᵥ e)
  rw [pull_form h,pull_form h,pull_form h] at hk
  apply le_trans (le_mul_of_one_le_right hz he)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hr)
  linarith only [hk]

theorem rate_pos (ha : 0 ≤ a) (hc : 0 ≤ c) (det : a*d ≠ b*c)
    (hu : c/2 ≤ d) (hv : a+c/2 ≤ d+2*b) :
    0 < rate a b c d := by
  have h₁ : 0 ≤ l c d * q a c := mul_nonneg (by unfold l;linarith) (by unfold q;linarith)
  have h₂ : 0 ≤ m a b c d * p c := mul_nonneg (by unfold m;linarith) (by unfold p;linarith)
  have h₃ : a*d-b*c = l c d * q a c - m a b c d * p c := by unfold l m p q;ring
  unfold rate
  by_contra! hh
  apply det
  linarith only [hh,h₁,h₂,h₃]

theorem loss_test (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hu : c/2 ≤ d) (hv : a+c/2 ≤ d+2*b)
    (hr : 0 < rate a b c d)
    (h : (table a b c d)ᵀ * compat * table a b c d = rate a b c d • B) :
    (B - compat).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · apply IsHermitian.sub (symmetric h hr)
    apply IsHermitian.ext
    intro i j
    rw [star_trivial]
    fin_cases i <;> fin_cases j <;> rfl
  intro z
  rw [star_trivial,sub_mulVec,dotProduct_sub,sub_nonneg]
  change form compat z z ≤ form B z z
  apply le_of_mul_le_mul_left _ hr
  rw [←pull_form h]
  let x := z 1
  let y := 2*z 0+z 1
  have hz : z = (![(y-x)/2,x] : Vec) := by
    ext i
    fin_cases i <;> simp [x,y]
  rw [hz,factor,pushed]
  have h₁ : 0 ≤ l c d * m a b c d := mul_nonneg (by unfold l;linarith) (by unfold m;linarith)
  have h₂ : 0 ≤ p c * q a c := mul_nonneg (by unfold p;linarith) (by unfold q;linarith)
  unfold rate
  linarith only [mul_nonneg h₁ (sq_nonneg x),mul_nonneg h₂ (sq_nonneg y)]

theorem test_iff (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 ≤ d) (det : a*d ≠ b*c) :
    Test (table a b c d) ↔ c/2 ≤ d ∧ a+c/2 ≤ d+2*b := by
  refine ⟨necessary hc hd ha det,?_⟩
  rintro ⟨hu,hv⟩
  have hr := rate_pos ha hc det hu hv
  have hh : (table a b c d)ᵀ * compat * table a b c d =
      rate a b c d • pullback (table a b c d) (rate a b c d) := by
    rw [pullback,smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
  have hl := loss_test ha hc hu hv hr hh
  exact ⟨_,hr,_,hh,anchor hh hr hl,hl⟩

end Response.QRS.Gram.Binary
#print axioms Response.QRS.Gram.Binary.test_iff
