module

public import SATDotMomentAxisPairReal
@[expose] public section

/-! One integer axis certificate for a true finite report of any size.
The root interval is used only at a cell midpoint. Each axis table is
checked once, not on every old × posterior rectangle. -/
noncomputable section
namespace Response.SATSign.DotMoment.NumericAxis
open Real

abbrev Q : ℤ := 100000000000000
abbrev R : ℤ := 10000000000000000
abbrev U : ℤ := 1000000000000

structure Axis where
  root : ℤ
  lo : ℕ
  hi : ℕ
deriving Inhabited

def rootOK (C a b y l h : ℤ) : Prop :=
  0<l ∧ l≤h ∧ l^2*(2*C*Q)≤(2*C*Q-(a+b)*y)*R^2 ∧
    (2*C*Q-(a+b)*y)*R^2≤h^2*(2*C*Q)

def leftOK (C a b y w : ℤ) (A : Axis) : Prop :=
  let l := A.root
  let h := l+1
  (A.lo=0 ∧ A.hi=0) ∨
  (rootOK C a b y l h ∧
    (A.lo:ℤ)*4*C*Q^2*h*l^3≤U*(100*w)*(4*C*Q*l^3*R+(a-b)*y*h*R^3) ∧
    (A.hi:ℤ)*4*C*Q^2*h*h^3≤U*(100*w)*(4*C*Q*h^3*R+(b-a)*y*h*R^3))

def rightOK (C a b y : ℤ) (A : Axis) : Prop :=
  let l := A.root
  let h := min R (l+1)
  (A.lo=0 ∧ A.hi=0) ∨
    (rootOK C a b y l h ∧ h≤R ∧
      (A.lo:ℤ)*4*C*Q*R^2*l≤U*(2*C*Q*l*(R-h)^2+(a-b)*y*(R-l)*R^2) ∧
      (A.hi:ℤ)*4*C*Q*R^2*h≤U*(2*C*Q*h*(R-h)^2+(b-a)*y*(R-h)*R^2))

def coord (C a : ℤ) : ℝ := a/C
def mid (C a b : ℤ) : ℝ := ((a:ℝ)+b)/(2*(C:ℝ))
def factor (k : ℕ) : ℝ := k/10^12

def leftLine (y w m x : ℝ) := w*(1/√(1-y*m)+(x-m)*(y/(2*(√(1-y*m))^3)))
def rightLine (q m p : ℝ) := (1-√(1-q*m))^2/2+(p-m)*(q/2)*(1/√(1-q*m)-1)

theorem leftEndpoints {C a b y w : ℤ} {A : Axis}
    (hC : 0<C) (hab : a<b) (hy : 0≤y) (hw : 0≤w)
    (hc : leftOK C a b y w A) :
    (A.lo=0 ∧ A.hi=0) ∨
    (factor A.lo≤leftLine ((y:ℝ)/10^14) ((w:ℝ)/10^12) (mid C a b) (coord C a) ∧
    factor A.hi≤leftLine ((y:ℝ)/10^14) ((w:ℝ)/10^12) (mid C a b) (coord C b)) := by
  let l := A.root
  let h := l+1
  rcases hc with hz | ⟨⟨hl,hlh,h0,h1⟩,hL,hP⟩
  · exact Or.inl hz
  · refine Or.inr ?_
    have hh : 0<h := (show 0<l from hl).trans_le hlh
    have hw' : 0≤(100*w:ℤ) := by positivity
    have hp := paired_old_axes (C:=(C:ℝ)) (q:=(Q:ℝ)) (R:=(R:ℝ))
      (U:=(U:ℝ)) (a:=(a:ℝ)) (b:=(b:ℝ)) (Y:=(y:ℝ)) (w:=((100*w:ℤ):ℝ))
      (l:=(l:ℝ)) (h:=(h:ℝ)) (L:=(A.lo:ℝ)) (P:=(A.hi:ℝ))
      (by exact_mod_cast hC) (by norm_num [Q]) (by norm_num [R]) (by norm_num [U])
      (by exact_mod_cast hab) (by exact_mod_cast hl) (by exact_mod_cast hh)
      (by exact_mod_cast hy) (by exact_mod_cast hw')
      (by exact_mod_cast h0) (by exact_mod_cast h1)
      (by exact_mod_cast hL) (by exact_mod_cast hP)
    have eW : ((100*w:ℤ):ℝ)/(Q:ℝ) = (w:ℝ)/10^12 := by norm_num [Q]; ring
    have eQ : (Q:ℝ)=(10:ℝ)^14 := by norm_num [Q]
    have eU : (U:ℝ)=(10:ℝ)^12 := by norm_num [U]
    rw [eW] at hp
    simpa only [eQ,eU,mid,coord,factor,leftLine] using hp

theorem rightEndpoints {C a b y : ℤ} {A : Axis}
    (hC : 0<C) (hab : a<b) (hy : 0≤y) (hc : rightOK C a b y A) :
    (A.lo=0 ∧ A.hi=0) ∨
      (factor A.lo≤rightLine ((y:ℝ)/10^14) (mid C a b) (coord C a) ∧
       factor A.hi≤rightLine ((y:ℝ)/10^14) (mid C a b) (coord C b)) := by
  let l := A.root
  let h := min R (l+1)
  rcases hc with hz | ⟨⟨hl,hlh,h0,h1⟩,hH,hL,hP⟩
  · exact Or.inl hz
  · have hh : 0<h := (show 0<l from hl).trans_le hlh
    refine Or.inr ?_
    have hp := paired_p_axes (C:=(C:ℝ)) (q:=(Q:ℝ)) (R:=(R:ℝ))
      (U:=(U:ℝ)) (a:=(a:ℝ)) (b:=(b:ℝ)) (Y:=(y:ℝ))
      (l:=(l:ℝ)) (h:=(h:ℝ)) (L:=(A.lo:ℝ)) (P:=(A.hi:ℝ))
      (by exact_mod_cast hC) (by norm_num [Q]) (by norm_num [R]) (by norm_num [U])
      (by exact_mod_cast hab) (by exact_mod_cast hl) (by exact_mod_cast hh)
      (by exact_mod_cast hy) (by exact_mod_cast hH)
      (by exact_mod_cast h0) (by exact_mod_cast h1)
      (by exact_mod_cast hL) (by exact_mod_cast hP)
    have eQ : (Q:ℝ)=(10:ℝ)^14 := by norm_num [Q]
    have eU : (U:ℝ)=(10:ℝ)^12 := by norm_num [U]
    simpa only [eQ,eU,mid,coord,factor,rightLine] using hp

theorem actualOldAxis {α β x₀ x₁ m x y w L H : ℝ}
    (hα : 0≤α) (hβ : 0≤β) (ht : α+β=1)
    (hx : x=α*x₀+β*x₁) (hm : 0<1-y*m) (hY : 0<1-y*x)
    (hw : 0≤w) (hL : 0≤L) (hH : 0≤H)
    (h₀ : L=0 ∧ H=0 ∨ L≤leftLine y w m x₀ ∧ H≤leftLine y w m x₁) :
    0≤α*L+β*H ∧ α*L+β*H≤w/√(1-x*y) := by
  refine ⟨by positivity,?_⟩
  rcases h₀ with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
  · rw [h₀,h₁,mul_zero,mul_zero,add_zero]
    positivity
  · unfold leftLine at h₀ h₁
    rw [mul_add,mul_left_comm w] at h₀ h₁
    have hA := affine_end_lower hα hβ ht hx h₀ h₁
    apply hA.trans
    rw [mul_comm x y,div_eq_mul_one_div,mul_left_comm _ w,←mul_add]
    apply mul_le_mul_of_nonneg_left _ hw
    change _ ≤ (√(1-y*x))⁻¹; simpa only [one_mul,one_div] using inverse_root_tangent hY hm

theorem actualPostAxis {α β p₀ p₁ m p q L H : ℝ}
    (hα : 0≤α) (hβ : 0≤β) (ht : α+β=1)
    (hp : p=α*p₀+β*p₁) (hm : 0<1-q*m) (hQ : 0≤1-q*p)
    (hL : 0≤L) (hH : 0≤H)
    (h₀ : L=0 ∧ H=0 ∨ L≤rightLine q m p₀ ∧ H≤rightLine q m p₁) :
    0≤α*L+β*H ∧ α*L+β*H≤(1-√(1-p*q))^2/2 := by
  refine ⟨by positivity,?_⟩
  rcases h₀ with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
  · rw [h₀,h₁,mul_zero,mul_zero,add_zero]
    positivity
  · unfold rightLine at h₀ h₁
    rw [mul_assoc] at h₀ h₁
    apply (affine_end_lower hα hβ ht hp h₀ h₁).trans
    rw [mul_comm p q]
    simpa only [mul_assoc] using square_root_tangent hQ hm

#print axioms leftEndpoints
#print axioms rightEndpoints
#print axioms actualOldAxis
#print axioms actualPostAxis
end Response.SATSign.DotMoment.NumericAxis
