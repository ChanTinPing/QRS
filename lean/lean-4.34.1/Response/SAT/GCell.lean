module

public import Response.SAT.GCharges
@[expose] public section
open Real
noncomputable section
namespace Response.SAT.Frame

/-- One geometric cell, in square-root coordinates. -/
structure Cell (u v D : ℝ) : Prop where
  pos : 0 < v
  ratio : u = 31/32*v
  lo : u^2 ≤ D
  hi : D ≤ v^2

namespace Cell
variable {u v D A B : ℝ}

def s (u v D : ℝ) := (v^2-D)/(v^2-u^2)
def t (u v D : ℝ) := (D-u^2)/(v^2-u^2)
def y (u v D : ℝ) := s u v D*u + t u v D*v
def left (u v D : ℝ) := s u v D*u/y u v D
def right (u v D : ℝ) := t u v D*v/y u v D

theorem upos (h : Cell u v D) : 0 < u := by rw [h.ratio]; exact mul_pos (by norm_num) h.pos
theorem lt (h : Cell u v D) : u < v := by linarith only [h.ratio,h.pos]
theorem sq_lt (h : Cell u v D) : u^2 < v^2 := by nlinarith only [h.upos,h.lt]
theorem dpos (h : Cell u v D) : 0 < D := (sq_pos_of_pos h.upos).trans_le h.lo
theorem spos (h : Cell u v D) : 0 ≤ s u v D :=
  div_nonneg (sub_nonneg.mpr h.hi) (sub_nonneg.mpr h.sq_lt.le)
theorem tpos (h : Cell u v D) : 0 ≤ t u v D :=
  div_nonneg (sub_nonneg.mpr h.lo) (sub_nonneg.mpr h.sq_lt.le)
theorem st (h : Cell u v D) : s u v D+t u v D = 1 := by
  rw [s,t,←add_div,sub_add_sub_cancel,div_self (sub_pos.mpr h.sq_lt).ne']
theorem mean (h : Cell u v D) : D = s u v D*u^2 + t u v D*v^2 := by
  unfold s t
  have hd := sub_pos.mpr h.sq_lt
  field_simp
  ring
theorem low_y (h : Cell u v D) : u ≤ y u v D := by
  unfold y
  linarith only [mul_nonneg h.tpos (sub_nonneg.mpr h.lt.le),congrArg (· * u) h.st]
theorem ypos (h : Cell u v D) : 0 < y u v D := h.upos.trans_le h.low_y
theorem left_pos (h : Cell u v D) : 0 ≤ left u v D :=
  div_nonneg (mul_nonneg h.spos h.upos.le) h.ypos.le
theorem right_pos (h : Cell u v D) : 0 ≤ right u v D :=
  div_nonneg (mul_nonneg h.tpos h.pos.le) h.ypos.le
theorem weights (h : Cell u v D) : left u v D + right u v D = 1 := by
  rw [left,right,←add_div];exact div_self h.ypos.ne'
theorem rms (h : Cell u v D) : √D ≤ (1 + 0.00013203125) * y u v D := by
  have hm : D-(y u v D)^2 = s u v D*t u v D*(v-u)^2 := by
    unfold y
    linear_combination h.mean - (s u v D*u^2+t u v D*v^2) * h.st
  have ht : s u v D*t u v D ≤ 1/4 := by
    nlinarith only [sq_nonneg (s u v D-t u v D),congrArg (· ^ 2) h.st]
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) h.ypos.le)
  rw [sq_sqrt h.dpos.le]
  have hn := mul_le_mul_of_nonneg_right ht (sq_nonneg (v-u))
  have hy : u^2 ≤ (y u v D)^2 := by nlinarith only [h.low_y,h.upos]
  rw [h.ratio] at hn hy
  rw [h.ratio] at hm ⊢
  nlinarith only [hn,hy,hm,sq_nonneg v]

private theorem cs {s t U V : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hu : 0 < U) (hv : 0 < V) (u v : ℝ) :
    (s*u+t*v)^2 ≤ (s*U+t*V)*(s*(u^2/U)+t*(v^2/V)) := by
  field_simp
  linarith only [mul_nonneg (mul_nonneg hs ht) (sq_nonneg (u*V-v*U))]

private theorem concave {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hA : 0 < A) (hB : 0 ≤ B) (u v : ℝ) :
    (s*(A+B*u^2)+t*(A+B*v^2))*(s*(u^2/(A+B*u^2))+t*(v^2/(A+B*v^2))) ≤
      (s+t)*(s*u^2+t*v^2) := by
  have hu : 0 < A+B*u^2 := by positivity
  have hv : 0 < A+B*v^2 := by positivity
  field_simp
  linarith only [mul_nonneg (mul_nonneg hs ht) (mul_nonneg (mul_nonneg hA.le hB)
    (sq_nonneg (u^2-v^2)))]

private theorem rescale {x y F c : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hc : 0 < c) (h : x ≤ (1+0.00013203125)*y)
    (hl : y^2 ≤ c*(y*F)) (hu : c*(y*F) ≤ x^2) :
    |x/c-F| ≤ 0.00013203125*(x/c) := by
  have h₁ : y ≤ c*F := by
    apply le_of_mul_le_mul_left _ hy
    linarith only [hl]
  have h₂ : c*F ≤ (1+0.00013203125)*x := by
    apply le_of_mul_le_mul_left _ hy
    linarith only [hu,mul_le_mul_of_nonneg_right h hx.le]
  rw [abs_le,←mul_div_assoc,div_sub' hc.ne',←neg_div,div_le_div_iff_of_pos_right hc,div_le_div_iff_of_pos_right hc]
  constructor
  · linarith only [h₂]
  · linarith only [h₁,h,hy]

theorem fraction (h : Cell u v D) (hA : 0 < A) (hB : 0 ≤ B) :
    |√D/(A+B*D) - (left u v D * (u/(A+B*u^2)) + right u v D * (v/(A+B*v^2)))| ≤
      0.00013203125*(√D/(A+B*D)) := by
  have hu : 0 < A+B*u^2 := by positivity
  have hv : 0 < A+B*v^2 := by positivity
  have he : s u v D * (A+B*u^2) + t u v D * (A+B*v^2) = A+B*D := by
    linear_combination A*h.st-B*h.mean
  have hf : y u v D*(left u v D*(u/(A+B*u^2))+right u v D*(v/(A+B*v^2))) =
      s u v D * (u^2/(A+B*u^2)) + t u v D * (v^2/(A+B*v^2)) := by
    rw [left,right,mul_add,←mul_assoc,←mul_assoc (y u v D),
      mul_div_cancel₀ _ h.ypos.ne',mul_div_cancel₀ _ h.ypos.ne']
    ring
  apply rescale (sqrt_pos.mpr h.dpos) h.ypos
    (add_pos_of_pos_of_nonneg hA (mul_nonneg hB h.dpos.le)) h.rms
  · rw [hf,←he]
    exact cs h.spos h.tpos hu hv u v
  rw [hf,←he,sq_sqrt h.dpos.le]
  have hh := concave h.spos h.tpos hA hB u v
  rw [h.st,one_mul,←h.mean] at hh
  exact hh

end Cell
end Response.SAT.Frame
#print axioms Response.SAT.Frame.Cell.rms
#print axioms Response.SAT.Frame.Cell.weights
#print axioms Response.SAT.Frame.Cell.fraction
