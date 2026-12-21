module

public import Response.SAT.GFrame
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.SAT.Frame
open ER (Law UnitInterval)
open Green (Coeff)

def det (k : Coeff) := k.a*k.d-k.b*k.c
def left (k : Coeff) (y : ℝ) := k.eval 0 y
def right (k : Coeff) (y : ℝ) := k.eval 1 y
def slope (k : Coeff) (y : ℝ) := left k y / right k y

theorem affine (k : Coeff) (x y : ℝ) :
    k.eval x y = right k y - (1-x)*(right k y-left k y) := by
  unfold left right Green.Coeff.eval Green.plane
  ring

def Good (k : Coeff) (y : ℝ) := 0 < left k y ∧ left k y ≤ right k y

variable {k l : Coeff} {x y a b : ℝ}

theorem Good.pos (h : Good k y) : 0 < right k y := h.1.trans_le h.2

theorem Good.mem (h : Good k y) : slope k y ∈ Set.Ioc (0:ℝ) 1 :=
  ⟨div_pos h.1 h.pos,(div_le_one h.pos).mpr h.2⟩

theorem Good.eq (h : Good k y) (x : ℝ) :
    k.eval x y = right k y*(1-(1-x)*(1-slope k y)) := by
  rw [affine]
  unfold slope
  have := h.pos
  field_simp

theorem real_good (ha : a ∈ Set.Ioc (0:ℝ) 1) (hb : b ∈ Set.Ioc (0:ℝ) 1)
    (hy : y ∈ Set.Ioc (0:ℝ) 1) (o : Bool) : Good (Green.model o a b) y := by
  have hx := ha.1
  have hu := hy.1
  have hv := hb.1
  have hw := sub_nonneg.mpr hb.2
  cases o <;> simp only [Good,Green.model,ite_true,Bool.false_eq_true,ite_false,left,
    right,Green.Coeff.eval,Green.plane,zero_mul,add_zero,zero_add,mul_zero,mul_one]
  · exact ⟨hv,le_add_of_nonneg_right (by positivity)⟩
  exact ⟨mul_pos hx hu,by nlinarith [mul_nonneg hv.le (sub_nonneg.mpr
    ((mul_le_of_le_one_left hu.le ha.2).trans hy.2))]⟩

theorem real_or_zero (ha : a ∈ Green.unit) (hb : b ∈ Green.unit)
    (hy : y ∈ Set.Ioc (0:ℝ) 1) (o : Bool) :
    Good (Green.model o a b) y ∨ det (Green.model o a b) = 0 := by
  rcases ha.1.eq_or_lt with h|h
  · right; subst a; cases o <;> simp [det,Green.model]
  rcases hb.1.eq_or_lt with h'|h'
  · right; subst b; cases o <;> simp [det,Green.model]
  exact Or.inl (real_good ⟨h,ha.2⟩ ⟨h',hb.2⟩ hy o)

theorem prior_mem (i : Domain) (Y : UnitInterval) : 1-v i*Y.val ∈ Set.Ioc (0:ℝ) 1 :=
  ⟨sub_pos.mpr ((mul_le_of_le_one_right i.2.property.1 Y.property.2).trans_lt i.2.property.2),
    sub_le_self _ (mul_nonneg i.2.property.1 Y.property.1)⟩

def dest (hk : Good k y) (hl : Good l x) : Domain :=
  (⟨slope k y,hk.mem⟩,⟨1-slope l x,sub_nonneg.mpr hl.mem.2,sub_lt_self _ hl.mem.1⟩)

theorem subst_post {i : Domain} (hk : Good k y) (hl : Good l x) :
    k.eval (u i) y = right k y*denom i (dest hk hl) := hk.eq _

theorem subst_prior {i : Domain} (hk : Good k y) (hl : Good l x) (Y : UnitInterval) :
    l.eval (1-v i*Y.val) x = right l x*(1-(v i*v (dest hk hl))*Y.val) := by
  rw [hl.eq]
  change _ = right l x*(1-(v i*(1-slope l x))*Y.val)
  ring
end Response.SAT.Frame
