module

public import Response.SATModel.Quoted
@[expose] public section

/-!
# Rank-two credit in original coefficients

All arrays in this file use zero-based indices. Values beyond index
61 are ignored. In particular a certificate can supply a total
function by padding a finite list with zeros.
-/
noncomputable section
namespace Response.SATModel.Field
open Real Finset
open ER (Law)
open scoped RealInnerProductSpace

abbrev Matrix62 := ℕ → ℕ → ℝ
abbrev Line := ℕ → ℝ
def face (v : Line) (U : Matrix62) := ∑ i ∈ range 62, ∑ j ∈ range 62,v i * v j * U i j

def diag62 (f : Line) (i j : ℕ) := if i=j then f i else (0 : ℝ)
def tensor62 (D E : Line) (i j : ℕ) := D i * E j
def top62 (i j : ℕ) := canopy (tick i) (tick j)
def fee62 (i : ℕ) := ((0.925-0.0806) / excess i - 0.0001) / ((i:ℝ)+1)

theorem face_add (v : Line) (U T : Matrix62) : face v (U+T) = face v U + face v T := by
  simp only [face,Pi.add_apply,mul_add,sum_add_distrib]

theorem face_sub (v : Line) (U T : Matrix62) : face v (U-T) = face v U - face v T := by
  simp only [face,Pi.sub_apply,mul_sub,sum_sub_distrib]

theorem face_scale (v : Line) (a : ℝ) (U : Matrix62) : face v (a • U) = a * face v U := by
  simp only [face,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))

theorem face_diag (v f : Line) : face v (diag62 f) = ∑ i ∈ range 62,v i^2 * f i := by
  simp [face,diag62,sq]
  exact sum_congr rfl (fun i hi => ite_eq_left (mem_range.mp hi))

theorem face_tensor (x : Space) (D E : Line) :
    face (coord x) (tensor62 D E) = assign x D * assign x E := by
  unfold face tensor62 assign
  rw [sum_mul]
  exact sum_congr rfl (fun i _ => by
    rw [mul_sum]; exact sum_congr rfl (fun j _ => by ring))

structure Ridge where
  a : ℝ
  b : ℝ
  c : ℝ
  D : Line
  E : Line

def Ridge.credit (r : Ridge) : Matrix62 :=
  (r.a*r.c-r.b^2)⁻¹ •
    (r.c • tensor62 r.D r.D - r.b • (tensor62 r.D r.E + tensor62 r.E r.D) +
      r.a • tensor62 r.E r.E)

def Ridge.matrix (r : Ridge) := diag62 fee62 - top62 + r.credit

theorem Ridge.credit_eq (r : Ridge) (x : Space) :
    face (coord x) r.credit = refund r.a r.b r.c (assign x r.D) (assign x r.E) := by
  simp only [credit,face_scale,face_add,face_sub,face_tensor,refund]
  ring

theorem face_fee (z : Space) :
    face (coord (excess.mul z)) (diag62 fee62) =
      (0.925-0.0806)*excess.size z ^ 2 - 0.0001 * ‖excess.mul z‖^2 := by
  rw [face_diag,price_excess,← real_inner_self_eq_norm_sq,(narrow_excess z).inner,
    mul_sum,mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold fee62
  rw [div_mul_eq_div_div]
  ring

theorem Ridge.formula (r : Ridge) (z : Space) :
    face (coord (excess.mul z)) r.matrix =
      (0.925-0.0806)*excess.size z ^ 2 -
      (canopy (excess.mul z) (excess.mul z) + 0.0001 * ‖excess.mul z‖^2 -
      refund r.a r.b r.c (assign (excess.mul z) r.D) (assign (excess.mul z) r.E)) := by
  rw [matrix,face_add,face_sub,face_fee,credit_eq,
    (narrow_excess z).rows_eq (narrow_excess z)]
  unfold face rows top62
  ring

#print axioms Ridge.formula
end Response.SATModel.Field
