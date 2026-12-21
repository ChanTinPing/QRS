module

public import SATMidRay
@[expose] public section

/-! Elementary weighted maps on real generating rays. -/

noncomputable section
namespace Response.SATSign.Middle
open SAT
open scoped RealInnerProductSpace

def baseNum (e : Bool) (q : Place) := if e then q.1.val else q.2.val
def linearNum (e : Bool) (q : Place) :=
  if e then 1-q.1.val-q.2.val else -q.2.val
def scaleNum (e : Bool) (q : Place) :=
  if e then (1-q.1.val)*(1-q.2.val) else q.2.val*(1-q.2.val)
def divisor (q : Place) (p : Param) := 1-p.val*q.2.val
def numerator (e : Bool) (q : Place) (p : Param) := baseNum e q + linearNum e q * p.val

theorem divisor_pos (q : Place) (p : Param) : 0 < divisor q p := sub_pos.mpr (pair_lt _ _)

def move (e : Bool) (q : Place) (p : Param) : Param :=
  ⟨numerator e q p / divisor q p,by
    have hU := q.1.property
    have hV := q.2.property
    have hp := p.property
    refine ⟨div_nonneg ?_ (divisor_pos q p).le,(div_lt_one (divisor_pos q p)).mpr ?_⟩
    · cases e <;> simp only [numerator,baseNum,linearNum,ite_true,Bool.false_eq_true,ite_false]
      · nlinarith only [mul_nonneg hV.1 (sub_nonneg.mpr hp.2.le)]
      · nlinarith only [mul_nonneg hU.1 (sub_nonneg.mpr hp.2.le),
          mul_nonneg hp.1 (sub_nonneg.mpr hV.2.le)]
    · cases e <;> simp only [numerator,baseNum,linearNum,divisor,ite_true,Bool.false_eq_true,ite_false]
      · nlinarith only [hV.2]
      · nlinarith only [mul_pos (sub_pos.mpr hU.2) (sub_pos.mpr hp.2)]⟩

def shifted (e : Bool) (q r : Place) : Place := (move e q r.1,move e q r.2)
def amount (e : Bool) (q r : Place) :=
  scaleNum e q ^ 2 / (divisor q r.2 ^ 3 * divisor q r.1)
def turned (e : Bool) (q r : Place) : Space := amount e q r • atom (shifted e q r)

theorem move_cont (e : Bool) (p : Param) : Continuous (fun q => move e q p) := by
  unfold move
  refine Continuous.subtype_mk (Continuous.div ?_ ?_ fun q => (divisor_pos q p).ne') _
  · cases e <;> simp only [numerator,baseNum,linearNum,ite_true,Bool.false_eq_true,ite_false] <;>
      fun_prop
  · unfold divisor; fun_prop

theorem turned_cont (e : Bool) (r : Place) : Continuous (fun q => turned e q r) := by
  refine Continuous.smul (Continuous.div ?_ ?_ fun q =>
    (mul_pos (pow_pos (divisor_pos q r.2) 3) (divisor_pos q r.1)).ne')
    (atom_cont.comp ((move_cont e r.1).prodMk (move_cont e r.2)))
  · cases e <;> simp only [scaleNum,ite_true,Bool.false_eq_true,ite_false] <;> fun_prop
  · unfold divisor; fun_prop

theorem turned_coord (e : Bool) (q r : Place) (i : Index) :
    turned e q r i = root i * nullInsertSecond (baseNum e q) (linearNum e q) q.2.val
      r.1.val i.1 i.2 r.2.val := by
  have he : scaleNum e q ^ 2 = (linearNum e q + baseNum e q * q.2.val)^2 := by
    cases e <;> simp only [scaleNum,baseNum,linearNum,ite_true,Bool.false_eq_true,ite_false] <;> ring
  rw [turned,FunLike.coe_smul,Pi.smul_apply,smul_eq_mul,atom_coord,amount,he]
  simp only [generator,shifted,move,numerator,divisor,nullInsertSecond,nullInsertMap,nullInsertDen,
    div_eq_mul_inv,mul_inv_rev]
  ring

private theorem turned_complex (e : Bool) (q r : Place) (i : Index) :
    (turned e q r i : ℂ) = (root i:ℂ) * nullRadialTransfer (baseNum e q) (linearNum e q)
      q.2.val (scaleNum e q) r.2.val r.1.val i := by
  rw [turned,FunLike.coe_smul,Pi.smul_apply,smul_eq_mul,atom_coord,amount]
  simp only [generator,shifted,move,numerator,divisor,nullRadialTransfer,nullRadialVector,nullRadialMap]
  push_cast
  ring

theorem turned_norm (e : Bool) (q r : Place) : ‖turned e q r‖ ≤ ‖atom r‖ := by
  have hp : ‖(r.2.val:ℂ)‖ = r.2.val := by rw [Complex.norm_real,Real.norm_of_nonneg r.2.property.1]
  have hx : ‖(r.1.val:ℂ)‖ = r.1.val := by rw [Complex.norm_real,Real.norm_of_nonneg r.1.property.1]
  let T := nullRadialTransfer (baseNum e q) (linearNum e q) q.2.val (scaleNum e q) r.2.val r.1.val
  have h : (∑' i, Observation.coeff i.1 * ‖T i‖^2) ≤
      2/((1-‖(r.2.val:ℂ)‖^2)^3*(1-‖(r.1.val:ℂ)‖^2)) := by
    have ha := hp.trans_lt r.2.property.2
    have hb := hx.trans_lt r.1.property.2
    cases e
    · exact (nullRadialTransfer_minus_le q.2.property.1 q.2.property.2 ha hb).2
    · exact (nullRadialTransfer_plus_le q.1.property.1 q.1.property.2
        q.2.property.1 q.2.property.2 ha hb).2
  rw [hp,hx] at h
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [atom_norm,← real_inner_self_eq_norm_sq,← (has_inner _ _).tsum_eq]
  apply le_trans (le_of_eq ?_) h
  apply tsum_congr
  intro i
  have hg := congrArg norm (turned_complex e q r i)
  change ‖(turned e q r i:ℂ)‖ = ‖(root i:ℂ) * T i‖ at hg
  rw [norm_mul,Complex.norm_real,Complex.norm_real] at hg
  simp only [Real.norm_eq_abs] at hg
  rw [← sq,← sq_abs,hg,mul_pow,sq_abs,root_sq]

end Response.SATSign.Middle
