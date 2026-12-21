module

public import SATReverseTruePoissonStep
@[expose] public section

/-! Split the bare one-round witness across the variable and clause
ends. The variable observable is any [0,1]-valued discrepancy weighted
by **all zero outputs**, not only the soft outputs. Neither weight
depends on the incoming hidden bit. -/
noncomputable section
open scoped Classical ENNReal Topology
open MeasureTheory Response.ER Response.SATModel.EnergyBridge Filter Set
namespace Response.SATModel.ReverseReport

variable {Ω : Type} [MeasurableSpace Ω]

def zeroWeight (T : NorthRoundState Ω) (x : Ω) :=
  T.witness x * (1-T.U x)

def insertedWeight (T : NorthRoundState Ω) (s : Ω) (y : ℝ) :=
  northWitnessEval (fieldU (T.A s*(1-y)) (T.D s)) * fieldC (T.A s*(1-y)) (T.D s)

def turn (x z : ℝ) := z*(1-x)/(1-x*z)

theorem turn_range {x z : ℝ} (hx : x ∈ Ico 0 1) (hz : z ∈ Ico 0 1) :
    turn x z ∈ Icc 0 1 := by
  have hp := sub_pos.mpr ((mul_le_of_le_one_right hx.1 hz.2.le).trans_lt hx.2)
  refine ⟨div_nonneg (mul_nonneg hz.1 (sub_nonneg.mpr hx.2.le)) hp.le,
    (div_le_iff₀ hp).mpr ?_⟩
  linarith only [hz.2]

theorem product_field {x z : ℝ} (hx : x ∈ Ico 0 1) (hz : z ∈ Ico 0 1) :
    x*z ∈ Ico 0 1 :=
  ⟨mul_nonneg hx.1 hz.1,(mul_le_of_le_one_right hx.1 hz.2.le).trans_lt hx.2⟩

theorem zeroWeight_range (T : NorthRoundState Ω) (x : Ω) :
    zeroWeight T x ∈ Icc (1-T.U x) 1 := by
  have p := sub_pos.mpr (T.U_range x).2
  have h := northWitnessEval_range (T.U_range x)
  refine ⟨le_mul_of_one_le_left p.le h.1,?_⟩
  unfold zeroWeight NorthRoundState.witness
  exact (mul_le_mul_of_nonneg_right h.2 p.le).trans_eq (inv_mul_cancel₀ p.ne')

theorem insertedWeight_range (T : NorthRoundState Ω) (s : Ω) {y : ℝ} (hy : y ∈ Ico 0 1) :
    insertedWeight T s y ∈ Icc 0 1 := by
  have hA : T.A s*(1-y) ∈ Ioc 0 1 :=
    ⟨mul_pos (T.armA s).1 (sub_pos.mpr hy.2),
      (mul_le_of_le_one_right (T.armA s).1.le (sub_le_self _ hy.1)).trans (T.armA s).2⟩
  have hN := physical_fieldW_pos hA (T.armD s)
  refine ⟨mul_nonneg ((by norm_num : (0:ℝ)≤1).trans
    (northWitnessEval_range (physical_fieldU_range hA (T.armD s))).1) ?_,
    northWitness_times_C hA (T.armD s)⟩
  exact div_nonneg (mul_nonneg hA.1.le (T.armD s).1.le) hN.le

theorem insertedWeight_measurable (T : NorthRoundState Ω) :
    Measurable (fun p : Ω × ℝ => insertedWeight T p.1 p.2) := by
  let a (p : Ω × ℝ) := T.A p.1 * (1-p.2)
  let d (p : Ω × ℝ) := T.D p.1
  have ha : Measurable a := (T.measA.comp measurable_fst).mul
    (measurable_const.sub measurable_snd)
  have hd : Measurable d := T.measD.comp measurable_fst
  have hw : Measurable (fun p => fieldW (a p) (d p)) :=
    (ha.add hd).sub (ha.mul hd)
  have hu : Measurable (fun p => fieldU (a p) (d p)) :=
    ((measurable_const.sub ha).mul hd).div hw
  have hc : Measurable (fun p => fieldC (a p) (d p)) :=
    (ha.mul hd).div hw
  have hE : Measurable (fun p => northWitnessEval (fieldU (a p) (d p))) := by
    unfold northWitnessEval
    exact Measurable.tsum (fun n => measurable_const.mul (hu.pow_const n))
  change Measurable (fun p => northWitnessEval (fieldU (a p) (d p)) * fieldC (a p) (d p))
  exact hE.mul hc

theorem split_mark (T : NorthRoundState Ω) (D : Ω → ℝ) (s x z : Ω) :
    insertedWeight T s (T.U x*T.U z) * (turn (T.U x) (T.U z) * D x) =
      ((1-T.U x)*D x) * (noAssignments T).pointwiseResponse (T.U x) s z := by
  have hx := T.U_range x
  have hz := T.U_range z
  have hn := (sub_pos.mpr (product_field hx hz).2).ne'
  have hp := (T.insertionNormalizer_pos s hx hz).ne'
  unfold insertedWeight turn
  rw [T.insertionField_U s hx hz,T.insertionField_C s hx hz]
  change _ = ((1-T.U x)*D x)*(T.C s*(T.U z+0)/(1-T.U x*T.U z*T.V s)*
    northWitnessEval ((T.U s+T.U x*T.U z*T.C s)/(1-T.U x*T.U z*T.V s)))
  field_simp
  ring

theorem marked_zero_unit (T : NorthRoundState Ω) (D : Ω → ℝ)
    (h : ∀ x,D x ∈ Icc 0 1) (s x z : Ω) :
    ((1-T.U x)*D x) * (noAssignments T).pointwiseResponse (T.U x) s z ∈ Icc 0 1 := by
  rw [← split_mark]
  have hl := insertedWeight_range T s (product_field (T.U_range x) (T.U_range z))
  have ht := turn_range (T.U_range x) (T.U_range z)
  have mul {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) : a*b ∈ Icc 0 1 :=
    ⟨mul_nonneg ha.1 hb.1,(mul_le_of_le_one_right ha.1 hb.2).trans ha.2⟩
  exact mul hl (mul ht (h x))

#print axioms split_mark
#print axioms marked_zero_unit
end Response.SATModel.ReverseReport
