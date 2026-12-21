module

public import Response.SAT.GRealPrice
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.SAT.Frame
open Green (model Coeff)
open ER (UnitInterval)

def polar (g : ℝ → ℝ) (i : Domain) := g (v i) / √(u i)^3
theorem polar_gauge {g : ℝ → ℝ} (hg : ∀ x ∈ Set.Ico (0:ℝ) 1, 1 ≤ g x) :
    Gauge (polar g) := by
  constructor
  intro i
  have hh : 0 < u i := i.1.property.1
  rw [polar,div_mul_cancel₀ _ (by positivity)]
  exact hg _ i.2.property

def tax (k : Coeff) (U : ℝ) :=
  det k^2*√U^3/(right k U ^ 3*√(slope k U)^3)

def base (a b U : ℝ) := b+a*(1-b)*U

theorem right_eq (a b U : ℝ) (o : Bool) : right (model o a b) U = base a b U := by
  cases o <;> simp only [right,model,Green.Coeff.eval,Green.plane,base,ite_true,
    Bool.false_eq_true,ite_false] <;> ring

variable {a b U : ℝ}
theorem base_pos (ha : a ∈ Green.unit) (hb : b ∈ Set.Ioc (0:ℝ) 1)
    (hu : U ∈ Green.unit) : 0 < base a b U :=
  add_pos_of_pos_of_nonneg hb.1 (mul_nonneg
    (mul_nonneg ha.1 (sub_nonneg.mpr hb.2)) hu.1)

theorem side_mem (ha : a ∈ Green.unit) (hb : b ∈ Set.Ioc (0:ℝ) 1)
    (hu : U ∈ Green.unit) : b/base a b U ∈ Set.Icc b 1 := by
  have hh := base_pos ha hb hu
  refine ⟨(le_div_iff₀ hh).mpr ?_,(div_le_one hh).mpr ?_⟩
  · have he := mul_le_of_le_one_left (sub_nonneg.mpr hb.2) ha.2
    exact mul_le_of_le_one_right hb.1.le (by
      unfold base
      linarith only [(mul_le_of_le_one_right
        (mul_nonneg ha.1 (sub_nonneg.mpr hb.2)) hu.2).trans he])
  exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg ha.1 (sub_nonneg.mpr hb.2)) hu.1)

theorem tax_sq {k : Coeff} (hk : Good k U) (hu : 0 < U) :
    tax k U ^ 2 = det k ^ 4*U^3/(right k U ^ 3*left k U ^ 3) := by
  unfold tax
  rw [div_pow,mul_pow,mul_pow,← pow_mul,show 2*2=4 by decide,
    pow_right_comm (√U),pow_right_comm (√(slope k U)),sq_sqrt hu.le,sq_sqrt hk.mem.1.le]
  have hl := hk.1
  have hr := hk.pos
  unfold slope
  field_simp

theorem tax_plus (ha : a ∈ Set.Ioc (0:ℝ) 1) (hb : b ∈ Set.Ioc (0:ℝ) 1)
    (hu : U ∈ Set.Ioc (0:ℝ) 1) :
    tax (model true a b) U = √(a*b)*√(b/base a b U)^3 := by
  have ha' := ha.1
  have hb' := hb.1
  have hu' := hu.1
  have hv := base_pos (Set.Ioc_subset_Icc_self ha) hb (Set.Ioc_subset_Icc_self hu)
  apply (sq_eq_sq₀ (by unfold tax; rw [right_eq]; positivity) (by positivity)).mp
  rw [tax_sq (real_good ha hb hu true) hu',right_eq,mul_pow,
    pow_right_comm (√(b/base a b U)),sq_sqrt (by positivity),sq_sqrt (by positivity)]
  simp [det,left,model,Green.Coeff.eval,Green.plane]
  field_simp

theorem tax_minus (ha : a ∈ Set.Ioc (0:ℝ) 1) (hb : b ∈ Set.Ioc (0:ℝ) 1)
    (hu : U ∈ Set.Ioc (0:ℝ) 1) :
    tax (model false a b) U = √(a*b)*√(1-b/base a b U)^3*√(1-b) := by
  have ha' := ha.1
  have hb' := hb.1
  have hu' := hu.1
  have hv := base_pos (Set.Ioc_subset_Icc_self ha) hb (Set.Ioc_subset_Icc_self hu)
  have he := (side_mem (Set.Ioc_subset_Icc_self ha) hb (Set.Ioc_subset_Icc_self hu)).2
  apply (sq_eq_sq₀ (by unfold tax; rw [right_eq]; positivity) (by positivity)).mp
  rw [tax_sq (real_good ha hb hu false) hu',right_eq,mul_pow,mul_pow (√(a*b)),
    pow_right_comm (√(1-b/base a b U)),sq_sqrt (sub_nonneg.mpr he),
    sq_sqrt (sub_nonneg.mpr hb.2),sq_sqrt (by positivity)]
  simp [det,left,model,Green.Coeff.eval,Green.plane]
  field_simp
  unfold base
  ring
end Response.SAT.Frame