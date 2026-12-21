module

public import Response.SATModel.GridScreen
public import Response.SATModel.Packed
@[expose] public section

noncomputable section
namespace Response.SATModel.Field.Mesh
open MeasureTheory Real Finset Pack
open ER (Law UnitInterval)
open SAT (Input independent fullValue W update)
open scoped RealInnerProductSpace Topology

abbrev Slot := ℕ × ℕ
abbrev Table := List Slot
def position (i : ℕ) : UnitInterval :=
  ⟨(31/32:ℝ)^i,by exact ⟨by positivity,pow_le_one₀ (by norm_num) (by norm_num)⟩⟩
def pack (l : Table) := Batch.rows l Prod.snd
def purse (l : Table) := (pack l).mass

def deposit : Table → Measure UnitInterval
  | [] => 0
  | p :: l => (p.2:ENNReal) • Measure.dirac (position p.1) + deposit l

theorem position_pos (i : ℕ) : 0 < (position i).val := pow_pos (by norm_num) _

theorem deposit_mass (l : Table) : deposit l Set.univ = (purse l : ENNReal) := by
  induction l with
  | nil => simp [deposit,purse,pack,Batch.mass,Batch.rows,Batch.sumNat]
  | cons p l ih =>
    rw [deposit,_root_.add_apply,_root_.smul_apply,ih]
    have hu : purse (p::l) = p.2 + purse l := by
      change p.2*1 + purse l = _
      simp
    rw [hu]
    simp

theorem deposit_int (l : Table) (f : UnitInterval → ℝ) : Integrable f (deposit l) := by
  induction l with
  | nil => simp [deposit]
  | cons p l ih =>
    rw [deposit]
    exact ((integrable_dirac (by simp)).smul_measure (by simp)).add_measure ih

theorem deposit_eval (l : Table) (f : UnitInterval → ℝ) :
    (∫ x,f x ∂deposit l) = (pack l).total (fun p => f (position p.1)) := by
  induction l with
  | nil => simp [deposit,pack,Batch.rows,Batch.sumReal]
  | cons p l ih =>
    rw [deposit,integral_add_measure
      ((integrable_dirac (by simp)).smul_measure (by simp)) (deposit_int l f),
      integral_smul_measure,integral_dirac,ih,smul_eq_mul,ENNReal.toReal_natCast]
    rfl

theorem deposit_pos (l : Table) : ∀ᵐ x ∂deposit l,0 < x.val := by
  induction l with
  | nil => simp [deposit]
  | cons p l ih =>
    rw [deposit,ae_add_measure_iff]
    exact ⟨Measure.ae_smul_measure (by simpa using position_pos p.1) _,ih⟩

def law (l : Table) (h : 0 < purse l) : Law := ⟨
  ENNReal.ofReal ((purse l : ℝ)⁻¹) • deposit l, by
    constructor
    rw [_root_.smul_apply,deposit_mass,smul_eq_mul,ENNReal.ofReal_inv_of_pos
      (by exact_mod_cast h),ENNReal.ofReal_natCast]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast h.ne') (by simp)⟩

variable {l : Table} {h : 0 < purse l}

theorem law_alive (l : Table) (h : 0 < purse l) : Alive (law l h) :=
  ⟨Measure.ae_smul_measure (deposit_pos l) _,(deposit_int _ _).smul_measure ENNReal.ofReal_ne_top⟩

theorem law_eval (l : Table) (h : 0 < purse l) (f : UnitInterval → ℝ) :
    (∫ x,f x ∂(law l h).toMeasure) = (pack l).total (fun p => f (position p.1)) / purse l := by
  change (∫ x,f x ∂ENNReal.ofReal ((purse l:ℝ)⁻¹) • deposit l) = _
  rw [integral_smul_measure,deposit_eval,ENNReal.toReal_ofReal (by positivity),smul_eq_mul,
    div_eq_inv_mul]

def pair (l : Table) := (pack l).tensor (pack l)

theorem pair_mass (l : Table) : (pair l).mass = purse l * purse l := Batch.tensor_mass _ _

def atoms (i : Slot × Slot) : Input := (position i.1.1,position i.2.1)

theorem pair_eval (l : Table) (h : 0 < purse l) {f : Input → ℝ}
    (hf : Integrable f (independent (law l h) (law l h))) :
    (∫ x,f x ∂independent (law l h) (law l h)) =
      (pair l).total (fun p => f (atoms p)) / ((pair l).mass:ℝ) := by
  rw [independent,integral_prod f hf,law_eval,pair_mass,Nat.cast_mul]
  simp only [law_eval,div_eq_mul_inv,(pack l).scale]
  change _ = (pack l).total (fun i => (pack l).total (fun j =>
    f (position i.1,position j.1))) * _
  rw [mul_inv,mul_assoc]

#print axioms pair_eval
end Response.SATModel.Field.Mesh
