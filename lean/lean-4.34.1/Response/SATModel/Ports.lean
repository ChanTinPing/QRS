module

public import Response.SATModel.Mesh
@[expose] public section

noncomputable section
namespace Response.SATModel.Field.Mesh
open MeasureTheory Real Finset Pack
open ER (Law UnitInterval)
open SAT (Input independent fullValue W update)
open scoped RealInnerProductSpace Topology

def denom (i : ℕ) := (100:ℕ)*32^i
def num (p i : ℕ) := p*31^i

def ratioNum (a b : ℕ) (ij : Slot × Slot) :=
  (denom ij.1.1 - num a ij.1.1) * num b ij.2.1
def ratioDen (a b : ℕ) (ij : Slot × Slot) :=
  num a ij.1.1 * denom ij.2.1 + ratioNum a b ij
def readNat (q a b : ℕ) (ij : Slot × Slot) :=
  q * ratioNum a b ij / ratioDen a b ij

theorem denom_pos (i : ℕ) : 0 < denom i := by unfold denom;positivity
theorem num_pos {a : ℕ} (ha : 0 < a) (i : ℕ) : 0 < num a i := by unfold num;positivity
theorem num_under {a : ℕ} (ha : a ≤ 100) (i : ℕ) : num a i ≤ denom i :=
  Nat.mul_le_mul ha (Nat.pow_le_pow_left (by decide) i)

theorem physical_ratio (a i : ℕ) :
    ((a:ℝ)/100)*(position i).val = (num a i:ℝ) / denom i := by
  unfold num denom position
  push_cast
  rw [div_pow,div_mul_div_comm]

def Ports (a b : ℕ) (g : Input → Input) : Prop :=
  Measurable g ∧ ∀ u : Input, (g u).1.val = ((a:ℝ)/100)*u.1.val ∧
    (g u).2.val = ((b:ℝ)/100)*u.2.val

variable {q a b : ℕ} {g : Input → Input}

def reading (g : Input → Input) (ij : Slot × Slot) :=
  (SAT.report (g (atoms ij)).1 (g (atoms ij)).2).val

theorem Ports.avoid (hg : Ports a b g) (ha : a ∈ Set.Icc 1 100)
    (hq : 0 < q) (ij : Slot × Slot) :
    Below (reading g ij) ((readNat q a b ij:ℝ)/q) (1/(q:ℝ)) := by
  have hp := num_pos (show 0 < a from ha.1) ij.1.1
  have hd : 0 < ratioDen a b ij :=
    Nat.add_pos_left (Nat.mul_pos hp (denom_pos _)) _
  apply Below.floor hq hd (SAT.report _ _).property.2
  have h₁ : (0:ℝ) < denom ij.1.1 := by exact_mod_cast denom_pos _
  have h₂ : (0:ℝ) < denom ij.2.1 := by exact_mod_cast denom_pos _
  have h₀ : (0:ℝ) < ratioDen a b ij := by exact_mod_cast hd
  change (q:ℝ)*update _ _ = _
  rw [(hg.2 _).1,(hg.2 _).2]
  unfold atoms
  simp only [physical_ratio]
  have he : W ((num a ij.1.1:ℝ)/denom ij.1.1) ((num b ij.2.1:ℝ)/denom ij.2.1) =
      (ratioDen a b ij:ℝ) / ((denom ij.1.1:ℝ) * denom ij.2.1) := by
    unfold W ratioDen ratioNum
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (num_under ha.2 _)]
    field_simp
    ring
  unfold update
  rw [he]
  unfold SAT.force ratioNum
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (num_under ha.2 _)]
  field_simp

theorem Ports.price (hg : Ports a b g) (l : Table) (h : 0 < purse l) (k : ℕ) :
    read (independent (law l h) (law l h)) g k =
      (pair l).total (fun ij => reading g ij ^ k) / (pair l).mass := by
  apply pair_eval
  refine Integrable.of_bound ?_ 1 ?_
  · have hm : Measurable (fun u => (SAT.report (g u).1 (g u).2).val) :=
      measurable_subtypeVal.comp (SAT.report_meas.comp hg.1)
    exact (hm.pow_const _).aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro u
    have hr := (SAT.report (g u).1 (g u).2).property
    rw [Real.norm_of_nonneg (pow_nonneg hr.1 k)]
    exact pow_le_one₀ hr.1 hr.2

theorem idle : Ports 100 100 id := by
  refine ⟨measurable_id,?_⟩
  intro u
  norm_num

theorem introduce {p : Probe} (hp : p.val.val = (a:ℝ)/100) :
    Ports a 100 (left p.val) ∧ Ports 100 a (right p.val) := by
  constructor
  · refine ⟨by unfold left SAT.mult;fun_prop,?_⟩
    intro u
    norm_num [left,SAT.mult,hp]
  · refine ⟨by unfold right SAT.mult;fun_prop,?_⟩
    intro u
    norm_num [right,SAT.mult,hp]

#print axioms Ports.avoid
#print axioms Ports.price
end Response.SATModel.Field.Mesh
