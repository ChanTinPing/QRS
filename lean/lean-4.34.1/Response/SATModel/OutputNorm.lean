module

public import Response.SATModel.Symbols
@[expose] public section

/-!
# A stable column, not an operator-norm approximation

Two independent copies of a positive survival law A are read, with and
without a fixed inserted mark. The norm of the **entire output vector**
has no loss depending on the number or size of its coordinates.
-/

noncomputable section
namespace Response.SATModel.Field
open MeasureTheory Real Finsupp Finset
open ER (Law UnitInterval)
open SAT (Input independent)
open scoped RealInnerProductSpace

namespace Packet

def flip (u : Spot) : Spot := ⟨u.val.swap,u.property.2,u.property.1⟩

variable {A B : Law}

theorem both_out (ha : Alive A) (u : Spot) (x : Sample) :
    ⟪Bridge.combine atom x, output A u + output A (flip u)⟫ =
      collect A (fun v => duet x (step u.val v)) := by
  rw [inner_add_right,output_view ha,output_view ha]
  unfold collect duet independent
  erw [integral_add (int_view (step_meas u.val) x)
    (int_view (measurable_swap.comp (step_meas u.val)) x)]
  congr 1
  exact (integral_prod_swap (μ := A.toMeasure) (ν := A.toMeasure)
    (fun v => view x (step (flip u).val v))).symm

theorem near_pair (ha : Alive A) (hb : Alive B) (u : Spot) :
    ‖(output A u + output A (flip u)) - (output B u + output B (flip u))‖ ≤
      2 * (√2 * ‖spectrum A-spectrum B‖) := by
  apply bound (by positivity)
  intro x
  rw [inner_sub_right,both_out ha,both_out hb]
  exact ((le_abs_self _).trans (law_pair ha hb x u)).trans_eq (by ring)

theorem output_near (ha : Alive A) (hb : Alive B) :
    ‖vector (updateLaw A) - vector (updateLaw B)‖ ≤ √2 * ‖spectrum A-spectrum B‖ := by
  have h := near_pair ha hb base
  rw [show flip base = base from rfl, output_base ha, output_base hb,
    add_sub_add_comm, ← two_smul ℝ, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h
  exact (mul_le_mul_iff_right₀ (by norm_num : (0:ℝ)<2)).mp h

def column (A : Law) (s : Probe) : Space :=
  output A (wall true s) + output A (wall false s) - (2:ℝ) • output A base

theorem column_coord (ha : Alive A) (s : Probe) (n : ℕ) :
    coord (column A s) n = slope (independent A A) s.val (n+1) := by
  simp only [column,coord_sub,coord_add,coord_smul,output_coord ha,
    wall_left,wall_right,base_id,slope]

theorem column_near (ha : Alive A) (hb : Alive B) (s : Probe) :
    ‖column A s - column B s‖ ≤ 4 * √2 * ‖spectrum A-spectrum B‖ := by
  unfold column
  rw [sub_sub_sub_comm, ← smul_sub]
  refine (norm_sub_le _ _).trans ((add_le_add (near_pair ha hb (wall true s)) ?_).trans_eq
    (show 2*(√2 * ‖spectrum A-spectrum B‖) + 2*(√2 * ‖spectrum A-spectrum B‖) = _ by ring))
  rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),output_base ha,output_base hb]
  exact mul_le_mul_of_nonneg_left (output_near ha hb) (by norm_num)

theorem column_entry {P : Law} {d : ℝ} (hp : Alive P) (hd : 0 ≤ d) (s t : Probe) :
    ⟪atom t,column (arm d P) s⟫ = entry d P s.val t.val := by
  apply (coord_inner _ _).unique
  apply (entry_series d P s.val t.property).congr_fun
  intro n
  rw [coord_atom,column_coord (hp.compound hd)]

theorem column_test {P : Law} {d : ℝ} (hp : Alive P) (hd : 0 ≤ d) (s : Probe) (x : Space) :
    ⟪x,column (arm d P) s⟫ = responseForm d P (atom s) x := by
  apply dense_atoms.induction_on x
    (p := fun y => ⟪y,column (arm d P) s⟫ = responseForm d P (atom s) y)
    (isClosed_eq (by fun_prop) (by fun_prop))
  intro v
  simp only [Bridge.combine,linearCombination_apply,Finsupp.sum,sum_inner,real_inner_smul_left,
    column_entry hp hd,responseForm,map_sum,map_smul,smul_eq_mul,(response_tested hp.1 hd).atom_pair]

#print axioms column_near
#print axioms output_near
#print axioms column_test
end Packet

end Response.SATModel.Field
