module

public import Response.SAT.GLoss
public import Response.SAT.GSchur
@[expose] public section
open MeasureTheory Finset Filter
open scoped Topology
noncomputable section
namespace Response.SAT.Green
open Reflection Observation
variable {x y : Input} {z : Scene State}

def chi (x y : Input) := 1-x.1.val*y.1.val
def base (z : Scene State) := chi z.1.1 z.2.2 * chi z.1.2 z.2.1
def top (s : ℕ) (z : Scene State) := coeff s * loss s z.2.1.2.val * loss s z.2.2.2.val *
  (z.1.1.2.val * z.1.2.2.val)
def term (s n : ℕ) (z : Scene State) := top s z * base z ^ n
def cut (N : ℕ) (z : Scene State) := ∑ s ∈ Finset.range N, ∑ n ∈ Finset.range N, term s n z

theorem chi_mem (x y : Input) : chi x y ∈ unit :=
  flip_unit ⟨mul_nonneg x.1.property.1 y.1.property.1,
    (mul_le_of_le_one_left y.1.property.1 x.1.property.2).trans y.1.property.2⟩

theorem base_nn (z : Scene State) : 0 ≤ base z :=
  mul_nonneg (chi_mem _ _).1 (chi_mem _ _).1

theorem top_nn (s : ℕ) (z : Scene State) : 0 ≤ top s z :=
  mul_nonneg (mul_nonneg (mul_nonneg (by unfold coeff; positivity)
    (loss_nn z.2.1.2.property _)) (loss_nn z.2.2.2.property _))
    (mul_nonneg z.1.1.2.property.1 z.1.2.2.property.1)

theorem term_nn (s n : ℕ) (z : Scene State) : 0 ≤ term s n z :=
  mul_nonneg (top_nn _ _) (pow_nonneg (base_nn _) _)

theorem term_cont (s n : ℕ) : Continuous (term s n) := by
  unfold term top loss base chi
  fun_prop

theorem cut_int (A N : ChannelLaw) (j : ℕ) :
    Integrable (cut j) (draw (coupled A A) N N) := by
  unfold draw
  apply compact_int
  unfold cut
  exact continuous_finsetSum _ fun s _ => continuous_finsetSum _ fun n _ => term_cont s n

theorem cut_nn (j : ℕ) (z : Scene State) : 0 ≤ cut j z :=
  sum_nonneg fun s _ => sum_nonneg fun n _ => term_nn s n z

theorem cut_mono (z : Scene State) : Monotone (fun j => cut j z) := by
  intro i j hij
  unfold cut
  refine le_trans (sum_le_sum_of_subset_of_nonneg (range_mono hij)
    (fun s _ _ => sum_nonneg fun n _ => term_nn s n z)) ?_
  exact sum_le_sum fun s _ => sum_le_sum_of_subset_of_nonneg (range_mono hij)
    (fun n _ _ => term_nn s n z)

theorem cut_limit (ha : End.bit z.1.1.2.val) (hb : End.bit z.1.2.2.val)
    (hx : 0 < z.1.1.1.val) (hy : 0 < z.2.2.1.val) :
    Tendsto (fun j => cut j z) atTop (𝓝 (load true z)) := by
  have hp : 0 < 1-base z := by
    apply sub_pos.mpr
    exact (mul_le_of_le_one_right (chi_mem _ _).1 (chi_mem _ _).2).trans_lt
      (sub_lt_self _ (mul_pos hx hy))
  have hr := hasSum_geometric_of_lt_one (base_nn z) (sub_pos.mp hp)
  have he := opposite_series z ha hb
  rw [show (priors true z.1).eval z.2.1.1.val z.2.2.1.val = 1-base z by
    simp only [priors,model,ite_true,Coeff.eval,plane,base,chi]; ring] at he
  change HasSum (fun s => top s z/(1-base z)) (load true z) at he
  have hu := (he.mul_right (1-base z)).tendsto_sum_nat
  simp only [div_mul_cancel₀ _ hp.ne'] at hu
  have ht := hu.mul hr.tendsto_sum_nat
  simpa only [cut,term,← mul_sum,← sum_mul,mul_assoc,mul_inv_cancel₀ hp.ne',mul_one] using ht
end Response.SAT.Green
#print axioms Response.SAT.Green.cut_limit
