module

public import ZigzagPosMomAbsent
@[expose] public section

/-! On the ambient graph the repaired labels have one more vertex than
the largest colour class. The same signed estimate covers these queries. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue

namespace CountGate
open Slots Shadow
variable {n x b k f : ℕ} {V : Block n} {P : Finset (Block x)}

theorem append_window {x b k : ℕ → ℕ} {δ : ℝ} (h : Peak x b (1+δ))
    (hk : OrderAt x (fun i => (k i:ℝ)) 1) (lo : 1/3 < δ) :
    ∀ᶠ i in atTop, ∀ {n : ℕ} {V : Block n} (hv : V.card = x i)
      {P : Finset (Block (x i))} {f : ℕ}, Shape P (b i) (k i) → (internal P).card = f →
      LocalAbsence (b i+1) ((internal P).map (edge hv))
        (fun G => ambientMass hv (b i) (k i) f P G/2) := by
  let ε := log 2/2
  have lp := log_pos (show (1:ℝ)<2 by norm_num)
  have ep : 0 < ε := by unfold ε;linarith
  have es : ε < log 2 := by unfold ε;linarith
  have E := eta_order h hk
  have size := (E.mul ((h.small.add (OrderAt.fixed h.large zero_lt_one) h.large).nat 2)).smaller
    (OrderAt.fixed h.large (sub_pos.mpr es)) h.large (by norm_num)
  filter_upwards [absent_window h hk lo ep es,E.pos,size] with i law en se n V hv P f p pf
  have a := law hv p pf
  refine ⟨fun G => div_nonneg (a.nn G) (by norm_num),?_⟩
  intro S leg dis small
  have d : (S.card:ℝ) ≤ (b i+1:ℝ)^2 := by exact_mod_cast small.trans (Nat.choose_le_pow _ _)
  have e := a.absent S leg
  rw [Finset.sdiff_eq_self_of_disjoint dis] at e
  simp only [Zigzag.miss,mul_ite,mul_one,mul_zero,← sum_filter] at e
  rw [← sum_div]
  have ef : exp (ηBound (x i) (b i) (k i)*S.card+ε) ≤ 2 := by
    apply (Real.le_log_iff_exp_le (by norm_num : (0:ℝ)<2)).mp
    change ηBound (x i) (b i) (k i)*(b i+1:ℝ)^2 < log 2-ε at se
    linarith only [se,mul_le_mul_of_nonneg_left d en.le]
  exact (div_le_div_of_nonneg_right
    (e.trans (div_le_div_of_nonneg_right ef (by positivity))) (by norm_num : (0:ℝ)≤2)).trans_eq (by ring)

#print axioms append_window

end CountGate

end Response.Zigzag.Replica.FibreRepair
