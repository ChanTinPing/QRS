module

public import Response.Zigzag.Slope
public import Response.Zigzag.Side
@[expose] public section
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Tilt
variable {n b : ℕ} {K L : ℝ}
def F (b : ℕ) (K : ℝ) (G : Graph n) := readout (weight (b := b) K) G
theorem pack (n b : ℕ) (K : ℝ) : Packing (cand n b) (weight K) := by
  apply packing (valid K) (positive K)
  exact fun T hT j hj k hk hn => (feasible hT).1 j hj k hk hn.symm

theorem one_side (h : Bracket n b K) (hl : Bracket n b L) (hn : 4*b ≤ n)
    (G : Graph n) : F b K G - F b L G ≤ |K-L| * slope n b := by
  have he : partition (weight K) (seen G b) ≤
      exp (|K-L| * slope n b) * partition (weight L) (seen G b) := by
    unfold partition
    rw [mul_sum]
    apply sum_le_sum
    intro T _
    by_cases ht : T ⊆ seen G b
    · simp only [term,ite_eq_left ht,weight]
      split
      · rename_i hf
        exact compare h hl hn (budget hf.2)
      simp
    simp [term,ht]
  have hx := log_le_log ((pack n b K).positive _) he
  rw [log_mul (exp_pos _).ne' ((pack n b L).positive _).ne',log_exp] at hx
  exact sub_le_iff_le_add.mpr hx

theorem lipschitz (h : Bracket n b K) (hl : Bracket n b L) (hn : 4*b ≤ n)
    (G : Graph n) : |F b K G - F b L G| ≤ |K-L| * slope n b := by
  have hx := one_side hl h hn G
  rw [abs_sub_comm L K] at hx
  exact abs_le.mpr ⟨by linarith,one_side h hl hn G⟩

theorem slow {u b : ℕ → ℕ} {p : ℝ} (h : Peak u b p) :
    OrderAt u (fun i => slope (u i) (b i)) 0 := by
  have he : OrderAt u (fun i => log (u i)) 0 :=
    ⟨(large_log.comp h.large).eventually (eventually_gt_atTop 0),log_ratio.comp (large_log.comp h.large)⟩
  have hb := h.small
  have hh := (OrderAt.fixed h.large (show (0:ℝ)<4 by norm_num)).add
    ((OrderAt.fixed h.large (show (0:ℝ)<2 by norm_num)).mul hb) h.large
  simpa [slope] using (((hb.mul hh).add (OrderAt.fixed h.large
    (show (0:ℝ)<48 by norm_num)) h.large).add he h.large)
end Response.Zigzag.Tilt
