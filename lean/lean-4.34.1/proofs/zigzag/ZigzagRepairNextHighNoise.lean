module

public import ZigzagExclWindow
public import ZigzagMenuFrame
@[expose] public section

/-! The lower-layer count can fluctuate. Its weighted contribution is
smaller than the high-phase test margin, uniformly over colour budgets. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.Profile
open Tilt Residue FibreRepair
variable {n b k : ℕ} {G : Graph n} {q : ℕ × ℕ} {w : ℝ} {f : ℕ → ℕ}
open MenuAnchor
variable {u A B : ℕ → ℕ} {δ d ζ v t ε : ℝ} {a r : ℕ}

def noisy (n a b : ℕ) (w : ℝ) :=
  univ.filter (fun G : Graph n => w ≤ |price n a b * ((count b G:ℝ)-expected n b)|)

theorem noisy_bound {w : ℝ} (hw : 0 < w)
    (hb : ∑ G : Graph n, ((count b G:ℝ)-expected n b)^2 ≤
      Fintype.card (Graph n) * (2*expected n b)) :
    fraction (noisy n a b w) ≤ (price n a b)^2*(2*expected n b)/w^2 := by
  let R := noisy n a b w
  have hh (G : Graph n) (hG : G ∈ R) :
      w^2 ≤ (price n a b)^2*((count b G:ℝ)-expected n b)^2 := by
    have he := pow_le_pow_left₀ hw.le (mem_filter.mp hG).2 2
    rwa [sq_abs,mul_pow] at he
  rw [fraction,div_le_div_iff₀ (by positivity) (by positivity),← nsmul_eq_mul,← sum_const]
  refine le_trans (sum_le_sum hh) (le_trans (sum_le_sum_of_subset_of_nonneg
    (subset_univ R) (fun _ _ _ => by positivity)) ?_)
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans_eq (by ring)

theorem noisy_rare (h : Peak u A δ) (hb : Peak u B (1+δ))
    (hd : 1/2 < δ) (hd' : δ < 1) (hv : 1-δ < 2*v) :
    rare (u:=u) fun i => noisy (u i) (A i) (B i) ((u i:ℝ)^v) := by
  have he := price_order h hb (by linarith) hd'.le
  have hw := (OrderAt.base h.large).power v
  have hh := ((he.nat 2).mul ((OrderAt.fixed h.large (by norm_num : (0:ℝ)<2)).mul hb.amount)).div
    (hw.nat 2)
  have ht := hh.zero h.large (by push_cast;linarith)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall fun _ => fraction_nonneg _
  filter_upwards [Menu.variance_eventually hb (by linarith),hw.pos] with i hi hp
  exact noisy_bound hp hi

#print axioms noisy_rare
end Response.Zigzag.Replica.Profile