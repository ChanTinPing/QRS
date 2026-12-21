module

public import ZigzagProfileTests
@[expose] public section

/-! High-power clipping needs only a logarithmic bound on the
single-placement edge correction, uniformly for powers up to two. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

namespace Witness
open Filter
open scoped Topology
variable {x f : ℕ} {V : Block n} {P : Finset (Block n)} {θ β H v : ℝ}


theorem top_edges (h : OnResidue P V x b k f) : k * b.choose 2 ≤ f := by
  rw [←h.edges,←pairColumns_eq_internal P h.dis]
  unfold pairColumns
  rw [←attach_eq_univ,sum_attach _ (fun A : Block n => A.card.choose 2)]
  refine le_trans ?_ (sum_le_sum_of_subset (show topBlocks P b ⊆ P from filter_subset _ _))
  rw [←h.top,←Nat.nsmul_eq_mul,←sum_const]
  exact sum_le_sum fun _ ha => by rw [(mem_filter.mp ha).2]

theorem field_positive (h : OnResidue P V x b k f) :
    0 ≤ lowSingleField x k b f 1 := by
  rw [lowSingleField,one_mul,sub_nonneg]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast top_edges h) (by norm_num)

theorem edge_shift (h : OnResidue P V x b k f) (hb : 2 ≤ b) (hx : b ≤ x) (hk : 0 < k)
    (vp : 0 ≤ v) (vh : v ≤ 2) :
    let z := 1-exp (-(v*topTilt x k b))
    let t := v*lowSingleField x k b f 1/2 + edgePrice b x z
    0 ≤ t ∧ (x:ℝ)*t ≤ 8*b := by
  intro z t
  have bp : 0 ≤ topTilt x k b := by unfold topTilt topPoissonMean; positivity
  obtain ⟨zp,zu,_⟩ := exp_deficit (mul_nonneg vp bp)
  have hf := field_positive h
  have xp : 0 < (x:ℝ) := by exact_mod_cast (show 0 < x by omega)
  have N := pair_count_lower (hb.trans hx)
  have np : 0 < ((ER.pairs x).card:ℝ) := lt_of_lt_of_le (by positivity) N
  have zz : 0 ≤ z := zp
  have ep : 0 ≤ edgePrice b x z := by unfold edgePrice; positivity
  refine ⟨add_nonneg (by positivity) ep,?_⟩
  have w : t ≤ 2*(f:ℝ)/(ER.pairs x).card := by
    refine le_trans (add_le_add_right (edgePrice_mono (b:=b) le_rfl zp zu)
      (v*lowSingleField x k b f 1/2)) ?_
    rw [edgePrice_eq hb hx,mul_assoc v (topTilt x k b),topTilt_mul_expected hk hx]
    refine le_trans ?_ (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right vh (Nat.cast_nonneg (α:=ℝ) f)) np.le)
    unfold lowSingleField
    exact le_of_eq (by ring)
  refine (mul_le_mul_of_nonneg_left w xp.le).trans ?_
  rw [←mul_div_assoc,div_le_iff₀ np]
  linarith only [mul_le_mul_of_nonneg_left h.edge_le xp.le,
    mul_le_mul_of_nonneg_right N (Nat.cast_nonneg (α:=ℝ) b)]

theorem edge_remainder (h : OnResidue P V x b k f) {t : ℝ}
    (tp : 0 ≤ t) (u : (x:ℝ)*t ≤ 8*b) :
    |-(f:ℝ)*t + (x.choose 2:ℝ)*t^2/2| ≤ 40*(b:ℝ)^2 := by
  have l : (f:ℝ)*t ≤ 8*(b:ℝ)^2 := by
    linarith only [mul_le_mul_of_nonneg_right h.edge_le tp,
      mul_le_mul_of_nonneg_right u (Nat.cast_nonneg (α:=ℝ) b)]
  have c : (x.choose 2:ℝ) ≤ (x:ℝ)^2 := by exact_mod_cast Nat.choose_le_pow x 2
  have r : (x.choose 2:ℝ)*t^2 ≤ 64*(b:ℝ)^2 := by
    linarith only [mul_le_mul_of_nonneg_right c (sq_nonneg t),
      pow_le_pow_left₀ (by positivity) u 2]
  exact (abs_add_le _ _).trans (by rw [abs_mul,abs_neg,abs_of_nonneg tp,
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) f),abs_of_nonneg (by positivity)]; linarith only [l,r])

#print axioms edge_shift
end Witness

end Response.Zigzag.Replica.FibreRepair
