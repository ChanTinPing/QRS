module

public import ZigzagPosMomDeviation
public import Response.Zigzag.Menu
@[expose] public section

/-! Tightness of the standardized count and finite unions of rare bands. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.MenuAnchor
open Residue FibreRepair

theorem rare_biUnion {u : ℕ → ℕ} {S : ∀ i, ℝ → Finset (Graph (u i))}
    (rareS : ∀ z, rare (u:=u) fun i => S i z) (T : Finset ℝ) :
    rare (u:=u) fun i => T.biUnion (S i) := by
  induction T using Finset.induction_on with
  | empty =>
    simp only [biUnion_empty,rare,fraction,card_empty,Nat.cast_zero,zero_div]
    exact tendsto_const_nhds
  | @insert a s _ ih =>
    simp only [biUnion_insert]
    exact (rareS a).add ih

def outsideCount (n b : ℕ) (L : ℝ) :=
  univ.filter fun G : Graph n => L < |CountGate.Y b G|

theorem tight {n b : ℕ} {L : ℝ} (ep : 0 < expected n b) (lp : 0 < L)
    (var : ∑ G : Graph n, ((count b G:ℝ)-expected n b)^2 ≤
      Fintype.card (Graph n) * (2*expected n b)) :
    fraction (outsideCount n b L) ≤ 2/L^2 := by
  have h (G : Graph n) (hg : G ∈ outsideCount n b L) :
      L^2*expected n b ≤ ((count b G:ℝ)-expected n b)^2 := by
    have high := (mem_filter.mp hg).2
    rw [CountGate.count_form,abs_div,abs_of_pos (Real.sqrt_pos.mpr ep),
      lt_div_iff₀ (Real.sqrt_pos.mpr ep)] at high
    simpa only [mul_pow,Real.sq_sqrt ep.le,sq_abs] using
      pow_le_pow_left₀ (by positivity) high.le 2
  have hc := (sum_le_sum h).trans ((sum_le_sum_of_subset_of_nonneg
    (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans var)
  rw [sum_const,nsmul_eq_mul,← mul_assoc,← mul_assoc] at hc
  rw [fraction,div_le_div_iff₀ (by positivity) (by positivity),mul_comm (2:ℝ)]
  exact le_of_mul_le_mul_right hc ep

theorem finite_bands {ε : ℝ} (ep : 0 < ε) (L : ℝ) :
    ∃ t : Finset ℝ, ∀ y : ℝ, |y| ≤ L →
      ∃ z ∈ t, z+3*(ε/16) ≤ y ∧ y ≤ z+5*(ε/16) := by
  let U (z : ℝ) := Set.Ioo (z+3*(ε/16)) (z+5*(ε/16))
  have cover : Set.Icc (-L) L ⊆ ⋃ z, U z := by
    intro y _
    exact Set.mem_iUnion.mpr ⟨y-4*(ε/16),by unfold U;rw [Set.mem_Ioo];constructor <;> linarith⟩
  obtain ⟨t,ht⟩ := isCompact_Icc.elim_finite_subcover U (fun _ => isOpen_Ioo) cover
  refine ⟨t,fun y hy => ?_⟩
  obtain ⟨z,hz,yz⟩ := Set.mem_iUnion₂.mp (ht (abs_le.mp hy))
  exact ⟨z,hz,yz.1.le,yz.2.le⟩

#print axioms finite_bands
#print axioms tight

end Response.Zigzag.Replica.MenuAnchor
