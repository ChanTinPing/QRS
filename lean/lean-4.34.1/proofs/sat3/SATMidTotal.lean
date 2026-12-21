module

public import SATMidRay
public import Response.SATModel.Coordinates
@[expose] public section

/-! Totality of the real elementary rays by two real power-series tests. -/

noncomputable section
namespace Response.SATSign.Middle
open SAT
open scoped RealInnerProductSpace

private theorem vanish {f : ℕ → ℝ}
    (h : ∀ p : Param, HasSum (fun j => f j * p.val^j) 0) (j : ℕ) : f j = 0 := by
  apply SATModel.Field.vanish_series _ j
  intro p hp hp'
  simpa only [zero_mul,pow_succ,← mul_assoc] using
    (h ⟨p,hp.le,hp'⟩).mul_right p

theorem atom_separates {z : Space} (h : ∀ r : Place, ⟪z,atom r⟫ = 0) : z = 0 := by
  let c (j t : ℕ) := z (j,t)*root (j,t)*((j:ℝ)+2)*((j:ℝ)+1)
  have h₀ (x p : Param) :
      HasSum (fun i : Index => (c i.1 i.2*x.val^i.2)*p.val^i.1) 0 := by
    have hh := has_inner z (atom (x,p))
    rw [h] at hh
    refine hh.congr_fun fun i => ?_
    rw [atom_coord]
    simp only [generator,c]
    ring
  have h₁ (x : Param) (j : ℕ) : (∑' t, c j t * x.val^t) = 0 := by
    refine vanish (f := fun k => ∑' t, c k t * x.val^t) ?_ j
    intro p
    apply (h₀ x p).prod_fiberwise
    intro k
    have hs := (h₀ x p).summable.prod_factor k
    rw [← tsum_mul_right]
    exact hs.hasSum
  have h₂ (j t : ℕ) : c j t = 0 := by
    refine vanish (f := c j) ?_ t
    intro x
    let p : Param := ⟨1/2,by norm_num,by norm_num⟩
    have hp : p.val^j ≠ 0 := pow_ne_zero _ (by norm_num [p])
    have hs : Summable (fun t => c j t * x.val^t) := by
      apply (((h₀ x p).summable.prod_factor j).div_const (p.val^j)).congr
      exact fun _ => mul_div_cancel_right₀ _ hp
    exact (h₁ x j) ▸ hs.hasSum
  apply lp.ext
  funext i
  obtain ⟨j,t⟩ := i
  have hr : 0 < root (j,t) := by unfold root Observation.coeff; positivity
  have hh := h₂ j t
  unfold c at hh
  exact (mul_eq_zero.mp (mul_eq_zero.mp (mul_eq_zero.mp hh |>.resolve_right
    (by positivity)) |>.resolve_right (by positivity))).resolve_right hr.ne'

theorem atom_dense : DenseRange (Finsupp.linearCombination ℝ atom) := by
  let S := (Finsupp.linearCombination ℝ atom).range
  change Dense (S : Set Space)
  rw [Submodule.dense_iff_topologicalClosure_eq_top,← Submodule.orthogonal_eq_bot_iff]
  apply eq_bot_iff.mpr
  intro z hz
  rw [Submodule.mem_bot]
  apply atom_separates
  intro r
  apply (S.topologicalClosure.mem_orthogonal' z).mp hz
  apply S.le_topologicalClosure
  exact ⟨Finsupp.single r 1,by rw [Finsupp.linearCombination_single,one_smul]⟩

end Response.SATSign.Middle
