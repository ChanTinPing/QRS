module

public import Response.ER.Variation
@[expose] public section

open MeasureTheory Real Finset
open scoped Topology
noncomputable section
namespace Response.ER
variable {k j : ℕ}

theorem loss_mix (hk : 2 ≤ k) (P Q : Law) (t : UnitInterval) (u : UnitInterval) :
    loss k (mix P Q t) u = (1-t.val) * loss k P u + t.val * loss k Q u := by
  unfold loss
  refine mix_integral P Q t (f := fun v : UnitInterval => -log (q k u v)) ?_
  have hu : Continuous (fun v : UnitInterval => (u, v)) :=
    continuous_const.prodMk continuous_id
  change Continuous ((fun p : UnitInterval × UnitInterval => -log (q k p.1 p.2)) ∘
    (fun v : UnitInterval => (u, v)))
  exact (logq_cont hk).comp hu

theorem impact_mix (hk : 2 ≤ k) (R : ArrayLaw j) (P Q : Law) (t : UnitInterval) :
    impact hk R (mix P Q t) = (1-t.val) * impact hk R P + t.val * impact hk R Q := by
  have hi (S : Law) : Integrable (fun u => loss k S (message hk u)) (joint R) :=
    ((loss_cont hk S).comp (continuous_message hk j)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold impact
  simp_rw [loss_mix hk]
  rw [integral_add ((hi P).const_mul _) ((hi Q).const_mul _),
    integral_const_mul,integral_const_mul]

def patchLaw (j : ℕ) (P Q : Law) (t : UnitInterval) (r : ℕ) : ArrayLaw j :=
  fun i => if i.val < r then mix P Q t else P

def background (P Q : Law) (t : UnitInterval) (i : Fin (j+1)) :=
  dropInput (patchLaw (j+1) P Q t i.val) i

theorem same_background (P Q : Law) (t : UnitInterval) (i : Fin (j+1)) :
    dropInput (patchLaw (j+1) P Q t (i.val + 1)) i = background P Q t i := by
  funext l
  have hn := Fin.succAbove_ne i l
  simp only [background,dropInput,patchLaw]
  split_ifs <;> first | rfl | omega

def delta (hk : 2 ≤ k) (P Q : Law) (t : UnitInterval) (j : ℕ) : ℝ :=
  ∑ i : Fin (j+1), (impact hk (background P Q t i) P - impact hk (background P Q t i) Q)

theorem telescope (hk : 2 ≤ k) (P Q : Law) (t : UnitInterval) (j : ℕ) :
    logVertex k (fun _ : Fin (j+1) => mix P Q t) -
      logVertex k (fun _ : Fin (j+1) => P) = t.val * delta hk P Q t j := by
  let g (r : ℕ) := logVertex k (patchLaw (j+1) P Q t r)
  have h (i : Fin (j+1)) : g (i.val + 1) - g i.val = t.val *
      (impact hk (background P Q t (j := j) i) P - impact hk (background P Q t i) Q) := by
    unfold g
    rw [split_vertex hk _ i, split_vertex hk (patchLaw _ _ _ _ i.val) i, same_background]
    have h1 : patchLaw (j+1) P Q t (i.val+1) i = mix P Q t := by simp [patchLaw]
    have h2 : patchLaw (j+1) P Q t i.val i = P := by simp [patchLaw]
    rw [h1,h2,impact_mix]
    unfold background
    ring
  unfold delta
  rw [mul_sum]
  simp_rw [← h]
  rw [Fin.sum_univ_eq_sum_range (fun r => g (r+1) - g r),sum_range_sub]
  have hn : patchLaw (j+1) P Q t (j+1) = fun _ => mix P Q t := by
    funext i; simp [patchLaw,i.isLt]
  have hz : patchLaw (j+1) P Q t 0 = fun _ => P := by
    funext i; simp [patchLaw]
  simp [g,hn,hz]

theorem delta_cont (hk : 2 ≤ k) (P Q : Law) (j : ℕ) :
    Continuous (fun t => delta hk P Q t j) := by
  apply continuous_finsetSum
  intro i _
  have hb : Continuous (fun t => background P Q t i) := by
    apply continuous_pi
    intro l
    unfold background dropInput patchLaw
    split
    · exact mix_continuous P Q
    · exact continuous_const
  exact ((impact_cont hk j P).comp hb).sub ((impact_cont hk j Q).comp hb)
theorem impact_bound (hk : 2 ≤ k) (R : ArrayLaw j) (P : Law) :
    ‖impact hk R P‖ ≤ -log (1-1/(k:ℝ)) := by
  unfold impact
  simpa using norm_integral_le_of_norm_le_const (μ := joint R) (f := fun u => loss k P (message hk u))
    (Filter.Eventually.of_forall fun u => loss_bound hk P _)

theorem delta_bound (hk : 2 ≤ k) (P Q : Law) (j : ℕ) (t : UnitInterval) :
    ‖delta hk P Q t j‖ ≤ ((j:ℝ)+1) * (2 * -log (1-1/(k:ℝ))) := by
  unfold delta
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ : Fin (j+1), (2 * -log (1-1/(k:ℝ))) := by
      apply sum_le_sum
      intro i _
      refine (norm_sub_le _ _).trans ?_
      rw [two_mul]
      exact add_le_add (impact_bound hk _ _) (impact_bound hk _ _)
    _ = _ := by simp

theorem delta_zero (hk : 2 ≤ k) (P Q : Law) (j : ℕ) :
    delta hk P Q origin j = ((j:ℝ)+1) *
      (impact hk (fun _ : Fin j => P) P - impact hk (fun _ : Fin j => P) Q) := by
  have he (i : Fin (j+1)) : background P Q origin i = fun _ => P := by
    funext l
    simp [background,patchLaw,dropInput]
  simp [delta,he,mul_sub]

end Response.ER
