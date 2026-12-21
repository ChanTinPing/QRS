module

public import Response.ER.Classify
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.ER

def blank : UnitInterval := ⟨1,zero_le_one,le_rfl⟩
def allBlank : Law := ⟨Measure.dirac blank, by infer_instance⟩

theorem all_blank_rate {k : ℕ} {d : ℝ} (hk : 2 ≤ k) (hd : 0 ≤ d) :
    phi k d allBlank = 0 := by
  have hi (j : ℕ) : (∫ u, log (Z k (inputs u)) ∂listLaw allBlank j) ≤ 0 := by
    exact integral_nonpos fun u => log_nonpos (z_pos hk u).le (bounds hk _ (inputs_mem u)).2.2
  have h1 : vertex k d allBlank ≤ 0 :=
    tsum_nonpos (fun j => mul_nonpos_of_nonneg_of_nonpos (mass_nonneg hd j) (hi j))
  have h2 := vertex_low hk hd allBlank
  have hw : wild allBlank = 1 := by simp [wild,allBlank,blank]
  simp [hw,show k ≠ 0 by omega] at h2
  have he : energy k allBlank allBlank = 0 := by
    rw [energy_loss hk]
    simp [loss,allBlank,blank,q]
  have h : phi k d allBlank = vertex k d allBlank + d / 2 * energy k allBlank allBlank := by
    unfold phi energy
    rw [integral_neg,mul_neg,← sub_eq_add_neg]
    rfl
  rw [h,he,mul_zero,add_zero]
  exact le_antisymm h1 h2

/-- The global value, including the possibility of the all-wildcard law. -/
theorem global_minimum {k : ℕ} {d : ℝ} (hk : 10000 ≤ k) (hl : 128 ≤ log k)
    (lo : (2*(k:ℝ)-1)*log k-2 ≤ d) (hi : d ≤ (2*(k:ℝ)-1)*log k) :
    ∃ hd : 0 < d, ∃ P : Law,
      (∀ Q : Law, (wild Q ≤ 2/((k:ℝ)-1) ∧ Q = transform (by omega : 2 ≤ k) hd.le Q) ↔ Q = P) ∧
      IsLeast (Set.range (phi k d)) (min 0 (phi k d P)) := by
  obtain ⟨hd,P,hp,_⟩ := reduce_all_laws hk hl lo hi
  have hk' : 2 ≤ k := by omega
  refine ⟨hd,P,hp,?_,?_⟩
  · rcases le_total 0 (phi k d P) with h|h
    · exact ⟨allBlank,(all_blank_rate hk' hd.le).trans (min_eq_left h).symm⟩
    · exact ⟨P,(min_eq_right h).symm⟩
  · rintro y ⟨Q,rfl⟩
    obtain ⟨R,hR,hm⟩ := optimal_fixed_point_exists hk' hd
    apply le_trans _ (hm Q)
    by_cases hn : phi k d R < 0
    · have hs := negative_fixed_small (by omega : 4 ≤ k) hl lo hi hd.le R hR hn
      rw [(hp R).mp ⟨hs,hR⟩]
      exact min_le_right _ _
    · exact (min_le_left _ _).trans (le_of_not_gt hn)
end Response.ER
