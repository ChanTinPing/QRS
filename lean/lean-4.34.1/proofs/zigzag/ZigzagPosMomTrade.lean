module

public import ZigzagPosMomTransfer
public import ZigzagPosMomPairScreen
@[expose] public section

/-! A single error tolerance for the relative second moment and
the two losses in the first moment. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue

namespace CountGate

def over (d : ℝ) := (1+2*d)*(exp d*(1+d))-1+d

theorem choose_error {ε : ℝ} (ep : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ d < log 2 ∧ over d + 2*(5*d) ≤ ε^2 := by
  have y : ContinuousAt (fun d => over d + 2*(5*d)) 0 := by unfold over;fun_prop
  have a := y.eventually (gt_mem_nhds (show over 0+2*(5*0) < ε^2 by
    simp [over,sq_pos_of_pos ep]))
  have l : ∀ᶠ d : ℝ in 𝓝 0, d < log 2 := gt_mem_nhds base_pos
  have t := (a.and l).filter_mono (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
  obtain ⟨d,⟨p,q⟩,u⟩ := (t.and self_mem_nhdsWithin).exists
  exact ⟨d,u,q,p.le⟩

theorem projected_error {τ d : ℝ} (top : τ ≤ 1) (dp : 0 < d) :
    (τ+2*d)*(exp d*(1+d))+d ≤ τ+over d := by
  have y : 1 ≤ exp d*(1+d) := one_le_mul_of_one_le_of_one_le
    (Real.one_le_exp_iff.mpr dp.le) (by linarith)
  unfold over
  linarith only [mul_nonneg (sub_nonneg.mpr top) (sub_nonneg.mpr y)]

theorem trade {x b k f g m : ℕ} {D z κ r ε d : ℝ} {I : Type} [Fintype I] [Nonempty I]
    (P : I → Finset (Block x)) (hb : 3 ≤ b)
    (bp : 0 < highGraphSingleBenchmark x k b f) (dp : 0 < d) (ep : 0 < ε)
    (budget : over d + 2*(5*d) ≤ ε^2)
    (first : ∀ i, tail x b r-5*d ≤ finiteMean (screened b k f g m D z κ r (P i)))
    (second : ∀ i, finiteMean (fun j => innerCost b k f g m D z κ r (P i) (P j)) ≤
      (tail x b r+2*d)*(exp d*(1+d))+d)
    {z' : ℝ} (hr : r ≤ z') (test : Graph x → ℝ) (unit : ∀ G, 0 ≤ test G ∧ test G ≤ 1) :
    finiteMean (fun G => step z' (Y b G)*test G) ≤
      ε+finiteMean (fun i => finiteMean (fun G => uncut b k f (P i) G*test G)) := by
  have tp : tail x b r ≤ 1 := by
    rw [← plain_ev _ hb]
    exact (law_tail_bounds ..).2
  let w (i : I) := screened b k f g m D z κ r (P i)
  let evt (G : Graph x) := step r (Y b G)
  have h (G : Graph x) : evt G^2 = evt G := by unfold evt step;split <;>norm_num
  have a (i : I) (G : Graph x) : evt G*w i G = w i G := by
    by_cases l : w i G = 0
    · rw [l,mul_zero]
    have t := (screened_support (by omega) bp l).2.2
    rw [show evt G = 1 by unfold evt step;rw [ite_eq_left t],one_mul]
  have q := transfer evt w (fun i => uncut b k f (P i)) ep budget h a
    (fun i G => (screened_bounds (by omega) bp g m D z κ r (P i) G).2.1) first
    (fun i => (second i).trans (projected_error tp dp)) test unit
  refine le_trans (avg_mono ?_) q
  intro G
  refine mul_le_mul_of_nonneg_right ?_ (unit G).1
  unfold evt step
  split_ifs <;> linarith

#print axioms trade
end CountGate

end Response.Zigzag.Replica.FibreRepair
