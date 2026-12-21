module

public import ERReportJointTransfer
@[expose] public section

/-! Pay a single true joint-L1 approximation before passing an entire
empirical-channel multiplier through the corrected rooted law. -/
open scoped Classical BigOperators Topology
open Finset Real Filter MeasureTheory Response.ER Response.ER.Probe Response.SATGraph
noncomputable section
namespace Response.ERLower.ReportFixed

private theorem marginal_price {O : Type} [Fintype O] (m n : Probe.Law O)
    (f : O → ℝ) {R : ℝ} (hR : ∀ o, |f o| ≤ R) :
    |avg m f - avg n f| ≤ R * ∑ o, |m.w o - n.w o| := by
  unfold avg
  rw [← sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro o _
  rw [← sub_mul,abs_mul,mul_comm R]
  exact mul_le_mul_of_nonneg_left (hR o) (abs_nonneg _)

variable {A : Type} [Fintype A]
local instance : MeasurableSpace (Channel A) := borel _
local instance : BorelSpace (Channel A) := ⟨rfl⟩

/-- The two observations and all nominated addresses are common. Hiding,
cutting or restoring a field must therefore be incorporated in each
experiment's genuine joint law, not in a separate unconditional prior. -/
theorem continuous_under_jointL1
    {O W I : ℕ → Type} [∀ t, Fintype (O t)] [∀ t, Fintype (W t)] [∀ t, Fintype (I t)]
    (m n : ∀ t, Probe.Law (O t)) (p q : ∀ t, O t → Probe.Law (W t))
    (u : ∀ t, O t → Probe.Law (I t)) (word : ∀ t, O t → I t → W t → A)
    (h : Tendsto (fun t => jointL1 (m t) (n t) (p t) (q t)) atTop (𝓝 0))
    (g : C(Channel A, ℝ)) {R : ℝ} (hR : 0 ≤ R) (hg : ∀ Γ, |g Γ| ≤ R) :
    Tendsto (fun t => |avg (m t) (fun o => g (jointChannel (u t) (p t) (word t) o)) -
      avg (n t) (fun o => g (jointChannel (u t) (q t) (word t) o))|) atTop (𝓝 0) := by
  let P (t : ℕ) (o : O t) := jointChannel (u t) (p t) (word t) o
  let Q (t : ℕ) (o : O t) := jointChannel (u t) (q t) (word t) o
  let U (t : ℕ) : ProbabilityMeasure (Channel A × Channel A) :=
    ⟨atoms (m t) (fun o => (P t o,Q t o)), atoms_probability _ _⟩
  have moments (j : A →₀ ℕ) :
      Tendsto (fun t => ∫ x, |momentRead j x.1 - momentRead j x.2| ∂(U t).val) atTop (𝓝 0) := by
    simp only [U,atoms_read]
    have hb (t : ℕ) := moment_under_jointL1 (m t) (n t) (p t) (q t) (u t) (word t) j
    have hh := h.const_mul (2 * testSize j)
    rw [mul_zero] at hh
    exact squeeze_zero (fun _ => Probe.nonneg _ fun _ => abs_nonneg _) hb hh
  have gc := continuous_multiplier_drift U moments g
  simp only [U,atoms_read] at gc
  have upper (t : ℕ) :
      |avg (m t) (fun o => g (P t o)) - avg (n t) (fun o => g (Q t o))| ≤
        avg (m t) (fun o => |g (P t o) - g (Q t o)|) + R * jointL1 (m t) (n t) (p t) (q t) := by
    refine (abs_sub_le _ (avg (m t) (fun o => g (Q t o))) _).trans ?_
    refine add_le_add (abs_avg_sub _ _ _) ((marginal_price _ _ _ (fun o => hg (Q t o))).trans ?_)
    exact mul_le_mul_of_nonneg_left (marginal_under_jointL1 (m t) (n t) (p t) (q t)) hR
  have E := gc.add (h.const_mul R)
  rw [mul_zero,add_zero] at E
  exact squeeze_zero (fun _ => abs_nonneg _) upper E

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.continuous_under_jointL1
