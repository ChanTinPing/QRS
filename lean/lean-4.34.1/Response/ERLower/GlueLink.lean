module

public import Response.ERLower.PoissonMissing
public import Response.ERLower.IsolatedSoft
@[expose] public section

open Real Response.ER Response.ER.Probe
open scoped Classical BigOperators
noncomputable section
namespace Response.ERLower

/-- On the linked event both oriented letters are wildcards. The true
compatibility multiplier is then bounded by k/(k-1); conditioning it
on the finite exterior missing sets preserves this cap. -/
def supportedLink {k : ℕ} (μ : Probe.Law (State k)) (g : State k → State k → ℝ) :=
  avg μ (fun s => avg μ (fun t => if linked s t then g s t else 0))

theorem linked_tilt_le {k : ℕ} (μ : Probe.Law (State k)) (g : State k → State k → ℝ)
    {c A : ℝ} (hc : 0 ≤ c) (hA : 0 ≤ A) (hg : ∀ s t, linked s t → g s t ≤ c)
    (hm : ∀ a b, a≠b → avg μ (presentPair a b) ≤ A) :
    supportedLink μ g ≤ c*(k:ℝ)^3*A^2 := by
  have he (s t : State k) : (if linked s t then g s t else 0) ≤
      c*(if linked s t then (1:ℝ) else 0) := by
    split
    · rename_i h
      simpa [h] using hg s t h
    · simp_all
  calc
    _ ≤ avg μ (fun s => avg μ (fun t => c*(if linked s t then (1:ℝ) else 0))) :=
      Probe.mono _ (fun s => Probe.mono _ (he s))
    _ ≤ _ := by
      simp_rw [Probe.scale]
      have h := mul_le_mul_of_nonneg_left (linked_pair_bound μ μ hA hA hm hm) hc
      convert h using 1; ring

theorem poisson_isolated_link {k : ℕ} {d : ℝ} {P : Law}
    (h : SoftWindow ((k:ℝ)-1) d) (hs : wild P ≤ 1/((k:ℝ)-1))
    (g : State k → State k → ℝ)
    (hg : ∀ s t, linked s t → g s t ≤ (k:ℝ)/((k:ℝ)-1))
    {b : ℝ}
    (hb : b ≤ d*supportedLink (poissonMissing (show 2 ≤ k by
        have h' := h.size
        have h'' : (2:ℝ) ≤ k := by linarith
        exact_mod_cast h'') (window_small_d h).1 P) g) :
    0.49/(k:ℝ) ≤ wild (transform (show 2 ≤ k by
        have h' := h.size
        have h'' : (2:ℝ) ≤ k := by linarith
        exact_mod_cast h'') (window_small_d h).1 P) - b := by
  have hk : 2 ≤ k := by
    have h' := h.size
    have h'' : (2:ℝ) ≤ k := by linarith
    exact_mod_cast h''
  have hd := (window_small_d h).1
  have hc : 0 ≤ (k:ℝ)/((k:ℝ)-1) := by
    have hh : (2:ℝ) ≤ k := by exact_mod_cast hk
    exact div_nonneg (by positivity) (by linarith)
  have he := linked_tilt_le (poissonMissing hk hd P) g hc
    (pairAbsence_nonneg (P:=P) hd hk) hg
    (fun a b hab => (poissonMissing_pair hk hd P hab).le)
  exact isolated_soft_of_edge_budget h hs he hb

end Response.ERLower

#print axioms Response.ERLower.poisson_isolated_link
