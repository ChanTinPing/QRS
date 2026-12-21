module

public import Response.SATGraph.PosteriorBill
@[expose] public section

/-!
# A deterministic tariff for both global-pinning charges

Distinguish the clipping constant K (which can grow polynomially)
from C, the *fixed* word normalizer. Multiplying the shortfall by K
would lose the perturbative estimate.
-/

open scoped Classical
open Real Finset Response.ER Response.ER.Probe Response.ER.Pins
noncomputable section
namespace Response.SATGraph

variable {A I W J U S : Type} {k : ℕ}

def tariff (H k T : ℕ) (ε D K r C ρ : ℝ) :=
  price K r * (C * (4*ε^3*T * (k*ρ + 2*((k:ℝ)^2/H)) + k*(D+3*T*ε^4))) + 4*ε^3*T*r

def recost (k : ℕ) (r C θ : ℝ) := price C r * (C*(k*θ)) + r

variable [Fintype W] [Fintype U] [Fintype I] [Nonempty I]
    (L : Tables A I S) (f : W → S → A) (B : Packet A U k)
    (q : Probe.Law W) (p : A → ℝ) {T : ℕ} {ρ ε D K r C : ℝ}

theorem Tables.packet_tariff
    (near : ∀ w a, |available (L.tests f) a w - p a| ≤ ρ)
    (hC : 0 ≤ C)
    (norm : ∀ a : Fin k → A, normalizer p a ≤ C)
    (he : 0 ≤ ε) (hd : 0 ≤ D) :
    L.charge f B q p T ε D K r ≤ tariff (Fintype.card I) k T ε D K r C ρ := by
  unfold charge tariff
  apply add_le_add _ le_rfl
  apply mul_le_mul_of_nonneg_left _ (price_nonneg _ _)
  rw [← avg_const B.law (C*_)]
  apply Probe.mono
  intro u
  have hv : avg q (shortfall (L.tests f) p (B.request u)) ≤ k * ρ := by
    refine (Probe.mono q (g:=fun _ => k*ρ) ?_).trans_eq (avg_const q _)
    intro w
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,shortfall] using
      sum_le_sum (s:=univ) (fun j _ => near w (B.request u j))
  have hv' : 0 ≤ avg q (shortfall (L.tests f) p (B.request u)) :=
    Probe.nonneg _ (fun _ => sum_nonneg (fun _ _ => abs_nonneg _))
  unfold offerBill
  apply mul_le_mul (norm _) _ (by positivity) _
  · apply add_le_add _ le_rfl
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact add_le_add hv le_rfl
  exact hC

variable [Fintype J]

theorem scan_sub (μ : Probe.Law J) (x : J → Query W)
    (F G : Probe.Law W → ℝ) (T : ℕ) (q : Probe.Law W) :
    scan μ x (fun t => F t - G t) T q = scan μ x F T q - scan μ x G T q := by
  rw [eq_sub_iff_add_eq,← scan_add]
  simp only [sub_add_cancel]


end Response.SATGraph
