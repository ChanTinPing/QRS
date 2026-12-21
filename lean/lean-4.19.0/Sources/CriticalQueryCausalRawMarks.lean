module

public import CriticalQueryDelayedEndpointTV
@[expose] public section

/-! A randomized mark can be installed after the actual new host labels
have been drawn, without perturbing any future label kernel. -/
namespace JSP960.CriticalQuery.Predictable
open Finset
noncomputable section
variable {Z A : Type*} [Fintype Z] [Fintype A] [DecidableEq Z]

def causalMarkedKernel (K : List Z→FiniteLaw Z) (Add : List (Z×A)→Z→FiniteLaw A)
    (h : List (Z×A)) : FiniteLaw (Z×A) :=
  join (K (h.map Prod.fst)) (Add h)

theorem causal_marked_first_marginal (K : List Z→FiniteLaw Z) (Add : List (Z×A)→Z→FiniteLaw A)
    (h : List (Z×A)) :
    (mapLaw (causalMarkedKernel K Add h) Prod.fst).mass=(K (h.map Prod.fst)).mass := by
  funext z
  rw [fst_map_mass]
  change (∑ a,(K (h.map Prod.fst)).mass z*(Add h z).mass a)=(K (h.map Prod.fst)).mass z
  rw [←mul_sum,(Add h z).total,mul_one]

theorem causal_mark_does_not_change_future_labels
    (K : List Z→FiniteLaw Z) (Add : List (Z×A)→Z→FiniteLaw A)
    (h : List (Z×A)) (n : ℕ) :
    pushMass (mapPath Prod.fst n) (pathLaw (causalMarkedKernel K Add) h n).mass =
      (pathLaw K (h.map Prod.fst) n).mass :=
  projected_adaptive_path _ _ Prod.fst (causal_marked_first_marginal K Add) h n

#print axioms causal_mark_does_not_change_future_labels
end
end JSP960.CriticalQuery.Predictable
