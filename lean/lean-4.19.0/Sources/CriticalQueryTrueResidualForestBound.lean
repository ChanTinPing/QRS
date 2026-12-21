module

public import CriticalQueryTrueResidualForestLatent
public import CriticalQueryTrueResidualForestClip
@[expose] public section

namespace JSP960.CriticalQuery.Predictable
open Finset
noncomputable section
variable {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

def forestExteriorClippedLog (P : FiniteLaw Ω) (F : Ω→α) (X : α→α→Ω→β)
    (q : FiniteLaw α) (x y : α) (z : β) : ℝ :=
  forestClippedLogError (exteriorRootMass P F X q x y z) (exteriorRootMass P F X q y x z)

/-- Plug the true common exterior likelihoods directly into the forest
Dirichlet comparison; the finite TV right side is on the single true
sample law. Radius/variance and local embedding estimation are outside
this generic wrapper, as is the chosen chain's Poincaré theorem. -/
theorem forest_latent_clipped_eventTV
    (P : FiniteLaw Ω) (F : Ω→α) (X : α→α→Ω→β) (q : FiniteLaw α)
    (hq : ∀ x,0<q.mass x) (K : α→α→ℝ) (M : ℝ)
    (hK : ∀ x y,0≤K x y) (hM : 0≤M)
    (hRev : ∀ x y,q.mass x*K x y=q.mass y*K y x)
    (hPoincare : ∀ f : α→ℝ, finiteVariance q f≤(M/2)*∑ x,∑ y,q.mass x*K x y*(f x-f y)^2) :
    EventTVBound (mapLaw P F).mass q.mass
      (√(2*M*(mean P (fun ω => ∑ y,K (F ω) y*
          forestExteriorClippedLog P F X q (F ω) y (X (F ω) y ω))))) := by
  apply forest_latent_exterior_eventTV P F X q hq K M hK hM hRev hPoincare
  · intro x y z
    exact forestClippedLogError_symm _ _
  · intro x y z
    exact forest_sqrt_difference_clip _ _ (exteriorRootMass_nonneg P F X q x y z)
      (exteriorRootMass_nonneg P F X q y x z)

end
end JSP960.CriticalQuery.Predictable
