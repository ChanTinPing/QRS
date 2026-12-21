module

public import RegularMarkedLocal
@[expose] public section

/-! Marginalization along a vertex embedding under the product law. -/
open Finset
open scoped Classical Topology
noncomputable section
namespace Response.Regular.PairingLimit

namespace Marked

theorem mean_embedding {V J W : Type} [Fintype W] [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V]
    (π : W → ℝ) (hπ : ∑ w, π w = 1) (g : J ↪ V) (f : (J → W) → ℝ) :
    mean π (fun y : V → W => f (y ∘ g)) = mean π f := by
  let s := univ.image g
  let e : J ≃ ↥s := Equiv.ofBijective
    (fun j => ⟨g j,mem_image_of_mem _ (mem_univ _)⟩) (by
      constructor
      · intro i j h
        exact g.injective (congrArg Subtype.val h)
      · intro v
        obtain ⟨j,_,hj⟩ := mem_image.mp v.property
        exact ⟨j,Subtype.ext hj⟩)
  have h := mean_restrict π hπ s (fun y => f (y ∘ e))
  refine h.trans ?_
  unfold mean
  refine Fintype.sum_equiv (e.symm.arrowCongr (Equiv.refl W)) _ _ fun y => ?_
  exact congrArg (· * f (y ∘ e)) (Fintype.prod_equiv e.symm _ _ fun i => by simp)

#print axioms mean_embedding
end Marked
end Response.Regular.PairingLimit
