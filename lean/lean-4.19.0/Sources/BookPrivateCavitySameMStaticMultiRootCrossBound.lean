module

public import BookPrivateCavitySameMStaticMultiRootSupportPayoff
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Reservoir
open scoped BigOperators
variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]

theorem actual_multiRoot_cross_mean_variance
    {J : I→Type*} [∀ i,Fintype (J i)] [∀ i,DecidableEq (J i)]
    (A : V→V→Bool) (r₀ : I→Bool→V→Bool) (p : ℕ)
    (hA : triangleFreeBool A) (h₀ : ∀ i,colourPairAllowed A (r₀ i) (r₀ i) p)
    (comp : ∀ i,V→J i) (rep : ∀ i,J i→V)
    (hrep : ∀ i j,comp i (rep i j)=j ∧ r₀ i false (rep i j)≠r₀ i true (rep i j))
    (hpath : ∀ i x,r₀ i false x≠r₀ i true x → Relation.ReflTransGen
      (exclusiveEdge A (r₀ i false) (r₀ i true)) x (rep i (comp i x)))
    (hcomp : ∀ i x y,A x y=true → r₀ i false x≠r₀ i true x → r₀ i false y≠r₀ i true y → comp i x=comp i y)
    (W : I→V×V→ℝ)
    (hO : ∀ i,5≤(oddComponents (exclusiveRootCount (comp i) (r₀ i false) (r₀ i true))
      (exclusiveRootCount (comp i) (r₀ i true) (r₀ i false))).card)
    (B χ : ℝ) (hB : 0≤B)
    (hW : ∀ i xy,xy.1∈xorRowsSupport (r₀ i) → xy.2∈xorRowsSupport (r₀ i) → |W i xy|≤B)
    (hC : ∀ i,restrictedComponentSquareMass (xorRowsSupport (r₀ i)) (comp i)≤χ)
    (hN : 0<(Fintype.card I:ℝ)) :
    jointColourE A r₀ p
       (fun r=>((∑ i,rowCrossPayoff (comp i) (W i) (r i))/(Fintype.card I:ℝ))^2) ≤
      (4*B^2*χ^2)/(Fintype.card I:ℝ) := by
  have h (i : I) := actual_rowCross_support_bound A (r₀ i) p (h₀ i) (comp i) (rep i)
    (hrep i) (hpath i) (hcomp i) (W i) (hO i) B hB (hW i)
  apply jointColour_variance_mean_le A r₀ p hA h₀ _ (fun i=>(h i).1) _ hN
  intro i
  refine (h i).2.trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact pow_le_pow_left₀ (by unfold restrictedComponentSquareMass; positivity) (hC i) _

end JSP960.BookPrivateCavity.SameM
