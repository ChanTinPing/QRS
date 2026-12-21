module

public import CriticalQueryTrueResidualForestExactSliceCoreAbsence
public import CriticalQueryTrueResidualForestNativeCoreCatalogLengths
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Reference Predictable
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem forest_exact_core_absence_normalized (G : SimpleGraph V) (K : Finset ℕ)
    (k : ℕ) (hk : k≤Fintype.card V) (qLo qHi tLo tHi μ a b : ℝ)
    (hLo : 0≤qLo) (hLo₁ : qLo≤1) (hHi : 0≤qHi) (hHi₁ : qHi≤1)
    (htLo : 0≤tLo) (htLo₁ : tLo≤1) (htHi : 0≤tHi) (htHi₁ : tHi≤1)
    (hlo : Real.exp (-μ-a)≤eventProb (bitField qHi hHi hHi₁)
      (avoids (fun F=>allPresent F) (forestCoreCatalogLengths G K)))
    (hhi : eventProb (bitField qLo hLo hLo₁)
      (avoids (fun F=>allPresent F) (forestCoreCatalogLengths G K))≤Real.exp (-μ+b)) :
    let N := Fintype.card V
    let P := sliceMean (univ:Finset V) k (forestSliceNoCore (forestCoreCatalogLengths G K))
    let eLo := Real.exp (μ+(N:ℝ)*qLo*tLo^2-tLo*((k:ℝ)-(N:ℝ)*qLo))
    let eHi := Real.exp (μ+(N:ℝ)*qHi*tHi^2-tHi*((N:ℝ)*qHi-(k:ℝ)))
    Real.exp (-a)-eHi ≤ Real.exp μ*P ∧ Real.exp μ*P ≤ Real.exp b+eLo := by
  have H := forest_slice_core_absence_from_iid_bounds (forestCoreCatalogLengths G K)
    k hk qLo qHi tLo tHi _ _ hLo hLo₁ hHi hHi₁ htLo htLo₁ htHi htHi₁ hlo hhi
  dsimp only at H ⊢
  have h₁ := mul_le_mul_of_nonneg_left H.1 (Real.exp_nonneg μ)
  have h₂ := mul_le_mul_of_nonneg_left H.2 (Real.exp_nonneg μ)
  rw [mul_sub,←Real.exp_add,←Real.exp_add] at h₁
  rw [mul_add,←Real.exp_add,←Real.exp_add] at h₂
  rw [show μ+(-μ-a) = -a by ring] at h₁
  rw [show μ+(-μ+b) = b by ring] at h₂
  constructor
  · convert h₁ using 3; ring
  · convert h₂ using 3; ring

#print axioms forest_exact_core_absence_normalized
end
end JSP960.CriticalQuery.FixedSample
