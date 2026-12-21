module

public import CriticalQueryTrueResidualForestHostSigned
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X : Type*}

def forestNormFactors (H : Finset X) (w : X → ℝ) (P : X→X→ℝ) (phi : ForestShape→X→ℝ) :
    ForestShape → List ℝ
  | .nil => []
  | .cons c s =>
    let z := forestExpect H w (fun x=>phi c x*(forestScaled H w P phi c).2 x)
    z :: (forestNormFactors H w P phi c ++ forestNormFactors H w P phi s)

theorem forest_normalizer_factor_list (H : Finset X) (w : X → ℝ) (P : X→X→ℝ)
    (phi : ForestShape→X→ℝ) (t : ForestShape) :
    (forestScaled H w P phi t).1 = (forestNormFactors H w P phi t).prod := by
  induction t with
  | nil => rfl
  | cons c s hc hs =>
    simp only [forestScaled,forestNormFactors,List.prod_cons,List.prod_append]
    rw [←hc,←hs]
    ring

theorem forest_normalizer_factor_count (H : Finset X) (w : X → ℝ) (P : X→X→ℝ)
    (phi : ForestShape→X→ℝ) (t : ForestShape) :
    (forestNormFactors H w P phi t).length = t.mass := by
  induction t with
  | nil => rfl
  | cons c s hc hs => simp [forestNormFactors,ForestShape.mass,hc,hs,Nat.add_comm,Nat.add_assoc]

/-- Averaging a root over all positions can use the stationary weighting but
must compensate one power of its degree. This factor is root-only. -/
theorem forest_stationary_root_compensation (H : Finset X) (A : X→X→ℝ)
    (D : ℝ) (f : X → ℝ) (hD : D ≠ 0) (hN : (H.card : ℝ) ≠ 0)
    (hav : ∑ y ∈ H,forestHostDegree H A y = (H.card:ℝ)*D)
    (hd : ∀ x ∈ H, forestHostDegree H A x ≠ 0) :
    (∑ x ∈ H, f x)/(H.card:ℝ) =
      forestExpect H (forestHostStationary H A) (fun x=>D/forestHostDegree H A x*f x) := by
  unfold forestExpect forestHostStationary
  rw [hav,sum_div]
  apply sum_congr rfl
  intro x hx
  field_simp [hD,hN,hd x hx]
  ring

end
end JSP960.CriticalQuery.FixedSample
