module

public import Response.Regular.LowIsolation
public import Response.Regular.LowAverage
public import Response.Regular.MeshModel
public import Response.Regular.PivotTypes
@[expose] public section

open Real Finset Filter Topology Equiv Response.ER Response.ER.Profile
open Response.Regular.Pivot Response.Regular.Mesh
open scoped Classical
noncomputable section
namespace Response.Regular.Low
variable {V E C : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype C] [DecidableEq C] {n : ℕ} {p ε : ℝ}

def central (C : Type) [Fintype C] [DecidableEq C] (n m N : ℕ) (p ε : ℝ) :=
  ∑ t ∈ Chart.window (wordPorts (C:=C) (d:=n)) (pairedLaw p) N ε,
    coefficient m N Prod.swap wordPorts t

theorem central_bound (φ : E × Bool ≃ V × Fin (n+1)) (h : 0 < Fintype.card V)
    (s : Finset (V → TwoWords C n))
    (ok : ∀ x ∈ s, (∀ a, (inducedLaw wordPorts (sample x h)).w a.swap =
      (inducedLaw wordPorts (sample x h)).w a) ∧
      (∀ a, |(sample x h).w a - pairedLaw p a| ≤ ε)) :
    (∑ x ∈ s, matching Prod.swap (labels φ wordPorts x)) ≤
      central C n (Fintype.card E) (Fintype.card V) p ε := by
  unfold central
  rw [← double_types φ _ (fun t ht => (Chart.mem.mp ht).1.1),← sum_filter]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => matching_nonneg _ _)
  intro x hx
  obtain ⟨sym,close⟩ := ok x hx
  refine mem_filter.mpr ⟨mem_univ _,Chart.mem.mpr ⟨⟨Profile.total x,?_⟩,close⟩⟩
  intro a
  have typ := joined_type wordPorts (sample_type x h) φ
  rw [← Nat.cast_inj (R:=ℝ),typ,typ,sym]

end Response.Regular.Low
