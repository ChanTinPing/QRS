module

public import CriticalQueryTrueResidualForestPhysicalCount
public import CriticalQueryTrueResidualForestActualDegreePowerBudget
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset FixedSample
open scoped Classical
noncomputable section
variable {X : Type*}

/-- The mean log homomorphism error is quadratic in the L² field
and branch scales. Uniform errors only guarantee admissible
tilts and never get inserted into its leading rate. -/
theorem forest_physical_count_log_of_degree_rms
    (H : Finset X) (A : X→X→ℝ) (D σ v U M T : ℝ) (b : ℕ)
    (hD : 0<D) (hN : 0<(H.card:ℝ)) (hσ : 0≤σ) (hv : 0≤v)
    (hU : 0≤U) (hM : 0≤M)
    (hav : ∑ x∈H,forestHostDegree H A x=(H.card:ℝ)*D)
    (hA0 : ∀ x∈H,∀ y∈H,0≤A x y) (hSym : ∀ x∈H,∀ y∈H,A x y=A y x)
    (hMin : ∀ x∈H,0<forestHostDegree H A x)
    (hCap : ∀ x∈H,forestHostDegree H A x≤2*D)
    (hSup : ∀ x∈H,|forestHostDegree H A x/D-1|≤σ)
    (hRMS : (∑ x∈H,(forestHostDegree H A x/D-1)^2)/(H.card:ℝ)≤v) :
    let P := forestHostTransition H A
    let π := forestHostStationary H A
    let φ := forestHostField H A D
    let Z := (b:ℝ)*σ
    let η := Z+Real.exp Z*Z^2
    let B := (1+Real.exp Z*Z)*(b:ℝ)*√(2*v)
    let W := (b:ℝ)*v+2*Real.exp Z*(b:ℝ)^2*v
    (∀ t,t.maxWidth≤b →
      (∀ x∈H,|forestBranchMessage H π P φ t x|≤U) ∧
      forestL2 H π (forestBranchMessage H π P φ t)≤M) →
    η+(b:ℝ)*U≤T → T+Real.exp T*T^2≤1/2 →
    ∀ t,t.maxWidth≤b →
      |Real.log ((∑ x∈H,forestHostHom H A t x)/((H.card:ℝ)*D^t.mass))|≤
      (1+(t.mass:ℝ))*(2*(W+Real.exp T*(B+(b:ℝ)*M)^2)) := by
  dsimp only
  intro hMsg hT hSmall t ht
  have hb := forest_physical_degree_power_budgets H A D σ v b hD hN hσ hv hav
    (fun x hx=>(hMin x hx).le) hCap hSup hRMS
  have h := forest_physical_count_log_of_messages H A D t b _ U T _ M _
    hD hN hU hM hA0 hSym hav hMin ht
      (fun k hk=>(hb k hk).1) (fun k hk=>(hb k hk).2.1)
      (fun k hk=>(hb k hk).2.2) hMsg hT hSmall
  exact h.trans_eq (by ring)

end
end JSP960.CriticalQuery.Predictable

