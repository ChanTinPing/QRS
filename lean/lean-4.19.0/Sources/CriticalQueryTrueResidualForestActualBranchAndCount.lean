module

public import CriticalQueryTrueResidualForestActualCountRMS
public import CriticalQueryTrueResidualForestPhysicalMessages
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset FixedSample
noncomputable section

/-- A branch L² budget of order ω times the field L² suffices
independently of the sup budget, provided the local width is low
enough relative to the signed spectral contraction. -/
theorem forest_branch_l2_pick_budget (ω B T : ℝ) (b : ℕ)
    (hω : 0≤ω) (hB : 0≤B)
    (hExp : Real.exp T*T≤1/2) (hωb : (b:ℝ)*ω≤1/16) :
    2*Real.sqrt (ω^2)*((1+Real.exp T*T)*(B+(b:ℝ)*(4*ω*B)))≤4*ω*B := by
  rw [Real.sqrt_sq hω]
  have h1 : (b:ℝ)*(4*ω*B)≤B/4 := by
    have h := mul_le_mul_of_nonneg_right hωb (show 0≤4*B by positivity)
    nlinarith only [h]
  have h2 : (1+Real.exp T*T)*(B+(b:ℝ)*(4*ω*B))≤2*B := by
    have hu : 1+Real.exp T*T≤3/2 := by linarith
    have hv : B+(b:ℝ)*(4*ω*B)≤5*B/4 := by linarith
    have hn : 0≤B+(b:ℝ)*(4*ω*B) := by positivity
    have h := mul_le_mul hu hv hn (by norm_num : (0:ℝ)≤3/2)
    linarith only [h,hB]
  nlinarith only [mul_le_mul_of_nonneg_left h2 (show 0≤2*ω by positivity)]

variable {X : Type*}

/-- The same branch witnesses used for conditional kernels produce
a mean-count bound; the L² budget itself is not a separate premise. -/
theorem forest_physical_branch_and_count
    (H : Finset X) (A : X→X→ℝ) (D σ v U T ω : ℝ) (b k : ℕ)
    (hD : 0<D) (hN : 0<(H.card:ℝ)) (hσ : 0≤σ) (hv : 0≤v)
    (hU : 0≤U) (hω : 0≤ω)
    (hA0 : ∀ x∈H,∀ y∈H,0≤A x y) (hA1 : ∀ x∈H,∀ y∈H,A x y≤1)
    (hSym : ∀ x∈H,∀ y∈H,A x y=A y x)
    (hav : ∑ x∈H,forestHostDegree H A x=(H.card:ℝ)*D)
    (hMin : ∀ x∈H,D/2≤forestHostDegree H A x)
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
    let E := 2*η+2*(Real.exp T*T^2)+4*(T+Real.exp T*T^2)^2
    let M := 4*ω*B
    (∀ f : X→ℝ, (∑ x∈H,π x*(forestKernelApply H (fun x y=>P x y-π y) f x)^2)≤
        ω^2*(∑ x∈H,π x*(f x)^2)) →
    η+(b:ℝ)*U≤T → T+Real.exp T*T^2≤1/2 →
    Real.exp T*T≤1/2 → (b:ℝ)*ω≤1/16 →
    ((∑ j∈Finset.range (k+1),(2:ℝ)^j*((b:ℝ)^j*E))+
      Real.sqrt (4*(H.card:ℝ)/D-1)*Real.sqrt ((ω^2)^k*((b:ℝ)^(k+1)*U)^2)≤U) →
    ∀ t,t.maxWidth≤b →
      ((∀ x∈H,|forestBranchMessage H π P φ t x|≤U) ∧
        forestL2 H π (forestBranchMessage H π P φ t)≤M) ∧
      |Real.log ((∑ x∈H,forestHostHom H A t x)/((H.card:ℝ)*D^t.mass))|≤
        (1+(t.mass:ℝ))*(2*(W+Real.exp T*(B+(b:ℝ)*M)^2)) := by
  dsimp only
  intro hOp hT hSmall hExp hωb hUS t ht
  let Z := (b:ℝ)*σ
  let B := (1+Real.exp Z*Z)*(b:ℝ)*√(2*v)
  let η := Z+Real.exp Z*Z^2
  have hZ : 0≤Z := by unfold Z; positivity
  have hB : 0≤B := by unfold B; positivity
  have hη : 0≤η := by unfold η; positivity
  have hMin' (x : X) (hx : x∈H) : 0<forestHostDegree H A x :=
    (half_pos hD).trans_le (hMin x hx)
  have hPow := forest_physical_degree_power_budgets H A D σ v b hD hN hσ hv hav
    (fun x hx=>(hMin' x hx).le) hCap hSup hRMS
  have hMsg := forest_physical_messages_bounds H A D b k (ω^2) η U T B (4*ω*B)
    hD hN (sq_nonneg _) hη hU (by positivity) hA0 hA1 hav hMin hOp
    (fun s hs=> (hPow s.width (s.width_le_max.trans hs)).1)
    (fun s hs=> (hPow s.width (s.width_le_max.trans hs)).2.1)
    hT hSmall hUS (forest_branch_l2_pick_budget ω B T b hω hB hExp hωb)
  exact ⟨hMsg t ht,forest_physical_count_log_of_degree_rms H A D σ v U (4*ω*B) T b
    hD hN hσ hv hU (by positivity) hav hA0 hSym hMin' hCap hSup hRMS hMsg hT hSmall t ht⟩

end
end JSP960.CriticalQuery.Predictable

