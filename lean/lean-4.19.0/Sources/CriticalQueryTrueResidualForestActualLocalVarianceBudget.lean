module

public import CriticalQueryTrueResidualForestActualChordSignedVariance
public import CriticalQueryTrueResidualForestActualLocalBudget
public import CriticalQueryTrueResidualForestPhysicalRows
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset SimpleGraph FixedSample
open scoped Classical
noncomputable section
variable {V X : Type*} [Fintype X] [DecidableEq X]

/-- Physical local template input: branches, hom counts, and synthetic
independent marks use one RMS budget. The chord Bonferroni witness
cost and actual source shape size remain separate. -/
theorem forest_local_shape_budget_variance_rate
    (H : Finset X) (G : SimpleGraph X) (S : SimpleGraph V) (R : Finset V)
    (D eC v σ U T ω : ℝ) (b L m B₁ B₂ : ℕ)
    (hD : 0<D) (hN : 0<(H.card:ℝ)) (hv : 0≤v) (hv1 : v≤1)
    (hσ : 0≤σ) (hσ1 : σ≤1/32) (hU : 0≤U) (hT : 0≤T)
    (hMin : ∀ x∈H,D/2≤forestHostDegree H (forestAdjMatrix G) x)
    (hCap : ∀ x∈H,forestHostDegree H (forestAdjMatrix G) x≤2*D)
    (hav : ∑ x∈H,forestHostDegree H (forestAdjMatrix G) x=(H.card:ℝ)*D)
    (hSup : ∀ x∈H,|forestHostDegree H (forestAdjMatrix G) x/D-1|≤σ)
    (hRMS : (∑ x∈H,(forestHostDegree H (forestAdjMatrix G) x/D-1)^2)/(H.card:ℝ)≤v)
    (hB₁ : ∀ x∈H,(H.filter (G.Adj x)).card≤B₁)
    (hB₂ : ∀ x∈H,∀ y∈H,x≠y →
      (H.filter (fun z=>G.Adj x z ∧ G.Adj y z)).card≤B₂)
    (hω : 0≤ω) (hω1 : ω≤1) (hω' : 4352*ω≤1)
    (hSmall : 2*(H.card:ℝ)*(4352*ω)^L≤1)
    (hp1 : D/(H.card:ℝ)≤1) :
    let w := b+3
    let Z := (w:ℝ)*σ
    let η := Z+Real.exp Z*Z^2
    let B := (1+Real.exp Z*Z)*(w:ℝ)*√(2*v)
    let M := 4*ω*B
    let p := D/(H.card:ℝ)
    let eH := 40*(w:ℝ)^2*v
    let δ := 744*(w:ℝ)^2*v
    let A := forestAdjMatrix G
    let P := forestHostTransition H A
    let π := forestHostStationary H A
    let φ := forestHostField H A D
    (∀ g : X→ℝ,forestL2 H π (forestKernelApply H (fun x y=>P x y-π y) g)≤ω*forestL2 H π g) →
    (∀ t,t.maxWidth≤w → (∀ x∈H,|forestBranchMessage H π P φ t x|≤U) ∧
      forestL2 H π (forestBranchMessage H π P φ t)≤M) →
    η+(w:ℝ)*U≤T → T+Real.exp T*T^2≤1/32 →
    Real.exp Z≤2 → Real.exp Z*Z≤1/2 → Real.exp T≤2 → Real.exp T*T≤1/2 →
    (w:ℝ)*ω≤1/16 →
    (∀ (t : ForestShape) (f : ForestPosition t ≃ ↥R),
      (∀ i j,forestPosAdj t i j ↔ S.Adj (f i).val (f j).val) →
      t.maxWidth≤b ∧ 0<t.mass ∧ eC*(t.mass:ℝ)≤1/2 ∧
      ((Fintype.card (ForestPosition t):ℝ)^2*
        max ((B₁:ℝ)*(2/(H.card:ℝ))) ((B₂:ℝ)*(5/(3*(D/2))))≤1) ∧
      ((forestChordPairs t).card:ℝ)*p≤1/2 ∧
      forestLocalChordCost H t b L m p δ (D/2) B₁ B₂ ω≤eC*(t.mass:ℝ)) →
    forestLocalShapeBudget H G S R D p eH eC := by
  dsimp only
  intro hOp hMsg hBT hTS hEZ hZT hET hExp hωb hShape
  let w := b+3
  let Z := (w:ℝ)*σ
  let A := forestAdjMatrix G
  let P := forestHostTransition H A
  let π := forestHostStationary H A
  let φ := forestHostField H A D
  let η := Z+Real.exp Z*Z^2
  let B := (1+Real.exp Z*Z)*(w:ℝ)*√(2*v)
  have hZ : 0≤Z := by unfold Z; positivity
  have hA0 (x : X) (_hx : x∈H) (y : X) (_hy : y∈H) : 0≤A x y := by
    classical
    unfold A forestAdjMatrix
    split_ifs <;> norm_num
  have hPos (x : X) (hx : x∈H) : 0<forestHostDegree H A x := (half_pos hD).trans_le (hMin x hx)
  have hSmall' : T+Real.exp T*T^2≤1/2 := hTS.trans (by norm_num)
  have hPow := forest_physical_degree_power_budgets H A D σ v w hD hN hσ hv hav
    (fun x hx=>(hPos x hx).le) hCap hSup hRMS
  have hF (s : ForestShape) (hs : s.maxWidth≤w) (x : X) (hx : x∈H) :
      |φ s x-1|≤η := (hPow s.width (s.width_le_max.trans hs)).1 x hx
  have hBranch (s : ForestShape) (hs : s.maxWidth≤w) (x : X) (hx : x∈H) :
      |forestBranchPsi H π P φ s x-1|≤1/32 :=
    (forest_branch_psi_near_one H π P φ w (⟨⟨s,hs⟩,0⟩ : ForestOccurrence w) η U T hU hBT
      (hF s hs) (fun t ht y hy=>(hMsg t ht).1 y hy) x hx).trans hTS
  have hTree (t : ForestShape) (ht : t.maxWidth≤b) :
      |Real.log ((∑ x∈H,forestHostHom H A t x)/((H.card:ℝ)*D^t.mass))|≤
        (1+(t.mass:ℝ))*(40*(w:ℝ)^2*v) := by
    have h := forest_physical_count_log_of_degree_rms H A D σ v U (4*ω*B) T w
      hD hN hσ hv hU (by unfold B; positivity) hav hA0 (fun x _ y _=>forest_adj_matrix_symm G x y)
      hPos hCap hSup hRMS hMsg hBT hSmall' t (ht.trans (by unfold w; omega))
    exact h.trans (mul_le_mul_of_nonneg_left
      (forest_actual_hom_scalar_rate Z T v ω w hZ hv hω (by unfold w; omega) hEZ hZT hET hωb) (by positivity))
  refine forest_local_shape_budget_from_host H G S R D _ eC _ (D/2) ω b L m B₁ B₂
    hD hN (half_pos hD) (by positivity) hMin hav (fun x hx=>(hSup x hx).trans hσ1)
    (fun s hs=>hBranch s (by unfold w; omega)) hB₁ hB₂ hω hω1 hω' hSmall hOp
    hTree _ rfl hp1 hShape ?_
  intro t ht
  dsimp only
  intro i j
  have hZT' : Real.exp Z*Z≤1/2 := hZT
  have hBup : B≤(3/2:ℝ)*(w:ℝ)*√(2*v) := by
    unfold B
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hZT']) (by positivity))
      (Real.sqrt_nonneg _)
  refine forest_actual_clean_independent_chord H G D v U T ω (b+2) t t i j
    (ht.trans (by omega)) (ht.trans (by omega))
    hD hN hv hv1 hU hT hω hω1 hMin hav (fun x hx=>(hSup x hx).trans hσ1) hRMS η
    hBT hSmall' hExp hωb hOp hF ?_ ?_
  · intro s hs
    exact ((hPow s.width (s.width_le_max.trans hs)).2.1).trans hBup
  · intro s hs
    exact ⟨(hMsg s hs).1,((hMsg s hs).2).trans
      (mul_le_mul_of_nonneg_left hBup (by positivity))⟩

end
end JSP960.CriticalQuery.Predictable

