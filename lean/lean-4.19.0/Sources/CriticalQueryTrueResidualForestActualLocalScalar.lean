module

public import CriticalQueryTrueResidualForestActualLocalVarianceBudget
public import CriticalQueryTrueResidualForestActualBranchAndCount
public import CriticalQueryTrueResidualForestActualBranchSupPick
public import CriticalQueryTrueResidualForestActualOriginalSize
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset SimpleGraph FixedSample
open scoped Classical
noncomputable section
variable {V X : Type*} [Fintype X] [DecidableEq X]

/-- Convert testable scalar controls on the actual common hole into the
branch-tree and chord hypotheses of the local shape comparison. -/
theorem forest_local_shape_budget_from_scalar
    (H : Finset X) (G : SimpleGraph X) (S : SimpleGraph V) (R : Finset V)
    (D eC v σ ω : ℝ) (b L m B₁ B₂ j : ℕ)
    (hD : 0<D) (hN : 0<(H.card:ℝ)) (hv : 0≤v) (hv1 : v≤1)
    (hσ : 0≤σ) (hσ1 : σ≤1/32)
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
    let F := ∑ i∈range (j+1),(2:ℝ)^i*(w:ℝ)^i
    let U := 8*F*η
    let T := η+(w:ℝ)*U
    let p := D/(H.card:ℝ)
    let δ := 744*(w:ℝ)^2*v
    let A := forestAdjMatrix G
    let P := forestHostTransition H A
    let π := forestHostStationary H A
    Z≤1/4 → T≤1/64 → 40*T^2≤η → (w:ℝ)*ω≤1/16 →
    Real.sqrt (4*(H.card:ℝ)/D-1)*Real.sqrt ((ω^2)^j*((w:ℝ)^(j+1))^2)≤1/2 →
    (∀ g : X→ℝ,forestL2 H π (forestKernelApply H (fun x y=>P x y-π y) g)≤ω*forestL2 H π g) →
    (∀ (t : ForestShape) (f : ForestPosition t ≃ ↥R),
      (∀ i j',forestPosAdj t i j' ↔ S.Adj (f i).val (f j').val) →
      t.maxWidth≤b ∧ 0<t.mass ∧ eC*(t.mass:ℝ)≤1/2 ∧
      ((Fintype.card (ForestPosition t):ℝ)^2*
        max ((B₁:ℝ)*(2/(H.card:ℝ))) ((B₂:ℝ)*(5/(3*(D/2))))≤1) ∧
      ((forestChordPairs t).card:ℝ)*p≤1/2 ∧
      forestLocalChordCost H t b L m p δ (D/2) B₁ B₂ ω≤eC*(t.mass:ℝ)) →
    forestLocalShapeBudget H G S R D p (40*(w:ℝ)^2*v) eC := by
  dsimp only
  intro hZ hT hTiny hW hTail hOp hShape
  let w := b+3
  let Z := (w:ℝ)*σ
  let η := Z+Real.exp Z*Z^2
  let F := ∑ i∈range (j+1),(2:ℝ)^i*(w:ℝ)^i
  let U := 8*F*η
  let T := η+(w:ℝ)*U
  let A := forestAdjMatrix G
  let P := forestHostTransition H A
  let π := forestHostStationary H A
  have hZ0 : 0≤Z := by unfold Z; positivity
  have hη : 0≤η := by unfold η; positivity
  have hU : 0≤U := by unfold U F; positivity
  have hT0 : 0≤T := by unfold T; positivity
  have hExp (x : ℝ) (hx : x≤1/2) : Real.exp x≤2 := by
    have he : Real.exp (1/2:ℝ)^2=Real.exp 1 := by
      rw [pow_two,←Real.exp_add]; congr 1; norm_num
    have h1 : Real.exp 1≤3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    exact (Real.exp_le_exp.mpr hx).trans (by nlinarith only [he,h1,Real.exp_nonneg (1/2)])
  change Z≤1/4 at hZ
  change T≤1/64 at hT
  have hEZ : Real.exp Z≤2 := hExp _ (hZ.trans (by norm_num))
  have hET : Real.exp T≤2 := hExp _ (hT.trans (by norm_num))
  have hZT : Real.exp Z*Z≤1/2 :=
    (mul_le_mul hEZ hZ hZ0 (by norm_num)).trans_eq (by norm_num)
  have hTT : Real.exp T*T≤1/2 :=
    (mul_le_mul hET hT hT0 (by norm_num)).trans (by norm_num)
  have hTS : T+Real.exp T*T^2≤1/32 := by
    have hT2 := pow_le_pow_left₀ hT0 hT 2
    have hs := mul_le_mul hET hT2 (sq_nonneg T) (by norm_num)
    linarith only [hT,hs]
  have hA0 (x : X) (_hx : x∈H) (y : X) (_hy : y∈H) : 0≤A x y := by
    unfold A forestAdjMatrix
    split_ifs <;> norm_num
  have hA1 (x : X) (_hx : x∈H) (y : X) (_hy : y∈H) : A x y≤1 := by
    unfold A forestAdjMatrix
    split_ifs <;> norm_num
  have hOp' (g : X→ℝ) :
      (∑ x∈H,π x*(forestKernelApply H (fun x y=>P x y-π y) g x)^2)≤
        ω^2*(∑ x∈H,π x*(g x)^2) := by
    have hπ0 (x : X) (hx : x∈H) : 0≤π x := by
      unfold π forestHostStationary forestHostDegree
      exact div_nonneg (sum_nonneg (fun y hy=>hA0 x hx y hy))
        (sum_nonneg (fun y hy=>sum_nonneg (fun z hz=>hA0 y hy z hz)))
    have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hOp g) 2
    change (Real.sqrt (∑ x∈H,π x*(forestKernelApply H (fun x y=>P x y-π y) g x)^2))^2≤
      (ω*Real.sqrt (∑ x∈H,π x*(g x)^2))^2 at hh
    rw [mul_pow,Real.sq_sqrt (sum_nonneg (fun x hx=>mul_nonneg (hπ0 x hx) (sq_nonneg _))),
      Real.sq_sqrt (sum_nonneg (fun x hx=>mul_nonneg (hπ0 x hx) (sq_nonneg _)))] at hh
    exact hh
  have hBud := forest_branch_sup_pick_budget η T ω H.card D w j hη hT0
    (hT.trans (by norm_num)) hET hTiny hTail
  have hBr := forest_physical_branch_and_count H A D σ v U T ω w j hD hN hσ hv hU hω
    hA0 hA1 (fun x _ y _=>forest_adj_matrix_symm G x y) hav hMin hCap hSup hRMS
    hOp' le_rfl (hTS.trans (by norm_num)) hTT hW hBud
  exact forest_local_shape_budget_variance_rate H G S R D eC v σ U T ω b L m B₁ B₂
    hD hN hv hv1 hσ hσ1 hU hT0 hMin hCap hav hSup hRMS hB₁ hB₂ hω hω1 hω' hSmall hp1
    hOp (fun t ht=>(hBr t ht).1) le_rfl hTS hEZ hZT hET hTT hW hShape

#print axioms forest_local_shape_budget_from_scalar
end
end JSP960.CriticalQuery.Predictable
