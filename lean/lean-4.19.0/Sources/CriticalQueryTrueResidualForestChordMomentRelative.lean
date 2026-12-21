module

public import CriticalQueryTrueResidualForestChordMomentBound
public import CriticalQueryTrueResidualForestCleanChordLaw
public import CriticalQueryTrueResidualForestChordForestSplit
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

def forestActualChordMomentError (H : Finset X) (c : ForestShape) (b L m : ℕ)
    (p δ d : ℝ) (B₁ B₂ : ℕ) (ω : ℝ) : ℝ :=
  let t := ForestTop c
    let k := (Fintype.card (ForestPosition t):ℝ)
    let u := max ((B₁:ℝ)*(2/(H.card:ℝ))) ((B₂:ℝ)*(5/(3*d)))
    let ε := 2*(H.card:ℝ)*(4352*ω)^L
    let E := (m:ℝ)*δ
    let B := ((b+2)^(1+16*m*L):ℕ)
    let ρ := (1+ε)^(8*m)
    let n := ((forestChordPairs t).card.choose m:ℝ)
    let err := p^m*((1+ε)^(4*m)*(1+E+Real.exp E*E^2)-1) +
        (2*m*(b+2):ℕ)*((1+ε)^(4*m)*((2/(H.card:ℝ))*(p*(1+δ))^(m-1)))

  n*err + ((2*m:ℕ)^2)*k^(2*m-1)*(B:ℝ)*(p^m+ρ*u^m) +
      ((2*m:ℕ)^(2*m))*ρ*(B:ℝ)^(2*m)*(k*u)

theorem forest_actual_clean_chord_relative_count (H : Finset X) (G : SimpleGraph X)
    (c : ForestShape) (b L m : ℕ) (hc : c.maxWidth≤b)
    (p δ D d : ℝ) (B₁ B₂ : ℕ) (hp : 0<p) (hδ : 0≤δ)
    (hD : 0<D) (hd : 0<d) (hN : 0<(H.card:ℝ))
    (hMin : ∀ x∈H,d≤forestHostDegree H (forestAdjMatrix G) x)
    (hav : ∑ x∈H,forestHostDegree H (forestAdjMatrix G) x=(H.card:ℝ)*D)
    (hdeg : ∀ x∈H,|forestHostDegree H (forestAdjMatrix G) x/D-1|≤1/32)
    (hBranch : ∀ s,s.maxWidth≤(b+1)+2 → ∀ x∈H,
      |forestBranchPsi H (forestHostStationary H (forestAdjMatrix G))
        (forestHostTransition H (forestAdjMatrix G)) (forestHostField H (forestAdjMatrix G) D) s x-1|≤1/32)
    (hB₁ : ∀ x∈H,(H.filter (G.Adj x)).card≤B₁)
    (hB₂ : ∀ x∈H,∀ y∈H,x≠y →
      (H.filter (fun z=>G.Adj x z ∧ G.Adj y z)).card≤B₂)
    (ω : ℝ) (hω : 0≤ω) (hω1 : ω≤1) (hω' : 4352*ω≤1)
    (hSmall : 2*(H.card:ℝ)*(4352*ω)^L≤1)
    (hSpec : let A := forestAdjMatrix G
      let π := forestHostStationary H A
      let P := forestHostTransition H A
      ∀ g : X→ℝ,forestL2 H π (forestKernelApply H (fun x y=>P x y-π y) g)≤ω*forestL2 H π g)
    (hRel : let t := ForestTop c
      let μ := fun i=>forestMarkProb H G t none i
      ∀ i j : ForestPosition t,
        |((∑ y∈H,∑ z∈H,μ i y*μ j z*forestAdjMatrix G y z)/p)-1|≤δ)
    (hWin : let k := (Fintype.card (ForestPosition (ForestTop c)):ℝ)
      let u := max ((B₁:ℝ)*(2/(H.card:ℝ))) ((B₂:ℝ)*(5/(3*d)))
      k^2*u≤1) 
    (hp1 : p≤1) (hsmall : ((forestChordPairs (ForestTop c)).card:ℝ)*p≤1/2) :
    let t := ForestTop c
    let err := fun j => forestActualChordMomentError H c b L j p δ d B₁ B₂ ω
    |forestInducedCount H G t none ∅/((forestLabelings H G t none).card:ℝ) /
      (1-p)^(forestChordPairs t).card-1|≤
      2*((t.mass:ℝ)*((((b+1+2:ℕ)^L:ℕ):ℝ)*(5/(3*d))+(t.mass:ℝ)*(4/(H.card:ℝ)))+(∑ j ∈ range (m+2),err j)+3*(((forestChordPairs t).card:ℝ)*p)^(m+1)) := by
  dsimp only
  let t := ForestTop c
  let err := fun j => forestActualChordMomentError H c b L j p δ d B₁ B₂ ω
  have hAllow := forest_allowed_nonempty_from_degree H G (fun x hx=>hd.trans_le (hMin x hx))
  have hNone : (forestAllowed H G none).Nonempty :=
    by simpa [forestAllowed] using (card_pos.mp (by exact_mod_cast hN : 0<H.card))
  have hL := forest_labelings_pos_of_allowed H G hAllow t none hNone
  have hBound := forest_clean_chord_relative_count H G t m p err hL hp.le hp1 hsmall (by
    intro j _
    exact forest_actual_clean_binomial_moment_bound H G c b L j hc p δ D d B₁ B₂ hp hδ hD hd hN
      hMin hav hdeg (fun s hs=>hBranch s (by omega)) hB₁ hB₂ ω hω hω1 hω' hSmall hSpec hRel hWin)
  have hWidth : t.maxWidth≤b+1 := by
    simp only [t,ForestTop,ForestShape.maxWidth,ForestShape.width,max_le_iff]
    omega
  have hCollision := forest_actual_forest_collision H G D d t (b+1) L hWidth hD hd hN hMin
    hav hdeg hBranch ω hω hω1 hω' hSmall hSpec
  refine hBound.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  simpa only [Nat.cast_pow] using (add_le_add_right (add_le_add_right hCollision
    (∑ j ∈ range (m+2),err j)) (3*(((forestChordPairs t).card:ℝ)*p)^(m+1)))
end
end JSP960.CriticalQuery.FixedSample

