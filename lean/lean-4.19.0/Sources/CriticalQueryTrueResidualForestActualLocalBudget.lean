module

public import CriticalQueryTrueResidualForestActualRemainderTV
public import CriticalQueryTrueResidualForestChordForestSignedRate
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset SimpleGraph FixedSample
open scoped Classical
noncomputable section
variable {V X : Type*} [Fintype X] [DecidableEq X]

def forestLocalChordCost (H : Finset X) (t : ForestShape) (b L m : ℕ)
    (p δ d : ℝ) (B₁ B₂ : ℕ) (ω : ℝ) : ℝ :=
  2*((t.mass:ℝ)*((((b+1+2:ℕ)^L:ℕ):ℝ)*(5/(3*d))+(t.mass:ℝ)*(4/(H.card:ℝ)))+
     (∑ j ∈ range (m+2),forestMultiChordMomentError H t b L j p δ d B₁ B₂ ω)+
     3*(((forestChordPairs t).card:ℝ)*p)^(m+1))

/-- Discharge the local count comparisons by the actual host tree
normalizers and the relative (rather than absolute) chord count theorem. -/
theorem forest_local_shape_budget_from_host
    (H : Finset X) (G : SimpleGraph X) (S : SimpleGraph V) (U : Finset V)
    (D eH eC δ d ω : ℝ) (b L m B₁ B₂ : ℕ)
    (hD : 0<D) (hN : 0<(H.card:ℝ)) (hd : 0<d) (hδ : 0≤δ)
    (hMin : ∀ x∈H,d≤forestHostDegree H (forestAdjMatrix G) x)
    (hav : ∑ x∈H,forestHostDegree H (forestAdjMatrix G) x=(H.card:ℝ)*D)
    (hDegree : ∀ x∈H,|forestHostDegree H (forestAdjMatrix G) x/D-1|≤1/32)
    (hBranch : ∀ s,s.maxWidth≤(b+1)+2 → ∀ x∈H,
      |forestBranchPsi H (forestHostStationary H (forestAdjMatrix G))
        (forestHostTransition H (forestAdjMatrix G)) (forestHostField H (forestAdjMatrix G) D) s x-1|≤1/32)
    (hB₁ : ∀ x∈H,(H.filter (G.Adj x)).card≤B₁)
    (hB₂ : ∀ x∈H,∀ y∈H,x≠y →
      (H.filter (fun z=>G.Adj x z ∧ G.Adj y z)).card≤B₂)
    (hω : 0≤ω) (hω1 : ω≤1) (hω' : 4352*ω≤1)
    (hSmall : 2*(H.card:ℝ)*(4352*ω)^L≤1)
    (hSpec : let A := forestAdjMatrix G
      let π := forestHostStationary H A
      let P := forestHostTransition H A
      ∀ g : X→ℝ,forestL2 H π (forestKernelApply H (fun x y=>P x y-π y) g)≤ω*forestL2 H π g)
    (hTree : ∀ t,t.maxWidth≤b →
      |Real.log ((∑ x∈H,forestHostHom H (forestAdjMatrix G) t x)/((H.card:ℝ)*D^t.mass))|≤
        (1+(t.mass:ℝ))*eH)
    (p := D/(H.card:ℝ)) (hP : p=D/(H.card:ℝ)) (hp1 : p≤1)
    (hShape : ∀ (t : ForestShape) (f : ForestPosition t ≃ ↥U),
      (∀ i j,forestPosAdj t i j ↔ S.Adj (f i).val (f j).val) →
      t.maxWidth≤b ∧ 0<t.mass ∧ eC*(t.mass:ℝ)≤1/2 ∧
      ((Fintype.card (ForestPosition t):ℝ)^2*
        max ((B₁:ℝ)*(2/(H.card:ℝ))) ((B₂:ℝ)*(5/(3*d)))≤1) ∧
      ((forestChordPairs t).card:ℝ)*p≤1/2 ∧
      forestLocalChordCost H t b L m p δ d B₁ B₂ ω≤eC*(t.mass:ℝ))
    (hRel : ∀ t,t.maxWidth≤b →
      let μ := fun i=>forestMarkProb H G t none i
      ∀ i j : ForestPosition t,
        |((∑ y∈H,∑ z∈H,μ i y*μ j z*forestAdjMatrix G y z)/p)-1|≤δ) :
    forestLocalShapeBudget H G S U D p eH eC := by
  intro t f hf
  obtain ⟨ht,hM,hEC,hWin,hsp,hCost⟩:=hShape t f hf
  have hdp (x : X) (hx : x∈H) : 0<forestHostDegree H (forestAdjMatrix G) x :=
    hd.trans_le (hMin x hx)
  have hHt : H.Nonempty := card_pos.mp (by exact_mod_cast hN)
  have hPos : 0<((forestLabelings H G t none).card:ℝ) := by
    exact_mod_cast card_pos.mpr (forest_labelings_nonempty H G hHt hdp t none trivial)
  have hp : 0<p := hP.symm ▸ div_pos hD hN
  have ht' : 0<Fintype.card (ForestPosition t) := by rw [forest_position_card]; exact hM
  refine ⟨hPos,?_,hEC,?_⟩
  · rw [mul_comm]
    exact forest_whole_hom_log H G D eH b hN hD hdp hTree t ht
  · exact (forest_multicomponent_clean_chord_relative_count H G t b L m ht ht' p δ D d B₁ B₂
      hp hδ hD hd hN hMin hav hDegree hBranch hB₁ hB₂ ω hω hω1 hω' hSmall hSpec
      (hRel t ht) hWin hp1 hsp).trans hCost

end
end JSP960.CriticalQuery.Predictable

