module

public import CriticalQueryTrueResidualForestChordPieceLevels
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

theorem forest_actual_cut_level_chords (H : Finset X) (G : SimpleGraph X)
    (c : ForestShape) (b : ℕ) (hc : c.maxWidth≤b)
    (T J : Finset (ForestPosition (ForestTop c)))
    (C : ForestMarkedChart (ForestPosition (ForestTop c)) X)
    (w : ForestPosition (ForestTop c)→List (ForestPosition (ForestTop c)))
    (hC : C.Valid H T (forestPosDepth (ForestTop c)))
    (hTrace : (forestPhysicalMarkedChart H G (ForestTop c)).Traces C H T w)
    (a : ForestPosition (ForestTop c)→Option (ForestPosition (ForestTop c)))
    (level tie : ForestPosition (ForestTop c)→ℕ)
    (hTie : let t := ForestTop c
      let U := forestExpandedCutSet C T J w
      let Xp := forestExpandedCutChart (forestPhysicalMarkedChart H G t) C T J
        (fun i=>forestMarkProb H G t none i)
      ∀ j∈U,∀ i,Xp.parent j=some i → tie i<tie j)
    (hLevels : let t := ForestTop c
      let U := forestExpandedCutSet C T J w
      let Xp := forestExpandedCutChart (forestPhysicalMarkedChart H G t) C T J
        (fun i=>forestMarkProb H G t none i)
      ∀ j∈U,∀ i∈U,a j=some i →
      let ci := level (forestChartRoot Xp (forestPosDepth t) i)
      let cj := level (forestChartRoot Xp (forestPosDepth t) j)
      ci<cj ∨ (ci=cj ∧ tie i<tie j))
    (ha : ∀ i∈forestExpandedCutSet C T J w,a i≠some i)
    (B : List (ForestPosition (ForestTop c))) (hB : B.Nodup) (hBset : B.toFinset=T)
    (Q : (ForestPosition (ForestTop c)→X)→ℝ)
    (hQ : ∀ f g,(∀ i∈T,f i=g i) → Q f=Q g)
    (hQUpper : ∀ f,(∀ i,f i∈H) → Q f≤1)
    (hClean : ∀ f,(∀ i,f i∈H) → Q f≠0 → ∀ j∈forestExpandedCutSet C T J w,
        ∀ i,a j=some i →
        forestLaterClean G ((forestPosParent (ForestTop c) j).map f) (f i) (f j))
    (D d : ℝ) (B₁ B₂ : ℕ) (hD : 0<D) (hd : 0<d) (hN : 0<(H.card:ℝ))
    (hMin : ∀ x∈H,d≤forestHostDegree H (forestAdjMatrix G) x)
    (hav : ∑ x∈H,forestHostDegree H (forestAdjMatrix G) x=(H.card:ℝ)*D)
    (hdeg : ∀ x∈H,|forestHostDegree H (forestAdjMatrix G) x/D-1|≤1/32)
    (hBranch : ∀ s,s.maxWidth≤b+1 → ∀ x∈H,
      |forestBranchPsi H (forestHostStationary H (forestAdjMatrix G))
        (forestHostTransition H (forestAdjMatrix G)) (forestHostField H (forestAdjMatrix G) D) s x-1|≤1/32)
    (hB₁ : ∀ x∈H,(H.filter (G.Adj x)).card≤B₁)
    (hB₂ : ∀ x∈H,∀ y∈H,x≠y →
      (H.filter (fun z=>G.Adj x z ∧ G.Adj y z)).card≤B₂)
    (f : ForestPosition (ForestTop c)→X) (hf : ∀ i,f i∈H) :
    let μ := fun i=>forestMarkProb H G (ForestTop c) none i
    let k := ((forestExpandedCutSet C T J w).filter (fun i=>(a i).isSome)).card
    forestChartIntegrate H B
      (fun g=>Q g*(B.map (fun i=>(C.cut J μ).factor none g i)).prod) f ≤
        (max ((B₁:ℝ)*(2/(H.card:ℝ))) ((B₂:ℝ)*(5/(3*d))))^k := by
  classical
  let t := ForestTop c
  let A := forestPhysicalMarkedChart H G t
  let μ := fun i=>forestMarkProb H G t none i
  let Xp := forestExpandedCutChart A C T J μ
  let U := forestExpandedCutSet C T J w
  have hpD : ∀ x∈H,0<forestHostDegree H (forestAdjMatrix G) x :=
    fun x hx=>hd.trans_le (hMin x hx)
  have hne : H.Nonempty := card_pos.mp (by exact_mod_cast hN)
  have hH := forest_allowed_nonempty_from_degree H G hpD
  have hP : (forestAllowed H G none).Nonempty := by
    classical
    unfold forestAllowed
    obtain ⟨x,hx⟩ := hne
    exact ⟨x,mem_filter.mpr ⟨hx,True.intro⟩⟩
  have hPos := forest_labelings_pos_of_allowed H G hH t none hP
  have hValid := forest_physical_chart_valid H G t hne hH
  have hXp : Xp.Valid H U (forestPosDepth t) :=
    forest_expanded_cut_valid A C H univ T J w (forestPosDepth t) hC hValid hTrace μ
      (subset_univ _) (fun i _ _=>forest_mark_sum_one H G t none i hPos)
  exact forest_actual_cut_ordered_chords H G c b hc T J C w hC hTrace a
    (forest_chord_order_piece_levels Xp H U (forestPosDepth t) hXp a level tie hTie hLevels)
    ha B hB hBset Q hQ hQUpper hClean D d B₁ B₂ hD hd hN hMin hav hdeg hBranch hB₁ hB₂ f hf
end
end JSP960.CriticalQuery.FixedSample
