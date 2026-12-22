module

public import CriticalQueryTrueResidualForestChordCutEventBound
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

omit [Fintype X] [DecidableEq X] in
theorem forest_child_shape_width_le (t : ForestShape) (i : ForestPosition t) :
    (forestPosChildShape t i).maxWidth≤t.maxWidth := by
  induction t with
  | nil => exact nomatch i
  | cons c s hc hs =>
    rcases i with _|(i|i)
    · exact (le_max_left _ _).trans (le_max_right ((.cons c s : ForestShape).width) _)
    · exact (hc i).trans ((le_max_left _ _).trans (le_max_right ((.cons c s : ForestShape).width) _))
    · exact (hs i).trans ((le_max_right _ _).trans (le_max_right ((.cons c s : ForestShape).width) _))

theorem forest_actual_cut_late_chords (H : Finset X) (G : SimpleGraph X)
    (c : ForestShape) (b : ℕ) (hc : c.maxWidth≤b)
    (T J : Finset (ForestPosition (ForestTop c)))
    (C : ForestMarkedChart (ForestPosition (ForestTop c)) X)
    (w : ForestPosition (ForestTop c)→List (ForestPosition (ForestTop c)))
    (hC : C.Valid H T (forestPosDepth (ForestTop c)))
    (hTrace : (forestPhysicalMarkedChart H G (ForestTop c)).Traces C H T w)
    (first : ForestPosition (ForestTop c)) (a : ForestPosition (ForestTop c)→Option (ForestPosition (ForestTop c)))
    (hTag : let t := ForestTop c
      let U := forestExpandedCutSet C T J w
      let Xp := forestExpandedCutChart (forestPhysicalMarkedChart H G t) C T J
        (fun i=>forestMarkProb H G t none i)
      ∀ j∈U,∀ i,a j=some i→i∈U ∧
        forestChartRoot Xp (forestPosDepth t) i=first ∧
        forestChartRoot Xp (forestPosDepth t) j≠first)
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
  apply forest_cut_completion_event_bound A C H G univ T J w (forestPosDepth t)
    hC hValid hTrace μ (subset_univ _) _ _ first a hTag B hB hBset Q hQ hQUpper _
    d (2/(H.card:ℝ)) B₁ B₂ hd (by positivity) hMin hB₁ hB₂ _ _ _ f hf
  · intro i _
    exact forest_mark_sum_one H G t none i hPos
  · intro i hi hp
    funext y
    exact forest_actual_traced_root_marginal H G t T C w hTrace i hi hp hne hH y
  · intro g hg hq j hj
    unfold forestChordGuard
    cases h : a j with
    | none => trivial
    | some i =>
      have hL := hClean g hg hq j hj i h
      change forestLaterClean G ((forestExpandedCutChart A C T J μ).parent j |>.map g) (g i) (g j)
      by_cases hs : j∈T ∧ (j∈J ∨ C.parent j=none)
      · simpa [forestExpandedCutChart,hs,forestLaterClean] using hL.1
      · simpa [forestExpandedCutChart,hs,A,forestPhysicalMarkedChart] using hL
  · intro i _ y hy
    have hM := forest_mark_actual_marginal_ratio H G D c b i hc hD hN hpD hav hPos hdeg hBranch y hy
    refine ⟨by unfold μ forestMarkProb; positivity,hM.2.trans ?_⟩
    have he : forestHostStationary H (forestAdjMatrix G) y =
        (forestHostDegree H (forestAdjMatrix G) y / D)/(H.card:ℝ) := by
      rw [forestHostStationary,hav]
      ring
    rw [he,←mul_div_assoc]
    apply (div_le_div_iff_of_pos_right hN).mpr
    linarith [(abs_le.mp (hdeg y hy)).2]
  · intro i _ y hy z hz
    change 0≤forestRawMarkRow H G (forestPosChildShape t i) (some y) z
    unfold forestRawMarkRow
    split
    · apply div_nonneg (Nat.cast_nonneg _)
      exact sum_nonneg (fun _ _=>Nat.cast_nonneg _)
    · exact le_rfl
  · intro i _
    let s := forestPosChildShape t i
    let M := forestBranchPsi H (forestHostStationary H (forestAdjMatrix G))
      (forestHostTransition H (forestAdjMatrix G)) (forestHostField H (forestAdjMatrix G) D) s
    refine ⟨M,?_,?_⟩
    · intro z hz
      have hW : s.maxWidth≤b+1 := (forest_child_shape_width_le t i).trans
        (show t.maxWidth≤b+1 from by
          simp only [t,ForestShape.maxWidth,ForestShape.width,max_le_iff]
          omega)
      have h := abs_le.mp (hBranch s hW z hz)
      change -(1/32:ℝ)≤M z-1 ∧ M z-1≤1/32 at h
      constructor <;> linarith [h.1,h.2]
    · intro y hy z hz
      exact forest_raw_mark_row_physical H G D s y z hy hz hD hN hpD hav
end
end JSP960.CriticalQuery.FixedSample
