module

public import CriticalQueryTrueResidualForestChordFilledChart
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V X : Type*} [DecidableEq V]

omit [DecidableEq V] in
private theorem forest_same_parent_root (C D : ForestMarkedChart V X)
    (h : C.parent=D.parent) (rank : V→ℕ) (i : V) :
    forestChartRoot C rank i=forestChartRoot D rank i := by
  unfold forestChartRoot
  generalize rank i+1=m
  induction m generalizing i with
  | zero => rfl
  | succ m ih =>
    rw [forestChartRootFuel,forestChartRootFuel,h]
    cases D.parent i <;> simp [ih]

/-- The cut-chart probability of the chosen clean tests is bounded by
one physical root/neighbor row price per selected test. The tests may
share early endpoints, and no independence of their labels is used. -/
theorem forest_cut_completion_event_bound (A C : ForestMarkedChart V X)
    (H : Finset X) (G : SimpleGraph X) (S T J : Finset V)
    (w : V→List V) (rank : V→ℕ) (hC : C.Valid H T rank) (hA : A.Valid H S rank)
    (hTrace : A.Traces C H T w) (μ : V→X→ℝ)
    (hS : forestExpandedCutSet C T J w⊆S)
    (hμNorm : ∀ i∈forestExpandedCutSet C T J w,∑ x∈H,μ i x=1)
    (hRoot : ∀ i∈T,C.parent i=none → C.row i none=μ i)
    (first : V) (a : V→Option V)
    (hTag : ∀ j∈forestExpandedCutSet C T J w,∀ i,
      a j=some i → i∈forestExpandedCutSet C T J w ∧
      forestChartRoot (forestExpandedCutChart A C T J μ) rank i=first ∧
      forestChartRoot (forestExpandedCutChart A C T J μ) rank j≠first)
    (B : List V) (hB : B.Nodup) (hBset : B.toFinset=T)
    (Q : (V→X)→ℝ) (hQ : ∀ f g,(∀ j∈T,f j=g j) → Q f=Q g)
    (hQUpper : ∀ f,(∀ i,f i∈H) → Q f≤1)
    (hEvent : ∀ f,(∀ i,f i∈H) → Q f≠0 → ∀ i∈forestExpandedCutSet C T J w,
      forestChordGuard (forestExpandedCutChart A C T J μ) G a f i)
    (d atom : ℝ) (B₁ B₂ : ℕ) (hd : 0<d) (hAtom : 0≤atom)
    (hMin : ∀ x∈H,d≤forestHostDegree H (forestAdjMatrix G) x)
    (hD : ∀ x∈H,(H.filter (G.Adj x)).card≤B₁)
    (hCodeg : ∀ x∈H,∀ y∈H,x≠y →
      (H.filter (fun z=>G.Adj x z ∧ G.Adj y z)).card≤B₂)
    (hμ : ∀ i∈forestExpandedCutSet C T J w,∀ z∈H,0≤μ i z ∧ μ i z≤atom)
    (hNonneg : ∀ i∈forestExpandedCutSet C T J w,∀ y∈H,∀ z∈H,0≤A.row i (some y) z)
    (hPhysical : ∀ i∈forestExpandedCutSet C T J w, ∃ M : X→ℝ,
      (∀ z∈H,(3/4:ℝ)≤M z ∧ M z≤5/4) ∧
      ∀ y∈H,∀ z∈H,A.row i (some y) z=
        forestTiltedKernel H (forestHostTransition H (forestAdjMatrix G)) M y z)
    (f : V→X) (hf : ∀ i,f i∈H) :
    let k := ((forestExpandedCutSet C T J w).filter (fun i=>(a i).isSome)).card
    let u := max ((B₁:ℝ)*atom) ((B₂:ℝ)*(5/(3*d)))
    forestChartIntegrate H B (fun g=>Q g*(B.map (fun i=>(C.cut J μ).factor none g i)).prod) f ≤ u^k := by
  classical
  let U := forestExpandedCutSet C T J w
  let D := forestExpandedFilledChart A C T J μ
  let E := B.flatMap (forestCutExpandedWord C J w)
  let u := max ((B₁:ℝ)*atom) ((B₂:ℝ)*(5/(3*d)))
  let k := (U.filter (fun i=>(a i).isSome)).card
  have hDU := forest_expanded_filled_valid A C H S T J w rank hC hA hTrace μ hS hμNorm
  have hEvent' : ∀ g,(∀ i,g i∈H) → Q g≠0 → ∀ i∈U,forestChordGuard D G a g i :=
    hEvent
  have hTag' : ∀ j∈U,∀ i∈U,a j=some i →
      forestChartRoot D rank i=first ∧ forestChartRoot D rank j≠first :=
    fun j hj i _ he=>by
      rw [forest_same_parent_root D (forestExpandedCutChart A C T J μ) rfl rank i,
        forest_same_parent_root D (forestExpandedCutChart A C T J μ) rfl rank j]
      exact (hTag j hj i he).2
  have ha : ∀ i∈U,a i≠some i := by
    intro i hi he
    exact (hTag i hi i he).2.2 (hTag i hi i he).2.1
  obtain ⟨L,hLn,hLU,hOrd⟩ := forest_chord_order_first_piece D H U rank hDU a first hTag'
  obtain ⟨hEn,hEU⟩:=forest_expanded_words_roster A C H T J w hTrace B hB hBset
  have hp : E.Perm L := List.perm_of_nodup_nodup_toFinset_eq hEn hLn (hEU.trans hLU.symm)
  have hNN : ∀ i∈U,∀ p : Option X,p.elim True (·∈H) → ∀ x∈H,0≤D.row i p x := by
    intro i hi p hp x hx
    cases p with
    | none => exact (hμ i hi x hx).1
    | some y => exact hNonneg i hi y hp x hx
  change _≤u^k
  rw [←forest_full_expand_integral A C H T J w hTrace rank hC μ B hB hBset Q hQ f]
  change forestChartIntegrate H E _ f≤u^k
  have hFunction :
      (fun g=>Q g*(E.map (fun i=>(forestExpandedCutChart A C T J μ).factor none g i)).prod) =
        (fun g=>Q g*(L.map (fun i=>D.factor none g i)).prod) := by
    funext g
    congr 1
    rw [←(hp.map (fun i=>D.factor none g i)).prod_eq]
    congr 1
    apply List.map_congr_left
    intro i hi
    exact (forest_expanded_filled_factor A C H T J w hTrace μ hRoot i
      (hEU ▸ List.mem_toFinset.mpr hi) g).symm
  rw [hFunction,forest_chart_integrate_perm H E L hp]
  refine (forest_chord_event_integral_le_guarded D H G L a Q hQUpper
    (fun g hg hq i hi=>hEvent' g hg hq i (hLU ▸ List.mem_toFinset.mpr hi)) ?_ f hf).trans ?_
  · intro g hg i hi
    apply hNN i (hLU ▸ List.mem_toFinset.mpr hi) _ _ _ (hg i)
    cases h : D.parent i <;> simp [h,hg]
  · have hu' := forest_chord_physical_guarded_bound D H G U rank hDU a L hLU hOrd ha
      d atom B₁ B₂ hd hAtom hMin hD hCodeg hNN (fun i hi z hz=>(hμ i hi z hz).2) hPhysical f hf
    refine hu'.trans_eq ?_
    change (L.map (fun i=>if (a i).isSome then u else 1)).prod=u^k
    rw [←List.prod_toFinset _ hLn,hLU]
    simp only [k,←prod_filter,prod_const]
end
end JSP960.CriticalQuery.FixedSample
