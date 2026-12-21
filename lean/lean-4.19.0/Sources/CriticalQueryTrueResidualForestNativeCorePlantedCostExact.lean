module

public import CriticalQueryTrueResidualForestNativeCorePlantedHistory
public import CriticalQueryTrueResidualForestNativeCorePlantedPhysicalBox
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO Reference
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem ForestPlantedEagerHistory.drop_prefix
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V) (S : Finset V)
    {xs ys : List (Arrival (V:=V))} (h : ForestPlantedEagerHistory G T S (xs++ys)) :
    ForestPlantedEagerHistory G T S ys := by
  induction xs with
  | nil => exact h
  | cons x xs ih =>
    cases h with
    | step h => exact ih h

theorem forest_planted_eager_width_exact
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V) (S : Finset V)
    (hI : liveInvariant G S T.state) (hQ : T.quota=(S∩T.state.unseen).card)
    (W : ℕ) (hW : ∀ x,(neighbors G x).card≤W+2)
    {a : List (Arrival (V:=V))} (hE : ForestPlantedEagerHistory G T S a) :
    forestPlantedVisibleWidth (active T.state.queue).length W (a.map (forestPlantedArrivalCount (V:=V) W)) =
      (active (canonicalHistory G T a).state.queue).length := by
  apply forest_planted_fifo_width_seen G T W a
  intro X Y hXY z zs hY
  rw [hXY,hY] at hE
  have hEZ := hE.drop_prefix G T S
  let F := canonicalHistory G T zs
  have hA : z=forestPlantedEagerAnswer G F S ∧ ForestPlantedEagerHistory G T S zs := by
    cases hEZ with
    | step hh => exact ⟨rfl,hh⟩
  obtain ⟨hQr,ys,hRun,_,_⟩ := forest_planted_eager_history_legal G T S hQ hA.2
  have hInv := hRun.invariant G S hI
  change F.quota=(S∩F.state.unseen).card at hQr
  dsimp only
  change (F.state.queue.current=[] ∧ F.state.queue.next=[] ∧ z=none) ∨ _
  cases hPop : F.state.queue.current with
  | nil =>
    exact Or.inl ⟨rfl,hInv.2.2.2.2.2.2.2 hPop,hA.1.trans (by simp [forestPlantedEagerAnswer,hPop])⟩
  | cons x old =>
    let H := children G x F.state.unseen S
    let B := hostHits G x F.state.unseen
    have hHZ : z=some (.inl H) := hA.1.trans (by simp [H,forestPlantedEagerAnswer,hPop,children])
    have hU : B⊆F.state.unseen := filter_subset _ _
    have hHB : H⊆B := inter_subset_right
    have hBB : B⊆neighbors G x := by intro y hy; simp [B,hostHits,neighbors] at *; exact hy.2
    refine Or.inr ⟨x,old,H,rfl,hHZ,(card_le_card (hHB.trans hBB)).trans (hW x),hHB,?_,?_⟩
    · rw [hQr]
      exact card_le_card (inter_subset_inter Subset.rfl hU)
    · rw [hQr,show H.card=(S∩B).card from rfl,←intersection_quota_batch S F.state.unseen B hU]
      exact card_le_card inter_subset_right

def forestPlantedTrueCountCost (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (W : ℕ) (μ : ℝ) (hμ : 0≤μ)
    (a : List (Arrival (V:=V))) : ℝ :=
  hsq (mapLaw (trueComponentKernel G T a) (forestPlantedArrivalCount (V:=V) W))
    (forestPlantedVisibleKernel (active T.state.queue).length W μ hμ
      (a.map (forestPlantedArrivalCount (V:=V) W)))

theorem forest_planted_actual_cost_tv (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (W : ℕ) (μ : ℝ) (hμ : 0≤μ) (n : ℕ) (e : ℝ) (he : 0≤e) :
    let K := trueComponentKernel G T
    let out := fun (_ : List (Arrival (V:=V)))=>forestPlantedArrivalCount (V:=V) W
    let L := forestPlantedVisibleKernel (active T.state.queue).length W μ hμ
    EventTVBound (pushMass (mapPath Prod.fst n) (pathLaw (actualJointView K out) [] n).mass)
      (pathLaw L [] n).mass
      (probability (pathLaw K [] n) (fun tr=>e<rawCostSum (forestPlantedTrueCountCost G T W μ hμ)
        (finalHistory n [] tr))+√e) := by
  dsimp only
  apply true_raw_cost_visible_TV_on_compatible_histories _ _ _ none _ ?_ n e he
  intro a ha
  have hh := readCompatible_defines_visible_history (fun (_ : List (Arrival (V:=V)))=>
    forestPlantedArrivalCount (V:=V) W) a ha
  rw [hh]
  have heq (b : List (Arrival (V:=V))) :
      readHistory (fun (_ : List (Arrival (V:=V)))=>forestPlantedArrivalCount (V:=V) W) b=
        b.map (forestPlantedArrivalCount (V:=V) W) := by
    induction b with
    | nil => rfl
    | cons x xs ih => simp [readHistory,ih]
  rw [heq]
  rfl

#print axioms forest_planted_eager_width_exact
#print axioms forest_planted_actual_cost_tv
end
end JSP960.CriticalQuery.FixedSample
