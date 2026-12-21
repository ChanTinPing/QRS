module

public import CriticalQuerySupercriticalWarningEdge
@[expose] public section

/-! Prefix-locality of the finite warning queries: unread rows outside
the relevant radius cannot change either the vertex or the planted-edge
survival report. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def nativePeelExpand (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset V :=
  S∪S.biUnion (nativePeelNeighbours G)

def nativePeelBall (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) (S : Finset V) : Finset V :=
  (nativePeelExpand G)^[t] S

theorem native_peel_ball_contains (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) (S : Finset V) :
    S⊆nativePeelBall G t S := by
  induction t with
  | zero => exact fun _ h=>h
  | succ t ih =>
    unfold nativePeelBall at *
    rw [Function.iterate_succ_apply']
    exact ih.trans subset_union_left

theorem native_peel_ball_expand (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) (S : Finset V) :
    nativePeelBall G t (nativePeelExpand G S)=nativePeelBall G (t+1) S := by
  unfold nativePeelBall
  rw [Function.iterate_succ_apply]

set_option maxHeartbeats 3200000 in
theorem native_peel_warning_congr_ball (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (d t : ℕ) (S : Finset V) (u v : V) (hu : u∈S)
    (hRow : ∀ x∈nativePeelBall G t S,∀ y,G.Adj x y↔H.Adj x y) :
    nativePeelWarning G d (t+1) u v=nativePeelWarning H d (t+1) u v := by
  induction t generalizing S u v with
  | zero =>
    have hN : nativePeelNeighbours G u=nativePeelNeighbours H u := by
      ext y
      simp only [nativePeelNeighbours,mem_filter,mem_univ,true_and]
      exact hRow u hu y
    simp [nativePeelWarning,hN]
  | succ t ih =>
    have hN : nativePeelNeighbours G u=nativePeelNeighbours H u := by
      ext y
      simp only [nativePeelNeighbours,mem_filter,mem_univ,true_and]
      exact hRow u (native_peel_ball_contains G (t+1) S hu) y
    have hRow' : ∀ x∈nativePeelBall G t (nativePeelExpand G S),∀ y,G.Adj x y↔H.Adj x y := by
      rwa [native_peel_ball_expand]
    have hE : (((nativePeelNeighbours G u).erase v).filter
        (fun w=>nativePeelWarning G d (t+1) w u=true))=
        (((nativePeelNeighbours H u).erase v).filter
        (fun w=>nativePeelWarning H d (t+1) w u=true)) := by
      rw [←hN]
      apply filter_congr
      intro w hw
      have hw' : w∈nativePeelExpand G S :=
        mem_union_right _ (mem_biUnion.mpr ⟨u,hu,(mem_erase.mp hw).2⟩)
      rw [ih (nativePeelExpand G S) w u hw' hRow']
    change decide (d-1≤(((nativePeelNeighbours G u).erase v).filter
        (fun w=>nativePeelWarning G d (t+1) w u=true)).card)=
      decide (d-1≤(((nativePeelNeighbours H u).erase v).filter
        (fun w=>nativePeelWarning H d (t+1) w u=true)).card)
    rw [hE]

theorem native_peel_vertex_survival_congr_ball (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (d t : ℕ) (S : Finset V) (u : V) (hu : u∈S)
    (hRow : ∀ x∈nativePeelBall G t S,∀ y,G.Adj x y↔H.Adj x y) :
    u∈nativeParallelPeel G d (t+1)↔u∈nativeParallelPeel H d (t+1) := by
  rw [←native_warning_survivors_eq_parallel_peeling,←native_warning_survivors_eq_parallel_peeling]
  have hN : nativePeelNeighbours G u=nativePeelNeighbours H u := by
    ext y
    simp only [nativePeelNeighbours,mem_filter,mem_univ,true_and]
    exact hRow u (native_peel_ball_contains G t S hu) y
  have hE : ((nativePeelNeighbours G u).filter (fun w=>nativePeelWarning G d t w u=true))=
      ((nativePeelNeighbours H u).filter (fun w=>nativePeelWarning H d t w u=true)) := by
    rw [←hN]
    apply filter_congr
    intro w hw
    have hw' : w∈nativePeelExpand G S := mem_union_right _ (mem_biUnion.mpr ⟨u,hu,hw⟩)
    cases t with
    | zero => rfl
    | succ t =>
      have hRow' : ∀ x∈nativePeelBall G t (nativePeelExpand G S),∀ y,G.Adj x y↔H.Adj x y := by
        rwa [native_peel_ball_expand]
      rw [native_peel_warning_congr_ball G H d t (nativePeelExpand G S) w u hw' hRow']
  simp only [nativeWarningSurvivors,mem_filter,mem_univ,true_and,hE]

#print axioms native_peel_warning_congr_ball
#print axioms native_peel_vertex_survival_congr_ball
end
end JSP960.CriticalQuery.FixedSample

