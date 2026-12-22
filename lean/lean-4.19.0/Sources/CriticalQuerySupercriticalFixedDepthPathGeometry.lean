module

public import CriticalQuerySupercriticalWarningLocal
public import Mathlib.Combinatorics.SimpleGraph.Paths
@[expose] public section

/-! A finite-radius ball has a certificate with distinct vertex labels
and no more exposed edges than the radius. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem native_peel_ball_walk (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (t : ℕ) (v : V) (hv : v∈nativePeelBall G t S) :
    ∃ u∈S,∃ w : G.Walk u v,w.length≤t := by
  induction t generalizing v with
  | zero => exact ⟨v,hv,SimpleGraph.Walk.nil,le_rfl⟩
  | succ t ih =>
    rw [nativePeelBall,Function.iterate_succ_apply'] at hv
    change v∈nativePeelExpand G (nativePeelBall G t S) at hv
    rcases mem_union.mp hv with hV | hN
    · obtain ⟨u,hu,w,hw⟩ := ih v hV
      exact ⟨u,hu,w,hw.trans (Nat.le_succ _)⟩
    · obtain ⟨u,hu,huv⟩ := mem_biUnion.mp hN
      obtain ⟨z,hz,w,hw⟩ := ih u hu
      have hAdj : G.Adj u v := (mem_filter.mp huv).2
      let w' := w.append (SimpleGraph.Walk.cons hAdj SimpleGraph.Walk.nil)
      exact ⟨z,hz,w',by simpa [w'] using Nat.succ_le_succ hw⟩

theorem native_peel_ball_simple_path (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (t : ℕ) (v : V) (hv : v∈nativePeelBall G t S) :
    ∃ u∈S,∃ w : G.Walk u v,w.IsPath∧w.length≤t := by
  obtain ⟨u,hu,w,hw⟩ := native_peel_ball_walk G S t v hv
  exact ⟨u,hu,w.bypass,w.bypass_isPath,w.length_bypass_le_length.trans hw⟩

theorem native_peel_ball_label_path (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (t : ℕ) (v : V) (hv : v∈nativePeelBall G t S) :
    ∃ j≤t,∃ u∈S,∃ e : Fin (j+1)↪V,
        e 0=u ∧ e (Fin.last j)=v ∧ ∀ i : Fin j,G.Adj (e i.castSucc) (e i.succ) := by
  obtain ⟨u,hu,w,hpath,hL⟩ := native_peel_ball_simple_path G S t v hv
  let j := w.length
  let e : Fin (j+1)↪V :=
    ⟨fun i=>w.getVert i.val,fun i k hh=>Fin.ext
      (hpath.getVert_injOn (Nat.lt_succ_iff.mp i.isLt) (Nat.lt_succ_iff.mp k.isLt) hh)⟩
  refine ⟨j,hL,u,hu,e,?_,?_,?_⟩
  · exact w.getVert_zero
  · exact w.getVert_length
  · intro i
    exact w.adj_getVert_succ i.isLt

#print axioms native_peel_ball_label_path
end
end JSP960.CriticalQuery.FixedSample

