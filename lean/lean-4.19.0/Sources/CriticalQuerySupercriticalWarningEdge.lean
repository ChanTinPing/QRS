module

public import CriticalQuerySupercriticalWarningPeel
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem native_warning_messages_give_survivor (G : SimpleGraph V) [DecidableRel G.Adj] (d t : ℕ)
    (u v : V) (huv : G.Adj u v)
    (hU : nativePeelWarning G d t u v=true)
    (hV : nativePeelWarning G d t v u=true) :
    u∈nativeWarningSurvivors G d t := by
  cases t with
  | zero => exact mem_univ _
  | succ t =>
    let F := (nativePeelNeighbours G u).filter (fun w=>nativePeelWarning G d t w u=true)
    have hIn : v∈F := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,huv⟩,
      native_peel_warning_decreasing G d t v u hV⟩
    have he : (((nativePeelNeighbours G u).erase v).filter (fun w=>nativePeelWarning G d t w u=true))=
      F.erase v := by ext w; simp [F,and_assoc,and_left_comm]
    have hD := of_decide_eq_true hU
    change d-1≤(((nativePeelNeighbours G u).erase v).filter (fun w=>nativePeelWarning G d t w u=true)).card at hD
    rw [he] at hD
    have hC := card_erase_add_one hIn
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    change d≤F.card
    omega

theorem native_parallel_peel_edge_warning_exact (G : SimpleGraph V) [DecidableRel G.Adj] (d t : ℕ)
    (u v : V) (huv : G.Adj u v) :
    (u∈nativeParallelPeel G d t ∧ v∈nativeParallelPeel G d t) ↔
      (nativePeelWarning G d t u v=true ∧ nativePeelWarning G d t v u=true) := by
  rw [←native_warning_survivors_eq_parallel_peeling]
  exact ⟨fun h=>⟨native_warning_surviving_vertex_sends G d t u v h.1,
      native_warning_surviving_vertex_sends G d t v u h.2⟩,
    fun h=>⟨native_warning_messages_give_survivor G d t u v huv h.1 h.2,
      native_warning_messages_give_survivor G d t v u huv.symm h.2 h.1⟩⟩

#print axioms native_parallel_peel_edge_warning_exact
end
end JSP960.CriticalQuery.FixedSample

