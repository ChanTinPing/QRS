module

public import ERFreshTarget
public import ERGraphLog
public import Response.SATGraph.CountLaw
@[expose] public section

/-! Relabel the iid requests without changing the order experiment.
For each fixed prefix, the real public record is read from the ordinary
graph law, including its uniform fallback. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool Response.Observation
open scoped Classical Topology

variable {A S I J : Type} [Fintype A] [Fintype S] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {rev : A → A} {k n l t h : ℕ}

theorem iid_order_reindex (e : I ≃ J) (p : Probe.Law A) (hr : Function.Involutive rev)
    (w : S → A) (f : Graph S → ℝ) :
    avg (iid p I) (fun r => orderRead hr w r f) =
      avg (iid p J) (fun r => orderRead hr w r f) := by
  rw [iid_reindex e]
  apply congrArg (avg _)
  funext r
  exact order_reindex (Equiv.refl S) e (v:=w) (w:=w) (r:=r) (s:=r ∘ e.symm)
    (fun _ => rfl) (fun i => by simp) hr f

variable [Nonempty A] [Nonempty (Slots (n*B l))]

theorem pin_display (rev : A → A) (w : History l A k n h)
    (F : FullLog l A n t → ℝ) :
    avg (pinKernel rev h n t w) (fun o => F (displayLog o)) =
      avg (graphLaw h rev (labels w.1) w.2) (fun g => publicRead F w.1 (toGraph g)) := by
  rw [pinKernel,wire,avg_joint,visibleGraph,avg_push]
  simp only [asks_same,questions,
    dite_eq_left (inferInstance : Nonempty (Slots (n*B l) × A)),pinDraw_eq,
    avg_push,displayLog,publicRead]

theorem order_display (hr : Function.Involutive rev) (w : History l A k n h)
    (good : Prop) (fits : good → Nonempty (BlankOrder rev (labels w.1) w.2))
    {c : ℝ} (hc : 0 ≤ c) (F : FullLog l A n t → ℝ) (hf : IsShort fullCode c F) :
    orderRead hr (labels w.1) w.2 (publicRead F w.1) ≤
      avg (pinKernel rev h n t w) (fun o => F (displayLog o)) +
        (if good then 0 else 1) * (Fintype.card (Digits l A n t)*c) := by
  rw [pin_display,orderRead,graphLaw]
  by_cases ok : Nonempty (BlankOrder rev (labels w.1) w.2)
  · simp only [dite_eq_left ok,avg_push,order_graph hr]
    exact le_add_of_nonneg_right (by split <;> positivity)
  rw [dite_eq_right ok,dite_eq_right ok,ite_eq_right (mt fits ok),one_mul]
  let q := Probe.uniform (ObservedPairs (n*B l) h)
  rw [← avg_const q (publicRead F w.1 _),← avg_const q ((Fintype.card (Digits l A n t):ℝ)*c),← Probe.add]
  apply Probe.mono
  intro g
  rw [publicRead,publicRead,← avg_const (pinDraw (labels w.1) t) ((Fintype.card (Digits l A n t):ℝ)*c),← Probe.add]
  exact Probe.mono _ fun _ => full_range hc hf _ _

#print axioms order_display
end Response.ERLower.Macro
