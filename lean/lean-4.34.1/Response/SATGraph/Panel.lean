module

public import Response.SATGraph.Perspective
public import Response.SATGraph.Unpin
@[expose] public section

/-!
# A common observable of two empirical report laws

The sample spaces can have different sizes and no common enumeration.
Tests use one side at a time, with an arbitrary bounded Lipschitz
multiplier on the pair. No relation between the two index orderings
is part of the observable.
-/

open scoped Classical
open Finset Response.ER Response.ER.Probe Response.ER.Pins
noncomputable section
namespace Response.SATGraph

variable {A I W : Type} [Fintype A] [Fintype I] [Fintype W]

theorem push_cost (p q : Probe.Law W) (f : W → A) :
    ∑ a, |(push p f).w a - (push q f).w a| ≤ ∑ w, |p.w w - q.w w| := by
  refine le_trans (b:=∑ a, ∑ w, |p.w w - q.w w| * (atom (f w)).w a) ?_ ?_
  · refine sum_le_sum (fun a _ => ?_)
    simp only [push,mix,avg,← sum_sub_distrib,← sub_mul]
    refine (abs_sum_le_sum_abs _ _).trans_eq ?_
    exact sum_congr rfl fun w _ => by rw [abs_mul,abs_of_nonneg ((atom (f w)).nonneg _)]
  · rw [sum_comm]
    simp only [← mul_sum,Probe.Law.total,mul_one,le_refl]

structure Panel (A : Type) [Fintype A] where
  I : Type
  [fin : Fintype I]
  pool : Bool → Probe.Law I
  rows : Bool → I → Probe.Law A

attribute [instance] Panel.fin

namespace Panel

def read (P : Panel A) (s : Bool) (f : Probe.Law A → ℝ) :=
  avg (P.pool s) fun i => f (P.rows s i)

def common (q : Probe.Law I) (w : Bool → I → Probe.Law A) : Panel A where
  I := I
  pool _ := q
  rows := w

def Near (P Q : Panel A) (ε : ℝ) : Prop :=
  ∀ s (f : Probe.Law A → ℝ) (C : ℝ), 0 ≤ C → (∀ x, |f x| ≤ C) →
    (∀ x y, |f x - f y| ≤ C * ∑ a, |x.w a - y.w a|) →
    |P.read s f - Q.read s f| ≤ C * ε

theorem Near.symm {P Q : Panel A} {ε : ℝ} (h : P.Near Q ε) : Q.Near P ε := by
  intro s f C hc hb hl
  rw [abs_sub_comm]
  exact h s f C hc hb hl

theorem Near.trans {P Q R : Panel A} {ε η : ℝ}
    (h : P.Near Q ε) (k : Q.Near R η) : P.Near R (ε+η) := by
  intro s f C hc hb hl
  rw [mul_add]
  exact (abs_sub_le _ (Q.read s f) _).trans (add_le_add (h s f C hc hb hl) (k s f C hc hb hl))

theorem near_rows (q : Bool → Probe.Law I) (p r : Bool → I → Probe.Law A)
    {ε : ℝ} (h : ∀ s, avg (q s) (fun i => ∑ a, |(p s i).w a - (r s i).w a|) ≤ ε) :
    Near (A:=A) { I := I, pool := q, rows := p } { I := I, pool := q, rows := r } ε := by
  intro s f C hc _ hl
  unfold read
  refine (abs_avg_sub _ _ _).trans ((Probe.mono (q s) (fun i => hl (p s i) (r s i))).trans ?_)
  rw [Probe.scale]
  exact mul_le_mul_of_nonneg_left (h s) hc

structure Sensor (A : Type) [Fintype A] where
  val : Panel A → ℝ
  cap : ℝ
  nn : 0 ≤ cap
  bound : ∀ p, |val p| ≤ cap
  shift : ∀ p q ε, p.Near q ε → |val p - val q| ≤ cap * ε

def stat (s : Bool) (f : UnitTest A) : Sensor A where
  val P := P.read s fun x => f.val x.w
  cap := 1
  nn := zero_le_one
  bound P := abs_avg_bound _ (fun _ => f.bounded _)
  shift P Q ε h := h s _ _ zero_le_one (fun _ => f.bounded _)
    (fun x y => by rw [one_mul]; exact f.lip _ _)

end Panel

end Response.SATGraph
