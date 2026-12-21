module

public import Response.SATGraph.Panel
public import Response.SATGraph.Smoothed
public import Response.SATGraph.Occupancy
@[expose] public section

/-!
# An ordered tuple sampled from the empirical panel

The two sides may even be indexed differently. Draws are independent
*conditional on the same pair of panels*. No law across panels has
been factored.
-/
open scoped Classical
open Finset Response.ER Response.ER.Probe Response.ER.Pins
noncomputable section
namespace Response.SATGraph

namespace Panel
variable {A I : Type} [Fintype A] [Fintype I] {k : ℕ} {C ε : ℝ}

abbrev Tray (A : Type) [Fintype A] (k : ℕ) := Fin k → Probe.Law A

def prepend (x : Probe.Law A) (v : Tray A k) : Tray A (k+1) :=
  Fin.cons x v

def dist (u v : Tray A k) := ∑ i, ∑ a, |(u i).w a-(v i).w a|

theorem prepend_dist (x y : Probe.Law A) (u v : Tray A k) :
    dist (prepend x u) (prepend y v) = ∑ a, |x.w a-y.w a| + dist u v := by
  rw [dist,Fin.sum_univ_succ]
  simp only [prepend,Fin.cons_zero,Fin.cons_succ,dist]

def draw (P : Panel A) : (k : ℕ) → (Fin k → Bool) → (Tray A k → ℝ) → ℝ
  | 0, _, f => f Fin.elim0
  | n+1, s, f => P.read (s 0) (fun x => P.draw n (s ∘ Fin.succ) (fun v => f (prepend x v)))

theorem draw_bound (P : Panel A) (s : Fin k → Bool) (f : Tray A k → ℝ) (hf : ∀ v, |f v| ≤ C) :
    |P.draw k s f| ≤ C := by
  induction k with
  | zero => exact hf _
  | succ n ih =>
    rw [draw]
    exact abs_avg_bound _ fun _ => ih _ _ (fun _ => hf _)

theorem draw_gap (P : Panel A) (s : Fin k → Bool) (f g : Tray A k → ℝ)
    (hf : ∀ v, |f v-g v| ≤ C) :
    |P.draw k s f - P.draw k s g| ≤ C := by
  induction k with
  | zero => exact hf _
  | succ n ih =>
    rw [draw,draw,read,read]
    refine (abs_avg_sub _ _ _).trans ((Probe.mono _ (g:=fun _ => C) ?_).trans_eq (avg_const _ _))
    exact fun _ => ih _ _ _ (fun _ => hf _)

theorem draw_near (P Q : Panel A) (h : P.Near Q ε)
    (s : Fin k → Bool) (f : Tray A k → ℝ) (hc : 0 ≤ C)
    (hf : ∀ v, |f v| ≤ C) (hl : ∀ u v, |f u-f v| ≤ C*dist u v) :
    |P.draw k s f - Q.draw k s f| ≤ (k*C)*ε := by
  induction k with
  | zero => simp [draw]
  | succ n ih =>
    let g := fun (V : Panel A) (x : Probe.Law A) =>
      V.draw n (s ∘ Fin.succ) (fun v => f (prepend x v))
    have h1 : |P.read (s 0) (g P) - Q.read (s 0) (g P)| ≤ C*ε := by
      refine h _ _ _ hc (fun _ => draw_bound _ _ _ (fun _ => hf _)) ?_
      intro x y
      apply draw_gap
      intro v
      simpa [prepend_dist,show dist v v=0 by simp [dist]] using hl (prepend x v) (prepend y v)
    have h2 : |Q.read (s 0) (g P) - Q.read (s 0) (g Q)| ≤ (n*C)*ε := by
      rw [read,read]
      refine (abs_avg_sub _ _ _).trans ((Probe.mono _ (g:=fun _ => (n*C)*ε) ?_).trans_eq (avg_const _ _))
      intro i
      apply ih _ _ (fun _ => hf _)
      intro u v
      simpa [prepend_dist] using hl (prepend (Q.rows (s 0) i) u) (prepend (Q.rows (s 0) i) v)
    rw [draw,draw]
    exact (abs_sub_le _ _ _).trans ((add_le_add h1 h2).trans_eq (by push_cast; ring))

theorem draw_common (q : Probe.Law I) (w : Bool → I → Probe.Law A)
    (s : Fin k → Bool) (f : Tray A k → ℝ) :
    (common q w).draw k s f =
      avg (iid q (Fin k)) (fun j => f (fun i => w (s i) (j i))) := by
  induction k with
  | zero =>
    rw [draw]
    symm
    refine Eq.trans ?_ (avg_const (iid q (Fin 0)) (f Fin.elim0))
    apply congrArg (avg _)
    funext j
    exact congrArg f (funext fun i => Fin.elim0 i)
  | succ n ih =>
    rw [draw,iid_cons]
    change avg q (fun i => (common q w).draw n (s ∘ Fin.succ)
      (fun v => f (prepend (w (s 0) i) v))) = _
    apply congrArg (avg q)
    funext i
    rw [ih]
    apply congrArg (avg _)
    funext j
    apply congrArg f
    funext u
    cases u using Fin.cases <;> simp [prepend]
end Panel

end Response.SATGraph
