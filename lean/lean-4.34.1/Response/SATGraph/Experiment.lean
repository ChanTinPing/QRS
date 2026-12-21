module

public import Response.SATGraph.Perspective
@[expose] public section

/-!
# Changing the experiment before computing a posterior statistic

The public record can include a graph, a random role, pin addresses,
answers and any auxiliary public types. The two experiments can be
realized using unrelated hidden random seeds. We require comparison
only after pushing to the common record and the hidden data to be tested.
-/

open scoped Classical
open Finset Response.ER Response.ER.Probe Response.ER.Pins
noncomputable section
namespace Response.SATGraph

variable {X W U V : Type} [Fintype X] [Fintype W] [Fintype U] [Fintype V]

structure Experiment (X W : Type) [Fintype X] [Fintype W] where
  visible : Probe.Law X
  conditional : X → Probe.Law W

namespace Experiment

def actual (q : Probe.Law U) (K : U → Probe.Law X) (g : X → U → W) :
    Experiment X W where
  visible := mix q K
  conditional x := push (posterior q K x) (g x)

variable (P Q : Experiment X W)
def pair := joint P.visible P.conditional

def evaluate (f : X → Probe.Law W → ℝ) := avg P.visible fun x => f x (P.conditional x)

theorem pair_actual (q : Probe.Law U) (K : U → Probe.Law X) (g : X → U → W)
    (f : X × W → ℝ) :
    avg (actual q K g).pair f = avg q (fun u => avg (K u) fun x => f (x,g x u)) := by
  rw [pair,avg_joint]
  simp only [actual,avg_push]
  conv_rhs => simp only [avg,mul_sum]; rw [sum_comm]
  rw [avg]
  refine sum_congr rfl fun x _ => ?_
  simpa only [avg,mul_assoc] using posterior_avg q K x (fun u => f (x,g x u))

def budget (δ : ℝ) := ∀ f : X × W → ℝ, (∀ z, |f z| ≤ 1) →
  |avg P.pair f - avg Q.pair f| ≤ δ

theorem expense {δ : ℝ} (h : P.budget Q δ) :
    ∑ x, ∑ w, |P.pair.w (x,w) - Q.pair.w (x,w)| ≤ δ := by
  let f (z : X × W) : ℝ := if Q.pair.w z ≤ P.pair.w z then 1 else -1
  have hf := h f (by intro z; unfold f; split <;> norm_num)
  rw [avg,avg,← sum_sub_distrib,Fintype.sum_prod_type] at hf
  refine le_trans ?_ (le_trans (le_abs_self _) hf)
  refine le_of_eq (sum_congr rfl fun x _ => sum_congr rfl fun w _ => ?_)
  dsimp only [f]
  split
  · rename_i e
    rw [abs_of_nonneg (sub_nonneg.mpr e)]
    ring
  · rename_i e
    rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge e))]
    ring

variable {M L δ : ℝ} {f : X → Probe.Law W → ℝ}
    (hb : ∀ x p, |f x p| ≤ M)
    (hl : ∀ x (p q : Probe.Law W), |f x p - f x q| ≤ L * ∑ a, |p.w a - q.w a|)

include hb hl in
theorem switch (h : P.budget Q δ) (hm : 0 ≤ M) (hL : 0 ≤ L) :
    |P.evaluate f - Q.evaluate f| ≤ (M+2*L)*δ := by
  have row (x : X) :
      |P.visible.w x * f x (P.conditional x) - Q.visible.w x * f x (Q.conditional x)| ≤
        (M + 2*L) * ∑ w, |P.pair.w (x,w) - Q.pair.w (x,w)| := by
    let p := P.visible.w x
    let q := Q.visible.w x
    let u := P.conditional x
    let v := Q.conditional x
    let d := ∑ a, |p*u.w a - q*v.w a|
    have e : |p-q| ≤ d := by
      have r := abs_sum_le_sum_abs (fun a => p*u.w a - q*v.w a) univ
      rwa [sum_sub_distrib,← mul_sum,← mul_sum,u.total,v.total,mul_one,mul_one] at r
    have gap : p * ∑ a, |u.w a - v.w a| ≤ d + |p-q| := by
      calc
        _ ≤ ∑ a, (|p*u.w a - q*v.w a| + |p-q| * v.w a) := by
          rw [mul_sum]
          apply sum_le_sum; intro a _
          have r := abs_sub_le (p*u.w a) (q*v.w a) (p*v.w a)
          rw [← mul_sub,abs_mul,abs_of_nonneg (P.visible.nonneg x),
            ← sub_mul,abs_mul (q-p),abs_of_nonneg (v.nonneg a),abs_sub_comm q p] at r
          exact r
        _ = _ := by rw [sum_add_distrib,← mul_sum,v.total,mul_one]
    change |p * f x u - q * f x v| ≤ (M+2*L)*d
    refine (abs_sub_le _ (p*f x v) _).trans ?_
    rw [← mul_sub,← sub_mul,abs_mul,abs_mul,abs_of_nonneg (P.visible.nonneg x)]
    have r := mul_le_mul_of_nonneg_left (hl x u v) (P.visible.nonneg x)
    refine (add_le_add r (mul_le_mul_of_nonneg_left (hb x v) (abs_nonneg (p-q)))).trans ?_
    rw [← mul_assoc,mul_comm p L,mul_assoc]
    nlinarith only [mul_le_mul_of_nonneg_left gap hL,
      mul_le_mul_of_nonneg_left e hL, mul_le_mul_of_nonneg_left e hm]
  have s := sum_le_sum (s:=univ) fun x _ => row x
  rw [← mul_sum] at s
  rw [evaluate,evaluate,avg,avg,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (s.trans
    (mul_le_mul_of_nonneg_left (expense P Q h) (by positivity)))

theorem push_budget {ν : Probe.Law U} {ξ : Probe.Law V}
    {K : U → Probe.Law X} {J : V → Probe.Law X} {a : X → U → W} {b : X → V → W}
    (h : ∀ g : X × W → ℝ, (∀ z, |g z| ≤ 1) →
      |avg ν (fun u => avg (K u) fun x => g (x,a x u)) -
       avg ξ (fun v => avg (J v) fun x => g (x,b x v))| ≤ δ) :
    (actual ν K a).budget (actual ξ J b) δ := by
  intro g hg
  rw [pair_actual,pair_actual]
  exact h g hg

end Experiment

end Response.SATGraph
