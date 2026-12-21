module

public import Response.SATGraph.Packet
@[expose] public section

/-!
# A bounded test of the missing letter, without a posterior denominator

A fresh hidden word has one distinguished letter. The public tuple seen
at the other letters tilts its law by a nonnegative likelihood vector.
Charge the test times the mass of the tuple. This perspective is
Lipschitz in the *joint* law, uniformly down to impossible observations.
-/

open scoped Classical
open Finset Response.ER Response.ER.Probe Response.ER.Pins
noncomputable section
namespace Response.SATGraph

variable {A U X : Type} [Fintype A] [Fintype U] [Fintype X]

structure UnitTest (A : Type) [Fintype A] where
  val : (A → ℝ) → ℝ
  bounded : ∀ x, |val x| ≤ 1
  lip : ∀ x y, |val x - val y| ≤ ∑ a, |x a - y a|

namespace UnitTest

variable (f : UnitTest A) (q : Probe.Law U) (g : U → A)

/-- The test seen from the reference experiment, omitting any null row. -/
def project (L : U → ℝ) :=
  avg q L * f.val (fun a => avg q (fun u => L u * (atom (g u)).w a) / avg q L)

theorem project_size (L : U → ℝ) :
    |f.project q g L| ≤ |avg q L| := by
  rw [project,abs_mul]
  exact (mul_le_mul_of_nonneg_left (f.bounded _) (abs_nonneg _)).trans_eq (mul_one _)

theorem project_lip {L R : U → ℝ} (hl : ∀ u, 0 ≤ L u) (hr : ∀ u, 0 ≤ R u) :
    |f.project q g L - f.project q g R| ≤ 3 * avg q (fun u => |L u - R u|) := by
  let J (l : U → ℝ) (a : A) := avg q (fun u => l u * (atom (g u)).w a)
  let z (l : U → ℝ) (a : A) := J l a / avg q l
  have dl := Probe.nonneg q hl
  have dr := Probe.nonneg q hr
  have da := abs_avg_sub q L R
  have dn := Probe.nonneg q (fun u => abs_nonneg (L u - R u))
  rcases dl.eq_or_lt with ell|ell
  · refine (abs_sub _ _).trans ((add_le_add (f.project_size q g L) (f.project_size q g R)).trans ?_)
    rw [← ell,abs_zero,zero_add]
    rw [← ell,zero_sub,abs_neg] at da
    linarith
  rcases dr.eq_or_lt with err|err
  · refine (abs_sub _ _).trans ((add_le_add (f.project_size q g L) (f.project_size q g R)).trans ?_)
    rw [← err,abs_zero,add_zero]
    rw [← err,sub_zero] at da
    linarith
  have hJ : ∑ a, |J L a - J R a| ≤ avg q (fun u => |L u - R u|) := by
    have w := sum_le_sum (s:=univ) fun a (_ : a ∈ univ) => abs_avg_sub q
      (fun u => L u * (atom (g u)).w a) (fun u => R u * (atom (g u)).w a)
    refine w.trans ?_
    rw [← avg_sum]
    refine Probe.mono q fun u => le_of_eq ?_
    simp only [← sub_mul,abs_mul,abs_of_nonneg ((atom (g u)).nonneg _),← mul_sum,
      Probe.Law.total,mul_one]
  have hz : ∑ a, |z R a| = 1 := by
    have hz' (a) : 0 ≤ z R a := div_nonneg
      (Probe.nonneg q (fun u => mul_nonneg (hr u) ((atom _).nonneg _))) dr
    simp only [abs_of_nonneg (hz' _),z,J,← sum_div,← avg_sum,← mul_sum,Probe.Law.total,mul_one]
    exact div_self err.ne'
  have df : avg q L * |f.val (z L) - f.val (z R)| ≤
      avg q (fun u => |L u - R u|) + |avg q L - avg q R| := by
    refine (mul_le_mul_of_nonneg_left (f.lip (z L) (z R)) dl).trans ?_
    rw [mul_sum]
    refine le_trans (b := ∑ a, (|J L a - J R a| + |avg q L - avg q R| * |z R a|)) ?_ ?_
    · refine sum_le_sum fun a _ => ?_
      rw [← abs_of_nonneg dl,← abs_mul,← abs_mul]
      have e : avg q L * (z L a - z R a) =
          (J L a - J R a) - (avg q L - avg q R) * z R a := by
        rw [mul_sub,sub_mul]
        simp only [z,mul_div_cancel₀ _ ell.ne',mul_div_cancel₀ _ err.ne']
        ring
      rw [e,abs_of_nonneg dl]
      exact abs_sub (J L a - J R a) ((avg q L - avg q R) * z R a)
    · rw [sum_add_distrib,← mul_sum,hz,mul_one]
      exact add_le_add_left hJ _
  change |avg q L * f.val (z L) - avg q R * f.val (z R)| ≤ _
  refine (abs_sub_le _ (avg q L * f.val (z R)) _).trans ?_
  rw [← mul_sub,← sub_mul,abs_mul,abs_mul,abs_of_nonneg dl]
  have h := mul_le_mul_of_nonneg_left (f.bounded (z R)) (abs_nonneg (avg q L - avg q R))
  linarith

theorem project_bayes (K : U → Probe.Law X) (p : Probe.Law X) (x : X) :
    f.project q g (fun u => likelihood (K u) p x) =
      likelihood (mix q K) p x * f.val (push (posterior q K x) g).w := by
  rw [project,← likelihood_mix]
  by_cases hs : likelihood (mix q K) p x = 0
  · simp [hs]
  congr 2
  funext a
  apply (div_eq_iff hs).mpr
  have h := congrArg (fun z => z / p.w x)
    (posterior_avg q K x (fun u => (atom (g u)).w a))
  change _ = avg (posterior q K x) (fun u => (atom (g u)).w a) * _
  rw [mul_comm,likelihood,div_mul_eq_mul_div,h]
  simp only [avg,likelihood,sum_div,div_mul_eq_mul_div,mul_div_assoc]

theorem projected (K : U → Probe.Law X) (p : Probe.Law X) (hp : Dominated (mix q K) p) :
    avg (mix q K) (fun x => f.val (push (posterior q K x) g).w) =
      avg p (fun x => f.project q g (fun u => likelihood (K u) p x)) := by
  simp only [f.project_bayes]
  exact (avg_change hp _).symm

end UnitTest

end Response.SATGraph
