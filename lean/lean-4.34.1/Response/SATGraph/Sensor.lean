module

public import Response.SATGraph.Predictor
@[expose] public section

/-!
# Multipliers and residual tests of an empirical panel
-/
open scoped Classical
open Finset Response.ER Response.ER.Probe Response.ER.Pins
noncomputable section
namespace Response.SATGraph

namespace Panel.Sensor
variable {A I : Type} [Fintype A] [Fintype I]

def mean (q : Probe.Law I) (f : I → Panel A → ℝ) (C : ℝ) (hc : 0 ≤ C)
    (hb : ∀ i P, |f i P| ≤ C)
    (hl : ∀ i P Q ε, P.Near Q ε → |f i P-f i Q| ≤ C*ε) : Sensor A where
  val P := avg q (fun i => f i P)
  cap := C
  nn := hc
  bound P := abs_avg_bound _ (fun i => hb i P)
  shift P Q ε h := (abs_avg_sub _ _ _).trans
    ((Probe.mono q (fun i => hl i P Q ε h)).trans_eq (avg_const _ _))

def product (F G : Sensor A) : Sensor A where
  val P := F.val P * G.val P
  cap := 2*F.cap*G.cap
  nn := mul_nonneg (mul_nonneg (by norm_num) F.nn) G.nn
  bound P := by
    rw [abs_mul]
    refine (mul_le_mul (F.bound _) (G.bound _) (abs_nonneg _) F.nn).trans ?_
    nlinarith [mul_nonneg F.nn G.nn]
  shift P Q ε h := by
    rw [show F.val P * G.val P - F.val Q * G.val Q =
      (F.val P - F.val Q)*G.val P + F.val Q*(G.val P - G.val Q) from by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact (add_le_add (mul_le_mul (F.shift _ _ _ h) (G.bound _)
      (abs_nonneg _) (mul_nonneg F.nn h.nn))
      (mul_le_mul (F.bound _) (G.shift _ _ _ h) (abs_nonneg _) F.nn)).trans_eq (by ring)

def difference (F G : Sensor A) : Sensor A where
  val P := F.val P - G.val P
  cap := F.cap+G.cap
  nn := add_nonneg F.nn G.nn
  bound P := (abs_sub _ _).trans (add_le_add (F.bound _) (G.bound _))
  shift P Q ε h := by
    rw [sub_sub_sub_comm,add_mul]
    exact (abs_sub _ _).trans (add_le_add (F.shift _ _ _ h) (G.shift _ _ _ h))

end Panel.Sensor

def UnitTest.constant (A : Type) [Fintype A] : UnitTest A where
  val _ := 1
  bounded _ := by simp
  lip _ _ := by rw [sub_self,abs_zero]; exact sum_nonneg fun _ _ => abs_nonneg _


end Response.SATGraph
