module

public import Response.SAT.MarkPrice
public import Response.SAT.Place
@[expose] public section
open MeasureTheory
noncomputable section
namespace Response.SAT.Green
open Reflection Observation
variable {a b c d p q : ℝ}

set_option maxHeartbeats 1500000 in
theorem Marks.bill (h : Marks p q a b c d) (w : ℝ) :
    (∫ z, density p q a b c d z / w ∂samples) =
      double p q (fun x y => (logCost (plane a b c d x y) + (1-plane a b c d x y))/w) := by
  rw [integral_div,h.2]
  unfold double gap plane
  ring

structure Coeff where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

def model (i : Bool) (x y : ℝ) : Coeff :=
  if i then ⟨0,y,x,-(y*x)⟩ else ⟨y,0,0,x*(1-y)⟩

def Coeff.eval (k : Coeff) := plane k.a k.b k.c k.d

theorem model_valid {x y : ℝ} (hx : x ∈ unit) (hy : y ∈ unit) (i : Bool)
    (hp : p ∈ unit) (hq : q ∈ unit) :
    let k := model i x y
    Marks p q k.a k.b k.c k.d := by
  cases i
  · exact same hx hy hp hq
  exact opposite hy hx hp hq

def planes (i : Bool) (s : State) := model i s.1.2.val s.2.2.val
def priors (i : Bool) (s : State) := model i s.1.1.val s.2.1.val

theorem bill_gate (i : Bool) (s t : State) :
    bill (gate i (s,t)) = (logCost ((planes i s).eval t.1.2.val t.2.2.val) +
      (1-(planes i s).eval t.1.2.val t.2.2.val)) / (priors i s).eval t.1.1.val t.2.1.val := by
  have he (r : State) : bill r = (logCost (applyVal alive (after r)) +
      (1-applyVal alive (after r))) / applyVal alive (before r) := by
    unfold bill adjusted
    rw [← closed,← closed,sub_sub_cancel]
  rw [he]
  have h₁ : applyVal alive (after (gate i (s,t))) = (planes i s).eval t.1.2.val t.2.2.val := by
    cases i <;> simp only [gate,Bool.false_eq_true,ite_true,ite_false,applyVal,alive,after,
      back,stacked,pairWith,mult,W,planes,model,Coeff.eval,plane] <;> ring
  have h₂ : applyVal alive (before (gate i (s,t))) = (priors i s).eval t.1.1.val t.2.1.val := by
    cases i <;> simp only [gate,Bool.false_eq_true,ite_true,ite_false,applyVal,alive,before,
      back,stacked,pairWith,mult,W,priors,model,Coeff.eval,plane] <;> ring
  rw [h₁,h₂]
end Response.SAT.Green
