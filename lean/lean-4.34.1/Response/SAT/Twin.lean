module

public import Response.SAT.Remove
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.SAT.Reflection
open ER (Law)

structure Twin where
  l : ChannelLaw
  r : ChannelLaw
  sl : SafeArm l
  sr : SafeArm r

def Twin.law (a : Twin) := coupled a.l a.r
instance (a : Twin) : IsProbabilityMeasure a.law := coupled_prob _ _
theorem Twin.sound (a : Twin) : Sound a.law := Reflection.sound a.sl a.sr

def Same (a b : Twin) := ∃ ρ σ : Law,
    Calibrated ρ a.l ∧ Calibrated σ a.r ∧ Calibrated ρ b.l ∧ Calibrated σ b.r

theorem Same.cancel {a b : Twin} (h : Same a b) (x : Twin) :
    marginal x.law a.law = marginal x.law b.law := by
  obtain ⟨_,_,ha,hb,hc,hd⟩ := h
  exact erase x.sound ha hb hc hd a.sound b.sound

def double (a b : Twin) := seriesFee (merge a.l b.r) (merge a.r b.l)

theorem double_eq (a b : Twin) :
    double a b = energy a.law b.law + marginal a.law b.law + marginal b.law a.law :=
  split_bill a.sl a.sr b.sl b.sr

def varied (a b c d : Twin) := double a c - double a d - double b c + double b d

theorem vary {a b c d : Twin} (h : Same a b) (g : Same c d) :
    varied a b c d =
      energy a.law c.law - energy a.law d.law - energy b.law c.law + energy b.law d.law := by
  rw [varied,double_eq,double_eq,double_eq,double_eq,
    h.cancel c,h.cancel d,g.cancel a,g.cancel b]
  ring

structure Stamp where
  first : Twin
  last : Twin
  same : Same first last

def positive (a b : Stamp) := varied a.first a.last b.first b.last

def chosen (a : Stamp) (i : Bool) := if i then a.first else a.last
def laws (a : Bool → Stamp) (p : Bool × Bool) := (chosen (a p.1) p.2).law
instance (a : Bool → Stamp) (p : Bool × Bool) : IsProbabilityMeasure (laws a p) :=
  inferInstanceAs (IsProbabilityMeasure (chosen (a p.1) p.2).law)

def sign (d : ℝ) (p : Bool × Bool) := if p.2 then d else -d

theorem marked_eq (a b : Bool → Stamp) (d : ℝ) :
    marked (sign d) (sign d) (laws a) (laws b) =
      d^2 * ∑ i, ∑ j, positive (a i) (b j) := by
  simp only [marked,Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [positive,vary (a i).same (b j).same]
  simp only [Fintype.sum_bool,sign,laws,chosen,ite_true,Bool.false_eq_true,ite_false]
  ring
end Response.SAT.Reflection
