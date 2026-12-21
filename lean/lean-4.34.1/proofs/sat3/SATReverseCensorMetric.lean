module

public import SATReverseMaskKernelInvariance
@[expose] public section

/-! The relation remembers the actual address, not merely a common
number of initial levels. A whole entering variable can be hidden at
the empty address, and a pair at a one-digit address. -/
noncomputable section
open scoped Classical
open MeasureTheory Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

inductive Censored : (n : ℕ) → List RouteDigit → BareShape n → BareShape n → Prop where
  | same {n} (v : List RouteDigit) (x : BareShape n) : Censored n v x x
  | even {k d} {v : List RouteDigit} {x y : BareShape (k+d)}
      (hv : v.length=2*d) (h : evenMasked k d v x y) : Censored (k+d) v x y
  | odd {k d} {v : List RouteDigit} {x y : BareShape (k+(d+1))}
      (hv : v.length=2*d+1) (h : oddMasked k d v x y) : Censored (k+(d+1)) v x y

theorem Censored.blind {n : ℕ} {v : List RouteDigit} {x y : BareShape n}
    (h : Censored n v x y) :
    ((menuAt n v.length).2.read x v).law=((menuAt n v.length).2.read y v).law := by
  cases h with
  | same => rfl
  | even hv h => rw [hv]; exact evenMasked_kernel h
  | odd hv h => rw [hv]; exact oddMasked_kernel h

theorem Censored.all (n : ℕ) (x y : BareShape n) : Censored n [] x y := by
  refine Censored.even (k:=n) (d:=0) rfl ⟨(),fun _=>x,fun _=>y,rfl,rfl,?_⟩
  intro j hj
  exact False.elim (hj rfl)

theorem Censored.exhausted {n : ℕ} {v : List RouteDigit} {x y : BareShape n}
    (h : Censored n v x y) (hl : 2*n≤v.length) : x=y := by
  cases h with
  | same => rfl
  | @even k d v x y hv he =>
    have hk : k=0 := by omega
    subst k
    obtain ⟨s,u,w,rfl,rfl,_⟩ := he
    have huw : u=w := by
      funext j
      exact (Subsingleton.elim (α:=Unit) (u j) (w j))
    rw [huw]
  | odd hv _ => omega

#print axioms Censored.blind
#print axioms Censored.exhausted
end Response.SATModel.ReverseReport
