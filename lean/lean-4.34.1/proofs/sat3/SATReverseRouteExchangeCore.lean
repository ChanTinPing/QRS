module

public import SATReversePortSamplerCore
@[expose] public section

/-! Actual named route sums and reversal at a common socket, without
an independence assumption between the named descendants of a word. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open Set MeasureTheory ProbabilityTheory
open Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

variable {J : Type} [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J]

def WordPath.sideRoute {J : Type} {a b : J} : WordPath J a b→List Bool
  | .nil _ => []
  | .cons u p => u.side :: p.sideRoute

theorem WordPath.sideRoute_snoc {J : Type} {a b c : J} (p : WordPath J a b) (u : WordTurn J b c) :
    (p.snoc u).sideRoute=p.sideRoute++[u.side] := by
  induction p with
  | nil => rfl
  | cons v p ih =>
    change v.side::(p.snoc u).sideRoute=v.side::(p.sideRoute++[u.side])
    rw [ih]

theorem WordPath.sideRoute_reverse {J : Type} {a b : J} (p : WordPath J a b) :
    p.reverse.sideRoute=p.sideRoute.reverse := by
  induction p with
  | nil => rfl
  | cons u tail ih =>
    rw [WordPath.reverse,WordPath.sideRoute_snoc,ih]
    simp [WordPath.sideRoute, WordTurn.reverse]


abbrev RoutedFrom (a : J) (r : List Bool) :=
  {p : (Σ b : J,WordPath J a b) // p.2.sideRoute=r}

def routedNil (a : J) : RoutedFrom a [] := ⟨⟨a,.nil a⟩,rfl⟩

def routedConsEquiv (a : J) (s : Bool) (r : List Bool) :
    (Σ b : J,{u : WordTurn J a b // u.side=s}×RoutedFrom b r) ≃ RoutedFrom a (s::r) where
  toFun p := ⟨⟨p.2.2.val.1,.cons p.2.1.val p.2.2.val.2⟩,by
    change p.2.1.val.side::p.2.2.val.2.sideRoute=s::r
    rw [p.2.1.property,p.2.2.property]⟩
  invFun
    | ⟨⟨_,.nil _⟩,h⟩ => False.elim (by simp [WordPath.sideRoute] at h)
    | ⟨⟨c,.cons u p⟩,h⟩ => ⟨_,⟨u,(List.cons.inj h).1⟩,⟨⟨c,p⟩,(List.cons.inj h).2⟩⟩
  left_inv p := by rcases p with ⟨b,⟨u,hu⟩,⟨⟨c,p⟩,hp⟩⟩; rfl
  right_inv p := by
    rcases p with ⟨⟨b,p⟩,h⟩
    cases p with
    | nil => simp [WordPath.sideRoute] at h
    | cons u p => rfl

def routedNilEquiv (a : J) : RoutedFrom a [] ≃ Unit where
  toFun _ := ()
  invFun _ := routedNil a
  left_inv p := by
    rcases p with ⟨⟨b,p⟩,h⟩
    cases p with
    | nil => rfl
    | cons u p => simp [WordPath.sideRoute] at h
  right_inv _ := rfl

def actualRouteRead (W : ActualWordSides J) :
    (r : List Bool)→(a : J)→(∀ b,WordPath J a b→ℝ≥0∞)→ℝ≥0∞
  | [],a,C => C a (.nil a)
  | s::r,a,C =>
      ∫⁻ q,sendFromWord s (fun b u =>
        actualRouteRead W r b (fun c p=>C c (.cons u p))) q ∂markContinuation (W.law s) a

theorem actualRouteRead_sum (W : ActualWordSides J) (r : List Bool) (a : J)
    (C : ∀ b,WordPath J a b→ℝ≥0∞) :
    actualRouteRead W r a C =
      ∑' p : RoutedFrom a r,p.val.2.mass W * C p.val.1 p.val.2 := by
  induction r generalizing a with
  | nil =>
    rw [← (routedNilEquiv a).symm.tsum_eq]
    rw [tsum_fintype,Finset.univ_unique,Finset.sum_singleton]
    change C a (.nil a)=1*C a (.nil a)
    rw [one_mul]
  | cons s r ih =>
    rw [actualRouteRead,actualWordOnwardTurn_read]
    rw [← (routedConsEquiv a s r).tsum_eq]
    rw [(_root_.tsum_sigma' (α := ENNReal))]
    apply tsum_congr
    intro b
    rw [(_root_.tsum_prod' (α := ENNReal))]
    apply tsum_congr
    intro u
    rw [ih,← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro p
    change u.val.conditionalMass W*(p.val.2.mass W*C p.val.1 (.cons u.val p.val.2)) =
      (u.val.conditionalMass W*p.val.2.mass W)*C p.val.1 (.cons u.val p.val.2)
    rw [mul_assoc]

def routedFlip (r : List Bool) :
    (Σ a : J,RoutedFrom a r) ≃ (Σ b : J,RoutedFrom b r.reverse) where
  toFun p := ⟨p.2.val.1,⟨⟨p.1,p.2.val.2.reverse⟩,by
    rw [WordPath.sideRoute_reverse,p.2.property]⟩⟩
  invFun p := ⟨p.2.val.1,⟨⟨p.1,p.2.val.2.reverse⟩,by
    rw [WordPath.sideRoute_reverse,p.2.property,List.reverse_reverse]⟩⟩
  left_inv p := by
    rcases p with ⟨a,⟨⟨b,p⟩,h⟩⟩
    simp only [WordPath.reverse_reverse]
  right_inv p := by
    rcases p with ⟨b,⟨⟨a,p⟩,h⟩⟩
    simp only [WordPath.reverse_reverse]

theorem actualRouteRead_paid_reversal (W : ActualWordSides J) (r : List Bool)
    (C : ∀ a b,WordPath J a b→ℝ≥0∞) :
    (∑' a,W.portMass a*actualRouteRead W r a (C a)) =
      ∑' b,W.portMass b*actualRouteRead W r.reverse b (fun a p=>C a b p.reverse) := by
  calc
    _ = ∑' p : (Σ a : J,RoutedFrom a r),
        W.portMass p.1*(p.2.val.2.mass W*C p.1 p.2.val.1 p.2.val.2) := by
      rw [(_root_.tsum_sigma' (α := ENNReal))]
      apply tsum_congr
      intro a
      rw [actualRouteRead_sum,← ENNReal.tsum_mul_left]
    _ = ∑' q : (Σ b : J,RoutedFrom b r.reverse),
        W.portMass q.1*(q.2.val.2.mass W*C q.2.val.1 q.1 q.2.val.2.reverse) := by
      rw [← (routedFlip (J:=J) r).tsum_eq]
      apply tsum_congr
      intro p
      change W.portMass p.1*(p.2.val.2.mass W*C p.1 p.2.val.1 p.2.val.2) =
        W.portMass p.2.val.1*(p.2.val.2.reverse.mass W*C p.1 p.2.val.1 p.2.val.2.reverse.reverse)
      rw [WordPath.reverse_reverse,← mul_assoc,← mul_assoc,wordPath_reversal]
    _ = _ := by
      rw [(_root_.tsum_sigma' (α := ENNReal))]
      apply tsum_congr
      intro b
      rw [actualRouteRead_sum,← ENNReal.tsum_mul_left]

#print axioms actualRouteRead_sum
#print axioms actualRouteRead_paid_reversal
end Response.SATModel.ReverseReport

