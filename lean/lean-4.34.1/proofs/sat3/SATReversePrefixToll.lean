module

public import SATReverseMenuSeries
@[expose] public section

/-! A clause side has two possible first exits. Prefixing the address
rather than deleting the first step pays for each address once, under
the actual mark law regardless of which exits survive. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open Set MeasureTheory
open Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

namespace AddressMenu
variable {n : ℕ} {I : Type} (M : AddressMenu n I)

def prefixRead (a : BareShape n) (x : RouteDigit) (v : List RouteDigit) : BareConcealment n a :=
  if v.head?=some x then M.read a v.tail else BareConcealment.retain n a

theorem prefix_charge (a : BareShape n) (x : RouteDigit) (v : List RouteDigit)
    (g : Measure (FieldWindow n)→ℝ≥0∞) (hz : g (finiteBareCell n a)=0) :
    g (M.prefixRead a x v).law ≤ ∑' i, if v=x::M.code i then
      (if a=M.shape i then g (M.cell i).law else 0) else 0 := by
  unfold prefixRead
  split
  · rename_i h
    cases v with
    | nil => simp at h
    | cons y v =>
      have hy : y=x := Option.some.inj h
      subst y
      simpa only [List.tail_cons,List.cons.injEq,true_and] using M.one_charge a v g hz
  · exact hz.le.trans bot_le

theorem prefix_bound {J : Type} [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J]
    (W : ActualWordSides J) (E : ExitCode J RouteDigit) (r : List Bool) (b : J)
    (a : BareShape n) (x : RouteDigit) (g : Tax n) (hz : ∀ ν,g ν ν=0) :
    actualRouteRead W r b (fun _ p=>actualShapeMass n a *
      g (finiteBareCell n a) (M.prefixRead a x (E.path p)).law) ≤ M.toll g a :=
  E.address_charge_le W r b _ (fun i=>x::M.code i) _
    (fun _ _ _=>M.prefix_charge a x _ (fun τ=>actualShapeMass n a * g (finiteBareCell n a) τ)
      (by rw [hz,mul_zero]))

#print axioms prefix_bound
end AddressMenu

variable {J : Type} [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J]

theorem routeCharge_scaled (W : ActualWordSides J) (r : List Bool) (b : J)
    (z : ℝ≥0∞) (F : ∀ a,WordPath J b a→ℝ≥0∞) :
    actualRouteRead W r b (fun a p=>z*F a p)=z*actualRouteRead W r b F := by
  rw [actualRouteRead_sum,actualRouteRead_sum,← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro p
  exact mul_left_comm _ _ _

theorem routeCharge_add (W : ActualWordSides J) (r : List Bool) (b : J)
    (F G : ∀ a,WordPath J b a→ℝ≥0∞) :
    actualRouteRead W r b (fun a p=>F a p+G a p)=actualRouteRead W r b F+actualRouteRead W r b G := by
  rw [actualRouteRead_sum,actualRouteRead_sum,actualRouteRead_sum]
  simp_rw [mul_add,(_root_.tsum_add (α := ENNReal))]

#print axioms routeCharge_scaled
#print axioms routeCharge_add
end Response.SATModel.ReverseReport
