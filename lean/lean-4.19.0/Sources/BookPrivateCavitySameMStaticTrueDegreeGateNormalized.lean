module

public import BookPrivateCavitySameMStaticTrueDegreeGateLimitODE
@[expose] public section

namespace JSP960.BookPrivateCavity
open MeasureTheory Set Finset Filter intervalIntegral
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped ENNReal BigOperators Topology
noncomputable section
variable {E T : Type} [DecidableEq T] [Fintype E] [Fintype T]

def degreeGateTime (h s : ℝ) : ℝ := (Real.exp (2*s)-1)/(2*h)

theorem degree_gate_time_deriv (h s : ℝ) (hh : 0<h) :
    HasDerivAt (degreeGateTime h) (Real.exp (2*s)/h) s := by
  have hD := ((((hasDerivAt_id s).const_mul 2).exp).sub_const 1).div_const (2*h)
  convert hD using 1
  dsimp only [id_eq]
  field_simp [hh.ne']
  ring

def degreeGateNormalHit (M : C(ClockWindow,(E×T)→ℝ)) (h : ℝ) (e : E) (q : T) (s : ℝ) : ℝ :=
  extendMap M e q (degreeGateTime h s)

def Catalog.degreeGateNormalLog (C : Catalog (E := E) (T := T))
    (M : C(ClockWindow,(E×T)→ℝ)) (h : ℝ) (e : E) (s : ℝ) : ℝ :=
  degreeGateRegularLog (C.offers e) (degreeGateNormalHit M h e) s

omit [Fintype E] [Fintype T] in
theorem degree_gate_normalized_omission (C : Catalog (E := E) (T := T))
    (M : C(ClockWindow,(E×T)→ℝ)) (h s : ℝ) (e : E) (q : T)
    (hq : q∈C.offers e) (hI : ∀ b∈C.offers e,degreeGateNormalHit M h e b s<1) :
    C.omit (extendMap M) e q (degreeGateTime h s) =
      Real.exp (-s+C.degreeGateNormalLog M h e s)/(1-degreeGateNormalHit M h e q s) := by
  change degreeGateRegularProduct ((C.offers e).erase q) (degreeGateNormalHit M h e) s = _
  rw [degree_gate_regular_parent_omission _ _ _ _ hq (hI q hq),
    degree_gate_regular_product_log _ _ _ hI]
  rfl

theorem degree_gate_normalized_hit_hasDerivAt (C : Catalog (E := E) (T := T))
    (τ : T) (a : ℝ≥0∞) [Fact (a≤1)] {B : ℝ} (hB₀ : 0≤B) (hB : ∀ e,(C.offers e).card≤B)
    (M : C(ClockWindow,(E×T)→ℝ)) (hM : Tendsto (C.degreeGateDepthMap τ a) atTop (𝓝 M))
    (h s : ℝ) (hh : 0<h) (hs : degreeGateTime h s∈Set.Ioo 0 1)
    (e : E) (q : T) (hLeft : q∈C.offers (C.left e q)) (hRight : q∈C.offers (C.right e q)) :
    let l := C.left e q
    let r := C.right e q
    HasDerivAt (degreeGateNormalHit M h e q)
      ((C.degreeGateChildWeight τ a e q/h)*
       (Real.exp (C.degreeGateNormalLog M h l s+C.degreeGateNormalLog M h r s)/
        ((1-degreeGateNormalHit M h l q s)*(1-degreeGateNormalHit M h r q s)))) s := by
  intro l r
  have hCap (g : E) (b : T) : degreeGateNormalHit M h g b s<1 := by
    have H := degree_gate_limit_hit_bounds C τ a M hM g b ⟨degreeGateTime h s,hs.1.le,hs.2.le⟩
    exact H.2.trans_lt hs.2
  have hD := (degree_gate_limit_hit_deriv C τ a hB₀ hB M hM e q (degreeGateTime h s) hs).comp s
    (degree_gate_time_deriv h s hh)
  change HasDerivAt (degreeGateNormalHit M h e q)
    (C.degreeGateWeighted τ a (extendMap M) e q (degreeGateTime h s)*(Real.exp (2*s)/h)) s at hD
  unfold Catalog.degreeGateWeighted at hD
  rw [degree_gate_normalized_omission C M h s l q hLeft (fun b _=>hCap l b),
    degree_gate_normalized_omission C M h s r q hRight (fun b _=>hCap r b)] at hD
  convert hD using 1
  have hL : 0<1-degreeGateNormalHit M h l q s := sub_pos.mpr (hCap l q)
  have hR : 0<1-degreeGateNormalHit M h r q s := sub_pos.mpr (hCap r q)
  have hExp : Real.exp (C.degreeGateNormalLog M h l s+C.degreeGateNormalLog M h r s) =
      Real.exp (-s+C.degreeGateNormalLog M h l s)*
      Real.exp (-s+C.degreeGateNormalLog M h r s)*Real.exp (2*s) := by
    rw [←Real.exp_add,←Real.exp_add]
    congr 1
    ring
  rw [hExp]
  field_simp [hh.ne',hL.ne',hR.ne']
  ring
end
end JSP960.BookPrivateCavity
