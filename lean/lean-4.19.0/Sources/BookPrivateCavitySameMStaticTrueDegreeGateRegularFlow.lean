module

public import BookPrivateCavitySameMStaticTrueDegreeGateRegularReal
@[expose] public section

namespace JSP960.BookPrivateCavity
open MeasureTheory Set Finset Filter intervalIntegral
open scoped ENNReal BigOperators Topology
noncomputable section
variable {E T : Type} [DecidableEq T]

theorem degree_gate_real_hit_deriv (C : Catalog (E := E) (T := T))
    (τ : T) (a : ℝ≥0∞) [Fact (a≤1)] (n : ℕ) (e : E) (q : T)
    (t : ℝ) (ht : t∈Set.Ioo 0 1) :
    let μ := degreeGateFixedTypeClock τ a
    HasDerivAt (fun x=>(C.gatedRegularHit μ n e q x).toReal)
      ((C.gatedMass μ n (C.left e q) (some q) t).toReal*
       (C.gatedMass μ n (C.right e q) (some q) t).toReal) t := by
  intro μ
  let F x := (C.gatedMass μ n (C.left e q) (some q) x).toReal*
    (C.gatedMass μ n (C.right e q) (some q) x).toReal
  have hC (g : E) : Continuous fun x => (C.gatedMass μ n g (some q) x).toReal :=
    degree_gate_regular_mass_continuous C τ a n g (some q)
  have hF : Continuous F := (hC _).mul (hC _)
  have hD := integral_hasDerivAt_right (hF.intervalIntegrable 0 t)
    hF.aestronglyMeasurable.stronglyMeasurableAtFilter hF.continuousAt
  apply hD.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
  rw [degree_gate_regular_hit_toReal_integral C μ n e q x hC,clipTime_of_mem ⟨hx.1.le,hx.2.le⟩]

theorem degree_gate_real_hit_deriv_regular (C : Catalog (E := E) (T := T))
    (τ : T) (a : ℝ≥0∞) [Fact (a≤1)] (n : ℕ) (e : E) (q : T)
    (t : ℝ) (ht : t∈Set.Ioo 0 1) :
    let μ := degreeGateFixedTypeClock τ a
    let l := C.left e q
    let r := C.right e q
    let w (g : E) := if τ∈C.privateOffers g (some q) then (1-a).toReal else 1
    let F (g : E) := ∏ r'∈C.privateOffers g (some q),(1-(C.gatedRegularHit μ n g r' t).toReal)
    HasDerivAt (fun x=>(C.gatedRegularHit μ (n+1) e q x).toReal) ((w l * w r)*(F l*F r)) t := by
  intro μ l r w F
  have hD := degree_gate_real_hit_deriv C τ a (n+1) e q t ht
  dsimp only at hD
  rw [degree_gate_regular_product_toReal C τ a,degree_gate_regular_product_toReal C τ a] at hD
  convert hD using 1
  dsimp only [w,F,l,r,μ]
  ring
end
end JSP960.BookPrivateCavity
