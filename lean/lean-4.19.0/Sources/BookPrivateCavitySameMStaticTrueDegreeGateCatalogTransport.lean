module

public import BookPrivateCavitySameMStaticTrueDegreeGateSyncTape
public import BookPrivateCavitySameMStaticTrueDegreeGateNativeForce
@[expose] public section

namespace JSP960.BookPrivateCavity
open MeasureTheory Set Finset Filter intervalIntegral
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped ENNReal BigOperators Topology Classical
noncomputable section
variable {E T E' T' : Type} [DecidableEq T] [DecidableEq T']

/-- Incidence-preserving graph restriction does not change the mixed
private mass. The order of the two child resources is immaterial. -/
theorem degree_gate_catalog_relabel_mass (C : Catalog (E := E) (T := T))
    (D : Catalog (E := E') (T := T')) (f : E→E') (g : T→T') (hg : Function.Injective g)
    (hRos : ∀ e p,(C.privateOffers e p).image g=D.privateOffers (f e) (p.map g))
    (hPair : ∀ e q,q∈C.offers e→
      ((f (C.left e q)=D.left (f e) (g q) ∧ f (C.right e q)=D.right (f e) (g q)) ∨
      (f (C.left e q)=D.right (f e) (g q) ∧ f (C.right e q)=D.left (f e) (g q))))
    (τ : T) (a : ℝ≥0∞) [Fact (a≤1)] (n : ℕ) (e : E) (p : Option T) (s : ℝ) :
    C.gatedMass (degreeGateFixedTypeClock τ a) n e p s =
      D.gatedMass (degreeGateFixedTypeClock (g τ) a) n (f e) (p.map g) s := by
  induction n generalizing e p s with
  | zero =>
    simp only [Catalog.gatedMass,Catalog.gatedTapeLaw,Catalog.gatedSurvives,Set.ofPred_true]
    rfl
  | succ n ih =>
    rw [degree_gate_actual_regular_product C τ a,degree_gate_actual_regular_product D (g τ) a]
    rw [←hRos e p]
    have hGate : g τ∈(C.privateOffers e p).image g ↔ τ∈C.privateOffers e p := by
      constructor
      · intro h
        obtain ⟨q,hq,h⟩ := mem_image.mp h
        exact (hg h) ▸ hq
      · intro h
        exact mem_image_of_mem _ h
    rw [if_congr hGate rfl rfl,Finset.prod_image (fun _ _ _ _ h=>hg h)]
    congr 1
    apply Finset.prod_congr rfl
    intro q hq
    have hQ : q∈C.offers e := by
      cases p with
      | none => exact hq
      | some b => exact mem_of_mem_erase hq
    have hEq : C.gatedRegularHit (degreeGateFixedTypeClock τ a) n e q s =
        D.gatedRegularHit (degreeGateFixedTypeClock (g τ) a) n (f e) (g q) s := by
      unfold Catalog.gatedRegularHit
      apply lintegral_congr
      intro x
      rw [ih (C.left e q) (some q) x,ih (C.right e q) (some q) x]
      rcases hPair e q hQ with ⟨hl,hr⟩|⟨hl,hr⟩
      · rw [hl,hr]
        rfl
      · rw [hl,hr,mul_comm]
        rfl
    rw [hEq]
end
end JSP960.BookPrivateCavity
