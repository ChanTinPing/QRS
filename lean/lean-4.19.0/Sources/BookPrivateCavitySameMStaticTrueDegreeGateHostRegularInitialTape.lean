module

public import BookPrivateCavitySameMStaticTrueDegreeGateNativeLimitLaw
@[expose] public section

namespace JSP960.BookPrivateCavity
open MeasureTheory Set Finset Filter
open scoped Topology ENNReal BigOperators Classical
noncomputable section

theorem degree_gate_uniform_zero_regular_catalogue {E T : Type} [DecidableEq T]
    (C : Catalog (E:=E) (T:=T)) (τ : T) (d : ℕ) (hc : ∀ e,(C.offers e).card=d)
    (hChild : ∀ e q,q∈C.offers e→q∈C.offers (C.left e q) ∧ q∈C.offers (C.right e q))
    (n : ℕ) :
    let μ := degreeGateFixedTypeClock τ 0
    ∀ (e f : E) (p q : Option T) (t : ℝ),
      (C.privateOffers e p).card=(C.privateOffers f q).card→
      C.gatedMass μ n e p t=C.gatedMass μ n f q t := by
  intro μ
  letI : Fact ((0:ℝ≥0∞)≤1) := ⟨zero_le_one⟩
  letI : ∀ t,IsProbabilityMeasure (μ t) := by intro t; dsimp [μ]; infer_instance
  induction n with
  | zero =>
    intro e f p q t _
    simp only [Catalog.gatedMass,Catalog.gatedSurvives,Set.setOf_true,measure_univ]
  | succ n ih =>
    intro e f p q t hR
    have hReg (u v : E) (s r : T) (hs : s∈C.offers u) (hr : r∈C.offers v) :
        C.gatedRegularHit μ n u s t=C.gatedRegularHit μ n v r t := by
      unfold Catalog.gatedRegularHit
      apply lintegral_congr
      intro x
      have hl : (C.privateOffers (C.left u s) (some s)).card=(C.privateOffers (C.left v r) (some r)).card := by
        simp only [Catalog.privateOffers,card_erase_of_mem (hChild u s hs).1,card_erase_of_mem (hChild v r hr).1,hc]
      have hr' : (C.privateOffers (C.right u s) (some s)).card=(C.privateOffers (C.right v r) (some r)).card := by
        simp only [Catalog.privateOffers,card_erase_of_mem (hChild u s hs).2,card_erase_of_mem (hChild v r hr).2,hc]
      rw [ih _ _ _ _ x hl,ih _ _ _ _ x hr']
    have hSub (u : E) (r : Option T) : C.privateOffers u r⊆C.offers u := by
      cases r <;> simp [Catalog.privateOffers,erase_subset]
    rw [degree_gate_actual_regular_product C τ 0,degree_gate_actual_regular_product C τ 0]
    simp only [tsub_zero,ite_self,one_mul]
    by_cases hNe : (C.privateOffers e p).Nonempty
    · obtain ⟨s,hs⟩ := hNe
      have hRow₁ : (∏ r∈C.privateOffers e p,(1-C.gatedRegularHit μ n e r t))=
          (1-C.gatedRegularHit μ n e s t)^((C.privateOffers e p).card) := by
        rw [←prod_const]
        exact prod_congr rfl fun r hr=>congrArg (fun z : ℝ≥0∞=>1-z) (hReg e e r s (hSub e p hr) (hSub e p hs))
      have hRow₂ : (∏ r∈C.privateOffers f q,(1-C.gatedRegularHit μ n f r t))=
          (1-C.gatedRegularHit μ n e s t)^((C.privateOffers f q).card) := by
        rw [←prod_const]
        exact prod_congr rfl fun r hr=>congrArg (fun z : ℝ≥0∞=>1-z) (hReg f e r s (hSub f q hr) (hSub e p hs))
      change (∏ r∈C.privateOffers e p,(1-C.gatedRegularHit μ n e r t))=
          (∏ r∈C.privateOffers f q,(1-C.gatedRegularHit μ n f r t))
      rw [hRow₁,hRow₂,hR]
    · have he := Finset.not_nonempty_iff_eq_empty.mp hNe
      have hf : C.privateOffers f q=∅ := card_eq_zero.mp (hR.symm.trans (by simp [he]))
      simp [he,hf]

end
end JSP960.BookPrivateCavity
