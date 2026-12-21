module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostTemplateMean
public import BookPrivateCavitySameMStaticTrueDegreeGateHostFreshTemplate
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open Filter Real
open scoped BigOperators Classical Topology
noncomputable section

theorem degree_gate_host_paid_template_mean {a c : ℝ}
    (hc : 0<c) (hca : 6*c≤a) (hcw : 6*c≤2*sharedCutEta) (hcm : 6*c≤1/2) (K : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ h ≤ lowerCommonSteps N, ∀ s : ℕ, ∀ P : Fin s → ℕ×ℕ,
      (∀ i, (P i).1 ≠ (P i).2) → (∀ i, (P i).1 < i.val+2 ∧ (P i).2 < i.val+2) →
      ∀ x : Edge, x.1<x.2 → x.2<s+2 → x∉degreeGateSlotTemplate P →
      (2+2*(s:ℝ))≤K*(Real.log (N:ℝ))^2 →
      let E := insert x (degreeGateSlotTemplate P)
      let A : Finset (Fin (s+2)→Fin N) := Finset.univ.filter Function.Injective
      let p := degreeAuxMass N h/degreeAuxMass N 0
      guardedHostMean (physicalCompleteOffers N) (t4ActualGood N a)
        (degreeAuxTemplateCount A (degreeAuxPhysicalMotif (v:=s+1) E)) h 0 (physicalCompleteGraph N)
          ≤ (1+2*(N:ℝ)^(-c))*(N:ℝ)^2*p^2*((N:ℝ)*p^2)^s := by
  filter_upwards [degree_gate_host_template_mean hc hca hcw hcm K,eventually_ge_atTop (12:ℕ)]
    with N hM _
  intro h hh s P hP hO x hX hV hAbsent hSize E A p
  have hCard : E.card = 2+2*s := degree_gate_slot_template_with_chord P hP x hAbsent
  have hOrd (e : Edge) (he : e∈E) : e.1<e.2 ∧ e.2<s+1+1 := by
    rcases mem_insert.mp he with rfl|he
    · exact ⟨hX,hV⟩
    · exact degree_gate_slot_template_legal P hO e he
  have hS : (E.card : ℝ)≤K*(Real.log (N:ℝ))^2 := by
    rw [hCard]
    exact_mod_cast hSize
  have h := hM h hh (s+1) E hOrd hS
  refine h.trans_eq ?_
  rw [hCard, Real.rpow_natCast, show s+1+1=2+s by omega]
  rw [pow_add (N:ℝ) 2 s,pow_add p 2 (2*s),pow_mul p 2 s,mul_pow]
  ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
