module

public import TrueFourCycleDirectIncidentResidual
public import TrueFourCycleDirectAveragedClock
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity MeasureTheory Set
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

/-- Disabled nonexistent faces are not treated as offered clock tokens.
The indicator represents actual initial eligibility, as decided in the
physical suffix roster of each accepted prefix. -/
def directEnabledResidual (S : Finset Offer) (Z : Offer)
    (g : Graph) (e : Edge) (t : ℝ) : ℝ := by
  classical
  exact if Z∈S then
    ∫ s in Ioc 0 t,rawGateMixedMean (S.erase Z) Z g e t s else 0

theorem raw_direct_enabled_residual (S : Finset Offer) (Z : Offer) (g : Graph)
    (hg : g.Nodup) (e : Edge) (he : e∈Z.edges) {t : ℝ} (ht : t≤1) :
    rawResourceMarginal (S.erase Z) g e t-rawResourceMarginal S g e t=
      directEnabledResidual S Z g e t := by
  classical
  by_cases hZ : Z∈S
  · simpa [directEnabledResidual,hZ] using actual_single_gate_residual S Z hZ g hg he ht
  · simp [directEnabledResidual,hZ,Finset.erase_eq_of_not_mem hZ]

/-- Both initially eligible or neither or exactly one, uniformly. -/
theorem direct_two_enabled_budget (S : Finset Offer) (A B : Offer) (hne : A≠B)
    (g : Graph) (hg : g.Nodup) (e : Edge) (heA : e∈A.edges) (heB : e∈B.edges)
    {t : ℝ} (ht : t≤1) :
    let K := (S.erase A).erase B
    rawResourceMarginal K g e t-rawResourceMarginal S g e t ≤
      directEnabledResidual (S.erase B) A g e t+directEnabledResidual (S.erase A) B g e t := by
  classical
  intro K
  by_cases ha : A∈S <;> by_cases hb : B∈S
  · have H := direct_actual_two_incident_residual S A B ha hb hne g hg e heA heB ht
    simpa [directEnabledResidual,Finset.mem_erase,hne,hne.symm,ha,hb,K,
      Finset.erase_right_comm] using H
  · have hA := raw_direct_enabled_residual S A g hg e heA ht
    simpa [K,Finset.erase_eq_of_not_mem hb,
      Finset.erase_eq_of_not_mem (show B∉S.erase A by simp [Finset.mem_erase,hb]),
      directEnabledResidual,hb] using hA.le
  · have hB := raw_direct_enabled_residual S B g hg e heB ht
    simpa [K,Finset.erase_eq_of_not_mem ha,
      Finset.erase_eq_of_not_mem (show A∉S.erase B by simp [Finset.mem_erase,ha]),
      directEnabledResidual,ha] using hB.le
  · simp [K,Finset.erase_eq_of_not_mem ha,Finset.erase_eq_of_not_mem hb,
      directEnabledResidual,ha,hb]

end
end JSP960.TrueFourCycle
