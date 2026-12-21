module

public import CriticalQueryActualLateNativeReferenceForestAtomPGWProduction
public import CriticalQueryActualLateNativeCyclicPGWAssemblyAtom
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section

theorem native_pgw_reference_intensity_eq (μ : ℝ) (L : ℕ) :
    referencePGWIntensity μ L=∑ l : Fin L,nativeCyclicLengthIntensity μ l := by
  unfold referencePGWIntensity
  rw [show (∑ l : Fin L,nativeCyclicLengthIntensity μ l)=
    ∑ m∈range L,μ^(m+4)/(2*((m+4:ℕ):ℝ)) from
      Fin.sum_univ_eq_sum_range (fun m=>μ^(m+4)/(2*((m+4:ℕ):ℝ))) _]
  apply sum_congr rfl
  intro m _
  unfold referenceCycleRate
  push_cast
  ring

theorem native_pgw_exact_atom_reference_upper {r W T L : ℕ} (μ : ℝ) (hμ : 0≤μ)
    (C : NativeLabelledCycleBlock r)
    (h : (nativeCyclicCanonicalPgwWithFailure r W T L μ hμ).mass (some C) ≤
      Real.exp (-(∑ l : Fin L,nativeCyclicLengthIntensity μ l)-μ*C.1.card)*
      μ^C.1.card/(r.descFactorial C.1.card:ℝ)) :
    (nativeCyclicCanonicalPgwWithFailure r W T L μ hμ).mass (some C) ≤
      referencePGWWeight r C.1.card μ (referencePGWIntensity μ L) := by
  refine h.trans_eq ?_
  unfold referencePGWWeight
  rw [native_pgw_reference_intensity_eq]
  rw [show -(∑ l : Fin L,nativeCyclicLengthIntensity μ l)-μ*(C.1.card:ℝ)=
    -μ*(C.1.card:ℝ)-(∑ l : Fin L,nativeCyclicLengthIntensity μ l) by ring]
  ring

#print axioms native_pgw_exact_atom_reference_upper
end
end JSP960.CriticalQuery.FixedSample
