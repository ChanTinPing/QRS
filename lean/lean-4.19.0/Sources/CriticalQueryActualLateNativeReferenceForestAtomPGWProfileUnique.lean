module

public import CriticalQueryActualLateNativeReferenceForestAtomPGWCountProfile
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable
open scoped Classical
noncomputable section

theorem native_pgw_recognized_common_seed_fibre {r W T L : ℕ} (μ : ℝ) (hμ : 0≤μ)
    (C : NativeLabelledCycleBlock r)
    (h : 0<(nativeCyclicCanonicalPgwWithFailure r W T L μ hμ).mass (some C)) :
    ∃ j : Fin L→Fin r, (∀ i,nativePGWVisibleLengthProfile r L C i=(j i).val) ∧
      0<(nativeCyclicCanonicalPgwKernel r W T L μ hμ (fun i=>some (j i))).mass (some C) ∧
      ∀ u,u≠(fun i=>some (j i))→
        (nativeCyclicCanonicalPgwKernel r W T L μ hμ u).mass (some C)=0 := by
  rw [native_cyclic_canonical_pgw_kernel_eq] at h
  obtain ⟨u,hu⟩ := native_pgw_pos_kernel_fibre _ _ _ h
  let j (i : Fin L) := Classical.choose (native_pgw_kernel_recovers_profile μ hμ u C hu i)
  have hju (i : Fin L) := (Classical.choose_spec (native_pgw_kernel_recovers_profile μ hμ u C hu i)).1
  have hj (i : Fin L) := (Classical.choose_spec (native_pgw_kernel_recovers_profile μ hμ u C hu i)).2
  have hEq : u=(fun i=>some (j i)) := funext hju
  refine ⟨j,hj,hEq ▸ hu,?_⟩
  intro v hne
  apply le_antisymm _ ((nativeCyclicCanonicalPgwKernel r W T L μ hμ v).nonneg _)
  by_contra! hP
  apply hne
  funext i
  obtain ⟨j',hv,hv'⟩ := native_pgw_kernel_recovers_profile μ hμ v C hP i
  rw [hv,show j'=j i from Fin.ext (hv'.symm.trans (hj i))]

#print axioms native_pgw_recognized_common_seed_fibre
end
end JSP960.CriticalQuery.FixedSample
