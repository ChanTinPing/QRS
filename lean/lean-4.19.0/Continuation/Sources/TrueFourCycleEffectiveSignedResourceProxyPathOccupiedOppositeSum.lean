module

public import TrueFourCycleEffectiveSignedResourceProxyPathOccupiedRosterCollapse
public import TrueFourCycleEffectiveSignedResourceProxyPathNativeOppositeRole
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookPrivateCavity JSP960.BookJointSurvival
open scoped Classical BigOperators
noncomputable section

/-- Branch the whole signed sum by the two physical opposite roles.
Neither the choice of length nor the choice of the native word is put
inside an absolute value. The neutral analogue keeps only the first
branch via its exact zero-cell identity. -/
theorem effective_proxy_native_opposite_partition_all_lengths
    {T : Offer} {g : Graph} (N : ℕ) (S : Finset ℕ)
    (roots : Fin 3→{e // e∈faceEdges T}) (hInj : Function.Injective roots)
    (F : (L : ℕ)→ℕ→(Fin (L+1)↪ℕ)→ℝ) :
    let mass (f : (L : ℕ)→ℕ→(Fin (L+1)↪ℕ)→ℝ) :=
      ∑ L∈S,∑ v∈range N,∑ xs∈nativeBoundedConeWords N L,f L v xs
    let V L v xs := (OwnedMarkedCore.cone v L xs).valid T g (roots 0).val
    mass (fun L v xs=>if V L v xs then F L v xs else 0) =
      (∑ i : Fin 2,
        mass (fun L v xs=>if V L v xs ∧
          coneSpoke v xs (Fin.last L)=(roots i.succ).val then F L v xs else 0)) := by
  classical
  intro mass V
  rw [Fin.sum_univ_two]
  simp only [mass,←sum_add_distrib]
  apply sum_congr rfl
  intro L _
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro xs _
  by_cases hv : V L v xs
  · have hop := effective_proxy_native_cone_opposite_role roots hInj v xs hv
    have h₀ : (0:Fin 2).succ=(1:Fin 3) := rfl
    have h₁ : (1:Fin 2).succ=(2:Fin 3) := rfl
    rw [h₀,h₁]
    by_cases h : (roots 1).val=coneSpoke v xs (Fin.last L)
    · have hn : (roots 2).val≠coneSpoke v xs (Fin.last L) :=
        fun h₂=>hop (propext ⟨fun _=>h₂,fun _=>h⟩)
      have hp₁ : V L v xs ∧ coneSpoke v xs (Fin.last L)=(roots 1).val := ⟨hv,h.symm⟩
      have hn₂ : ¬(V L v xs ∧ coneSpoke v xs (Fin.last L)=(roots 2).val) := fun H=>hn H.2.symm
      rw [ite_eq_left hv,ite_eq_left hp₁,ite_eq_right hn₂,add_zero]
    · have hy : (roots 2).val=coneSpoke v xs (Fin.last L) := by
        refine Classical.byContradiction ?_
        intro hn
        exact hop (propext ⟨fun hh=>False.elim (h hh),fun hh=>False.elim (hn hh)⟩)
      have hn₁ : ¬(V L v xs ∧ coneSpoke v xs (Fin.last L)=(roots 1).val) := fun H=>h H.2.symm
      have hp₂ : V L v xs ∧ coneSpoke v xs (Fin.last L)=(roots 2).val := ⟨hv,hy.symm⟩
      rw [ite_eq_left hv,ite_eq_right hn₁,ite_eq_left hp₂,zero_add]
  · simp [hv]

#print axioms effective_proxy_native_opposite_partition_all_lengths
end
end JSP960.TrueFourCycle
