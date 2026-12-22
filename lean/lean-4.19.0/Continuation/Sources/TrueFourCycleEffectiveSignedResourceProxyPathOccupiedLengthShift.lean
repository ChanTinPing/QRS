module

public import TrueFourCycleEffectiveSignedResourceProxyPathNativeSignedRoster
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture
open scoped Classical BigOperators
noncomputable section

/-- Move from native labelled length L to the physical wheel argument
k=L−2. Lengths 0,1,2 contribute nothing; the three- and four-rim
cases are not identified with one another. Works for any integer cap,
including the empty cap. -/
theorem effective_proxy_occupied_native_length_shift
    (m : ℕ) (f : ℕ→ℝ) (hZero : ∀ L<3,f L=0) :
    (∑ L∈range (m+1),f L)=∑ k∈Icc 1 (m-2),f (k+2) := by
  have hFiltered : (∑ L∈range (m+1),f L) =
      ∑ L∈(range (m+1)).filter (fun L=>3≤L),f L := by
    rw [sum_filter]
    apply sum_congr rfl
    intro L _
    by_cases h : 3≤L
    · rw [ite_eq_left h]
    · rw [ite_eq_right h,hZero L (by omega)]
  rw [hFiltered]
  apply sum_bij (fun L _=>L-2)
  · intro L hL
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hL
    have h₁' := mem_range.mp h₁
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  · intro L hL K hK hEq
    have h₁ := (mem_filter.mp hL).2
    have h₂ := (mem_filter.mp hK).2
    omega
  · intro k hk
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hk
    exact ⟨k+2,mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩,by omega⟩
  · intro L hL
    have h := (mem_filter.mp hL).2
    rw [show L-2+2=L by omega]

/-- On the literal split roster the vanishing of the three forbidden
lengths is a consequence of actual core validity, not a marked
product estimate. This lets the physical fibre use k+3 labels. -/
theorem effective_proxy_occupied_native_branch_length_shift
    (n m : ℕ) (T : Offer) (g : Graph) (e f : Edge)
    (F : (L : ℕ)→ℕ→(Fin (L+1)↪ℕ)→ℝ) :
    let W L := ∑ v∈range n,∑ xs∈nativeBoundedConeWords n L,
      if (OwnedMarkedCore.cone v L xs).valid T g e ∧
        coneSpoke v xs (Fin.last L)=f then F L v xs else 0
    (∑ L∈range (m+1),W L)=∑ k∈Icc 1 (m-2),W (k+2) := by
  intro W
  apply effective_proxy_occupied_native_length_shift m W
  intro L hL
  apply sum_eq_zero
  intro v _
  apply sum_eq_zero
  intro xs _
  exact ite_eq_right (fun h=>Nat.not_lt_of_ge h.1.1 hL)

#print axioms effective_proxy_occupied_native_branch_length_shift
end
end JSP960.TrueFourCycle
