module

public import TrueFourCycleEffectiveSignedResourceProxyPathSignedLengthSelection
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped Classical BigOperators
noncomputable section

/-- The two empty-arm cuts are disjoint from the interior spoke
carrier. Map j↦j+1 on interior cuts before forming the two-clock
product, so its central offset really is two links. -/
theorem effective_proxy_signed_spoke_boundaries {L : ℕ} (hL : 0<L)
    (f : Fin (L+1)→ℝ) :
    (∑ k,f k)=f 0+f (Fin.last L)+
      (∑ j : Fin (L-1),f ⟨j.val+1,by have := j.isLt;omega⟩) := by
  classical
  let I := (univ : Finset (Fin (L+1))).filter (fun k=>0<k.val ∧ k.val<L)
  have hI : (∑ j : Fin (L-1),f ⟨j.val+1,by have := j.isLt;omega⟩)=∑ k∈I,f k := by
    apply sum_bij (fun j _=>⟨j.val+1,by have := j.isLt;omega⟩)
    · intro j hj
      have := j.isLt
      exact mem_filter.mpr ⟨mem_univ _,by dsimp only;omega,by dsimp only;omega⟩
    · intro j hj k hk h
      exact Fin.ext (by have H := congrArg Fin.val h;dsimp only at H;omega)
    · intro k hk
      have H := (mem_filter.mp hk).2
      let j : Fin (L-1) := ⟨k.val-1,by omega⟩
      exact ⟨j,mem_univ _,Fin.ext (by dsimp [j];omega)⟩
    · intro j _
      rfl
  have h₀ : (0:Fin (L+1))≠Fin.last L := by
    intro h
    have H := congrArg Fin.val h
    simp only [Fin.val_zero,Fin.val_last] at H
    omega
  have hCompl : (univ : Finset (Fin (L+1))).filter (fun k=>¬(0<k.val∧k.val<L))=
      ({0,Fin.last L}:Finset (Fin (L+1))) := by
    ext k
    simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
    constructor
    · intro h
      have hh := k.isLt
      by_cases hz : k.val=0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by simp only [Fin.val_last];omega))
    · rintro (rfl|rfl) <;> simp
  have hSplit := sum_filter_add_sum_filter_not (univ : Finset (Fin (L+1)))
    (fun k=>0<k.val∧k.val<L) f
  rw [hCompl,sum_insert (by simpa only [mem_singleton] using h₀),sum_singleton] at hSplit
  rw [hI]
  linarith only [hSplit]

#print axioms effective_proxy_signed_spoke_boundaries
end
end JSP960.TrueFourCycle
