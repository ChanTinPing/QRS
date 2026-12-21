module

public import TrueFourCycleEffectiveSharedFactorLengthChart
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped BigOperators
noncomputable section

/-- An interior spoke has two central physical marks.  The depleted
left and right ranks therefore sum to L−2; empty whole-arm cuts at
ranks 0 and L are deliberately not included. -/
theorem effective_proxy_spoke_length_reindex (K : ℕ) (f : ℕ→ℕ→ℝ) :
    (∑ L∈range K,∑ j : Fin (L-1),f j.val j.rev.val) =
      ∑ p∈((range K ×ˢ range K).filter (fun p=>p.1+p.2+2<K)),
        f p.1 p.2 := by
  classical
  rw [Finset.sum_sigma' (range K) (fun L => (univ : Finset (Fin (L-1))))
    (fun L (j : Fin (L-1))=>f j.val j.rev.val)]
  apply Finset.sum_bij (fun z _ => (z.2.val,z.2.rev.val))
  · intro z hz
    have hL := mem_range.mp (mem_sigma.mp hz).1
    have h := z.2.isLt
    have hr := z.2.rev.isLt
    have hs := Fin.val_rev z.2
    exact mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,by
        change z.2.val+z.2.rev.val+2<K
        omega⟩
  · rintro ⟨L,j⟩ hj ⟨M,i⟩ hi h
    have h1 : j.val=i.val := congrArg Prod.fst h
    have h2 : j.rev.val=i.rev.val := congrArg Prod.snd h
    have he : L=M := by
      have hj' := j.isLt
      have hi' := i.isLt
      have hJ := Fin.val_rev j
      have hI := Fin.val_rev i
      omega
    subst M
    exact Sigma.ext rfl (heq_of_eq (Fin.ext h1))
  · intro p hp
    have hp' : p.1+p.2+2<K := (mem_filter.mp hp).2
    let j : Fin (p.1+p.2+2-1) := ⟨p.1,by omega⟩
    refine ⟨⟨p.1+p.2+2,j⟩,mem_sigma.mpr ⟨mem_range.mpr hp',mem_univ _⟩,?_⟩
    apply Prod.ext
    · rfl
    · dsimp only
      rw [Fin.val_rev]
      dsimp [j]
      omega
  · intro z hz
    rfl

#print axioms effective_proxy_spoke_length_reindex
end
end JSP960.TrueFourCycle
