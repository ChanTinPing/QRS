module

public import TrueFourCycleIndependentOffShortSoleAliasSharedMarkAtlas
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped Classical
noncomputable section

/-- Exactly one aliased paint class and distinct formal exposures
of the same physical edge force a unique common endpoint. The
conclusion is orientation-independent: it identifies both unordered
formal endpoint pairs, not their chosen presentation. -/
theorem off_short_sole_alias_actual_common_endpoint
    (paint : ℕ→ℕ) (u v s t b c : ℕ)
    (hPaint : ∀ p q,paint p=paint q→p=q ∨ (p=b ∧ q=c) ∨ (p=c ∧ q=b))
    (hUV : paint u≠paint v)
    (hSet : ({paint u,paint v}:Finset ℕ)={paint s,paint t})
    (hForm : ({u,v}:Finset ℕ)≠{s,t}) :
    ∃ x, x≠b ∧ x≠c ∧
      ((({u,v}:Finset ℕ)={x,b} ∧ ({s,t}:Finset ℕ)={x,c}) ∨
       (({u,v}:Finset ℕ)={x,c} ∧ ({s,t}:Finset ℕ)={x,b})) := by
  have hPair : (paint u=paint s ∧ paint v=paint t) ∨
      (paint u=paint t ∧ paint v=paint s) := by
    have hL : paint u∈({paint s,paint t}:Finset ℕ) := by rw [←hSet]; simp
    have hR : paint v∈({paint s,paint t}:Finset ℕ) := by rw [←hSet]; simp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hL hR
    rcases hL with hL|hL <;> rcases hR with hR|hR
    · exact (hUV (hL.trans hR.symm)).elim
    · exact Or.inl ⟨hL,hR⟩
    · exact Or.inr ⟨hL,hR⟩
    · exact (hUV (hL.trans hR.symm)).elim
  have align (s' t' : ℕ) (hL : paint u=paint s') (hR : paint v=paint t')
      (hF : ({u,v}:Finset ℕ)≠{s',t'}) :
      ∃ x, x≠b ∧ x≠c ∧
        ((({u,v}:Finset ℕ)={x,b} ∧ ({s',t'}:Finset ℕ)={x,c}) ∨
         (({u,v}:Finset ℕ)={x,c} ∧ ({s',t'}:Finset ℕ)={x,b})) := by
    rcases hPaint u s' hL with h|h|h <;> rcases hPaint v t' hR with k|k|k
    · exact (hF (by rw [h,k])).elim
    · obtain ⟨hv,ht⟩ := k
      subst v
      subst t'
      subst s'
      have hUB : u≠b := fun h=>hUV (congrArg paint h)
      have hUC : u≠c := fun h=>hUV ((congrArg paint h).trans hR.symm)
      exact ⟨u,hUB,hUC,Or.inl ⟨rfl,rfl⟩⟩
    · obtain ⟨hv,ht⟩ := k
      subst v
      subst t'
      subst s'
      have hUC : u≠c := fun h=>hUV (congrArg paint h)
      have hUB : u≠b := fun h=>hUV ((congrArg paint h).trans hR.symm)
      exact ⟨u,hUB,hUC,Or.inr ⟨rfl,rfl⟩⟩
    · obtain ⟨hu,hs⟩ := h
      subst u
      subst s'
      subst t'
      have hvB : v≠b := fun h=>hUV (congrArg paint h).symm
      have hvC : v≠c := fun h=>hUV (hL.trans (congrArg paint h).symm)
      exact ⟨v,hvB,hvC,Or.inl ⟨by simp [Finset.pair_comm],by simp [Finset.pair_comm]⟩⟩
    · obtain ⟨rfl,rfl⟩ := h
      obtain ⟨rfl,rfl⟩ := k
      exact (hUV rfl).elim
    · obtain ⟨rfl,rfl⟩ := h
      obtain ⟨rfl,rfl⟩ := k
      exact (hUV hL).elim
    · obtain ⟨hu,hs⟩ := h
      subst u
      subst s'
      subst t'
      have hvC : v≠c := fun h=>hUV (congrArg paint h).symm
      have hvB : v≠b := fun h=>hUV (hL.trans (congrArg paint h).symm)
      exact ⟨v,hvB,hvC,Or.inr ⟨by simp [Finset.pair_comm],by simp [Finset.pair_comm]⟩⟩
    · obtain ⟨rfl,rfl⟩ := h
      obtain ⟨rfl,rfl⟩ := k
      exact (hUV hL).elim
    · obtain ⟨rfl,rfl⟩ := h
      obtain ⟨rfl,rfl⟩ := k
      exact (hUV rfl).elim
  rcases hPair with ⟨hL,hR⟩|⟨hL,hR⟩
  · exact align s t hL hR hForm
  · have hx := align t s hL hR (by simpa [Finset.pair_comm] using hForm)
    simpa [Finset.pair_comm] using hx

end
end JSP960.TrueFourCycle
