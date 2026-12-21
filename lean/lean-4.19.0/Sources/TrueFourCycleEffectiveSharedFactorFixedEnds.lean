module

public import TrueFourCycleEffectiveSharedFactorVertexSplit
@[expose] public section

namespace JSP960.TrueFourCycle
noncomputable section

def effectiveConsVertex {k : ℕ} {I : Type*} (u : I) (x : Fin k→I) : Fin (k+1)→I :=
  Fin.cons (α:=fun _ : Fin (k+1)=>I) u x

@[simp] theorem effectiveConsVertex_zero {k : ℕ} {I : Type*} (u : I) (x : Fin k→I) :
    effectiveConsVertex u x 0=u := rfl

@[simp] theorem effectiveConsVertex_succ {k : ℕ} {I : Type*} (u : I) (x : Fin k→I) (i : Fin k) :
    effectiveConsVertex u x i.succ=x i := rfl

def effectiveFactorAssemble {L : ℕ} (j : Fin L) {I : Type*}
    (u v : I) (x : Fin j.val→I) (y : Fin j.rev.val→I) : Fin (L+1)→I :=
  fun i => Sum.elim (effectiveConsVertex u x) (effectiveConsVertex v y) ((effectiveFactorVertexEquiv j).symm i)

theorem effective_factor_assemble_left {L : ℕ} (j : Fin L) {I : Type*}
    (u v : I) (x : Fin j.val→I) (y : Fin j.rev.val→I) (i : Fin (j.val+1)) :
    effectiveFactorAssemble j u v x y (effectiveFactorVertexEquiv j (.inl i)) =
      effectiveConsVertex u x i := by
  simp [effectiveFactorAssemble]

theorem effective_factor_assemble_right {L : ℕ} (j : Fin L) {I : Type*}
    (u v : I) (x : Fin j.val→I) (y : Fin j.rev.val→I) (i : Fin (j.rev.val+1)) :
    effectiveFactorAssemble j u v x y (effectiveFactorVertexEquiv j (.inr i)) =
      effectiveConsVertex v y i := by
  simp [effectiveFactorAssemble]

def effectiveFixedFactorVerticesEquiv {L : ℕ} (j : Fin L) {I : Type*} (u v : I) :
    (Fin j.val→I) × (Fin j.rev.val→I) ≃
      {f : Fin (L+1)→I // f 0=u ∧ f (Fin.last L)=v} where
  toFun z := ⟨effectiveFactorAssemble j u v z.1 z.2,by
    constructor
    · have h := effective_factor_assemble_left j u v z.1 z.2 0
      rwa [effective_factor_vertices_left_first,effectiveConsVertex_zero] at h
    · have h := effective_factor_assemble_right j u v z.1 z.2 0
      rwa [effective_factor_vertices_right_first,effectiveConsVertex_zero] at h⟩
  invFun z := (
    fun i=>z.1 (effectiveFactorVertexEquiv j (.inl i.succ)),
    fun i=>z.1 (effectiveFactorVertexEquiv j (.inr i.succ)))
  left_inv z := by
    apply Prod.ext <;> funext i
    · exact (effective_factor_assemble_left j u v z.1 z.2 i.succ).trans (by rw [effectiveConsVertex_succ])
    · exact (effective_factor_assemble_right j u v z.1 z.2 i.succ).trans (by rw [effectiveConsVertex_succ])
  right_inv z := by
    apply Subtype.ext
    funext i
    let e := effectiveFactorVertexEquiv j
    have hh : e (e.symm i)=i := e.apply_symm_apply i
    rcases h : e.symm i with x|y
    · have hI : e (.inl x)=i := by rwa [h] at hh
      rw [←hI]
      dsimp only [e]
      rw [effective_factor_assemble_left]
      induction x using Fin.cases with
      | zero =>
        rw [effectiveConsVertex_zero,effective_factor_vertices_left_first]
        exact z.2.1.symm
      | succ => rfl
    · have hI : e (.inr y)=i := by rwa [h] at hh
      rw [←hI]
      dsimp only [e]
      rw [effective_factor_assemble_right]
      induction y using Fin.cases with
      | zero =>
        rw [effectiveConsVertex_zero,effective_factor_vertices_right_first]
        exact z.2.2.symm
      | succ => rfl

theorem effective_factor_assemble_injective_iff {L : ℕ} (j : Fin L) {I : Type*}
    (u v : I) (x : Fin j.val→I) (y : Fin j.rev.val→I) :
    Function.Injective (effectiveFactorAssemble j u v x y) ↔
      Function.Injective (effectiveConsVertex u x) ∧ Function.Injective (effectiveConsVertex v y) ∧
      ∀ i k, effectiveConsVertex u x i≠effectiveConsVertex v y k := by
  constructor
  · intro h
    have hL (i k : Fin (j.val+1)) (he : effectiveConsVertex u x i=effectiveConsVertex u x k) : i=k := by
      rw [←effective_factor_assemble_left j u v x y i,←effective_factor_assemble_left j u v x y k] at he
      exact Sum.inl.inj ((effectiveFactorVertexEquiv j).injective (h he))
    have hR (i k : Fin (j.rev.val+1)) (he : effectiveConsVertex v y i=effectiveConsVertex v y k) : i=k := by
      rw [←effective_factor_assemble_right j u v x y i,←effective_factor_assemble_right j u v x y k] at he
      exact Sum.inr.inj ((effectiveFactorVertexEquiv j).injective (h he))
    refine ⟨hL,hR,fun i k he=>?_⟩
    rw [←effective_factor_assemble_left j u v x y i,←effective_factor_assemble_right j u v x y k] at he
    exact Sum.noConfusion ((effectiveFactorVertexEquiv j).injective (h he))
  · rintro ⟨hL,hR,hSep⟩ i k he
    apply (effectiveFactorVertexEquiv j).symm.injective
    unfold effectiveFactorAssemble at he
    rcases hi : (effectiveFactorVertexEquiv j).symm i with a|a <;>
      rcases hk : (effectiveFactorVertexEquiv j).symm k with b|b
    · simp only [hi,hk,Sum.elim_inl,Sum.elim_inr] at he
      exact congrArg Sum.inl (hL he)
    · simp only [hi,hk,Sum.elim_inl,Sum.elim_inr] at he
      exact (hSep a b he).elim
    · simp only [hi,hk,Sum.elim_inl,Sum.elim_inr] at he
      exact (hSep b a he.symm).elim
    · simp only [hi,hk,Sum.elim_inl,Sum.elim_inr] at he
      exact congrArg Sum.inr (hR he)

#print axioms effectiveFixedFactorVerticesEquiv
#print axioms effective_factor_assemble_injective_iff
end
end JSP960.TrueFourCycle
