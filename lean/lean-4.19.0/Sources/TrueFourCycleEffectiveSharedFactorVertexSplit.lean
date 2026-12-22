module

public import TrueFourCycleEffectiveUnrestrictedWalkDyson
public import TrueFourCycleEffectiveSharedMarkClockIndex
@[expose] public section

namespace JSP960.TrueFourCycle
noncomputable section

abbrev EffectiveFactorVertexKey {L : ℕ} (j : Fin L) :=
  Fin (j.val+1) ⊕ Fin (j.rev.val+1)

def effectiveFactorVertexToPath {L : ℕ} (j : Fin L) : EffectiveFactorVertexKey j→Fin (L+1)
  | .inl i => ⟨i.val,i.isLt.trans_le (Nat.succ_le_succ j.isLt.le)⟩
  | .inr i => (⟨i.val,i.isLt.trans_le (Nat.succ_le_succ j.rev.isLt.le)⟩ : Fin (L+1)).rev

def effectivePathVertexToFactor {L : ℕ} (j : Fin L) (i : Fin (L+1)) : EffectiveFactorVertexKey j :=
  if h : i.val≤j.val then .inl ⟨i.val,Nat.lt_succ_of_le h⟩
  else .inr ⟨i.rev.val,by
    rw [Fin.val_rev,Fin.val_rev]
    have hi := i.isLt
    have hj := j.isLt
    omega⟩

def effectiveFactorVertexEquiv {L : ℕ} (j : Fin L) : EffectiveFactorVertexKey j ≃ Fin (L+1) where
  toFun := effectiveFactorVertexToPath j
  invFun := effectivePathVertexToFactor j
  left_inv i := by
    cases i with
    | inl i =>
      have hi : i.val≤j.val := Nat.le_of_lt_succ i.isLt
      exact dite_eq_left hi
    | inr i =>
      let a : Fin (L+1) := ⟨i.val,i.isLt.trans_le (Nat.succ_le_succ j.rev.isLt.le)⟩
      have h : ¬a.rev.val≤j.val := by
        rw [Fin.val_rev]
        have hi := i.isLt
        have hj := Fin.val_rev j
        dsimp [a]
        omega
      change effectivePathVertexToFactor j a.rev=.inr i
      simp only [effectivePathVertexToFactor,dite_eq_right h,Fin.rev_rev]
      rfl
  right_inv i := by
    unfold effectivePathVertexToFactor
    split
    · rfl
    · change i.rev.rev=i
      exact Fin.rev_rev i

theorem effective_factor_vertices_left_first {L : ℕ} (j : Fin L) :
    effectiveFactorVertexEquiv j (.inl 0)=0 := rfl

theorem effective_factor_vertices_right_first {L : ℕ} (j : Fin L) :
    effectiveFactorVertexEquiv j (.inr 0)=Fin.last L := rfl

theorem effective_factor_vertices_left_last {L : ℕ} (j : Fin L) :
    effectiveFactorVertexEquiv j (.inl (Fin.last _))=j.castSucc := rfl

theorem effective_factor_vertices_right_last {L : ℕ} (j : Fin L) :
    effectiveFactorVertexEquiv j (.inr (Fin.last _))=j.succ := by
  apply Fin.ext
  change (⟨j.rev.val, _⟩ : Fin (L+1)).rev.val=j.val+1
  rw [Fin.val_rev]
  change L+1-(j.rev.val+1)=j.val+1
  rw [Fin.val_rev]
  have h := j.isLt
  omega

#print axioms effectiveFactorVertexEquiv
#print axioms effective_factor_vertices_right_last
end
end JSP960.TrueFourCycle
