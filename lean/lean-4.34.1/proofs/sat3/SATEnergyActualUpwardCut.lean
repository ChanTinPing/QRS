module

public import SATEnergyActualCountableMicrobatch
@[expose] public section

/-!
# The physical upward cut is closed under current-clock dependencies

A child port removes its unique parent clause. Every remaining clause
request to that variable is then an owner port of a deeper clause,
with the same half index. In particular neither the actual testing
clause nor a sibling half can be a predecessor of an upward request.
-/
noncomputable section
open scoped Classical
namespace Response.SATModel.EnergyBridge

def namedParentClause (v : PhysicalRootVariable) : PhysicalRootClause :=
  match v.2.getLast? with
  | none => none
  | some (s,k,_) => some ((v.1,v.2.dropLast),s,k)

def isUpwardPort (i : Fin 3) (e : ActualRootPort) : Prop :=
  ∃ v s k,e.1 = some (v,s,k) ∧ v.1=i ∧ e.2.val=0

theorem namedRootPort_same_half (v : PhysicalRootVariable) (s : Bool) (j : ℕ) (i : Fin 3) :
    (namedRootPort (some (v,s,j)) i).1.1 = v.1 := by
  by_cases h : i.val=0 <;> simp [namedRootPort,h]

theorem namedRootPort_parent_of_child (v : PhysicalRootVariable) (s : Bool) (j : ℕ) (i : Fin 3)
    (h : i.val ≠ 0) :
    namedParentClause (namedRootPort (some (v,s,j)) i).1 = some (v,s,j) := by
  rcases v with ⟨k,l⟩
  simp [namedRootPort,h,namedParentClause]

theorem parent_or_owner (e : ActualRootPort) :
    e.1 = namedParentClause (namedRootPort e.1 e.2).1 ∨
      isUpwardPort (namedRootPort e.1 e.2).1.1 e := by
  rcases e with ⟨(_|⟨v,s,j⟩),i⟩
  · exact Or.inl rfl
  · by_cases h : i.val=0
    · exact Or.inr ⟨v,s,j,rfl,(namedRootPort_same_half v s j i).symm,h⟩
    · exact Or.inl (namedRootPort_parent_of_child v s j i h).symm

theorem makesValue_from_up (src dst : ActualRootPort) (b : Bool)
    (hparent : namedParentClause (namedRootPort dst.1 dst.2).1 = dst.1)
    (h : makesValue src dst b) :
    isUpwardPort (namedRootPort dst.1 dst.2).1.1 src := by
  rcases parent_or_owner src with hm|hu
  · exact (h.1 (hm.trans ((congrArg namedParentClause h.2.1).trans hparent))).elim
  · rwa [h.2.1] at hu

theorem upwardFollow_closed (w : RootClockWorld) (p : ActualHistory) (r : ℕ) (i : Fin 3)
    {src dst : ActualRootPort} (hd : isUpwardPort i dst) (h : trueRoundFollow w p r src dst) :
    isUpwardPort i src := by
  obtain ⟨v,s,j,hd₁,hi,hd₂⟩ := hd
  obtain ⟨k,hReady,hMake⟩ := h
  have hk : k.val≠0 := by
    intro h0
    exact hReady.2.2.2.1 (Fin.ext (h0.trans hd₂.symm))
  have hp : namedParentClause (namedRootPort dst.1 k).1 = dst.1 := by
    rw [hd₁]
    exact namedRootPort_parent_of_child v s j k hk
  have hu := makesValue_from_up src (dst.1,k) false hp hMake
  simpa only [hd₁,namedRootPort_same_half,hi] using hu

section Closed
variable {I : Type} (U : I → Prop)
    (seedA seedB : I → Prop) (followA followB : I → I → Prop)

theorem leastRound_on_closed_ports
    (hA : ∀ j i,U i → followA j i → U j) (hB : ∀ j i,U i → followB j i → U j)
    (hseed : ∀ i,U i → (seedA i ↔ seedB i))
    (hfollow : ∀ j i,U j → U i → (followA j i ↔ followB j i))
    (i : I) (hi : U i) :
    OrderHom.lfp (routeRound seedA followA) i ↔ OrderHom.lfp (routeRound seedB followB) i := by
  rw [leastRound_has_path,leastRound_has_path]
  have he (d : ℕ) (i : I) (hi : U i) :
      pathSupports seedA followA d i ↔ pathSupports seedB followB d i := by
    induction d generalizing i with
    | zero => rfl
    | succ d ih =>
      constructor
      · rintro (h|⟨j,hp,hf⟩)
        · exact Or.inl ((hseed i hi).mp h)
        · have hj := hA j i hi hf
          exact Or.inr ⟨j,(ih j hj).mp hp,(hfollow j i hj hi).mp hf⟩
      · rintro (h|⟨j,hp,hf⟩)
        · exact Or.inl ((hseed i hi).mpr h)
        · have hj := hB j i hi hf
          exact Or.inr ⟨j,(ih j hj).mpr hp,(hfollow j i hj hi).mpr hf⟩
  exact exists_congr (fun d => he d i hi)

end Closed
#print axioms makesValue_from_up
#print axioms upwardFollow_closed
#print axioms leastRound_on_closed_ports
end Response.SATModel.EnergyBridge