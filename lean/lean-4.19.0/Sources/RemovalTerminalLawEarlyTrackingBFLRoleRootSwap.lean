import RemovalTerminalLawEarlyTrackingBFLRoleBase
import RemovalTerminalLawEarlyTrackingBFLRoleTerminal

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess BookPrivateCavity BookJointSurvival
open scoped BigOperators

abbrev bflPairLadder : LadderState := ladderAppend emptyLadder (some 0)

def bflSwapPairRoot : Equiv.Perm (Fin 3) := Equiv.swap 0 1

@[simp] theorem bflSwapPairRoot_zero : bflSwapPairRoot 0=1 := Equiv.swap_apply_left ..
@[simp] theorem bflSwapPairRoot_one : bflSwapPairRoot 1=0 := Equiv.swap_apply_right ..
@[simp] theorem bflSwapPairRoot_two : bflSwapPairRoot 2=2 :=
  Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)

@[simp] theorem bflPairLadder_vertex {N : ℕ} (f : Fin 3→Fin N) (v : ℕ) (h : v<3) :
    bflVertex bflPairLadder f v=(f ⟨v,h⟩).val := by
  unfold bflVertex
  exact dif_pos h

theorem bflPairLadder_live_swap {N : ℕ} (a b : Fin N) (g : Graph) (f : Fin 3→Fin N)
    (hf : f∈ladderLiveRoster bflPairLadder (by decide) N a b g) :
    (f ∘ bflSwapPairRoot)∈ladderLiveRoster bflPairLadder (by decide) N b a g := by
  obtain ⟨hf,ha,hb,hE⟩ := (bflRootedCopies_mem_iff bflPairLadder (by decide) N a b g f).mp hf
  apply (bflRootedCopies_mem_iff bflPairLadder (by decide) N b a g _).mpr
  refine ⟨hf.comp bflSwapPairRoot.injective,?_,?_,?_⟩
  · change f (bflSwapPairRoot 0)=b
    simpa using hb
  · change f (bflSwapPairRoot 1)=a
    simpa using ha
  · intro e he
    have hE' : e=(0,2) ∨ e=(1,2) := by simpa [ladderAppend,emptyLadder] using he
    rcases hE' with rfl | rfl
    · have H := hE (1,2) (by simp [ladderAppend,emptyLadder])
      change canonicalEdge (bflVertex bflPairLadder (f ∘ bflSwapPairRoot) 0)
        (bflVertex bflPairLadder (f ∘ bflSwapPairRoot) 2) ∈ g
      simpa only [bflPairLadder_vertex _ _ (by decide : 0<3),
        bflPairLadder_vertex _ _ (by decide : 1<3),
        bflPairLadder_vertex _ _ (by decide : 2<3),Function.comp_apply,
        bflSwapPairRoot_zero,bflSwapPairRoot_two,Prod.fst,Prod.snd] using H
    · have H := hE (0,2) (by simp [ladderAppend,emptyLadder])
      change canonicalEdge (bflVertex bflPairLadder (f ∘ bflSwapPairRoot) 1)
        (bflVertex bflPairLadder (f ∘ bflSwapPairRoot) 2) ∈ g
      simpa only [bflPairLadder_vertex _ _ (by decide : 0<3),
        bflPairLadder_vertex _ _ (by decide : 1<3),
        bflPairLadder_vertex _ _ (by decide : 2<3),Function.comp_apply,
        bflSwapPairRoot_one,bflSwapPairRoot_two,Prod.fst,Prod.snd] using H

set_option maxHeartbeats 1200000 in
theorem bflPairLadder_hazard_swap {N : ℕ} (a b : Fin N) (T : Finset Offer) (g : Graph) :
    bflRoleNumerator bflPairLadder (by decide) N a b T g (0,2)=
      bflRoleNumerator bflPairLadder (by decide) N b a T g (1,2) := by
  classical
  unfold bflRoleNumerator
  refine Finset.sum_bij' (fun f _ => f ∘ bflSwapPairRoot) (fun f _ => f ∘ bflSwapPairRoot)
    (fun f hf => bflPairLadder_live_swap a b g f hf)
    (fun f hf => bflPairLadder_live_swap b a g f hf) ?_ ?_ ?_
  · intro f _
    funext i
    simp [bflSwapPairRoot]
  · intro f _
    funext i
    simp [bflSwapPairRoot]
  · intro f _
    simp only [Prod.fst,Prod.snd,bflPairLadder_vertex _ _ (by decide : 0<3),
      bflPairLadder_vertex _ _ (by decide : 1<3),bflPairLadder_vertex _ _ (by decide : 2<3),
      Function.comp_apply,bflSwapPairRoot_one,bflSwapPairRoot_two]
    change ((trackingWedges T g (canonicalEdge (f 0).val (f 2).val)).card:ℝ) =
      ((trackingWedges T g (canonicalEdge (f (bflSwapPairRoot 1)).val (f (bflSwapPairRoot 2)).val)).card:ℝ)
    rw [bflSwapPairRoot_one,bflSwapPairRoot_two]

theorem bflPairLadder_true_firstRoot_feedback {N : ℕ}
    (a b : Fin N) (hab : a≠b) (T : Finset Offer) (g : Graph)
    (hT : ∀ t,t∈T ↔ faceVerts t⊆Finset.range N) (hg : ∀ e∈g,e.1<e.2)
    (κ : ℝ) :
    let W := (bflRootedCopies bflPairLadder (by decide) N a b g:ℝ)
    let child := (bflRootedCopies (ladderAppend bflPairLadder (some 1)) (by decide) N b a g:ℝ)
    |bflRoleNumerator bflPairLadder (by decide) N a b T g (0,2)-κ*W-(child-κ*W)|≤3*W := by
  have hW : (bflRootedCopies bflPairLadder (by decide) N a b g:ℝ) =
      (bflRootedCopies bflPairLadder (by decide) N b a g:ℝ) := by
    rw [bflRole_one_count a b hab g T hT hg,bflRole_one_count b a hab.symm g T hT hg]
    simp [canonicalEdge,min_comm,max_comm]
  have hS : LadderGood bflPairLadder := by simp [LadderGood,ladderAppend,emptyLadder]
  have hE : (1,bflPairLadder.last)∈bflPairLadder.edges := by decide
  have hX := bflRole_actual_terminal_child bflPairLadder (ladderAppend bflPairLadder (some 1))
    hS .one rfl N b a T g hT hg 1 hE rfl κ
  dsimp only
  rw [bflPairLadder_hazard_swap,hW]
  norm_num [show bflPairLadder.last=2 by rfl] at hX ⊢
  exact hX
end JSP960.RemovalTerminalLaw
