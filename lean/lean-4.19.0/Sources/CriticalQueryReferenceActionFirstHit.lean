module

public import CriticalQueryReferenceActionResidualTF
public import CriticalQueryReferenceFirstHitTriangle
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]

theorem referenceAction_disjoint_congr (R A : Finset V) (g : RefFIFOState V→Prop)
    (i : ℕ) (x y : Finset V→Bool)
    (hxy : ∀ e,¬e⊆A→x e=y e) :
    Disjoint A (referenceActionState R g x i).found ↔
      Disjoint A (referenceActionState R g y i).found := by
  classical
  have H (x y : Finset V→Bool) (hxy : ∀ e,¬e⊆A→x e=y e)
      (hd : Disjoint A (referenceActionState R g x i).found) :
      Disjoint A (referenceActionState R g y i).found := by
    let F := referenceFullFIFO R
    let n := referenceActionTime R g x i
    have hTrace : F.readTrace y n refFIFOStart=F.readTrace x n refFIFOStart := by
      apply (F.trace_fiber_iff x y n refFIFOStart).mpr
      intro e b he
      have hSub : ¬e⊆A := by
        intro h
        have hU : ∀ t∈({e} : Finset (Finset V)),
            Disjoint (F.vertices t) (F.discovered (F.run x n refFIFOStart)) := by
          intro t ht
          rw [mem_singleton.mp ht]
          exact hd.mono_left h
        have HH := reference_genuinely_unseen_inside_disjoint_trace F x refFIFOStart n {e} hU e b he
        exact (mem_sdiff.mp HH).2 (mem_singleton_self e)
      exact (hxy e hSub).symm.trans ((F.trace_fiber_iff x x n refFIFOStart).mp rfl e b he)
    have hT := (referenceActionTape_fiber R g i x y).mpr hTrace.symm
    rw [←referenceActionState_known R g i x y hT]
    exact hd
  exact ⟨H x y hxy,H y x (fun e he=>(hxy e he).symm)⟩


theorem referenceAction_triangle_hit_factor (R t : Finset V) (g : RefFIFOState V→Prop)
    (ht : t∈triangleRoster R) (q : ℝ) (hp : 0≤q) (hq : q≤1) (i : ℕ) :
    let p := bitField (E:=Finset V) q hp hq
    let D := fun w => (referenceActionState R g w i).found
    eventProb p (fun w => allPresent (triangleMask t) w∧¬Disjoint t (D w)) =
      q^3*eventProb p (fun w=>¬Disjoint t (D w)) := by
  classical
  dsimp only
  let X := triangleMask t
  let p := bitField (E:=Finset V) q hp hq
  let p₀ := bitField (E:=↥X) q hp hq
  let p₁ := bitField (E:={e // e∉X}) q hp hq
  let P := split (fun e => e∈X)
  let A (x : X→Bool) := ∀ e,x e=true
  let fill (y : {e // e∉X}→Bool) (e : Finset V) : Bool := if h : e∈X then false else y ⟨e,h⟩
  let Hit (w : Finset V→Bool) := ¬Disjoint t (referenceActionState R g w i).found
  let B (y : {e // e∉X}→Bool) := Hit (fill y)
  have hA : allPresent X=(fun w => A (P w).1) := by
    funext w
    exact propext ⟨fun h e => h e.val e.prop,fun h e he => h ⟨e,he⟩⟩
  have hB : Hit=(fun w => B (P w).2) := by
    funext w
    apply propext (not_congr (referenceAction_disjoint_congr R t g i w (fill (P w).2) ?_))
    intro e he
    have hEx : e∉X := fun H => he (mem_powersetCard.mp H).1
    simp [fill,split,P,hEx]
  have hAprob : q^3=eventProb p₀ A := by
    have HA := eventProb_all_present X q hp hq
    have hX : X.card=3 := triangleMask_card ht
    rw [hX,hA] at HA
    exact HA.symm.trans (eventProb_bit_restrict X q hp hq A)
  have hBprob : eventProb p Hit=eventProb p₁ B := by
    rw [hB]
    have H := eventProb_bit_split X q hp hq (fun _ => True) B
    dsimp only at H
    rw [eventProb_true,one_mul] at H
    have He : (fun w : Finset V→Bool => True ∧ B ((split (fun e => e∈X) w).2)) =
        (fun w : Finset V→Bool => B (P w).2) := by
      funext w
      exact propext ⟨And.right,fun h => ⟨trivial,h⟩⟩
    rwa [He] at H
  change eventProb p (fun w => allPresent X w ∧ Hit w)=_
  rw [hA,hBprob,hAprob,hB]
  exact eventProb_bit_split X q hp hq A B

end
end JSP960.CriticalQuery.Reference
