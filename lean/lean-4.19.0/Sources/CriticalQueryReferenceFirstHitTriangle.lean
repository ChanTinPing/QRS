module

public import CriticalQueryReferenceFirstHit
public import CriticalQueryReferenceERTriangleGeometry
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset
open scoped BigOperators
noncomputable section
variable {V State : Type*} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 2200000 in
theorem er_triangle_hit_factor (F : AnchoredExposure V (Finset V) State)
    (hF : ∀ e,F.vertices e=e) (q : ℝ) (hp : 0≤q) (hq : q≤1)
    (R t : Finset V) (ht : t∈triangleRoster R) (n : ℕ) (s : State) :
    let p := bitField (E:=Finset V) q hp hq
    eventProb p (fun w => allPresent (triangleMask t) w∧F.hits t n s w) =
      q^3*eventProb p (F.hits t n s) := by
  classical
  let X := triangleMask t
  let p := bitField (E:=Finset V) q hp hq
  let p₀ := bitField (E:=↥X) q hp hq
  let p₁ := bitField (E:={e // e∉X}) q hp hq
  let P := split (fun e => e∈X)
  let A (x : X→Bool) := ∀ e,x e=true
  let fill (y : {e // e∉X}→Bool) (e : Finset V) : Bool := if h : e∈X then false else y ⟨e,h⟩
  let B (y : {e // e∉X}→Bool) := F.hits t n s (fill y)
  have hA : allPresent X=(fun w => A (P w).1) := by
    funext w
    exact propext ⟨fun h e => h e.val e.prop,fun h e he => h ⟨e,he⟩⟩
  have hB : F.hits t n s=(fun w => B (P w).2) := by
    funext w
    apply propext (F.hits_congr_off_inside t n s w (fill (P w).2) ?_)
    intro e he
    have hEx : e∉X := by
      intro H
      apply he
      rw [hF]
      exact (mem_powersetCard.mp H).1
    simp [fill,split,P,hEx]
  have hAprob : q^3=eventProb p₀ A := by
    have HA := eventProb_all_present X q hp hq
    have hX : X.card=3 := triangleMask_card ht
    rw [hX,hA] at HA
    have Hb := eventProb_bit_restrict X q hp hq A
    exact HA.symm.trans Hb
  have hBprob : eventProb p (F.hits t n s)=eventProb p₁ B := by
    rw [hB]
    have H := eventProb_bit_split X q hp hq (fun _ => True) B
    dsimp only at H
    rw [eventProb_true,one_mul] at H
    have He : (fun w : Finset V→Bool => True ∧ B ((split (fun e => e∈X) w).2)) =
        (fun w : Finset V→Bool => B (P w).2) := by
      funext w
      exact propext ⟨And.right,fun h => ⟨trivial,h⟩⟩
    rwa [He] at H
  dsimp only
  rw [hA,hBprob,hAprob,hB]
  exact eventProb_bit_split X q hp hq A B

end
end JSP960.CriticalQuery.Reference
