module

public import CriticalQueryReferenceActionLatchedLaw
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset Predictable
noncomputable section
variable {V : Type*} [DecidableEq V]

def referenceActionChosenKernel
    (R : Finset V) (g : ℕ×ℕ→Prop) (J B W : ℕ)
    (q : ℝ) (hp : 0≤q) (hq : q≤1) (h : List (VisibleFIFOReport (Fin (J+1)) W)) :
    FiniteLaw (VisibleFIFOReport (Fin (J+1)) W) := by
  classical
  let G := g ∘ (referenceActionCoordinates : RefFIFOState V→ℕ×ℕ)
  let out := referenceActionOut R G W (referenceRankBin J B)
  exact if H : ∃ z : ℕ×(Finset V→Bool),referenceGraphHistory out z.1 z.2=h then
    let z := Classical.choose H
    referenceActionFineKernel R G W q hp hq (referenceRankBin J B) (referenceActionState R G z.2 z.1)
  else referenceNoneAction W

theorem referenceAction_same_visible_kernel
    (R : Finset V) (g : ℕ×ℕ→Prop) (J B W : ℕ)
    (hB : 0<B) (hBW : W≤(J+1)*B) (hg : ∀ s,g s→s.1≤W ∧ s.2-s.1<R.card)
    (q : ℝ) (hp : 0≤q) (hq : q≤1) (i j : ℕ) (x y : Finset V→Bool) :
    let G := g ∘ (referenceActionCoordinates : RefFIFOState V→ℕ×ℕ)
    let b := referenceRankBin (V:=V) J B
    let out := referenceActionOut R G W b
    referenceGraphHistory out i x=referenceGraphHistory out j y →
      referenceActionFineKernel R G W q hp hq b (referenceActionState R G x i)=
      referenceActionFineKernel R G W q hp hq b (referenceActionState R G y j) := by
  classical
  dsimp only
  intro hh
  let G := g ∘ (referenceActionCoordinates : RefFIFOState V→ℕ×ℕ)
  let s := referenceActionState R G x i
  let t := referenceActionState R G y j
  have hs := referenceAction_latch_agrees R g W i hg (referenceRankBin J B) x
  have ht := referenceAction_latch_agrees R g W j hg (referenceRankBin J B) y
  dsimp only at hs ht
  let b := referenceRankBin (V:=V) J B
  let out := referenceActionOut R G W b
  let d := referenceLatchedCoordinates g (referenceGraphHistory out i x)
  change referenceGraphHistory out i x=referenceGraphHistory out j y at hh
  change (G t↔g (referenceLatchedCoordinates g (referenceGraphHistory out j y))) ∧
    (G t→ referenceActionCoordinates t=referenceLatchedCoordinates g (referenceGraphHistory out j y)) at ht
  rw [←hh] at ht
  change (G s↔g d) ∧ (G s→ referenceActionCoordinates s=d) at hs
  change (G t↔g d) ∧ (G t→ referenceActionCoordinates t=d) at ht
  change referenceActionFineKernel R G W q hp hq b s=
    referenceActionFineKernel R G W q hp hq b t
  by_cases hD:g d
  · have hS := referenceActionState_clean R G x i
    have hT := referenceActionState_clean R G y j
    have hA (u : RefFIFOState V) (hu : RefFIFOBatchClean R u) (hv : G u) : u.processed.card<R.card := by
      have hK := hu.card_known
      have hM := (hg _ hv).2
      change u.found.card-u.queue.length<R.card at hM
      omega
    exact referenceActionFineKernel_eq_of_coordinates R g J B W hB hBW q hp hq s t hS hT
      (hs.1.mpr hD) (ht.1.mpr hD) (hA _ hS (hs.1.mpr hD)) (hA _ hT (ht.1.mpr hD))
      (hg _ (hs.1.mpr hD)).1 ((hs.2 (hs.1.mpr hD)).trans (ht.2 (ht.1.mpr hD)).symm)
  · have zS : ¬(G s ∧ s.processed.card<R.card) := fun H=>hD (hs.1.mp H.1)
    have zT : ¬(G t ∧ t.processed.card<R.card) := fun H=>hD (ht.1.mp H.1)
    simp [referenceActionFineKernel,zS,zT]

theorem referenceAction_chosen_kernel_on_history
    (R : Finset V) (g : ℕ×ℕ→Prop) (J B W : ℕ)
    (hB : 0<B) (hBW : W≤(J+1)*B) (hg : ∀ s,g s→s.1≤W ∧ s.2-s.1<R.card)
    (q : ℝ) (hp : 0≤q) (hq : q≤1) (i : ℕ) (x : Finset V→Bool) :
    let G := g ∘ (referenceActionCoordinates : RefFIFOState V→ℕ×ℕ)
    let b := referenceRankBin (V:=V) J B
    let h := referenceGraphHistory (referenceActionOut R G W b) i x
    referenceActionFineKernel R G W q hp hq b (referenceActionState R G x i)=
      referenceActionChosenKernel R g J B W q hp hq h := by
  classical
  dsimp only
  simp only [referenceActionChosenKernel]
  split
  next h =>
    exact referenceAction_same_visible_kernel R g J B W hB hBW hg q hp hq i
      (Classical.choose h).1 x (Classical.choose h).2 (Classical.choose_spec h).symm
  next h => exact (h ⟨(i,x),rfl⟩).elim

variable [Fintype V]
/-- The actual coarse rank-bin history of the stopped ER exploration
has the exact product-of-visible-kernels law. The downstream TV proof
can compare this Markov law against the shared policy. -/
theorem referenceAction_chosen_path_law
    (R : Finset V) (g : ℕ×ℕ→Prop) (J B W : ℕ)
    (hB : 0<B) (hBW : W≤(J+1)*B) (hg : ∀ s,g s→s.1≤W ∧ s.2-s.1<R.card)
    (q : ℝ) (hp : 0<q) (hq : q<1) (n : ℕ) :
    let G := g ∘ (referenceActionCoordinates : RefFIFOState V→ℕ×ℕ)
    mapLaw (bitField (E:=Finset V) q hp.le hq.le)
      (referenceGraphReportPath (referenceActionOut R G W (referenceRankBin J B)) n 0)=
        pathLaw (referenceActionChosenKernel R g J B W q hp.le hq.le) [] n := by
  dsimp only
  exact referenceAction_visible_path_law _ _ _ q hp hq _ _
    (referenceAction_chosen_kernel_on_history R g J B W hB hBW hg q hp.le hq.le) n

end
end JSP960.CriticalQuery.Reference
