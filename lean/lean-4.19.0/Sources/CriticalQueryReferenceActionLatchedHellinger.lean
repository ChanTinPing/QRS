module

public import CriticalQueryReferenceActionLatchedPath
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset Predictable
noncomputable section
variable {V : Type*} [DecidableEq V]

def referenceLatchedIdeal (r W J B : ℕ) (q : ℝ) (g : ℕ×ℕ→Prop)
    (h : List (VisibleFIFOReport (Fin (J+1)) W)) :
    FiniteLaw (VisibleFIFOReport (Fin (J+1)) W) := by
  classical
  exact if g (referenceLatchedCoordinates g h) then visibleFIFOPoisson r W q (rankBinSize B) h
    else referenceNoneAction W

def referenceActionBill (r K W : ℕ) (q : ℝ) : ℝ :=
  2*(r:ℝ)*q^2+4*(((K:ℝ)+W)*q^2*W+r*q^3*(W:ℝ)^2)

theorem referenceAction_uniform_latched_hsq
    (R : Finset V) (g : ℕ×ℕ→Prop) (J B W K : ℕ)
    (hB : 0<B) (hBW : W≤(J+1)*B)
    (hg : ∀ s,g s→s.1≤W ∧ s.2-s.1<R.card ∧ s.2-s.1≤K)
    (q : ℝ) (hp : 0≤q) (hq : q≤1)
    (hBudget : (R.card:ℝ)*q*W+(K:ℝ)+W≤R.card)
    (i : ℕ) (x : Finset V→Bool) :
    let G := g ∘ (referenceActionCoordinates : RefFIFOState V→ℕ×ℕ)
    let b := referenceRankBin (V:=V) J B
    let h := referenceGraphHistory (referenceActionOut R G W b) i x
    hsq (referenceActionChosenKernel R g J B W q hp hq h)
        (referenceLatchedIdeal R.card W J B q g h) ≤ referenceActionBill R.card K W q := by
  classical
  dsimp only
  let G := g ∘ (referenceActionCoordinates : RefFIFOState V→ℕ×ℕ)
  let b := referenceRankBin (V:=V) J B
  let h := referenceGraphHistory (referenceActionOut R G W b) i x
  let s := referenceActionState R G x i
  let d := referenceLatchedCoordinates g h
  have hg' : ∀ s,g s→s.1≤W ∧ s.2-s.1<R.card := fun z hz=>⟨(hg z hz).1,(hg z hz).2.1⟩
  have ha := referenceAction_latch_agrees R g W i hg' b x
  change (G s↔g d) ∧ (G s→ referenceActionCoordinates s=d) at ha
  have hk := referenceAction_chosen_kernel_on_history R g J B W hB hBW hg' q hp hq i x
  change referenceActionFineKernel R G W q hp hq b s=referenceActionChosenKernel R g J B W q hp hq h at hk
  change hsq (referenceActionChosenKernel R g J B W q hp hq h) (referenceLatchedIdeal R.card W J B q g h)≤_
  rw [←hk]
  by_cases hD : g d
  · have hs := ha.1.mpr hD
    have hH := hg _ hs
    have hClean := referenceActionState_clean R G x i
    have hKnown : s.found.card=s.processed.card+s.queue.length := hClean.card_known
    have hWL : s.queue.length≤W := hH.1
    have hKL : s.processed.card≤K := by
      have h := hH.2.2
      change s.found.card-s.queue.length≤K at h
      omega
    have hRun : G s ∧ s.processed.card<R.card := by
      refine ⟨hs,?_⟩
      have h := hH.2.1
      change s.found.card-s.queue.length<R.card at h
      omega
    have hDec := (referenceLatchedCoordinates_active g h hD).symm.trans (ha.2 hs).symm
    have hSlot j := reference_old_rank_slot_size J B hB s hClean.nodup
      ((List.tail_sublist s.queue).length_le.trans (hWL.trans hBW)) j
    have hm : (R\s.found).card≤R.card := card_le_card sdiff_subset
    have hSub : s.found.card≤R.card := card_le_card hClean.found
    have hf : (s.found.card:ℝ)≤(K:ℝ)+W := by exact_mod_cast (by omega : s.found.card≤K+W)
    have hL : (s.queue.tail.toFinset.card:ℝ)≤W := by
      exact_mod_cast ((List.toFinset_card_le _).trans ((List.tail_sublist s.queue).length_le.trans hWL))
    have hG : (∑ j : Fin (J+1),(R.card:ℝ)*q^2*(rankBinSize B (s.queue.length-1) j:ℝ))≤
        ((R.card-s.found.card:ℕ):ℝ)*q := by
      rw [←mul_sum]
      simp_rw [←hSlot]
      rw [referenceSlotSize_sum,Fintype.card_coe,Nat.cast_sub hSub]
      have hA : (R.card:ℝ)*q*(s.queue.tail.toFinset.card:ℝ)≤(R.card:ℝ)*q*W :=
        mul_le_mul_of_nonneg_left hL (by positivity)
      calc
        _ = ((R.card:ℝ)*q*(s.queue.tail.toFinset.card:ℝ))*q := by ring
        _ ≤ (((R.card:ℝ)-s.found.card)*q) := mul_le_mul_of_nonneg_right (by linarith) hp
    have H := referenceAction_common_oracle_hsq R G W i q hp hq b (rankBinSize B) x h hRun hDec hSlot hG
    rw [show referenceLatchedIdeal R.card W J B q g h=visibleFIFOPoisson R.card W q (rankBinSize B) h by
      exact ite_eq_left hD]
    apply H.trans
    simp only [referenceActionBill]
    have hD' : (R.card:ℝ)-(R\s.found).card=(s.found.card:ℝ) := by
      rw [card_sdiff_of_subset hClean.found,Nat.cast_sub hSub]; ring
    rw [hD']
    have h1 := mul_le_mul_of_nonneg_right (show ((R\s.found).card:ℝ)≤R.card by exact_mod_cast hm) (sq_nonneg q)
    have h2 := mul_le_mul (mul_le_mul_of_nonneg_right hf (sq_nonneg q)) hL
      (by positivity : 0≤(s.queue.tail.toFinset.card:ℝ)) (by positivity : 0≤((K:ℝ)+W)*q^2)
    have h3 := mul_le_mul
      (mul_le_mul_of_nonneg_right (show ((R\s.found).card:ℝ)≤R.card by exact_mod_cast hm) (pow_nonneg hp 3))
      (pow_le_pow_left₀ (by positivity : 0≤(s.queue.tail.toFinset.card:ℝ)) hL 2)
      (sq_nonneg _) (by positivity : 0≤(R.card:ℝ)*q^3)
    linarith
  · have hNS : ¬(G s ∧ s.processed.card<R.card) := fun H=>hD (ha.1.mp H.1)
    rw [show referenceLatchedIdeal R.card W J B q g h=referenceNoneAction W by exact ite_eq_right hD]
    simp only [referenceActionFineKernel,hNS,ite_false,hsq_self]
    unfold referenceActionBill
    positivity

end
end JSP960.CriticalQuery.Reference
