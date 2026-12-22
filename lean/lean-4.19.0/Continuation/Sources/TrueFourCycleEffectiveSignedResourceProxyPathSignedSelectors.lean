module

public import TrueFourCycleEffectiveSignedResourceProxyPathSignedPhysicalLengthReindex
public import TrueFourCycleEffectiveSignedResourceProxyPathSignedHeadGeometry
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped Classical BigOperators
noncomputable section

def effectiveProxySpokeIndexHead (L d dB : ℕ) (k : Fin (L+1)) : Prop :=
  if k.val=0∨k.val=L then L-1<dB
  else k.val-1<d ∧ L-k.val-1<d

def effectiveProxyFaceIndexHead (L d : ℕ) (j : Fin L) : Prop :=
  j.val<d ∧ j.rev.val<d

/-- The exact selector used in the physical word correction matches
the two rectangular heads and the analogous one-arm boundary head.
This is independent of the word's true graph labels. -/
theorem effective_proxy_signed_selector_geometry
    (L d₀ d₁ d₂ s : ℕ) (hL : 0<L)
    (hs₀ : 2*s≤d₀) (hs₁ : 2*s≤d₁) (hs₂ : 2*s≤d₂) :
    let W := 2*max d₀ (max d₁ d₂)+3
    (∀ k : Fin (L+1),effectiveProxySpokeIndexHead L d₀ d₂ k→L<W) ∧
    (∀ j : Fin L,effectiveProxyFaceIndexHead L d₁ j→L<W) ∧
    (∀ k : Fin (L+1),¬effectiveProxySpokeIndexHead L d₀ d₂ k→2*s≤L+1) ∧
    (∀ j : Fin L,¬effectiveProxyFaceIndexHead L d₁ j→2*s≤L+1) := by
  intro W
  have h₀ : 2*d₀+3≤W := by
    unfold W
    have := le_max_left d₀ (max d₁ d₂)
    omega
  have h₁ : 2*d₁+3≤W := by
    unfold W
    have H := (le_max_left d₁ d₂).trans (le_max_right d₀ (max d₁ d₂))
    omega
  have h₂ : 2*d₂+3≤W := by
    unfold W
    have H := (le_max_right d₁ d₂).trans (le_max_right d₀ (max d₁ d₂))
    omega
  refine ⟨?_,?_,?_,?_⟩
  · intro k hk
    have h := k.isLt
    unfold effectiveProxySpokeIndexHead at hk
    split at hk
    · omega
    · rename_i hInterior
      have hK : 0<k.val ∧ k.val<L := by
        constructor <;> omega
      omega
  · intro j hj
    have hj' := j.isLt
    have hJ := Fin.val_rev j
    have hOrd := hj.1
    have hRev := hj.2
    omega
  · intro k hk
    have h := k.isLt
    unfold effectiveProxySpokeIndexHead at hk
    split at hk
    · omega
    · by_contra! h'
      apply hk
      omega
  · intro j hj
    have hj' := j.isLt
    have hJ := Fin.val_rev j
    by_contra! h
    apply hj
    constructor <;> omega

theorem effective_proxy_signed_interior_selector
    {L : ℕ} (j : Fin (L-1)) (d dB : ℕ) :
    effectiveProxySpokeIndexHead L d dB ⟨j.val+1,by have := j.isLt;omega⟩ ↔
      (j.val,j.rev.val)∈range d ×ˢ range d := by
  have hj := j.isLt
  have hr := Fin.val_rev j
  have h0 : ¬(j.val+1=0∨j.val+1=L) := by omega
  change (if j.val+1=0∨j.val+1=L then L-1<dB else
      j.val+1-1<d ∧ L-(j.val+1)-1<d) ↔ _
  rw [ite_eq_right h0,mem_product,mem_range,mem_range]
  omega

theorem effective_proxy_signed_face_selector
    {L : ℕ} (j : Fin L) (d : ℕ) :
    effectiveProxyFaceIndexHead L d j ↔ (j.val,j.rev.val)∈range d ×ˢ range d := by
  simp only [effectiveProxyFaceIndexHead,mem_product,mem_range]

#print axioms effective_proxy_signed_selector_geometry
#print axioms effective_proxy_signed_interior_selector
#print axioms effective_proxy_signed_face_selector
end
end JSP960.TrueFourCycle
