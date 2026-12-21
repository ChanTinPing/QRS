module

public import CriticalQueryActualLateNativeReferenceForestError0795
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Filter SimpleGraph Predictable Poissonization Reference
open scoped Classical Topology
noncomputable section

set_option maxHeartbeats 1500000 in
theorem native_0795_reference_atom_from_roster (A ε : ℝ) (hA : 0≤A) (hε : 0<ε) :
    ∀ᶠ R : ℝ in atTop,∀ (r M : ℕ) (K : Finset ℕ) (w : Finset (Fin r)→Bool) (q : ℝ)
      (hq : 0<q) (h1 : q<1), erTriangleFree (univ : Finset (Fin r)) w →
      let C := nativeLabelledCycleKey r K (nativeReferenceCycleBitsRead r w)
      let U := (univ : Finset (Fin r))\C.1
      let k := U.card
      let s := C.1.card
      let c := (r:ℝ)*q
      let i := ∑ m∈range (M-3),referenceCycleRate c (m+3)
      R/2≤(r:ℝ) → (s:ℝ)≤A*R^(41/100:ℝ) →
      R^(21/100:ℝ)≤(M:ℝ) → R^(-41/200:ℝ)/128≤1-c →
      C.2.card=2*s →
      (eventProb (bitField (E:=↥(U.powersetCard 2)) q hq.le h1.le)
        (fun x=>(forestRosterBitGraph U x).IsAcyclic)=
        eventProb (bitField (E:=Finset (Fin k)) q hq.le h1.le)
          (fun x=>(referenceRosterGraph (univ : Finset (Fin k)) x).IsAcyclic)) →
      (1-ε)*q^s*Real.exp (-c*(s:ℝ)-i) ≤
      eventProb (nativeERResidualLabelledLaw r q hq h1)
        (fun E=>nativeLabelledCycleKey r K E=C∧nativeCycleOutsideAcyclic r C E) := by
  filter_upwards [native_0795_reference_atom_error A ε hA hε,eventually_ge_atTop (1:ℝ)] with R hErr hR
  intro r M K w q hq h1 hTF C U k s c i hr hS hM hδ hCy hRoster
  have hkr : k≤r := by
    dsimp only [k]
    simpa [Fintype.card_fin] using card_le_univ U
  have hSize : r-k=s := by
    have hh := card_sdiff (subset_univ C.1)
    rw [card_univ,Fintype.card_fin] at hh
    change k=r-s at hh
    have hs : s≤r := by simpa [s,Fintype.card_fin] using card_le_univ C.1
    omega
  have hSmall : ((r-k:ℕ):ℝ)≤A*R^(41/100:ℝ) := by rwa [hSize]
  obtain ⟨hr3,hk2,_,hE⟩ := hErr r k M q hkr hr hSmall hM hq.le hδ
  try dsimp only at hE
  rw [hSize] at hE
  have hc : c<1 := by
    have hL : 0<R^(-41/200:ℝ)/128 := by
      exact div_pos (Real.rpow_pos_of_pos (by linarith) _) (by norm_num)
    linarith only [hδ,hL]
  have h := native_reference_cyclic_atom_lower_of_roster r (M-3) hr3 K w q hq h1 hc hTF hk2 hRoster
  try dsimp only at h
  let D₀ := c*(s:ℝ)*q/(1-q)+2/(k:ℝ)^2+(1/2+Real.exp (1/6))/(r:ℝ)+c^(M-3+4)/(1-c)
  have hD : D₀≤ε := hE
  have hF : C.2.card/2=s := by omega
  have h' : q^(C.2.card/2)*Real.exp (-c*(s:ℝ)-i-D₀)≤
      eventProb (nativeERResidualLabelledLaw r q hq h1)
        (fun E=>nativeLabelledCycleKey r K E=C∧nativeCycleOutsideAcyclic r C E) := by
    refine le_trans ?_ h
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hq.le _)
    apply Real.exp_le_exp.mpr
    change _≤-c*(s:ℝ)-c*(s:ℝ)*q/(1-q)-i-(2/(k:ℝ)^2+(1/2+Real.exp (1/6))/(r:ℝ)+c^(M-3+4)/(1-c))
    unfold D₀
    ring_nf
    exact le_rfl

  rw [hF] at h'
  have hRel : 1-ε≤Real.exp (-D₀) := by linarith only [hD,Real.add_one_le_exp (-D₀)]
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_right hRel (show 0≤q^s*Real.exp (-c*(s:ℝ)-i) by positivity)).trans
    (by
      calc
        _=q^s*Real.exp (-c*(s:ℝ)-i-D₀) := by
          rw [show -c*(s:ℝ)-i-D₀=(-D₀)+(-c*(s:ℝ)-i) by ring,Real.exp_add]
          ring
        _≤_ := h')

#print axioms native_0795_reference_atom_from_roster
end
end JSP960.CriticalQuery.FixedSample
