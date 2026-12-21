module

public import CriticalQueryActualLateNativeQueryObservationAtoms
public import CriticalQueryActualLateNativeNominalDensityTV
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open JSP960.TerminalDegreeAdaptive
open Real Finset Predictable Poissonization Reference
open scoped Classical
noncomputable section

/-- Direct independent-edge graph with no veto. Unused bit locations
are discarded, precisely as in the conditioned reference. -/
def nativeERPlainOrdinalLaw (k : ℕ) (q : ℝ) (hq : 0<q) (h1 : q<1) : FiniteLaw (Finset (Fin k×Fin k)) :=
  mapLaw (bitField (E:=Finset (Fin k)) q hq.le h1.le)
    (fun y=>literalInducedPairs (referenceRosterGraph (univ : Finset (Fin k)) y) univ)

theorem native_tf_to_plain_er_tv (k : ℕ) (q : ℝ) (hq : 0<q) (h1 : q<1) :
    EventTVBound (nativeERResidualOrdinalLaw k q hq h1).mass
      (nativeERPlainOrdinalLaw k q hq h1).mass ((k.choose 3:ℝ)*q^3) := by
  let R : Finset (Fin k) := univ
  let P := bitField (E:=Finset (Fin k)) q hq.le h1.le
  let A := erTriangleFree R
  let read (y : Finset (Fin k)→Bool) := literalInducedPairs (referenceRosterGraph R y) R
  have hA : 0<eventProb P A := eventProb_of_positive_atom _ _ (fun _=>false)
    (reference_zero_bits_triangle_free R) (er_bit_atom_positive hq h1 _)
  have hC : criticalReferenceTFLaw R q hq h1=nativeConditionalFiniteLaw P A hA := rfl
  have hMass := native_conditioning_half_l1_exact P A hA
  have hTotal := probability_compl_sum P A
  change eventProb P A+eventProb P (fun x=>¬A x)=1 at hTotal
  have hV := native_reference_raw_tf_lower_union k q hq h1
  have hV' : 1-(k.choose 3:ℝ)*q^3≤eventProb P A := hV
  have h0 : halfMassL1 (nativeERPlainOrdinalLaw k q hq h1) (nativeERResidualOrdinalLaw k q hq h1)≤
      (k.choose 3:ℝ)*q^3 := by
    change halfMassL1 (mapLaw P read) (mapLaw (criticalReferenceTFLaw R q hq h1) read)≤_
    rw [hC]
    exact (halfMassL1_mapLaw_contraction _ _ _).trans (by linarith only [hMass,hTotal,hV'])
  intro E
  rw [abs_sub_comm]
  exact (eventTV_of_halfMassL1 _ _ E).trans h0

theorem native_nominal_rate_upper_by_inv_sqrt (n : ℕ) (hn : 64≤n) :
    nativeNominalQ n≤2/√(n:ℝ) := by
  let N := (n:ℝ)
  let R := √N
  let d := nativeDegreeScale n
  have hN : (64:ℝ)≤N := by unfold N; exact_mod_cast hn
  have hN0 : 0<N := by linarith only [hN]
  have hR0 : 0<R := Real.sqrt_pos.mpr hN0
  have hD : d≤R := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) hR0.le).mp
    have hd2 : d^2=N/2 := Real.sq_sqrt (by positivity)
    have hR2 : R^2=N := Real.sq_sqrt hN0.le
    change d^2≤R^2
    rw [hd2,hR2]
    linarith only [hN]
  change d/(N-1)≤2/R
  have hN1 : 0<N-1 := by linarith only [hN]
  apply (div_le_div_iff₀ hN1 hR0).mpr
  have hZ := mul_le_mul_of_nonneg_right hD hR0.le
  nlinarith only [hZ,Real.sq_sqrt hN0.le,hN]

#print axioms native_tf_to_plain_er_tv
end
end JSP960.CriticalQuery.FixedSample

