module

public import TrueFourCycleIndependentOffFreshNativeLongPortPartition
public import TrueFourCycleIndependentOffFreshCanonicalNativeSector
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Set Filter
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

/-- Fixed root, original native nonempty-trunk long cells, and
their literal coefficients. The host path incidence has already
been reduced to exact trunk/port tags and their relative counts.
The negative convolution absorbs the leading signed term;
only price/count remainders use the unsigned mass budget. -/
theorem off_fresh_actual_root_long_signed_from_cells {J P : Type*}
    (N cap : ℕ) (G : Graph) (e : Edge) (base : Offer)
    (trunks : ℕ→ℕ→ℕ→Finset J) (ports : ℕ→ℕ→ℕ→J→Finset P)
    (tag : ℕ→ℕ→ℕ→DegreeGateHostMarkedObject→J×P)
    (h p dial M α β ξ U : ℝ) (hh : 0<h) (hp : 0≤p)
    (hM : 0≤M) (hα : 0≤α) (hβ : 0≤β) (hξ : 0≤ξ)
    (K L j0 : ℕ) (hCut : j0≤L)
    (hS : 0≤h*degreeGatePriorityPrimitive h 1) (hQ : 0≤degreeGateModelQ h 1)
    (hShort : ∀ u∈Icc 0 (h*degreeGatePriorityPrimitive h 1),|offFreshArmTaylor j0 u|≤M) :
    let S := h*degreeGatePriorityPrimitive h 1
    let dA := (1/2:ℝ)^L*Real.exp (4*S)
    let dT := (1/2:ℝ)^K*Real.exp (4*S)
    let Γ := α+β+α*β
    let cell := fun j m i =>
      (offFreshCanonicalNativeSector N cap (j+1+i) (j+1+(m-i)) (j+1) G base).filter (fun z=>z.1=e)
    let w := fun j m i => degreeGateModelQ h 1*degreeGateForkMass h i (m-i) (j+1) 1
    (∀ j∈range K,∀ m∈Finset.Ico j0 L,∀ i∈range (m+1),∀ z∈cell j m i,
      (tag j m i z).1∈trunks j m i ∧ (tag j m i z).2∈ports j m i (tag j m i z).1) →
    (∀ j∈range K,∀ m∈Finset.Ico j0 L,∀ i∈range (m+1),
      |((trunks j m i).card:ℝ)-(2:ℝ)^j*h^(j+1)|≤α*((2:ℝ)^j*h^(j+1))) →
    (∀ j∈range K,∀ m∈Finset.Ico j0 L,∀ i∈range (m+1),∀ a∈trunks j m i,
      (ports j m i a).card=6) →
    (∀ j∈range K,∀ m∈Finset.Ico j0 L,∀ i∈range (m+1),∀ a∈trunks j m i,∀ b∈ports j m i a,
      |(((cell j m i).filter (fun z=>tag j m i z=(a,b))).card:ℝ)-p*h^m|≤β*(p*h^m)) →
    (∀ j∈range K,∀ m∈Finset.Ico j0 L,∀ i∈range (m+1),0≤w j m i) →
    (∀ j∈range K,∀ m∈Finset.Ico j0 L,∀ i∈range (m+1),∀ z∈cell j m i,
      |degreeGateNativeMarkedCoefficient N cap G 1 dial z-(-1:ℝ)^(j+1+m)*w j m i|≤ξ*w j m i) →
    (∑ j∈range K,∑ m∈Finset.Ico j0 L,∑ i∈range (m+1),
      w j m i*((6*p)*(2:ℝ)^j*h^(j+1+m)))≤U →
    |∑ j∈range K,∑ m∈Finset.Ico j0 L,∑ i∈range (m+1),∑ z∈cell j m i,
      degreeGateNativeMarkedCoefficient N cap G 1 dial z|≤
      (6*p)*degreeGateModelQ h 1*((1+M)/2+dA/2+S*dT*(1+dA+M))+
        (Γ+ξ*(1+Γ))*U := by
  intro S dA dT Γ cell w hTag hTrunk hPorts hPort hWeight hNative hUnsigned
  have hcount j hj m hm i hi :=
    off_fresh_nonempty_native_long_count_from_ports (cell j m i) (trunks j m i)
      (ports j m i) (tag j m i) (hTag j hj m hm i hi) j m h p α β hh hp hα hβ
      (hTrunk j hj m hm i hi) (hPorts j hj m hm i hi) (hPort j hj m hm i hi)
  exact off_fresh_native_long_family_from_host_counts cell
    (degreeGateNativeMarkedCoefficient N cap G 1 dial) h (6*p) M ξ Γ U
    hh (by positivity) hM hξ (by unfold Γ; positivity) K L j0 hCut hS hQ hShort
    hWeight hcount hNative hUnsigned

#print axioms off_fresh_actual_root_long_signed_from_cells
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
