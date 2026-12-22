module

public import CriticalQueryActualLateNativeCyclicFrozenLaw
public import CriticalQueryActualLateNativeFrozenFibreAverage
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev NativeCyclicFineKey (V : Type*) (r : ℕ) :=
  NativeLabelledCycleBlock r × (Fin r→Option V) × Bool

def nativeCyclicFineInjectionKey
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (r : ℕ) (K : Finset ℕ)
    (e : Fin r↪↥U) : NativeCyclicFineKey V r :=
  let C := nativeLabelledCycleKey r K (nativeInjectionPairs G U r e)
  (C,fun x=>if x∈C.1 then some (e x).val else none,
    decide (G.comap (fun a : nativeForestPositions r C=>(e a.val).val)).IsAcyclic)

omit [Fintype V] in
theorem native_cyclic_good_fine_fibre_iff
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (r : ℕ) (K : Finset ℕ)
    (e₀ e : Fin r↪↥U)
    (h0 : (nativeCyclicFineInjectionKey G U r K e₀).2.2=true) :
    nativeCyclicFineInjectionKey G U r K e=nativeCyclicFineInjectionKey G U r K e₀ ↔
      NativeCyclicPinnedAcyclic G U r K e₀ e := by
  classical
  let C := nativeLabelledCycleKey r K (nativeInjectionPairs G U r e₀)
  let D := nativeLabelledCycleKey r K (nativeInjectionPairs G U r e)
  change decide (G.comap (fun x : nativeForestPositions r C=>(e₀ x.val).val)).IsAcyclic=true at h0
  change (D,_,_)= (C,_,_) ↔_
  constructor
  · intro h
    have hK : D=C := congrArg Prod.fst h
    have hPins := congrArg (fun z : NativeCyclicFineKey V r=>z.2.1) h
    have hA := congrArg (fun z : NativeCyclicFineKey V r=>z.2.2) h
    change (fun i=>if i∈D.1 then some (e i).val else none)=
      (fun i=>if i∈C.1 then some (e₀ i).val else none) at hPins
    change decide (G.comap (fun x : nativeForestPositions r D=>(e x.val).val)).IsAcyclic=
      decide (G.comap (fun x : nativeForestPositions r C=>(e₀ x.val).val)).IsAcyclic at hA
    rw [hK,h0] at hA
    refine ⟨hK,?_,of_decide_eq_true hA⟩
    intro x
    have hp := congrFun hPins x.val
    have hh : x.val∈D.1 := hK.symm ▸ x.property
    rw [ite_eq_left hh,ite_eq_left x.property] at hp
    exact Option.some.inj hp
  · rintro ⟨hK,hp,hA⟩
    change D=C at hK
    apply Prod.ext hK
    apply Prod.ext
    · funext i
      change (if i∈D.1 then some (e i).val else none)=
        (if i∈C.1 then some (e₀ i).val else none)
      have hK' : (i∈D.1)↔(i∈C.1) := by rw [hK]
      by_cases h : i∈C.1
      · exact (ite_eq_left (hK'.mpr h)).trans (by rw [hp ⟨i,h⟩,ite_eq_left h])
      · exact (ite_eq_right (fun h'=>h (hK'.mp h'))).trans (ite_eq_right h).symm
    · change decide (G.comap (fun x : nativeForestPositions r D=>(e x.val).val)).IsAcyclic=
        decide (G.comap (fun x : nativeForestPositions r C=>(e₀ x.val).val)).IsAcyclic
      rw [hK,h0]
      exact decide_eq_true hA

omit [Fintype V] in
theorem native_cyclic_good_fine_self
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (r : ℕ) (K : Finset ℕ)
    (e₀ : Fin r↪↥U)
    (h : (nativeCyclicFineInjectionKey G U r K e₀).2.2=true) :
    NativeCyclicPinnedAcyclic G U r K e₀ e₀ :=
  (native_cyclic_good_fine_fibre_iff G U r K e₀ e₀ h).mp rfl

theorem native_cyclic_conditional_event_coincide
    {A : Type*} [Fintype A] (P : FiniteLaw A) (B C : A→Prop)
    (hB : 0<eventProb P B) (hC : 0<eventProb P C) (hEq : ∀ x,B x↔C x) :
    nativeConditionalFiniteLaw P B hB=nativeConditionalFiniteLaw P C hC := by
  have h : B=C := funext (fun a=>propext (hEq a))
  subst C
  rfl

set_option maxHeartbeats 3500000 in
theorem native_cyclic_fine_read_uniform_frozen
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (r : ℕ) (K : Finset ℕ)
    [Fintype (Fin r↪↥U)] [Nonempty (Fin r↪↥U)]
    (e₀ : Fin r↪↥U) (h0 : (nativeCyclicFineInjectionKey G U r K e₀).2.2=true) :
    let C := nativeLabelledCycleKey r K (nativeInjectionPairs G U r e₀)
    let X := nativeForestPositions r C
    let R := nativeCyclicFrozenResidue G U r K e₀
    let Y := ForestPhysicalRetained (V:=X) R G (fun A=>A.IsAcyclic)
    letI : Fintype Y := Fintype.ofFinite Y
    let h := native_cyclic_good_fine_self G U r K e₀ h0
    letI : Nonempty Y := ⟨nativeCyclicFrozenAcyclicEquiv G U r K e₀ ⟨e₀,h⟩⟩
    let P := uniformFinite (Fin r↪↥U)
    let key := nativeCyclicFineInjectionKey G U r K
    mapLaw (nativeFiniteKeyFibre P key (key e₀)) (fun e=>nativeMaskedForestRead r C (nativeInjectionPairs G U r e))=
      mapLaw (uniformFinite Y) (fun f=>forestCanonicalDirected (forestCanonicalRetainedDecode R G f)) := by
  classical
  intro C X R Y h P key
  have hu : 0<P.mass e₀ := by unfold P uniformFinite; positivity
  have hB : 0<eventProb P (fun e=>key e=key e₀) :=
    eventProb_of_positive_atom _ _ _ rfl hu
  have hA : 0<eventProb P (NativeCyclicPinnedAcyclic G U r K e₀) :=
    eventProb_of_positive_atom _ _ _ h hu
  unfold nativeFiniteKeyFibre
  rw [dite_eq_left hB]
  rw [native_cyclic_conditional_event_coincide P (fun e=>key e=key e₀)
    (NativeCyclicPinnedAcyclic G U r K e₀) hB hA
    (fun e=>native_cyclic_good_fine_fibre_iff G U r K e₀ e h0)]
  exact native_cyclic_frozen_conditional_directed G U r K e₀ hA h

#print axioms native_cyclic_fine_read_uniform_frozen
end
end JSP960.CriticalQuery.FixedSample

