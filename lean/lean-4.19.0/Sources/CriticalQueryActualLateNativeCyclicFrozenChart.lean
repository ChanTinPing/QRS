module

public import CriticalQueryActualLateNativeCoreAcyclic
public import CriticalQueryActualLateNativeHoleUniformInjection
public import CriticalQueryTrueResidualForestActualFrozenUniform
@[expose] public section

/-! The literal positive cyclic-key fibre under uniform ordered physical
sampling, refined by pins on the cyclic positions and by acyclicity of
the complement, is exactly a uniform forest fibre in the physical hole
left by the frozen vertices. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def nativeCycleSplit (r : ℕ) (C : NativeLabelledCycleBlock r) :
    nativeForestPositions r C⊕↥C.1 ≃ Fin r :=
  Equiv.sumComm _ _ |>.trans (Equiv.sumCompl fun i=>i∈C.1)

theorem native_cycle_split_left (r : ℕ) (C : NativeLabelledCycleBlock r)
    (x : nativeForestPositions r C) : nativeCycleSplit r C (.inl x)=x.val := rfl

theorem native_cycle_split_right (r : ℕ) (C : NativeLabelledCycleBlock r)
    (x : C.1) : nativeCycleSplit r C (.inr x)=x.val := rfl

omit [Fintype V] in
theorem native_injection_pair_mem_iff_adj
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (r : ℕ)
    (e : Fin r↪↥U) (x y : Fin r) :
    (x,y)∈nativeInjectionPairs G U r e↔G.Adj (e x).val (e y).val := by
  unfold nativeInjectionPairs readEnumerationPairs literalInducedPairs
  simp [((e x).property),((e y).property)]

omit [Fintype V] in
theorem native_injection_pairs_well_formed
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (r : ℕ)
    (e : Fin r↪↥U) :
    nativePairsWellFormed (nativeInjectionPairs G U r e) := by
  intro x y h
  have ha := (native_injection_pair_mem_iff_adj G U r e x y).mp h
  exact ⟨fun h=>ha.ne (congrArg (fun t : Fin r=>(e t).val) h),
    (native_injection_pair_mem_iff_adj G U r e y x).mpr ha.symm⟩

omit [Fintype V] in
theorem native_graph_injection_read
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (r : ℕ)
    (e : Fin r↪↥U) :
    nativeGraphOfPairs (nativeInjectionPairs G U r e)=G.comap (Subtype.val ∘ e) := by
  ext x y
  change (x≠y∧(x,y)∈nativeInjectionPairs G U r e∧(y,x)∈nativeInjectionPairs G U r e)↔
    G.Adj (e x).val (e y).val
  rw [native_injection_pair_mem_iff_adj,native_injection_pair_mem_iff_adj]
  exact ⟨fun h=>h.2.1,fun h=>⟨fun e=>h.ne (by rw [e]),h,h.symm⟩⟩

def NativeCyclicPinnedAcyclic (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V)
    (r : ℕ) (K : Finset ℕ) (e₀ e : Fin r↪↥U) : Prop :=
  let C := nativeLabelledCycleKey r K (nativeInjectionPairs G U r e₀)
  nativeLabelledCycleKey r K (nativeInjectionPairs G U r e)=C ∧
  (∀ x : C.1,(e x.val).val=(e₀ x.val).val) ∧
  (G.comap (fun a : nativeForestPositions r C=>(e a.val).val)).IsAcyclic

set_option maxHeartbeats 2500000 in
omit [Fintype V] in
theorem native_injection_frozen_acyclic_event_iff
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V)
    (r : ℕ) (K : Finset ℕ) (e₀ e : Fin r↪↥U) :
    let C := nativeLabelledCycleKey r K (nativeInjectionPairs G U r e₀)
    NativeCyclicPinnedAcyclic G U r K e₀ e ↔
    (∀ x : C.1,(e x.val).val=(e₀ x.val).val) ∧
    (∀ x : nativeForestPositions r C,∀ y : C.1,¬G.Adj (e x.val).val (e y.val).val) ∧
    (G.comap (fun a : nativeForestPositions r C=>(e a.val).val)).IsAcyclic := by
  classical
  intro C
  let E := nativeInjectionPairs G U r e₀
  let F := nativeInjectionPairs G U r e
  have hEC : NativeCycleBlockClosed r C E :=
    native_labelled_cycle_key_closed r K E (native_injection_pairs_well_formed G U r e₀)
  have hIff := native_labelled_cyclic_key_fibre_characterization r K E F
    (native_injection_pairs_well_formed G U r e₀) (native_injection_pairs_well_formed G U r e)
  dsimp only at hIff
  change nativeLabelledCycleKey r K F=C↔_ at hIff
  have hAgree (hh : ∀ x : C.1,(e x.val).val=(e₀ x.val).val) (a b : Fin r) (ha : a∈C.1) (hb : b∈C.1) :
      (a,b)∈E↔(a,b)∈F := by
    unfold E F
    rw [native_injection_pair_mem_iff_adj,native_injection_pair_mem_iff_adj,hh ⟨a,ha⟩,hh ⟨b,hb⟩]
  constructor
  · rintro ⟨he,hp,hac⟩
    refine ⟨hp,?_,hac⟩
    intro x y hAdj
    have hF := (native_injection_pair_mem_iff_adj G U r e x.val y.val).mpr hAdj
    have he' := ((hIff.mp he).1).2.2 (x.val,y.val) hF (Or.inr y.property)
    exact x.property (hEC.2.1 _ he').1
  · rintro ⟨hp,hCross,hac⟩
    refine ⟨hIff.mpr ⟨?_,?_⟩,hp,hac⟩
    · refine ⟨?_,hEC.2.1,?_⟩
      · intro p hp'
        have hl := hEC.2.1 p hp'
        exact (hAgree hp _ _ hl.1 hl.2).mp (hEC.1 hp')
      · intro p hPre hEither
        have hA : G.Adj (e p.1).val (e p.2).val :=
          (native_injection_pair_mem_iff_adj G U r e _ _).mp hPre
        have hl : p.1∈C.1 ∧ p.2∈C.1 := by
          rcases hEither with h1|h2
          · exact ⟨h1,by by_contra h2; exact hCross ⟨p.2,h2⟩ ⟨p.1,h1⟩ hA.symm⟩
          · exact ⟨by by_contra h1; exact hCross ⟨p.1,h1⟩ ⟨p.2,h2⟩ hA,h2⟩
        exact hEC.2.2 p ((hAgree hp _ _ hl.1 hl.2).mpr hPre) (Or.inl hl.1)
    · intro D hD hSub
      let H₀ := G.comap (fun a : nativeForestPositions r C=>(e a.val).val)
      have hCycle : forestChordlessCycleSupport (nativeGraphOfPairs F) D := (mem_filter.mp hD).2.2
      obtain ⟨m,hm,b,hA,hCh,he⟩ := hCycle
      have hpB (i : Fin (m+1)) : b i∉C.1 := (mem_sdiff.mp
        (hSub (he ▸ mem_image.mpr ⟨i,mem_univ _,rfl⟩))).2
      let b' : Fin (m+1)↪nativeForestPositions r C :=
        ⟨fun i=>⟨b i,hpB i⟩,fun i j h=>b.injective (congrArg Subtype.val h)⟩
      apply native_acyclic_has_no_chordless_support H₀ (univ.image b') hac
      refine ⟨m,hm,b',?_,?_,rfl⟩
      · intro i
        have hEdge := hA i
        rw [show nativeGraphOfPairs F=G.comap (Subtype.val ∘ e) from native_graph_injection_read G U r e] at hEdge
        exact hEdge
      · intro i j hEdge
        apply hCh i j
        rw [show nativeGraphOfPairs F=G.comap (Subtype.val ∘ e) from native_graph_injection_read G U r e]
        exact hEdge

#print axioms native_injection_frozen_acyclic_event_iff
end
end JSP960.CriticalQuery.FixedSample

