module

public import CriticalQueryActualLateNativeForestSplice
public import CriticalQueryActualLateNativeHoleReadout
public import CriticalQueryTrueResidualForestNativeCoreCatalogLengths
@[expose] public section

/-! A canonical labelled key for the closed components grown from all
catalogue rings of specified lengths. Missing longer rings does not
affect the exact no-cross-edge reconstruction; it only affects the
separate promise that the unrecorded complement is a forest. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference
open scoped Classical
noncomputable section

def nativePairsWellFormed {I : Type*} (E : Finset (I×I)) : Prop :=
  ∀ a b,(a,b)∈E→a≠b∧(b,a)∈E

def nativeReachFromCatalog (r : ℕ) (K : Finset ℕ) (E : Finset (Fin r×Fin r)) :
    Finset (Fin r) :=
  univ.filter fun x=>∃ D∈forestCoreCatalogLengths (nativeGraphOfPairs E) K,
    ∃ y∈D,(nativeGraphOfPairs E).Reachable y x

def nativeLabelledCycleKey (r : ℕ) (K : Finset ℕ) (E : Finset (Fin r×Fin r)) :
    NativeLabelledCycleBlock r :=
  let P := nativeReachFromCatalog r K E
  (P,E.filter (fun e=>e.1∈P ∧ e.2∈P))

theorem native_labelled_cycle_key_closed (r : ℕ) (K : Finset ℕ) (E : Finset (Fin r×Fin r))
    (h : nativePairsWellFormed E) :
    NativeCycleBlockClosed r (nativeLabelledCycleKey r K E) E := by
  classical
  let H := nativeReachFromCatalog r K E
  let D := E.filter (fun e=>e.1∈H∧e.2∈H)
  change D⊆E ∧ (∀ e∈D,e.1∈H ∧ e.2∈H) ∧ (∀ e∈E,e.1∈H ∨ e.2∈H→e∈D)
  refine ⟨filter_subset _ _,fun e he=>(mem_filter.mp he).2,?_⟩
  intro e he hx
  have hAdj : (nativeGraphOfPairs E).Adj e.1 e.2 := ⟨(h _ _ he).1,he,(h _ _ he).2⟩
  have pass (a b : Fin r) (hA : (nativeGraphOfPairs E).Adj a b) (ha : a∈H) : b∈H := by
    obtain ⟨C,hC,y,hy,hr⟩ := (mem_filter.mp ha).2
    exact mem_filter.mpr ⟨mem_univ _,⟨C,hC,y,hy,hr.trans hA.reachable⟩⟩
  refine mem_filter.mpr ⟨he,?_⟩
  rcases hx with h1|h2
  · exact ⟨h1,pass _ _ hAdj h1⟩
  · exact ⟨pass _ _ hAdj.symm h2,h2⟩

theorem native_pairs_well_formed_relabel {I : Type*} [DecidableEq I]
    (E : Finset (I×I)) (e : Equiv.Perm I) (h : nativePairsWellFormed E) :
    nativePairsWellFormed (E.image (Prod.map e e)) := by
  intro a b hab
  obtain ⟨⟨x,y⟩,hxy,hEq⟩ := mem_image.mp hab
  have ha : e x=a := congrArg Prod.fst hEq
  have hb : e y=b := congrArg Prod.snd hEq
  rw [←ha,←hb]
  exact ⟨fun z=>(h x y hxy).1 (e.injective z),mem_image.mpr ⟨(y,x),(h x y hxy).2,rfl⟩⟩

variable {V : Type*} [Fintype V] [DecidableEq V]
omit [Fintype V] [DecidableEq V] in
theorem native_well_formed_literal_pairs (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    nativePairsWellFormed (literalInducedPairs G S) := by
  intro a b h
  obtain ⟨hS,hAdj⟩ := mem_filter.mp h
  obtain ⟨hA,hB⟩ := mem_product.mp hS
  exact ⟨hAdj.ne,mem_filter.mpr ⟨mem_product.mpr ⟨hB,hA⟩,hAdj.symm⟩⟩

omit [Fintype V] in
theorem native_well_formed_ordinal_sample (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (d : V) (S : Finset V) :
    nativePairsWellFormed (nativeOrdinalSamplePairs G k d S) := by
  intro a b h
  obtain ⟨_,hAdj⟩ := mem_filter.mp h
  have h' := native_well_formed_literal_pairs G S _ _ hAdj
  exact ⟨fun he=>h'.1 (congrArg (fun z : Fin k=>S.toList.getD z.val d) he),
    mem_filter.mpr ⟨mem_univ _,h'.2⟩⟩

private theorem native_event_mean_indicator {A : Type*} [Fintype A]
    (P : FiniteLaw A) (E : A→Prop) :
    eventProb P E=pathMean P (fun x=>if E x then (1:ℝ) else 0) := by
  classical
  unfold eventProb pathMean
  simp only [mul_ite,mul_one,mul_zero]

theorem native_labelled_cycle_key_bad_true_zero
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (r : ℕ) (hr : r≤U.card) (d : V)
    (K : Finset ℕ) :
    eventProb (nativeHostHoleLabelledLaw G U r hr d)
      (fun E=>¬NativeCycleBlockClosed r (nativeLabelledCycleKey r K E) E)=0 := by
  classical
  rw [native_event_mean_indicator]
  rw [native_labelled_hole_as_unlabelled_slice_random_readout]
  unfold sliceMean
  refine div_eq_zero_iff.mpr (Or.inl ?_)
  apply sum_eq_zero
  intro S _
  unfold pathMean
  apply sum_eq_zero
  intro e _
  have h := native_labelled_cycle_key_closed r K _
      (native_pairs_well_formed_relabel _ e (native_well_formed_ordinal_sample G r d S))
  simp only [ite_eq_right (not_not.mpr h),mul_zero]

theorem native_labelled_cycle_key_bad_reference_zero (r : ℕ) (q : ℝ) (hq : 0<q) (hq' : q<1)
    (K : Finset ℕ) :
    eventProb (nativeERResidualLabelledLaw r q hq hq')
      (fun E=>¬NativeCycleBlockClosed r (nativeLabelledCycleKey r K E) E)=0 := by
  classical
  rw [native_event_mean_indicator]
  unfold nativeERResidualLabelledLaw
  rw [forest_path_mean_apply_finite_kernel]
  unfold nativeERResidualOrdinalLaw
  rw [pathMean_mapLaw]
  unfold pathMean
  apply sum_eq_zero
  intro b _
  let E := literalInducedPairs (referenceRosterGraph univ b) univ
  change (criticalReferenceTFLaw univ q hq hq').mass b*pathMean (uniformlyRelabelPairs E) _=0
  unfold uniformlyRelabelPairs
  rw [pathMean_mapLaw]
  apply mul_eq_zero_of_right _ _
  unfold pathMean
  apply sum_eq_zero
  intro e _
  have h := native_labelled_cycle_key_closed r K _
      (native_pairs_well_formed_relabel E e (native_well_formed_literal_pairs _ univ))
  simp only [Function.comp_apply,ite_eq_right (not_not.mpr h),mul_zero]

#print axioms native_labelled_cycle_key_closed
#print axioms native_labelled_cycle_key_bad_true_zero
#print axioms native_labelled_cycle_key_bad_reference_zero
end
end JSP960.CriticalQuery.FixedSample

