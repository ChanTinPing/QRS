module

public import CriticalQueryActualLateNativeDisintegration
public import CriticalQueryActualLateNativeTrueCompletionTV
public import CriticalQueryTrueResidualForestNativeCorePlantedActualPacketLaw
public import CriticalQueryTrueResidualForestActualCanonicalLabel
@[expose] public section

/-! Finite positional splice: retain the exact labelled cyclic block
and only redraw the complementary forest. The reconstruction error,
cyclic marginal error and weighted frozen-forest error are separate. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference
open scoped Classical
noncomputable section

variable {A K : Type*} [Fintype A] [DecidableEq A] [Fintype K] [DecidableEq K]

def nativeFiniteKeyFibre (P : FiniteLaw A) (key : A→K) (k : K) : FiniteLaw A :=
  if h : 0<eventProb P (fun x=>key x=k) then nativeConditionalFiniteLaw P (fun x=>key x=k) h
  else P

omit [DecidableEq A] in
theorem native_finite_key_mass (P : FiniteLaw A) (key : A→K) (k : K) :
    (mapLaw P key).mass k=eventProb P (fun x=>key x=k) := by
  unfold mapLaw pushMass eventProb
  apply sum_congr rfl
  intro x _
  by_cases h : key x=k <;> simp [h]

omit [DecidableEq A] in
theorem native_key_fibre_mean (P : FiniteLaw A) (key : A→K) (u : K→A→ℝ) :
    pathMean (mapLaw P key) (fun k=>pathMean (nativeFiniteKeyFibre P key k) (u k))=
    pathMean P (fun x=>u (key x) x) := by
  classical
  unfold pathMean
  have h (k : K) :
      (mapLaw P key).mass k*(∑ x,(nativeFiniteKeyFibre P key k).mass x*u k x)=
      ∑ x,P.mass x*(if key x=k then u k x else 0) := by
    rw [native_finite_key_mass P key]
    by_cases hh : 0<eventProb P (fun x=>key x=k)
    · unfold nativeFiniteKeyFibre
      rw [dite_eq_left hh]
      exact native_conditional_mean_scaled P _ hh _
    · have h0 : eventProb P (fun x=>key x=k)=0 :=
        le_antisymm (le_of_not_gt hh) (eventProb_nonneg _ _)
      rw [h0,zero_mul]
      symm
      apply sum_eq_zero
      intro x _
      by_cases hx : key x=k
      · have h0' : P.mass x=0 := le_antisymm
          (le_of_not_gt (fun hp=>hh (eventProb_of_positive_atom P _ _ hx hp))) (P.nonneg _)
        simp [h0']
      · simp [hx]
  simp_rw [h]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [←mul_sum,Finset.sum_ite_eq,ite_eq_left (mem_univ _)]

abbrev NativeLabelledCycleBlock (r : ℕ) :=
  Finset (Fin r) × Finset (Fin r×Fin r)

abbrev nativeForestPositions (r : ℕ) (C : NativeLabelledCycleBlock r) :=
  {i : Fin r // i∉C.1}

def nativeMaskedForestRead (r : ℕ) (C : NativeLabelledCycleBlock r)
    (E : Finset (Fin r×Fin r)) : Finset (nativeForestPositions r C×nativeForestPositions r C) :=
  univ.filter fun e=>(e.1.val,e.2.val)∈E

def nativeCycleForestJoin (r : ℕ) (C : NativeLabelledCycleBlock r)
    (B : Finset (nativeForestPositions r C×nativeForestPositions r C)) :
    Finset (Fin r×Fin r) :=
  C.2 ∪ B.image (Prod.map Subtype.val Subtype.val)

def NativeCycleBlockClosed (r : ℕ) (C : NativeLabelledCycleBlock r)
    (E : Finset (Fin r×Fin r)) : Prop :=
  C.2⊆E ∧ (∀ e∈C.2,e.1∈C.1 ∧ e.2∈C.1) ∧
    (∀ e∈E,e.1∈C.1 ∨ e.2∈C.1→e∈C.2)

theorem native_cycle_forest_reconstruct (r : ℕ) (C : NativeLabelledCycleBlock r)
    (E : Finset (Fin r×Fin r)) (h : NativeCycleBlockClosed r C E) :
    nativeCycleForestJoin r C (nativeMaskedForestRead r C E)=E := by
  classical
  unfold nativeCycleForestJoin nativeMaskedForestRead
  ext e
  constructor
  · intro he
    rcases mem_union.mp he with hC|hE
    · exact h.1 hC
    · obtain ⟨⟨a,b⟩,he,heq⟩ := mem_image.mp hE
      exact heq ▸ (mem_filter.mp he).2
  · intro he
    by_cases h1 : e.1∈C.1 ∨ e.2∈C.1
    · exact mem_union_left _ (h.2.2 e he h1)
    · have h1' : e.1∉C.1 := fun h=>h1 (Or.inl h)
      have h2' : e.2∉C.1 := fun h=>h1 (Or.inr h)
      exact mem_union_right _ (mem_image.mpr
        ⟨(⟨e.1,h1'⟩,⟨e.2,h2'⟩),mem_filter.mpr ⟨mem_univ _,he⟩,Prod.eta _⟩)

def nativeCycleForestRecoveredLaw (r : ℕ) (P : FiniteLaw (Finset (Fin r×Fin r)))
    (key : Finset (Fin r×Fin r)→NativeLabelledCycleBlock r) :
    FiniteLaw (Finset (Fin r×Fin r)) :=
  applyFiniteRandomKernel (mapLaw P key) (fun C=>
    mapLaw (nativeFiniteKeyFibre P key C) (fun E=>nativeCycleForestJoin r C (nativeMaskedForestRead r C E)))

theorem native_cycle_forest_recovered_eq (r : ℕ) (P : FiniteLaw (Finset (Fin r×Fin r)))
    (key : Finset (Fin r×Fin r)→NativeLabelledCycleBlock r) :
    nativeCycleForestRecoveredLaw r P key =
    mapLaw P (fun E=>nativeCycleForestJoin r (key E) (nativeMaskedForestRead r (key E) E)) := by
  classical
  apply finite_law_eq_of_path_means
  intro u
  unfold nativeCycleForestRecoveredLaw
  rw [forest_path_mean_apply_finite_kernel]
  have h (C : NativeLabelledCycleBlock r) :
      pathMean (mapLaw (nativeFiniteKeyFibre P key C)
        (fun E=>nativeCycleForestJoin r C (nativeMaskedForestRead r C E))) u=
      pathMean (nativeFiniteKeyFibre P key C) (fun E=>u (nativeCycleForestJoin r C
        (nativeMaskedForestRead r C E))) := pathMean_mapLaw _ _ _
  simp_rw [h]
  refine (native_key_fibre_mean P key (fun C E=>u
    (nativeCycleForestJoin r C (nativeMaskedForestRead r C E)))).trans ?_
  exact (pathMean_mapLaw P _ u).symm

theorem native_cycle_forest_recovered_tv (r : ℕ) (P : FiniteLaw (Finset (Fin r×Fin r)))
    (key : Finset (Fin r×Fin r)→NativeLabelledCycleBlock r) :
    halfMassL1 P (nativeCycleForestRecoveredLaw r P key)≤
      eventProb P (fun E=>¬NativeCycleBlockClosed r (key E) E) := by
  classical
  rw [native_cycle_forest_recovered_eq]
  apply halfMassL1_le_of_EventTV
  intro s
  have hh : ∀ E, |(if E∈s then (1:ℝ) else 0)-
      (if nativeCycleForestJoin r (key E) (nativeMaskedForestRead r (key E) E)∈s then 1 else 0)|≤
      (if ¬NativeCycleBlockClosed r (key E) E then 1 else 0) := by
    intro E
    by_cases h : NativeCycleBlockClosed r (key E) E
    · rw [native_cycle_forest_reconstruct r _ E h,ite_eq_right (not_not.mpr h),sub_self,abs_zero]
    · rw [ite_eq_left h]
      split_ifs <;> norm_num
  rw [native_graph_event_as_mean,native_graph_event_as_mean,pathMean_mapLaw]
  unfold pathMean eventProb
  rw [←sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro e _
  rw [Function.comp_apply,←mul_sub,abs_mul,abs_of_nonneg (P.nonneg e)]
  exact (mul_le_mul_of_nonneg_left (hh e) (P.nonneg e)).trans_eq (by split <;> simp_all)

set_option maxHeartbeats 2200000 in
theorem native_labelled_cycle_forest_splice_bound
    (r : ℕ) (P Q : FiniteLaw (Finset (Fin r×Fin r)))
    (keyP keyQ : Finset (Fin r×Fin r)→NativeLabelledCycleBlock r) (F : NativeLabelledCycleBlock r→ℝ)
    (hF : ∀ C,
      halfMassL1 (mapLaw (nativeFiniteKeyFibre P keyP C) (nativeMaskedForestRead r C))
        (mapLaw (nativeFiniteKeyFibre Q keyQ C) (nativeMaskedForestRead r C))≤F C) :
    halfMassL1 P Q≤
      eventProb P (fun E=>¬NativeCycleBlockClosed r (keyP E) E)+
      eventProb Q (fun E=>¬NativeCycleBlockClosed r (keyQ E) E)+
      halfMassL1 (mapLaw P keyP) (mapLaw Q keyQ)+pathMean (mapLaw P keyP) F := by
  classical
  let A := nativeCycleForestRecoveredLaw r P keyP
  let B := nativeCycleForestRecoveredLaw r Q keyQ
  have hM : halfMassL1 A B≤halfMassL1 (mapLaw P keyP) (mapLaw Q keyQ)+pathMean (mapLaw P keyP) F := by
    unfold A B nativeCycleForestRecoveredLaw applyFiniteRandomKernel
    apply (halfMassL1_mapLaw_contraction _ _ _).trans
    apply (halfMassL1_join _ _ _ _).trans
    apply add_le_add_right
    unfold pathMean
    apply sum_le_sum
    intro C _
    apply mul_le_mul_of_nonneg_left _ ((mapLaw P keyP).nonneg C)
    dsimp only
    rw [←show mapLaw (mapLaw (nativeFiniteKeyFibre P keyP C) (nativeMaskedForestRead r C))
      (nativeCycleForestJoin r C)=mapLaw (nativeFiniteKeyFibre P keyP C)
        (fun E=>nativeCycleForestJoin r C (nativeMaskedForestRead r C E)) from by rw [map_comp_law]; rfl]
    rw [←show mapLaw (mapLaw (nativeFiniteKeyFibre Q keyQ C) (nativeMaskedForestRead r C))
      (nativeCycleForestJoin r C)=mapLaw (nativeFiniteKeyFibre Q keyQ C)
        (fun E=>nativeCycleForestJoin r C (nativeMaskedForestRead r C E)) from by rw [map_comp_law]; rfl]
    exact (halfMassL1_mapLaw_contraction _ _ _).trans (hF C)
  have hP := native_cycle_forest_recovered_tv r P keyP
  have hQ := native_cycle_forest_recovered_tv r Q keyQ
  have hSym : halfMassL1 B Q=halfMassL1 Q B := by
    unfold halfMassL1
    congr 1
    apply sum_congr rfl
    intro x _
    rw [abs_sub_comm]
  have hh := (halfMassL1_triangle P A Q).trans
    (add_le_add hP ((halfMassL1_triangle A B Q).trans
      (add_le_add hM (hSym ▸ hQ))))
  exact hh.trans_eq (by ring)

#print axioms native_labelled_cycle_forest_splice_bound
end
end JSP960.CriticalQuery.FixedSample

