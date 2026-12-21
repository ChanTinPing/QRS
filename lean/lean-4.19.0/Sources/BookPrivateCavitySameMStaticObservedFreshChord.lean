module

public import BookPrivateCavitySameMStaticObservedAlternatingPath
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Reservoir Filter
open scoped BigOperators Topology
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def freshChordWitnessRoster (A : V→V→Bool) (u v : V) (w : List V) : Finset V :=
  (exteriorWitnessRoster A u v (w.headD u) (w.getLastD v)).filter (fun z=>z∉w)

noncomputable def staleChordWitnessRoster (A : V→V→Bool) (u v : V) (w : List V) : Finset V :=
  (exteriorWitnessRoster A u v (w.headD u) (w.getLastD v)).filter (fun z=>z∈w)

noncomputable def physicalFreshChordCount (A : V→V→Bool) (L : ℕ) : ℝ :=
  ∑ u,∑ v,∑ w∈allSimpleXorPaths A u v L,((freshChordWitnessRoster A u v w).card:ℝ)

noncomputable def physicalStaleChordCount (A : V→V→Bool) (L : ℕ) : ℝ :=
  ∑ u,∑ v,∑ w∈allSimpleXorPaths A u v L,((staleChordWitnessRoster A u v w).card:ℝ)

theorem exteriorCodegree_chord_split (A : V→V→Bool) (u v : V) (w : List V) :
    exteriorCodegree (edgeWeight A) u v (w.headD u) (w.getLastD v)=
      (freshChordWitnessRoster A u v w).card+(staleChordWitnessRoster A u v w).card := by
  rw [exterior_codegree_card,←Nat.cast_add]
  let S := exteriorWitnessRoster A u v (w.headD u) (w.getLastD v)
  have hD : Disjoint (freshChordWitnessRoster A u v w) (staleChordWitnessRoster A u v w) := by
    refine Finset.disjoint_left.mpr (fun z hz hw=>?_ )
    exact (Finset.mem_filter.mp hz).2 (Finset.mem_filter.mp hw).2
  have hU : freshChordWitnessRoster A u v w ∪ staleChordWitnessRoster A u v w=S := by
    ext z
    by_cases h : z∈w <;> simp [S,freshChordWitnessRoster,staleChordWitnessRoster,h]
  rw [←Finset.card_union_of_disjoint hD,hU]

theorem actualPath_weight_split (A : V→V→Bool) (m : ℝ) {L : ℕ} (hL : 0<L)
    (hTri : triangleFreeBool A) :
    (∑ u,∑ v,∑ w∈allSimpleXorPaths A u v L,orderedXorPathWeight A u v m w)=
      (-1:ℝ)^L*(physicalFreshChordCount A L+physicalStaleChordCount A L-m*forcedPathCount A L) := by
  unfold physicalFreshChordCount physicalStaleChordCount forcedPathCount
  have hh (u v : V) (w : List V) (hw : w∈allSimpleXorPaths A u v L) :
      orderedXorPathWeight A u v m w =
        (-1:ℝ)^L*((freshChordWitnessRoster A u v w).card+(staleChordWitnessRoster A u v w).card-m) := by
    rw [physicalXorPath_weight_expand A u v m L hL hTri w hw,tipPairWeight,exteriorCodegree_chord_split]
  have h :
      (∑ u,∑ v,∑ w∈allSimpleXorPaths A u v L,orderedXorPathWeight A u v m w) =
      ∑ u,∑ v,∑ w∈allSimpleXorPaths A u v L,(-1:ℝ)^L*
        ((freshChordWitnessRoster A u v w).card+(staleChordWitnessRoster A u v w).card-m) := by
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    exact Finset.sum_congr rfl (hh u v)
  rw [h]
  simp_rw [←Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,
    nsmul_eq_mul,mul_comm _ m,←Finset.mul_sum]

theorem freshChordWitnessRoster_swap {L : ℕ} (hL : 0<L) (A : V→V→Bool) (u v : V) (w : List V)
    (hw : w∈allSimpleXorPaths A u v L) :
    freshChordWitnessRoster A u v w=freshChordWitnessRoster A v u w := by
  obtain ⟨_,hH⟩ := allSimpleXorPath_xor_head hL A u v w hw
  obtain ⟨⟨x,hx⟩,_⟩ := (physicalXorPath_mem _ _ _ _ _).mp hw
  have hL' := hostWalk_last_default_irrel _ _ _ _ hx v u
  unfold freshChordWitnessRoster exteriorWitnessRoster
  rw [hH,hL']
  ext z
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  tauto

theorem pathFreshChord_partition_rosters {L : ℕ} (hL : 0<L) (A : V→V→Bool) (u v : V) :
    (∑ w∈allSimpleXorPaths A u v L,((freshChordWitnessRoster A u v w).card:ℝ)) =
      (∑ w∈startTrueXorPaths A u v L,((freshChordWitnessRoster A u v w).card:ℝ)) +
       ∑ w∈startTrueXorPaths A v u L,((freshChordWitnessRoster A v u w).card:ℝ) := by
  classical
  have hD : Disjoint (startTrueXorPaths A u v L) (startTrueXorPaths A v u L) := by
    refine Finset.disjoint_left.mpr (fun w hU hV=>?_ )
    obtain ⟨hx,hh⟩ := allSimpleXorPath_xor_head hL A u v w (Finset.mem_filter.mp hU).1
    have hu := (Finset.mem_filter.mp hU).2
    have hv := (Finset.mem_filter.mp hV).2
    exact hx.2.2 (hu.trans ((congrArg (A v) hh).trans hv).symm)
  have hU : startTrueXorPaths A u v L ∪ startTrueXorPaths A v u L=allSimpleXorPaths A u v L := by
    apply Finset.eq_of_subset_of_card_le
    · apply Finset.union_subset
      · exact Finset.filter_subset _ _
      · rw [allSimpleXorPaths_swap A u v L]
        exact Finset.filter_subset _ _
    · rw [Finset.card_union_of_disjoint hD,←startTrueXorPaths_partition_card hL A u v]
  rw [←hU,Finset.sum_union hD]
  congr 1
  apply Finset.sum_congr rfl
  intro w hw
  have hh := (Finset.mem_filter.mp hw).1
  rw [←allSimpleXorPaths_swap A u v L] at hh
  rw [freshChordWitnessRoster_swap hL A u v w hh]

theorem physicalFreshChordCount_twice_startTrue {L : ℕ} (hL : 0<L) (A : V→V→Bool) :
    physicalFreshChordCount A L=2*(∑ u,∑ v,∑ w∈startTrueXorPaths A u v L,
      ((freshChordWitnessRoster A u v w).card:ℝ)) := by
  unfold physicalFreshChordCount
  simp_rw [pathFreshChord_partition_rosters hL,Finset.sum_add_distrib]
  have hSymm : (∑ u,∑ v,∑ w∈startTrueXorPaths A v u L,((freshChordWitnessRoster A v u w).card:ℝ)) =
      ∑ u,∑ v,∑ w∈startTrueXorPaths A u v L,((freshChordWitnessRoster A u v w).card:ℝ) :=
    Finset.sum_comm
  rw [hSymm]
  ring


abbrev staticLabelledAlternatingFreshChord (A : V→V→Bool) (L : ℕ) :=
  Σ e : staticLabelledAlternatingPath A L,
    {z // z∈freshChordWitnessRoster A (e.1 (.inl true)) (e.1 (.inl false)) (List.ofFn (fun i=>e.1 (.inr i)))}

theorem physicalFreshChordCount_eq_labelled {L : ℕ} (hL : 0<L) (A : V→V→Bool)
    (hTri : triangleFreeBool A) :
    physicalFreshChordCount A L=2*(Fintype.card (staticLabelledAlternatingFreshChord A L):ℝ) := by
  rw [physicalFreshChordCount_twice_startTrue hL A]
  congr 1
  rw [Fintype.card_sigma,Nat.cast_sum]
  simp only [Fintype.card_coe]
  let E := staticLabelledAlternatingPath_equiv hL A hTri
  let f (x : Σ u : V, Σ v : V,{w // w∈startTrueXorPaths A u v L}) :=
    ((freshChordWitnessRoster A x.1 x.2.1 x.2.2.1).card:ℝ)
  change _=∑ e, f (E e)
  rw [E.sum_comp f]
  simp_rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  exact Finset.sum_subtype (startTrueXorPaths A u v L) (fun _=>Iff.rfl)
    (fun w=>((freshChordWitnessRoster A u v w).card:ℝ))


theorem exteriorOtherWitnesses_eq_erase_card (A : V→V→Bool) (u v x y t : V) :
    exteriorOtherWitnesses A u v x y t=((exteriorWitnessRoster A u v x y).erase t).card := by
  classical
  have he : (exteriorWitnessRoster A u v x y).erase t =
      (Finset.univ.erase t).filter (fun z=>z≠u ∧ z≠v ∧ z≠x ∧ z≠y ∧ A x z=true ∧ A y z=true) := by
    ext z
    simp [exteriorWitnessRoster]
  rw [he]
  have hc : (∑ _∈(Finset.univ.erase t).filter (fun z=>z≠u ∧ z≠v ∧ z≠x ∧ z≠y ∧ A x z=true ∧ A y z=true),(1:ℝ))=
      (((Finset.univ.erase t).filter (fun z=>z≠u ∧ z≠v ∧ z≠x ∧ z≠y ∧ A x z=true ∧ A y z=true)).card:ℝ) := by simp
  rw [←hc]
  unfold exteriorOtherWitnesses
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro z _
  by_cases h : z≠u ∧ z≠v ∧ z≠x ∧ z≠y
  · cases hx : A x z <;> cases hy : A y z <;> simp [edgeWeight,h,hx,hy]
  · have hh : ¬(z≠u ∧ z≠v ∧ z≠x ∧ z≠y ∧ A x z=true ∧ A y z=true) :=
      fun hz=>h ⟨hz.1,hz.2.1,hz.2.2.1,hz.2.2.2.1⟩
    simp [h,hh]

theorem exteriorOtherWitnesses_eq_fresh_path_two (A : V→V→Bool) (u v : V) (w : List V)
    (hw : w∈allSimpleXorPaths A u v 2) :
    exteriorOtherWitnesses A u v (w.headD u) (w.getLastD v) (middleTipDefault u w)=
      (freshChordWitnessRoster A u v w).card := by
  obtain ⟨⟨x,hx⟩,_⟩ := (physicalXorPath_mem _ _ _ _ _).mp hw
  cases hx with
  | next hxz hZ =>
    cases hZ with
    | next hzy hY =>
      cases hY with
      | zero y =>
        rw [exteriorOtherWitnesses_eq_erase_card]
        apply congrArg (fun F : Finset V=>(F.card:ℝ))
        ext z
        simp [freshChordWitnessRoster,exteriorWitnessRoster,middleTipDefault,List.getLastD_cons,
          List.getLastD_nil]
        tauto

theorem lengthTwoFreshCentered_exact (A : V→V→Bool) (m : ℝ) :
    lengthTwoFreshCentered A m=physicalFreshChordCount A 2-m*forcedPathCount A 2 := by
  unfold lengthTwoFreshCentered physicalFreshChordCount forcedPathCount
  have h :
      (∑ u,∑ v,∑ w∈allSimpleXorPaths A u v 2,
        (exteriorOtherWitnesses A u v (w.headD u) (w.getLastD v) (middleTipDefault u w)-m)) =
      ∑ u,∑ v,∑ w∈allSimpleXorPaths A u v 2,(((freshChordWitnessRoster A u v w).card:ℝ)-m) := by
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    exact Finset.sum_congr rfl (fun w hw=>by rw [exteriorOtherWitnesses_eq_fresh_path_two A u v w hw])
  rw [h]
  simp_rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_comm _ m,←Finset.mul_sum]


omit [Fintype V] [DecidableEq V] in
theorem getLastD_numbered_path {L : ℕ} (f : Fin (L+1)→V) (u : V) :
    (List.ofFn f).getLastD u=f (Fin.last L) := by
  have hn : List.ofFn f≠[] := fun h=>Nat.succ_ne_zero _ (List.ofFn_eq_nil_iff.mp h)
  have hg : (List.ofFn f).getLast hn=f (Fin.last L) := by
    rw [List.getLast_ofFn]
    rfl
  rw [List.getLastD_eq_getLast?,(List.getLast_eq_iff_getLast?_eq_some hn).mp hg]
  rfl

theorem staticLabelledAlternatingFreshChord_mem {L : ℕ} (A : V→V→Bool)
    (e : staticLabelledAlternatingPath A L) (z : V) :
    z∈freshChordWitnessRoster A (e.1 (.inl true)) (e.1 (.inl false)) (List.ofFn (fun i=>e.1 (.inr i))) ↔
      (∀ i : Bool⊕Fin (L+1),z≠e.1 i) ∧
      A (e.1 (.inr 0)) z=true ∧ A (e.1 (.inr (Fin.last L))) z=true := by
  unfold freshChordWitnessRoster exteriorWitnessRoster
  rw [getLastD_numbered_path,show ((List.ofFn (fun i=>e.1 (.inr i))).headD (e.1 (.inl true)))=e.1 (.inr 0)
    by simp [List.ofFn_succ]]
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,List.mem_ofFn]
  constructor
  · rintro ⟨⟨hu,hv,_,_,hx,hy⟩,hn⟩
    refine ⟨?_,hx,hy⟩
    intro i
    cases i with
    | inl b => cases b; exact hv; exact hu
    | inr i => exact fun hi=>hn ⟨i,hi.symm⟩
  · rintro ⟨h,hx,hy⟩
    exact ⟨⟨h (.inl true),h (.inl false),h (.inr 0),h (.inr (Fin.last L)),hx,hy⟩,
      fun ⟨i,hi⟩=>h (.inr i) hi.symm⟩

theorem longFinitePathCentered_exact (A : V→V→Bool) (m : ℝ) (r : ℕ)
    (hTri : triangleFreeBool A) :
    longFinitePathCentered A m r=∑ L∈Finset.Icc 3 r,
      (-1:ℝ)^L*(physicalFreshChordCount A L+physicalStaleChordCount A L-m*forcedPathCount A L) := by
  unfold longFinitePathCentered
  have hComm :
      (∑ u,∑ v,∑ L∈Finset.Icc 3 r,∑ w∈allSimpleXorPaths A u v L,orderedXorPathWeight A u v m w)=
      ∑ L∈Finset.Icc 3 r,∑ u,∑ v,∑ w∈allSimpleXorPaths A u v L,orderedXorPathWeight A u v m w := by
    simp_rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.Icc 3 r)]
  rw [hComm]
  exact Finset.sum_congr rfl (fun L hL=>actualPath_weight_split A m
    (by have := (Finset.mem_Icc.mp hL).1; omega) hTri)


theorem fresh_centered_from_labelled_law {I : Type*} (l : Filter I) {W : I→Type*}
    [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]
    (A : ∀ i,W i→W i→Bool) (m d : I→ℝ) (b : ℝ) {L : ℕ} (hL : 0<L)
    (hTri : ∀ᶠ i in l,triangleFreeBool (A i))
    (hM : Tendsto m l (𝓝 (b^2)))
    (hPath : Tendsto (fun i=>(Fintype.card (staticLabelledAlternatingPath (A i) L):ℝ)/(d i)^5)
        l (𝓝 (b^(2*L+1))))
    (hFresh : Tendsto (fun i=>(Fintype.card (staticLabelledAlternatingFreshChord (A i) L):ℝ)/(d i)^5)
        l (𝓝 (b^(2*L+3)))) :
    Tendsto (fun i=>(physicalFreshChordCount (A i) L-m i*forcedPathCount (A i) L)/(d i)^5) l (𝓝 0) := by
  have h := (hFresh.const_mul (2:ℝ)).sub (hM.mul (hPath.const_mul (2:ℝ)))
  have hEqu : 2*b^(2*L+3)-b^2*(2*b^(2*L+1))=0 := by
    rw [show 2*L+3=2+(2*L+1) by omega,pow_add]
    ring
  rw [hEqu] at h
  refine h.congr' ?_
  filter_upwards [hTri] with i hi
  rw [physicalFreshChordCount_eq_labelled hL _ hi,forcedPathCount_eq_labelledAlternatingPath hL _ hi]
  ring

theorem longFinite_centered_from_labelled_law {I : Type*} (l : Filter I) {W : I→Type*}
    [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)] (A : ∀ i,W i→W i→Bool)
    (m d : I→ℝ) (b : ℝ) (r : ℕ)
    (hTri : ∀ᶠ i in l,triangleFreeBool (A i)) (hM : Tendsto m l (𝓝 (b^2)))
    (hPath : ∀ L∈Finset.Icc 3 r,Tendsto (fun i=>(Fintype.card (staticLabelledAlternatingPath (A i) L):ℝ)/(d i)^5)
        l (𝓝 (b^(2*L+1))))
    (hFresh : ∀ L∈Finset.Icc 3 r,Tendsto (fun i=>(Fintype.card (staticLabelledAlternatingFreshChord (A i) L):ℝ)/(d i)^5)
        l (𝓝 (b^(2*L+3))))
    (hStale : ∀ L∈Finset.Icc 3 r,Tendsto (fun i=>physicalStaleChordCount (A i) L/(d i)^5) l (𝓝 0)) :
    Tendsto (fun i=>longFinitePathCentered (A i) (m i) r/(d i)^5) l (𝓝 0) := by
  have hEach (L : ℕ) (hL : L∈Finset.Icc 3 r) :
      Tendsto (fun i=>(-1:ℝ)^L*
        ((physicalFreshChordCount (A i) L-m i*forcedPathCount (A i) L)/(d i)^5+
          physicalStaleChordCount (A i) L/(d i)^5)) l (𝓝 0) := by
    have hp : 0<L := by have := (Finset.mem_Icc.mp hL).1; omega
    have h := ((fresh_centered_from_labelled_law l A m d b hp hTri hM (hPath L hL) (hFresh L hL)).add
      (hStale L hL)).const_mul ((-1:ℝ)^L)
    simpa only [add_zero,mul_zero] using h
  have hh := tendsto_finset_sum (Finset.Icc 3 r) (fun L hL=>hEach L hL)
  simp only [Finset.sum_const_zero] at hh
  refine hh.congr' ?_
  filter_upwards [hTri] with i hi
  rw [longFinitePathCentered_exact _ _ _ hi,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro L _
  ring

end JSP960.BookPrivateCavity.SameM
