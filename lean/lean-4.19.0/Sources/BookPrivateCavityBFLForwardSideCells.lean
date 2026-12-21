module

public import BookPrivateCavityBFLForwardSideMomentImages
public import RemovalTerminalLawEarlyTrackingBFLMomentRoster
public import RemovalTerminalLawEarlyTrackingBFLMomentIterate
public import BookPrivateCavityBFLForwardSidePartition
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open scoped BigOperators

noncomputable def sideAssignment {k N : ℕ} (F : ForwardSideFan k)
    (root : ℕ→Fin N) (f : Fin (k+1)→Fin N) (i : ℕ) : Fin N :=
  if h : ∃ j, F.label j=i then f (Classical.choose h) else root i

@[simp] theorem sideAssignment_free {k N : ℕ} (F : ForwardSideFan k)
    (root : ℕ→Fin N) (f : Fin (k+1)→Fin N) (i : Fin (k+1)) :
    sideAssignment F root f (F.label i)=f i := by
  unfold sideAssignment
  have h : ∃ j, F.label j=F.label i := ⟨i,rfl⟩
  rw [dite_eq_left h,F.label.injective (Classical.choose_spec h)]

theorem sideAssignment_root {k N : ℕ} (F : ForwardSideFan k)
    (I : Finset ℕ) (hI : F.RootCompatible I) (root : ℕ→Fin N)
    (f : Fin (k+1)→Fin N) (i : ℕ) (hi : i∈I) :
    sideAssignment F root f i=root i := by
  unfold sideAssignment
  rw [dite_eq_right]
  rintro ⟨j,rfl⟩
  exact hI.2.2.2 j hi

noncomputable def sidePinnedRoster {k N : ℕ} (F : ForwardSideFan k)
    (root : ℕ→Fin N) (pin : Fin (k+1)) (tip : Fin N) : Finset (Fin (k+1)→Fin N) := by
  classical
  exact Finset.univ.filter (fun f => f pin=tip ∧
    Set.InjOn (fun i => (sideAssignment F root f i).val) (F.vertices Finset.univ))

noncomputable def sideImageTests {k N : ℕ} (F : ForwardSideFan k)
    (root : ℕ→Fin N) (f : Fin (k+1)→Fin N) : Finset Edge :=
  F.imageTests (fun i => (sideAssignment F root f i).val)

noncomputable def sideFixedOldSlots {k N : ℕ}
    (f : Fin (k+1)→Fin N) (V : Finset (Fin N)) : Finset (Fin (k+1)) :=
  Finset.univ.filter (fun i => f i ∈ V)

theorem sideAssignment_oldSlots {k N : ℕ} (F : ForwardSideFan k) (root : ℕ→Fin N)
    (f : Fin (k+1)→Fin N) (V : Finset (Fin N)) :
    F.oldSlots (fun i => (sideAssignment F root f i).val) (V.image Fin.val) =
      sideFixedOldSlots f V := by
  classical
  ext i
  simp only [ForwardSideFan.oldSlots,sideFixedOldSlots,Finset.mem_filter,Finset.mem_univ,true_and,
    sideAssignment_free,Finset.mem_image]
  constructor
  · rintro ⟨j,hj,he⟩
    exact Fin.ext he ▸ hj
  · exact fun h => ⟨f i,h,rfl⟩

theorem pinned_side_overlap_cell {k N : ℕ} (F : ForwardSideFan k)
    (I : Finset ℕ) (hI : F.RootCompatible I) (root : ℕ→Fin N)
    (pin : Fin (k+1)) (tip : Fin N) (V : Finset (Fin N)) (htip : tip∈V)
    (E : Finset Edge) (hE : ∀ e∈E, e.1∈V.image Fin.val ∧ e.2∈V.image Fin.val)
    (K : ℕ) (hK : V.card≤K) (J : Finset (Fin (k+1)))
    (M : ℕ) (hM : 3≤M) (hMsize : k+1=M-1)
    (p : ℝ) (hN : (1:ℝ)≤N) (hp : (N:ℝ)^(-(1/2:ℝ)+1/(M:ℝ))≤p) (hp1 : p≤1) :
    let A := (sidePinnedRoster F root pin tip).filter (fun f => sideFixedOldSlots f V=J);
    let S := sideImageTests F root;
    (∑ f∈A,p^(S f \ E).card) ≤ (K:ℝ)^(k+1)*
      (((N:ℝ)^(k+1)*p^F.edges.card)/(N:ℝ)^(2/(M:ℝ))) := by
  classical
  let A := (sidePinnedRoster F root pin tip).filter (fun f => sideFixedOldSlots f V=J)
  let S := sideImageTests F root
  let Z := F.edges.filter (fun e => e.1∈I ∪ J.image F.label ∧ e.2∈I ∪ J.image F.label)
  obtain ⟨hN0,hp0⟩ : (0:ℝ)<N ∧ 0<p := ⟨by linarith,(Real.rpow_pos_of_pos (by linarith) _).trans_le hp⟩
  by_cases hA : A.Nonempty
  · have hAcard := labelled_overlap_card_bound (∅ : Finset (Fin (k+1))) J V
      (fun _ => tip) A (by simp) (by
        intro f hf i hi
        have hs : sideFixedOldSlots f V=J := (Finset.mem_filter.mp hf).2
        rw [← hs] at hi
        exact (Finset.mem_filter.mp hi).2)
    have hJc : J.card≤k+1 := by simpa using Finset.card_le_card (Finset.subset_univ J)
    have hComp : (Finset.univ \ ((∅ : Finset (Fin (k+1)))∪J)).card=k+1-J.card := by
      rw [Finset.empty_union,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
    have hAcard' : A.card ≤ V.card^J.card*N^(k+1-J.card) := by
      simpa only [hComp,Fintype.card_fin] using hAcard
    have hPin : pin∈J := by
      obtain ⟨f,hf⟩ := hA
      have hs : sideFixedOldSlots f V=J := (Finset.mem_filter.mp hf).2
      have hh := (Finset.mem_filter.mp hf).1
      simp only [sidePinnedRoster,Finset.mem_filter,Finset.mem_univ,true_and] at hh
      rw [← hs]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh.1.symm ▸ htip⟩
    have hVpos : 1≤K := (Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨tip,htip⟩)).trans hK
    have hCell : (∑ f∈A,p^(S f \ E).card) ≤
        (V.card^J.card*N^(k+1-J.card):ℕ)*p^(F.edges.card-Z.card) := by
      apply overlap_weight_sum_bound _ _ _ _ hp0.le hp1 _ _ ?_ hAcard'
      intro f hf
      have hs : sideFixedOldSlots f V=J := (Finset.mem_filter.mp hf).2
      have hf' := (Finset.mem_filter.mp hf).1
      simp only [sidePinnedRoster,Finset.mem_filter,Finset.mem_univ,true_and] at hf'
      have hOld := F.oldTests_subset_exposed I hI (fun i => (sideAssignment F root f i).val)
        (V.image Fin.val) E hE
      rw [sideAssignment_oldSlots,hs] at hOld
      change F.oldTests (fun i => (sideAssignment F root f i).val) E ⊆ Z at hOld
      change _ ≤ (F.imageTests (fun i => (sideAssignment F root f i).val) \ E).card
      rw [F.imageTests_difference_card _ hf'.2]
      exact Nat.sub_le_sub_left (Finset.card_le_card hOld) _
    have hSc := F.uniform_overlap_scale_at_cutoff I hI J ⟨pin,hPin⟩ Z
      (Finset.Subset.rfl) M hM hMsize hN hp hp1
    have hKpow : ((V.card:ℝ)^J.card) ≤ (K:ℝ)^(k+1) := by
      have hh : (1:ℝ)≤K := by exact_mod_cast hVpos
      exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hK) _).trans
        (pow_le_pow_right₀ hh hJc)
    refine hCell.trans ?_
    push_cast
    rw [mul_assoc]
    exact mul_le_mul hKpow hSc (by positivity) (Nat.cast_nonneg _ |> fun h => pow_nonneg h _)
  · have h : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    change (∑ f∈A,p^(S f \ E).card) ≤ _
    rw [h,Finset.sum_empty]
    positivity

theorem pinned_side_overlap_sum {k N : ℕ} (F : ForwardSideFan k)
    (I : Finset ℕ) (hI : F.RootCompatible I) (root : ℕ→Fin N)
    (pin : Fin (k+1)) (tip : Fin N) (V : Finset (Fin N)) (htip : tip∈V)
    (E : Finset Edge) (hE : ∀ e∈E, e.1∈V.image Fin.val ∧ e.2∈V.image Fin.val)
    (K : ℕ) (hK : V.card≤K)
    (M : ℕ) (hM : 3≤M) (hMsize : k+1=M-1)
    (p : ℝ) (hN : (1:ℝ)≤N) (hp : (N:ℝ)^(-(1/2:ℝ)+1/(M:ℝ))≤p) (hp1 : p≤1) :
    ∑ f∈sidePinnedRoster F root pin tip,p^(sideImageTests F root f \ E).card ≤
      (2*(K:ℝ))^(k+1)*(((N:ℝ)^(k+1)*p^F.edges.card)/(N:ℝ)^(2/(M:ℝ))) := by
  classical
  let A := sidePinnedRoster F root pin tip
  let S := sideImageTests F root
  let B := ((N:ℝ)^(k+1)*p^F.edges.card)/(N:ℝ)^(2/(M:ℝ))
  let cell (J : Finset (Fin (k+1))) := A.filter (fun f => sideFixedOldSlots f V=J)
  change (∑ f∈A,p^(S f \ E).card) ≤ (2*(K:ℝ))^(k+1)*B
  rw [← Finset.sum_fiberwise A (fun f => sideFixedOldSlots f V) (fun f => p^(S f \ E).card)]
  calc
    _ ≤ ∑ _ : Finset (Fin (k+1)), (K:ℝ)^(k+1)*B :=
      Finset.sum_le_sum (fun J _ =>
        pinned_side_overlap_cell F I hI root pin tip V htip E hE K hK J M hM hMsize p hN hp hp1)
    _ = _ := by
      rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_finset,Fintype.card_fin]
      push_cast
      rw [mul_pow,mul_assoc]

noncomputable def ForwardSideFan.testLabels {k N : ℕ} (F : ForwardSideFan k) (root : ℕ→Fin N)
    (f : Fin (k+1)→Fin N) : Finset (Fin N) :=
  (F.vertices Finset.univ).image (sideAssignment F root f)

theorem ForwardSideFan.testLabels_card_le {k N : ℕ} (F : ForwardSideFan k) (root : ℕ→Fin N)
    (f : Fin (k+1)→Fin N) : (F.testLabels root f).card ≤ k+4 := by
  refine Finset.card_image_le.trans ?_
  unfold ForwardSideFan.vertices
  have h := Finset.card_union_le ({F.hub,F.left,F.right} : Finset ℕ)
    ((Finset.univ : Finset (Fin (k+1))).image F.label)
  have hF : ((Finset.univ : Finset (Fin (k+1))).image F.label).card≤k+1 := by
    simpa using (Finset.card_image_le (s := (Finset.univ : Finset (Fin (k+1)))) (f := F.label))
  have hM : ({F.hub,F.left,F.right} : Finset ℕ).card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (by simp))))
  omega

theorem ForwardSideFan.imageTests_labels {k N : ℕ} (F : ForwardSideFan k)
    (root : ℕ→Fin N) (f : Fin (k+1)→Fin N) (e : Edge)
    (he : e ∈ sideImageTests F root f) :
    e.1∈(F.testLabels root f).image Fin.val ∧ e.2∈(F.testLabels root f).image Fin.val := by
  obtain ⟨e₀,he₀,rfl⟩ := Finset.mem_image.mp he
  have h := F.edge_endpoints _ he₀
  apply (edge_endpoints_mem _).mpr
  exact ⟨Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ h.1),
    Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ h.2)⟩

theorem pinned_side_attach_iterate {k N : ℕ} (F : ForwardSideFan k)
    (I : Finset ℕ) (hI : F.RootCompatible I) (root : ℕ→Fin N)
    (pin : Fin (k+1)) (tip : Fin N)
    (r K : ℕ) (hK : 1+r*(k+4)≤K)
    (M : ℕ) (hM : 3≤M) (hMsize : k+1=M-1)
    (p : ℝ) (hN : (1:ℝ)≤N) (hp : (N:ℝ)^(-(1/2:ℝ)+1/(M:ℝ))≤p) (hp1 : p≤1) :
    rootedAttachWeight (sidePinnedRoster F root pin tip) (sideImageTests F root) p r ∅ ≤
      ((2*(K:ℝ))^(k+1)*(((N:ℝ)^(k+1)*p^F.edges.card)/(N:ℝ)^(2/(M:ℝ))))^r := by
  classical
  let G (U : Finset (Fin N)) (W : Finset Edge) :=
    tip∈U ∧ ∀ e∈W, e.1∈U.image Fin.val ∧ e.2∈U.image Fin.val
  have hp0 := (Real.rpow_pos_of_pos (by linarith : (0:ℝ)<N) (-(1/2:ℝ)+1/(M:ℝ))).le.trans hp
  refine rootedAttachWeight_iterate _ _ (F.testLabels root) p _ hp0 (by positivity)
    G K (k+4) ?_ ?_ ?_ r {tip} ∅ ?_ ?_
  · exact fun f _ => F.testLabels_card_le root f
  · intro U W f hUW _
    refine ⟨Finset.mem_union_left _ hUW.1,?_⟩
    intro e he
    rcases Finset.mem_union.mp he with h | h
    · exact ⟨Finset.image_mono Fin.val Finset.subset_union_left (hUW.2 e h).1,
        Finset.image_mono Fin.val Finset.subset_union_left (hUW.2 e h).2⟩
    · exact ⟨Finset.image_mono Fin.val Finset.subset_union_right (F.imageTests_labels root f e h).1,
        Finset.image_mono Fin.val Finset.subset_union_right (F.imageTests_labels root f e h).2⟩
  · intro U W hUW hB
    exact pinned_side_overlap_sum F I hI root pin tip U hUW.1 W hUW.2 K hB M hM hMsize p hN hp hp1
  · simpa using hK
  · exact ⟨by simp,by simp⟩

end JSP960.BookPrivateCavity


