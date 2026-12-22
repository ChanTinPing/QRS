module

public import CriticalQueryTrueResidualForestLiftTopFlat
public import CriticalQueryTrueResidualForestUniformGarland
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset
open scoped Classical
noncomputable section
variable {E : Type*} [Fintype E] [DecidableEq E]

theorem forest_lift_supported_face_iff (F : Finset E→Prop) (m : ℕ)
    (hDC : ∀ x y : Finset E,y⊆x → F x → F y) (hm : Fintype.card E≤m)
    (q : FiniteLaw (FeasibleEdgeState E F)) (hq : ∀ x,0<q.mass x)
    (S : Finset (E⊕Fin m)) :
    0<uniformFaceMass (forestLiftTopFlat F m (forestPolarizedLift F m hm q)) S ↔
      S.card≤m ∧ F S.toLeft := by
  classical
  let Q := forestLiftTopFlat F m (forestPolarizedLift F m hm q)
  have hSub (A B : Finset (E⊕Fin m)) (h : A⊆B) : A.toLeft⊆B.toLeft :=
    fun e he=>mem_toLeft.mpr (h (mem_toLeft.mp he))
  constructor
  · intro h
    change 0<uniformFaceMass Q S at h
    have hE : ∃ T, S⊆T∧0<Q.mass T := by
      by_contra! h'
      have hz : uniformFaceMass Q S=0 := by
        unfold uniformFaceMass
        apply sum_eq_zero
        intro T _
        by_cases ht : S⊆T
        · exact (ite_eq_left ht).trans (le_antisymm (h' T ht) (Q.nonneg T))
        · exact ite_eq_right ht
      exact h.ne' hz
    obtain ⟨T,hST,hT⟩:=hE
    have hTop : ∃ x : ForestLiftTop F m,forestLiftTopLabels x=T := by
      by_contra! h'
      change 0<(∑ x : ForestLiftTop F m,if forestLiftTopLabels x=T then
        (forestPolarizedLift F m hm q).mass x else 0) at hT
      simp [h'] at hT
    obtain ⟨x,rfl⟩:=hTop
    have hx : (forestLiftTopLabels x).toLeft=x.val.1.val := by simp [forestLiftTopLabels]
    exact ⟨(card_le_card hST).trans_eq (forest_lift_top_labels_card F m x),
      hDC _ _ (hx ▸ hSub _ _ hST) x.val.1.property⟩
  · rintro ⟨hCard,hF⟩
    let R := S.toLeft
    let D := S.toRight
    have hRD : R.card+D.card=S.card := by
      rw [←card_disjSum,toLeft_disjSum_toRight]
    have hD : m-(R.card+D.card)≤((univ:Finset (Fin m))\D).card := by
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
      omega
    obtain ⟨J,hJD,hJ⟩ := exists_subset_card_eq hD
    have hDis : Disjoint D J := by
      apply disjoint_left.mpr
      intro y hyD hyJ
      exact (mem_sdiff.mp (hJD hyJ)).2 hyD
    let T := R.disjSum (D∪J)
    have hDT : R.card+(D∪J).card=m := by
      rw [card_union_of_disjoint hDis,hJ]
      omega
    let x : ForestLiftTop F m := ⟨(⟨R,hF⟩,D∪J),hDT⟩
    have hTx : forestLiftTopLabels x=T := rfl
    have hST : S⊆T := by
      rw [←toLeft_disjSum_toRight (u:=S)]
      intro v hv
      apply mem_disjSum.mpr
      rcases mem_disjSum.mp hv with h|⟨b,hb,he⟩
      · exact Or.inl h
      · exact Or.inr ⟨b,mem_union_left _ hb,he⟩
    have hPos : 0<Q.mass T := by
      rw [←hTx,show Q=forestLiftTopFlat F m (forestPolarizedLift F m hm q) from rfl,
        forest_lift_top_flat_mass_exact,forest_polarized_lift_mass_exact]
      exact div_pos (hq _) (by exact_mod_cast Nat.choose_pos (show R.card≤m by omega))
    change 0<uniformFaceMass Q S
    unfold uniformFaceMass
    have h := single_le_sum (f:=fun U=>if S⊆U then Q.mass U else 0)
      (fun U _=>by split_ifs; exact Q.nonneg U; exact le_rfl) (mem_univ T)
    rw [ite_eq_left hST] at h
    exact hPos.trans_le h

theorem forest_lift_faces_link_connected (F : Finset E→Prop) (m : ℕ)
    (hDC : ∀ x y : Finset E,y⊆x → F x → F y) (hm : Fintype.card E≤m)
    (q : FiniteLaw (FeasibleEdgeState E F)) (hq : ∀ x,0<q.mass x)
    (S : Finset (E⊕Fin m)) (hS : S.card+2<m) :
    uniformFaceLinkConnected (forestLiftTopFlat F m (forestPolarizedLift F m hm q)) m S := by
  classical
  let Q := forestLiftTopFlat F m (forestPolarizedLift F m hm q)
  intro x y
  by_cases he : x=y
  · exact Or.inl he
  right; right
  have hX := (uniform_face_link_support_mem Q S _).mp x.property
  have hY := (uniform_face_link_support_mem Q S _).mp y.property
  let B := insert y.val (insert x.val S)
  have hB : B.toRight.card<m := by
    have h := Finset.card_toLeft_add_card_toRight (u:=B)
    have h₁ := Finset.card_insert_le (a:=y.val) (s:=insert x.val S)
    have h₂ := Finset.card_insert_le (a:=x.val) (s:=S)
    change B.card≤_ at h₁
    omega
  have hUnused : ((univ:Finset (Fin m))\B.toRight).Nonempty := by
    apply Finset.card_pos.mp
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  obtain ⟨z,hz⟩:=hUnused
  have hzB : Sum.inr z∉B := fun h=>(mem_sdiff.mp hz).2 (mem_toRight.mpr h)
  have hzS : Sum.inr z∉S := fun h=>hzB (mem_insert_of_mem (mem_insert_of_mem h))
  have hzx : Sum.inr z≠x.val := fun h=>hzB (mem_insert_of_mem (h.symm ▸ mem_insert_self x.val S))
  have hzy : Sum.inr z≠y.val := fun h=>hzB (h.symm ▸ mem_insert_self _ _)
  have hFX := (forest_lift_supported_face_iff F m hDC hm q hq (insert x.val S)).mp hX.2
  have hFY := (forest_lift_supported_face_iff F m hDC hm q hq (insert y.val S)).mp hY.2
  have hF : F S.toLeft := hDC _ _ (fun e he=>mem_toLeft.mpr (mem_insert_of_mem (mem_toLeft.mp he))) hFX.2
  have hZ : 0<uniformFaceMass Q (insert (Sum.inr z) S) :=
    (forest_lift_supported_face_iff F m hDC hm q hq _).mpr
      ⟨(card_insert_le ..).trans (by omega),by simpa using hF⟩
  let z' : UniformFaceSites Q S := ⟨Sum.inr z,(uniform_face_link_support_mem Q S _).mpr ⟨hzS,hZ⟩⟩
  refine ⟨z',?_,?_⟩
  · have hne : x≠z' := fun h=>hzx (congrArg (fun a : UniformFaceSites Q S=>a.val) h).symm
    unfold uniformFacePairStep
    rw [ite_eq_right hne]
    apply div_pos _ (mul_pos (by exact_mod_cast Nat.sub_pos_of_lt (by omega : S.card+1<m)) hX.2)
    exact (forest_lift_supported_face_iff F m hDC hm q hq _).mpr
      ⟨(card_insert_le ..).trans ((Nat.succ_le_succ (card_insert_le ..)).trans (by omega)),by change F (insert (Sum.inr z) (insert x.val S)).toLeft; simpa using hFX.2⟩
  · have hne : z'≠y := fun h=>hzy (congrArg (fun a : UniformFaceSites Q S=>a.val) h)
    unfold uniformFacePairStep
    rw [ite_eq_right hne]
    apply div_pos _ (mul_pos (by exact_mod_cast Nat.sub_pos_of_lt (by omega : S.card+1<m)) hZ)
    exact (forest_lift_supported_face_iff F m hDC hm q hq _).mpr
      ⟨(card_insert_le ..).trans ((Nat.succ_le_succ (card_insert_le ..)).trans (by omega)),by change F (insert y.val (insert (Sum.inr z) S)).toLeft; rw [insert_comm]; simpa using hFY.2⟩
end
end JSP960.CriticalQuery.Predictable
