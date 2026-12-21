module

public import BookPrivateCavityPhysicalBookAsymptotic
public import BookJointSurvivalOperator
public import BookJointSurvivalBannedIncidence
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
open MeasureTheory Set
open scoped BigOperators
noncomputable local instance : DecidableEq Offer := Classical.decEq _

noncomputable def cutLocation (g : Graph) (e : Edge) : Option (CutEdge g) :=
  if h : e ∈ g.toFinset then some ⟨e,h⟩ else none

theorem face_other_projection (g : Graph) (os : Finset Offer)
    (hw : ∀ a ∈ os, Eligible g a) (a : CutFace os) (e : CutEdge g) :
    ((physicalFace g os hw a).erase e).map (⟨Subtype.val,Subtype.val_injective⟩ :
      CutEdge g ↪ Edge) = faceEdges a.1 \ {e.1} := by
  classical
  ext x
  constructor
  · rintro hx
    obtain ⟨f,hf,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨hne,hf'⟩ := Finset.mem_erase.mp hf
    exact Finset.mem_sdiff.mpr ⟨(mem_physicalFace g os hw a f).mp hf',
      fun hh => hne (Subtype.ext (Finset.mem_singleton.mp hh))⟩
  · intro hx
    obtain ⟨hF,hN⟩ := Finset.mem_sdiff.mp hx
    have hg : x ∈ g.toFinset := List.mem_toFinset.mpr
      (eligible_iff_edges.mp (hw _ a.2) x (mem_faceEdges.mp hF))
    let f : CutEdge g := ⟨x,hg⟩
    exact Finset.mem_map.mpr ⟨f,Finset.mem_erase.mpr ⟨
      fun hh => hN (Finset.mem_singleton.mpr (congrArg Subtype.val hh)),
      (mem_physicalFace g os hw a f).mpr hF⟩,rfl⟩

theorem physicalTransition_eq_incidenceOp (g : Graph) (os : Finset Offer)
    (hw : ∀ a ∈ os, Eligible g a) (D : ℝ) :
    physicalTransition g os hw D = incidenceOp Subtype.val (cutLocation g) os D := by
  classical
  ext z e
  rw [physicalTransition_by_triangles,incidenceOp_apply]
  simp only [smul_apply,sum_apply,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul,triangleBlock_coord,linearRow,rawRow,div_eq_inv_mul]
  congr 1
  rw [← Finset.sum_filter]
  let E : CutFace os ↪ Offer := ⟨Subtype.val,Subtype.val_injective⟩
  have hA : (Finset.univ.filter (fun a : CutFace os => e ∈ physicalFace g os hw a)).map E =
      incidence os e.1 := by
    ext a
    rw [Finset.mem_map]
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,mem_physicalFace,incidence]
    exact ⟨fun ⟨b,hb,h⟩ => h ▸ ⟨b.2,hb⟩,fun ⟨ha,hf⟩ => ⟨⟨a,ha⟩,hf,rfl⟩⟩
  rw [← hA,Finset.sum_map]
  apply Finset.sum_congr rfl
  intro a ha
  change ∑ f ∈ (physicalFace g os hw a).erase e, z f =
    ∑ x ∈ faceEdges a.1 \ {e.1}, edgeValue (cutLocation g) z x
  rw [← face_other_projection g os hw a e,Finset.sum_map]
  apply Finset.sum_congr rfl
  intro q hq
  change z q = edgeValue (cutLocation g) z q.1
  rw [edgeValue,cutLocation,dite_eq_left q.2]
  rfl

theorem incidence_cut_subset {os sub : Finset Offer} (h : sub ⊆ os) (e : Edge) :
    incidence sub e ⊆ incidence os e := fun _ ha =>
  Finset.mem_filter.mpr ⟨h (Finset.mem_filter.mp ha).1,(Finset.mem_filter.mp ha).2⟩

theorem incidence_removed_parts {os sub : Finset Offer} (e : Edge) :
    incidence (os \ sub) e = incidence os e \ incidence sub e := by
  ext a
  simp [incidence,Finset.mem_sdiff]
  tauto

theorem rawRow_abs_bound (os : Finset Offer) (z : Edge → ℝ) (e : Edge) {M : ℝ}
    (hz : ∀ e, |z e| ≤ M) :
    |rawRow os z e| ≤ 2*((incidence os e).card:ℝ)*M := by
  have hFace (t : Offer) (ht : t ∈ incidence os e) :
      |∑ f ∈ faceEdges t \ {e}, z f| ≤ 2*M := by
    have he := (Finset.mem_filter.mp ht).2
    have hc : (faceEdges t \ {e}).card = 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr he),faceEdges_card]
      simp
    exact (Finset.abs_sum_le_sum_abs ..).trans
      ((Finset.sum_le_sum (fun f _ => hz f)).trans_eq (by rw [Finset.sum_const,hc,nsmul_eq_mul]; norm_num))
  unfold rawRow
  calc
    _ ≤ ∑ t ∈ incidence os e, |∑ f ∈ faceEdges t \ {e}, z f| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _t ∈ incidence os e, 2*M := Finset.sum_le_sum hFace
    _ = _ := by simp; ring

theorem incidenceOp_removed_norm (g : Graph) {os sub : Finset Offer} (hSub : sub ⊆ os)
    {D J : ℝ} (hD : 0 < D) (hJ : 0 ≤ J)
    (hPer : ∀ e : CutEdge g, ((incidence (os \ sub) e.1).card:ℝ) ≤ J) :
    ‖incidenceOp (I:=CutEdge g) Subtype.val (cutLocation g) sub D -
      incidenceOp (I:=CutEdge g) Subtype.val (cutLocation g) os D‖ ≤ 2*J/D := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro e
  rw [sub_apply]
  change ‖incidenceOp Subtype.val (cutLocation g) sub D v e -
    incidenceOp Subtype.val (cutLocation g) os D v e‖ ≤ _
  rw [incidenceOp_apply,incidenceOp_apply,Real.norm_eq_abs,linearRow,linearRow,← sub_div]
  have hsplit : rawRow os (edgeValue (cutLocation g) v) e.1 =
      rawRow (os \ sub) (edgeValue (cutLocation g) v) e.1+
      rawRow sub (edgeValue (cutLocation g) v) e.1 := by
    rw [rawRow,rawRow,rawRow,incidence_removed_parts,
      Finset.sum_sdiff (incidence_cut_subset hSub e.1)]
  rw [hsplit,show rawRow sub (edgeValue (cutLocation g) v) e.1 -
      (rawRow (os \ sub) (edgeValue (cutLocation g) v) e.1+
        rawRow sub (edgeValue (cutLocation g) v) e.1) =
      -rawRow (os \ sub) (edgeValue (cutLocation g) v) e.1 by ring,
      abs_div,abs_neg,abs_of_pos hD]
  have hV (x : Edge) : |edgeValue (cutLocation g) v x| ≤ ‖v‖ := by
    unfold edgeValue
    cases h : cutLocation g x with
    | none => simp
    | some y => simpa [← Real.norm_eq_abs] using norm_le_pi_norm v y
  have hb := rawRow_abs_bound (os \ sub) (edgeValue (cutLocation g) v) e.1
    hV
  calc
    _ ≤ (2*((incidence (os \ sub) e.1).card:ℝ)*‖v‖)/D :=
      div_le_div_of_nonneg_right hb hD.le
    _ ≤ 2*J/D*‖v‖ := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hPer e) (by norm_num)) (norm_nonneg _)) hD.le

theorem reduced_incidence_defect (seed : Finset Edge) (os retained : Finset Offer)
    (e : Edge) :
    (incidence (os \ (enabledList seed os \ retained)) e).card ≤
      seed.card^2+(incidence retained e).card := by
  classical
  have hSub : incidence (os \ (enabledList seed os \ retained)) e ⊆
      incidence (disabledList seed os) e ∪ incidence retained e := by
    intro a ha
    obtain ⟨hremove,hFace⟩ := Finset.mem_filter.mp ha
    obtain ⟨ho,hn⟩ := Finset.mem_sdiff.mp hremove
    by_cases hR : a ∈ retained
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hR,hFace⟩)
    · have hDis : enabled seed a = false := by
        cases hb : enabled seed a
        · rfl
        · exact (hn (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨ho,hb⟩,hR⟩)).elim
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨ho,hDis⟩,hFace⟩)
  exact (Finset.card_le_card hSub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (disabled_incidence_le seed os e) _))

theorem physical_banned_semigroup_bound
    (g : Graph) (os : Finset Offer) (hw : ∀ a ∈ os, Eligible g a)
    (sub : Finset Offer) (hSub : sub ⊆ os) (hwS : ∀ a ∈ sub, Eligible g a)
    {D J P S : ℝ} (hD : 0 < D) (hJ : 0 ≤ J) (hP : 0 ≤ P)
    (hPer : ∀ e : CutEdge g, ((incidence (os \ sub) e.1).card:ℝ) ≤ J)
    (hOrig : ∀ t ∈ Icc 0 S, ‖NormedSpace.exp ((-t) • physicalTransition g os hw D)‖ ≤ P) :
    ∀ t ∈ Icc 0 S, ‖NormedSpace.exp ((-t) • physicalTransition g sub hwS D)‖ ≤
      P*Real.exp (P*S*(2*J/D)) := by
  let a := -physicalTransition g os hw D
  let b := -physicalTransition g sub hwS D
  have hNear : ‖b-a‖ ≤ 2*J/D := by
    have he : b-a = -(physicalTransition g sub hwS D - physicalTransition g os hw D) := by
      simp [a,b,sub_eq_add_neg,add_comm]
    rw [he,norm_neg,physicalTransition_eq_incidenceOp g sub hwS D,
      physicalTransition_eq_incidenceOp g os hw D]
    exact incidenceOp_removed_norm g hSub hD hJ hPer
  have hOld (t : ℝ) (ht : t ∈ Icc 0 S) : ‖NormedSpace.exp (t • a)‖ ≤ P := by
    change ‖NormedSpace.exp (t • -physicalTransition g os hw D)‖ ≤ P
    rw [smul_neg, ← neg_smul]
    exact hOrig t ht
  intro t ht
  have hh := op_duhamel_semigroup_bound a b hP (show 0 ≤ 2*J/D by positivity) hNear hOld t ht
  change ‖NormedSpace.exp (t • -physicalTransition g sub hwS D)‖ ≤ _ at hh
  rw [smul_neg,← neg_smul] at hh
  exact hh

theorem physical_banned_counts (g : Graph) (os sub : Finset Offer) (hSub : sub ⊆ os)
    (hwS : ∀ t ∈ sub, Eligible g t)
    {D J δ : ℝ} (hD : 0 < D) (hDmin : 4 ≤ D) (hδ : δ+J/D ≤ 1/2)
    (hPer : ∀ e : CutEdge g, ((incidence (os \ sub) e.1).card:ℝ) ≤ J)
    (hLive : ∀ e : CutEdge g, |((incidence os e.1).card:ℝ)-D| ≤ δ*D) :
    (∀ e, (((physicalCatalog g sub hwS).offers e).card : ℝ)/D ≤ 2) ∧
    (∀ e, |1 - (((physicalCatalog g sub hwS).offers e).card : ℝ)/D| ≤ δ+J/D) ∧
    (∀ e, 2 ≤ ((physicalCatalog g sub hwS).offers e).card) := by
  have hE (a : Finset Offer) (e : Edge) : edgeHitChoices a e = incidence a e := by
    ext t
    simp [edgeHitChoices,incidence,mem_faceEdges]
  apply physical_counts_from_live_guard g sub hwS hD hδ hDmin
  intro e he
  let f : CutEdge g := ⟨e,he⟩
  have h := Finset.card_sdiff_of_subset (incidence_cut_subset hSub e)
  rw [← incidence_removed_parts] at h
  have heq : ((incidence os e).card:ℝ) =
      ((incidence (os \ sub) e).card:ℝ) + ((incidence sub e).card:ℝ) := by
    have hh := Finset.card_le_card (incidence_cut_subset hSub e)
    exact_mod_cast (show (incidence os e).card =
      (incidence (os \ sub) e).card + (incidence sub e).card by omega)
  have hk := hLive f
  have hp := hPer f
  change |((incidence os e).card:ℝ)-D| ≤ δ*D at hk
  change ((incidence (os \ sub) e).card:ℝ) ≤ J at hp
  rw [hE,add_mul,div_mul_cancel₀ _ hD.ne']
  have hM : 0 ≤ ((incidence (os \ sub) e).card:ℝ) := by positivity
  have hpp := abs_le.mp hk
  exact abs_le.mpr ⟨by linarith only [hpp.1,hp,heq],by linarith only [hpp.2,hp,heq,hM]⟩

theorem reduced_repair_incidence_defect {m : ℕ} (L : BirthLog m) (offers : Finset Offer)
    (birthType : Fin m → Offer) (hType : ∀ i, faceVerts (birthType i) = L.birthVertices i)
    (a : ℕ) (hSparse : ∀ U, (within U L.seed).card ≤ a*U.card) (e : Edge) :
    let retained := L.retainedBirthTypes (L.repairMarks offers) birthType
    (incidence (offers \ (enabledList L.seed offers \ retained)) e).card
      ≤ L.seed.card^2+2+(4*a+24)*L.extra.card := by
  dsimp only
  have h := reduced_incidence_defect L.seed offers
    (L.retainedBirthTypes (L.repairMarks offers) birthType) e
  have hR := L.repair_banned_incidence_le offers birthType hType a hSparse e
  omega

end JSP960.BookPrivateCavity

