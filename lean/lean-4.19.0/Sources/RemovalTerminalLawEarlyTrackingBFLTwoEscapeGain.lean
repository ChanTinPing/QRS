module

public import RemovalTerminalLawEarlyTrackingBFLOneEscape
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants

theorem bfl_defect_set_gap_incoming_gain (E : Finset Edge) (C F : Finset ℕ)
    (defect : Finset ℕ) (par : ℕ→ℕ) (bonus : Finset Edge) (hdis : Disjoint C F)
    (hpar : ∀ v∈F \ defect, par v≠v-1)
    (hChain : ∀ v∈F, (v-1,v)∈E ∧ v-1∈C∪F)
    (hOld : ∀ v∈F \ defect, (par v,v)∈E ∧ par v∈C∪F)
    (hBonus : ∀ e∈bonus, e∈E ∧ e.1∈F ∧ e.2∈C) :
    (selectedInside C E).card+F.card+(F \ defect).card+bonus.card ≤ (selectedInside (C∪F) E).card := by
  classical
  let A := F.image (fun v => (v-1,v))
  let B := (F \ defect).image (fun v => (par v,v))
  let Old := selectedInside C E
  let New := selectedInside (C∪F) E
  have hA : A.card=F.card :=
    Finset.card_image_of_injective _ fun _ _ he => congrArg Prod.snd he
  have hB : B.card=(F \ defect).card :=
    Finset.card_image_of_injective _ fun _ _ he => congrArg Prod.snd he
  have htA (e : Edge) (he : e∈A) : e.2∈F := by
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp he
    exact hv
  have htB (e : Edge) (he : e∈B) : e.2∈F := by
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp he
    exact (Finset.mem_sdiff.mp hv).1
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro e ha hb
    obtain ⟨x,hx,he⟩ := Finset.mem_image.mp ha
    obtain ⟨y,hy,he'⟩ := Finset.mem_image.mp hb
    have h := Prod.mk.inj (he.trans he'.symm)
    obtain ⟨h1,h2⟩ := h
    subst y
    exact hpar x hy h1.symm
  have hAin : A⊆New := by
    intro e he
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_filter.mpr ⟨(hChain v hv).1,(hChain v hv).2,Finset.mem_union_right _ hv⟩
  have hBin : B⊆New := by
    intro e he
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_filter.mpr ⟨(hOld v hv).1,(hOld v hv).2,Finset.mem_union_right _ ((Finset.mem_sdiff.mp hv).1)⟩
  have hOin : Old⊆New := by
    intro e he
    have hh := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨hh.1,Finset.mem_union_left _ hh.2.1,Finset.mem_union_left _ hh.2.2⟩
  have hEx : bonus⊆New := by
    intro e he
    have hh := hBonus e he
    exact Finset.mem_filter.mpr ⟨hh.1,Finset.mem_union_right _ hh.2.1,Finset.mem_union_left _ hh.2.2⟩
  have hd := Finset.disjoint_left.mp hdis
  have hO : Disjoint Old (A∪B) := by
    rw [Finset.disjoint_left]
    intro e ho he
    have hc : e.2∈C := (Finset.mem_filter.mp ho).2.2
    rcases Finset.mem_union.mp he with ha|hb
    · exact hd hc (htA e ha)
    · exact hd hc (htB e hb)
  have hExD : Disjoint (Old∪(A∪B)) bonus := by
    rw [Finset.disjoint_left]
    intro e ho he
    have hp := (hBonus e he).2
    rcases Finset.mem_union.mp ho with h₁|h₂
    · exact hd (Finset.mem_filter.mp h₁).2.1 hp.1
    rcases Finset.mem_union.mp h₂ with h₂|h₂
    · exact hd hp.2 (htA e h₂)
    · exact hd hp.2 (htB e h₂)
  have hb : (Old∪(A∪B)∪bonus)⊆New :=
    Finset.union_subset (Finset.union_subset hOin (Finset.union_subset hAin hBin)) hEx
  have H := Finset.card_le_card hb
  rw [Finset.card_union_of_disjoint hExD,Finset.card_union_of_disjoint hO,
    Finset.card_union_of_disjoint hAB,hA,hB] at H
  change Old.card+F.card+(F \ defect).card+bonus.card≤New.card
  omega

def bflDefectRows (w : List LadderLetter) : Finset ℕ :=
  (((w.zipIdx 2).filter (fun x => x.1=.escape)).map Prod.snd).toFinset

theorem bflDefectRows_card (w : List LadderLetter) :
    (bflDefectRows w).card=escapeCount w := by
  let L := w.zipIdx 2
  let V := L.filter (fun x => x.1=.escape)
  have hsub : (V.map Prod.snd).Sublist (L.map Prod.snd) :=
    (show V.Sublist L from List.filter_sublist).map _
  have hnod : (L.map Prod.snd).Nodup := by dsimp [L]; rw [List.zipIdx_map_snd]; exact List.nodup_range'
  change (V.map Prod.snd).toFinset.card=_
  rw [List.toFinset_card_of_nodup (hsub.nodup hnod),List.length_map]
  have HH : V.map Prod.fst=w.filter (·=.escape) := by
    dsimp [V,L]
    conv_rhs => rw [←List.zipIdx_map_fst 2 w,List.filter_map]
    rfl
  unfold escapeCount
  rw [←HH,List.length_map]

theorem bflDefectRows_mem (w : List LadderLetter) (v : ℕ) :
    v∈bflDefectRows w ↔ 2≤v ∧ w[v-2]?=some .escape := by
  simp only [bflDefectRows,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨c,i⟩,⟨hm,rfl⟩,rfl⟩
    obtain ⟨ha,hb,hc⟩ := List.mem_zipIdx hm
    exact ⟨ha,List.getElem?_eq_some_iff.mpr ⟨by omega,hc.symm⟩⟩
  · rintro ⟨ha,hb⟩
    obtain ⟨hh,hc⟩ := List.getElem?_eq_some_iff.mp hb
    refine ⟨(.escape,v),⟨?_,rfl⟩,rfl⟩
    apply List.mem_iff_getElem.mpr
    refine ⟨v-2,by simpa using hh,?_⟩
    rw [List.getElem_zipIdx,hc]
    congr 1
    omega

theorem bfl_actual_defect_gain (M : ℕ) (hM : 3≤M) (w : List LadderLetter)
    (t : LadderState) (ht : ladderRun emptyLadder w=some t)
    (hB : BFLBoundedWord M w) (C F : Finset ℕ) (V : Finset Edge)
    (hD : Disjoint C F) (hF : ∀ v∈F,2≤v ∧ v<t.last)
    (hprior : ∀ v∈F,∀ x<v,x∈C∪F)
    (hV : ∀ ed∈V,ed∈t.edges ∧ ed.1∈F ∧ ed.2∈C) :
    (selectedInside C t.edges).card+2*F.card+V.card ≤
      (selectedInside (C∪F) t.edges).card+(F∩bflDefectRows w).card := by
  let R := bflDefectRows w
  let par := bflOldPred w
  have P (v : ℕ) (hv : v∈F \ R) :
      olderLadderPred? w v=some (par v) ∧ par v+2≤v ∧ (par v,v)∈t.edges := by
    obtain ⟨hm,hne⟩ := Finset.mem_sdiff.mp hv
    have G := bfl_marked_incoming M hM w t ht hB v (hF v hm).1 (hF v hm).2.le
    have hp : olderLadderPred? w v=some (par v) := by
      cases H : olderLadderPred? w v with
      | none =>
        exact (hne ((bflDefectRows_mem w v).mpr ⟨(hF v hm).1,G.2.1.mp H⟩)).elim
      | some x => simp [par,bflOldPred,H]
    exact ⟨hp,(G.2.2 _ hp).1,G.1 _ |>.mpr (Or.inr hp)⟩
  have H := bfl_defect_set_gap_incoming_gain t.edges C F R par V hD
    (by intro v hv; have HH := (P v hv).2.1; omega)
    (by intro v hv
        have G := bfl_marked_incoming M hM w t ht hB v (hF v hv).1 (hF v hv).2.le
        exact ⟨G.1 _ |>.mpr (Or.inl rfl),hprior v hv _ (by have := hF v hv; omega)⟩)
    (by intro v hv
        have H := P v hv
        exact ⟨H.2.2,hprior v (Finset.mem_sdiff.mp hv).1 _ (by omega)⟩) hV
  have HC := Finset.card_sdiff_add_card_inter F R
  change (selectedInside C t.edges).card+2*F.card+V.card ≤
    (selectedInside (C∪F) t.edges).card+(F∩R).card
  omega

theorem bflTwoEscape_batch_arithmetic (M r loss : ℕ) (hr : r≤M-1)
    (hl : 2*r+1≤loss) : (2*(M-1)+1)*r≤(M-1)*loss := by
  calc
    (2*(M-1)+1)*r = 2*(M-1)*r+r := by ring
    _ ≤ 2*(M-1)*r+(M-1) := by omega
    _ = (M-1)*(2*r+1) := by ring
    _ ≤ (M-1)*loss := Nat.mul_le_mul_left _ hl

theorem bflTwoEscape_defects_of_selected (w : List LadderLetter) (hc : escapeCount w=2)
    (C F : Finset ℕ) (hd : Disjoint C F) (e : ℕ)
    (heC : e∈C) (heD : e∈bflDefectRows w) :
    (F∩bflDefectRows w).card≤1 := by
  have hs : F∩bflDefectRows w⊆(bflDefectRows w).erase e := by
    intro v hv
    obtain ⟨hvF,hvD⟩ := Finset.mem_inter.mp hv
    exact Finset.mem_erase.mpr ⟨fun h => Finset.disjoint_left.mp hd (h.symm ▸ heC) hvF,hvD⟩
  have h := Finset.card_le_card hs
  rw [Finset.card_erase_of_mem heD,bflDefectRows_card,hc] at h
  exact h

theorem bflTwoEscape_defects_all (w : List LadderLetter) (hc : escapeCount w=2)
    (F : Finset ℕ) : (F∩bflDefectRows w).card≤2 := by
  have h : (F∩bflDefectRows w).card≤(bflDefectRows w).card :=
    Finset.card_le_card Finset.inter_subset_right
  rwa [bflDefectRows_card,hc] at h

end JSP960.RemovalTerminalLaw
