module

public import RemovalTerminalLawEarlyTrackingBFLMarkedParents
public import RemovalTerminalLawEarlyTrackingBFLOuterGap
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants

theorem bfl_marked_gap_incoming_gain (E : Finset Edge) (C F : Finset ℕ)
    (defect : ℕ) (par : ℕ→ℕ) (bonus : Finset Edge) (hdis : Disjoint C F)
    (hpar : ∀ v∈F.erase defect, par v≠v-1)
    (hChain : ∀ v∈F, (v-1,v)∈E ∧ v-1∈C∪F)
    (hOld : ∀ v∈F.erase defect, (par v,v)∈E ∧ par v∈C∪F)
    (hBonus : ∀ e∈bonus, e∈E ∧ e.1∈F ∧ e.2∈C) :
    (selectedInside C E).card+F.card+(F.erase defect).card+bonus.card ≤ (selectedInside (C∪F) E).card := by
  classical
  let A := F.image (fun v => (v-1,v))
  let B := (F.erase defect).image (fun v => (par v,v))
  let Old := selectedInside C E
  let New := selectedInside (C∪F) E
  have hA : A.card=F.card :=
    Finset.card_image_of_injective _ fun _ _ he => congrArg Prod.snd he
  have hB : B.card=(F.erase defect).card :=
    Finset.card_image_of_injective _ fun _ _ he => congrArg Prod.snd he
  have htA (e : Edge) (he : e∈A) : e.2∈F := by
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp he
    exact hv
  have htB (e : Edge) (he : e∈B) : e.2∈F := by
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_of_mem_erase hv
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
    exact Finset.mem_filter.mpr ⟨(hOld v hv).1,(hOld v hv).2,Finset.mem_union_right _ (Finset.mem_of_mem_erase hv)⟩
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
  change Old.card+F.card+(F.erase defect).card+bonus.card≤New.card
  omega

theorem bfl_oneescape_batch_arithmetic (M r loss : ℕ) (hM : 3≤M)
    (hr : r≤2*M-2)
    (hl : (r≤M-1 ∧ 2*r+1≤loss) ∨ 2*r+2≤loss) :
    (2*(2*M-2)+2)*r ≤ (2*M-2)*loss := by
  let m := 2*M-2
  change (2*m+2)*r≤m*loss
  have hm : m=2*(M-1) := by dsimp [m]; omega
  have he : (2*m+2)*r=2*m*r+2*r := by ring
  rw [he]
  rcases hl with ⟨hshort,h⟩|h
  · calc
      2*m*r+2*r ≤ 2*m*r+m := by omega
      _ = m*(2*r+1) := by ring
      _ ≤ m*loss := Nat.mul_le_mul_left _ h
  · calc
      2*m*r+2*r ≤ 2*m*r+2*m := by omega
      _ = m*(2*r+2) := by ring
      _ ≤ m*loss := Nat.mul_le_mul_left _ h

/-- In the singleton escape gap, a missing next vertex cannot be counted
as already selected. Join through the next selected vertex instead. If its
older parent is the hinge b, its marked fan shortens the joined batch. -/
theorem bfl_escape_hinge_repair (M a b d : ℕ) (E : Finset Edge) (C : Finset ℕ)
    (par : ℕ→ℕ) (ha : 2≤a) (hb : b=a+1) (hd : b+1<d) (haC : a∉C)
    (hbC : b∈C) (hdC : d∈C) (hpre : ∀ j<a,j∈C)
    (hgap : ∀ j,b<j → j<d → j∉C)
    (hp : a≤par d ∧ par d+2≤d)
    (hmarked : par d=b → d≤b+(M-1))
    (hchain : ∀ v, a≤v → v≤d → (v-1,v)∈E)
    (hold : ∀ v,a<v → v≤d → (par v,v)∈E)
    (hpar : ∀ v,a<v → v≤d → par v+2≤v) :
    let F := (Finset.Ico a b)∪(Finset.Ico (b+1) d)
    F.Nonempty ∧ Disjoint C F ∧
      ((F.card≤M-1 ∧ (selectedInside C E).card+2*F.card+1≤
        (selectedInside (C∪F) E).card) ∨
       (selectedInside C E).card+2*F.card+2≤
        (selectedInside (C∪F) E).card) := by
  classical
  dsimp
  let F := (Finset.Ico a b)∪(Finset.Ico (b+1) d)
  change F.Nonempty ∧ Disjoint C F ∧ _
  have haF : a∈F := Finset.mem_union_left _ (Finset.mem_Ico.mpr ⟨le_rfl,by omega⟩)
  have hdF : d-1∈F := Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega,by omega⟩)
  have hrng : ∀ v∈F,a≤v ∧ v<d := by
    intro v hv
    rcases Finset.mem_union.mp hv with h|h
    all_goals have H := Finset.mem_Ico.mp h; omega
  have hdis : Disjoint C F := by
    rw [Finset.disjoint_left]
    intro v hv hF
    rcases Finset.mem_union.mp hF with h|h
    · have H := Finset.mem_Ico.mp h
      have he : v=a := by omega
      exact haC (he ▸ hv)
    · have H := Finset.mem_Ico.mp h
      exact hgap v (by omega) H.2 hv
  have hprior : ∀ v∈F,∀ x<v,x∈C∪F := by
    apply bfl_double_gap_lower_labels C a b d hbC hpre
  have finish (V : Finset Edge) (hV : ∀ e∈V,e∈E ∧ e.1∈F ∧ e.2∈C) :
      (selectedInside C E).card+2*F.card+V.card ≤
        (selectedInside (C∪F) E).card+1 := by
    have Hp := bfl_marked_gap_incoming_gain E C F a par V hdis
    have H := Hp
      (by intro v hv
          have h := Finset.mem_erase.mp hv
          have hr := hrng v h.2
          have hh := hpar v (by omega) hr.2.le
          omega)
      (by intro v hv; exact ⟨hchain v (hrng v hv).1 (hrng v hv).2.le,hprior v hv _ (by have := hrng v hv; omega)⟩)
      (by intro v hv
          have h := Finset.mem_erase.mp hv
          have hr := hrng v h.2
          have hh := hpar v (by omega) hr.2.le
          exact ⟨hold v (by omega) hr.2.le,hprior v h.2 _ (by omega)⟩) hV
    have hcard := Finset.card_erase_add_one haF
    omega
  have hbase (ed : Edge) (he : ed∈({(a,b),(d-1,d)} : Finset Edge)) :
      ed∈E ∧ ed.1∈F ∧ ed.2∈C := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl|rfl
    · exact ⟨by simpa only [show b-1=a by omega] using hchain b (by omega) (by omega),haF,hbC⟩
    · exact ⟨hchain d (by omega) le_rfl,hdF,hdC⟩
  have htwo : ({(a,b),(d-1,d)} : Finset Edge).card=2 := by
    rw [Finset.card_insert_of_notMem,Finset.card_singleton]
    simp only [Finset.mem_singleton,Prod.mk.injEq,not_and]
    omega
  refine ⟨⟨a,haF⟩,hdis,?_⟩
  change (F.card≤M-1 ∧ (selectedInside C E).card+2*F.card+1≤
    (selectedInside (C∪F) E).card) ∨
    (selectedInside C E).card+2*F.card+2≤(selectedInside (C∪F) E).card
  by_cases h : par d=b
  · left
    have hcard : F.card=d-b := by
      dsimp [F]
      rw [Finset.card_union_of_disjoint]
      · simp only [Nat.card_Ico]; omega
      · rw [Finset.disjoint_left]
        intro x hx hy
        have H := Finset.mem_Ico.mp hx
        have H' := Finset.mem_Ico.mp hy
        omega
    have H := finish _ hbase
    rw [htwo] at H
    have hshort := hmarked h
    omega
  · right
    have hpd : par d∈F := by
      by_cases H : par d=a
      · simpa only [H] using haF
      · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega,by omega⟩)
    let V : Finset Edge := insert (par d,d) {(a,b),(d-1,d)}
    have hthree : V.card=3 := by
      dsimp [V]
      rw [Finset.card_insert_of_notMem,htwo]
      simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,not_or]
      omega
    have H := finish V (by
      intro ed he
      rcases Finset.mem_insert.mp he with rfl|he
      · exact ⟨hold d (by omega) le_rfl,hpd,hdC⟩
      · exact hbase ed he)
    rw [hthree] at H
    omega

end JSP960.RemovalTerminalLaw
