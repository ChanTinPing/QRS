module

public import BookPrivateCavitySameMStaticBallFinite
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open Classical
open scoped BigOperators
variable {V : Type*} [DecidableEq V]

structure NumberedTipPath (V : Type*) (k : ℕ) where
  tip : Fin (k+1) ↪ V

def numberedTipSet {k : ℕ} (P : NumberedTipPath V k) : Finset V :=
  Finset.univ.image P.tip

def numberedStep {k : ℕ} (P : NumberedTipPath V k) (i : Fin k) : Sym2 V :=
  Sym2.mk (P.tip i.castSucc,P.tip i.succ)

def numberedSteps {k : ℕ} (P : NumberedTipPath V k) : Finset (Sym2 V) :=
  Finset.univ.image (numberedStep P)

omit [DecidableEq V] in
theorem numberedStep_inj {k : ℕ} (P : NumberedTipPath V k) :
    Function.Injective (numberedStep P) := by
  intro i j he
  unfold numberedStep at he
  rcases Sym2.mk_eq_mk_iff.mp he with h|h
  · exact Fin.castSucc_injective _ (P.tip.injective (congrArg Prod.fst h))
  · have h1 := congrArg Fin.val (P.tip.injective (congrArg Prod.fst h))
    have h2 := congrArg Fin.val (P.tip.injective (congrArg Prod.snd h))
    change i.val=j.val+1 at h1
    change i.val+1=j.val at h2
    omega

theorem numberedSteps_card {k : ℕ} (P : NumberedTipPath V k) :
    (numberedSteps P).card=k := by
  unfold numberedSteps
  rw [Finset.card_image_of_injective _ (numberedStep_inj P),Finset.card_univ,Fintype.card_fin]

theorem numbered_step_endpoints_of_mem {k : ℕ} (P : NumberedTipPath V k) (x y : V)
    (h : Sym2.mk (x,y)∈numberedSteps P) : x∈numberedTipSet P ∧ y∈numberedTipSet P := by
  obtain ⟨i,_,he⟩ := Finset.mem_image.mp h
  unfold numberedStep at he
  have ha : P.tip i.castSucc∈numberedTipSet P := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hb : P.tip i.succ∈numberedTipSet P := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  rcases Sym2.mk_eq_mk_iff.mp he with h|h
  · have h1 : P.tip i.castSucc=x := congrArg Prod.fst h
    have h2 : P.tip i.succ=y := congrArg Prod.snd h
    exact ⟨h1 ▸ ha,h2 ▸ hb⟩
  · have h1 : P.tip i.castSucc=y := congrArg Prod.fst h
    have h2 : P.tip i.succ=x := congrArg Prod.snd h
    exact ⟨h2 ▸ hb,h1 ▸ ha⟩

def commonTipSlots {k l : ℕ} (P : NumberedTipPath V k) (Q : NumberedTipPath V l) : Finset (Fin (k+1)) :=
  Finset.univ.filter (fun i=>P.tip i∈numberedTipSet Q)

theorem commonTipSlots_card {k l : ℕ} (P : NumberedTipPath V k) (Q : NumberedTipPath V l) :
    (commonTipSlots P Q).card=(numberedTipSet P∩numberedTipSet Q).card := by
  rw [←Finset.card_image_of_injective (commonTipSlots P Q) P.tip.injective]
  congr 1
  ext x
  simp only [Finset.mem_image,commonTipSlots,Finset.mem_filter,Finset.mem_univ,true_and,
    Finset.mem_inter,numberedTipSet]
  constructor
  · rintro ⟨i,h,rfl⟩
    exact ⟨⟨i,rfl⟩,h⟩
  · rintro ⟨⟨i,hi⟩,h⟩
    exact ⟨i,hi.symm ▸ h,hi⟩

def commonStepSlots {k l : ℕ} (P : NumberedTipPath V k) (Q : NumberedTipPath V l) : Finset (Fin k) :=
  Finset.univ.filter (fun i=>numberedStep P i∈numberedSteps Q)

theorem commonStepSlots_card {k l : ℕ} (P : NumberedTipPath V k) (Q : NumberedTipPath V l) :
    (commonStepSlots P Q).card=(numberedSteps P∩numberedSteps Q).card := by
  rw [←Finset.card_image_of_injective (commonStepSlots P Q) (numberedStep_inj P)]
  congr 1
  ext x
  simp only [Finset.mem_image,commonStepSlots,Finset.mem_filter,Finset.mem_univ,true_and,
    Finset.mem_inter,numberedSteps]
  constructor
  · rintro ⟨i,h,rfl⟩
    exact ⟨⟨i,rfl⟩,h⟩
  · rintro ⟨⟨i,hi⟩,h⟩
    exact ⟨i,hi.symm ▸ h,hi⟩

theorem commonStep_in_commonTip {k l : ℕ} (P : NumberedTipPath V k) (Q : NumberedTipPath V l) (i : Fin k)
    (h : i∈commonStepSlots P Q) : i.castSucc∈commonTipSlots P Q ∧ i.succ∈commonTipSlots P Q := by
  have hE := numbered_step_endpoints_of_mem Q (P.tip i.castSucc) (P.tip i.succ) (Finset.mem_filter.mp h).2
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hE.1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hE.2⟩⟩

theorem commonStep_forest_bound {k l : ℕ} (P : NumberedTipPath V k) (Q : NumberedTipPath V l) :
    (numberedSteps P∩numberedSteps Q).card≤(numberedTipSet P∩numberedTipSet Q).card-1 := by
  rw [←commonTipSlots_card,←commonStepSlots_card]
  by_cases h : (commonTipSlots P Q).Nonempty
  · let a := (commonTipSlots P Q).min' h
    have hs : (commonStepSlots P Q).image Fin.succ ⊆ (commonTipSlots P Q).erase a := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨hL,hR⟩ := commonStep_in_commonTip P Q j hj
      have hMin : a≤j.castSucc := Finset.min'_le _ _ hL
      refine Finset.mem_erase.mpr ⟨?_,hR⟩
      intro he
      rw [←he] at hMin
      exact (not_le_of_gt (show j.castSucc<j.succ from Nat.lt_succ_self j.val)) hMin
    have hCard := Finset.card_le_card hs
    rw [Finset.card_image_of_injective _ (Fin.succ_injective k),Finset.card_erase_of_mem (Finset.min'_mem _ _)] at hCard
    exact hCard
  · have he := Finset.not_nonempty_iff_eq_empty.mp h
    have hN : ¬(commonStepSlots P Q).Nonempty := by
      rintro ⟨i,hi⟩
      exact h ⟨i.succ,(commonStep_in_commonTip P Q i hi).2⟩
    rw [he,Finset.not_nonempty_iff_eq_empty.mp hN]
    simp

def numberedSpoke {k : ℕ} (P : NumberedTipPath V k) (u v : V) (color : Fin (k+1)→Bool) (i : Fin (k+1)) : Sym2 V :=
  Sym2.mk ((if color i then u else v),P.tip i)

def numberedSpokes {k : ℕ} (P : NumberedTipPath V k) (u v : V) (color : Fin (k+1)→Bool) : Finset (Sym2 V) :=
  Finset.univ.image (numberedSpoke P u v color)

omit [DecidableEq V] in
theorem oneSpoke_root_tip {k : ℕ} (_P : NumberedTipPath V k) (u v : V) (col : Fin (k+1)→Bool) (i : Fin (k+1)) :
    (if col i then u else v)=u ∨ (if col i then u else v)=v := by cases col i <;> simp

theorem numberedSpoke_inj {k : ℕ} (P : NumberedTipPath V k) (u v : V) (col : Fin (k+1)→Bool)
    (hu : u∉numberedTipSet P) (hv : v∉numberedTipSet P) : Function.Injective (numberedSpoke P u v col) := by
  intro i j he
  unfold numberedSpoke at he
  rcases Sym2.mk_eq_mk_iff.mp he with h|h
  · exact P.tip.injective (congrArg Prod.snd h)
  · have he : (if col i then u else v)=P.tip j := congrArg Prod.fst h
    have hT : P.tip j∈numberedTipSet P := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hR := (oneSpoke_root_tip P u v col i).resolve_left (fun h => hu (h ▸ (he.symm ▸ hT)))
    exact (hv (hR ▸ (he.symm ▸ hT))).elim

theorem numberedSpokes_shared_bound {k l : ℕ} (P : NumberedTipPath V k) (Q : NumberedTipPath V l)
    (u v : V) (col : Fin (k+1)→Bool) (col' : Fin (l+1)→Bool)
    (hu : u∉numberedTipSet P) (hv : v∉numberedTipSet P) :
    (numberedSpokes P u v col∩numberedSpokes Q u v col').card≤(numberedTipSet P∩numberedTipSet Q).card := by
  have hs : numberedSpokes P u v col∩numberedSpokes Q u v col' ⊆
      (commonTipSlots P Q).image (numberedSpoke P u v col) := by
    intro e he
    obtain ⟨hP,hQ⟩ := Finset.mem_inter.mp he
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hP
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hQ
    have hE := hi.trans hj.symm
    unfold numberedSpoke at hE
    have hf : P.tip i=Q.tip j := by
      rcases Sym2.mk_eq_mk_iff.mp hE with hh|hh
      · exact congrArg Prod.snd hh
      · have he : P.tip i=(if col' j then u else v) := congrArg Prod.snd hh
        have hT : P.tip i∈numberedTipSet P := Finset.mem_image_of_mem _ (Finset.mem_univ _)
        rcases oneSpoke_root_tip Q u v col' j with h|h
        · exact (hu (h ▸ (he ▸ hT))).elim
        · exact (hv (h ▸ (he ▸ hT))).elim
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf.symm ▸
      Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩,hi⟩
  exact ((Finset.card_le_card hs).trans Finset.card_image_le).trans_eq (commonTipSlots_card P Q)

theorem commonStep_two_gap_bound {k l : ℕ} (P : NumberedTipPath V k) (Q : NumberedTipPath V l)
    (a b : Fin (k+1)) (ha : a∈commonTipSlots P Q) (hb : b∈commonTipSlots P Q) (hab : a≠b)
    (hA : ∀ i∈commonStepSlots P Q,i.succ≠a)
    (hB : ∀ i∈commonStepSlots P Q,i.succ≠b) :
    (numberedSteps P∩numberedSteps Q).card≤(numberedTipSet P∩numberedTipSet Q).card-2 := by
  let S := commonTipSlots P Q
  let T := commonStepSlots P Q
  have hSub : T.image Fin.succ⊆(S.erase a).erase b := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_erase.mpr ⟨hB i hi,Finset.mem_erase.mpr ⟨hA i hi,(commonStep_in_commonTip P Q i hi).2⟩⟩
  have hb' : b∈S.erase a := Finset.mem_erase.mpr ⟨Ne.symm hab,hb⟩
  have hc := Finset.card_le_card hSub
  rw [Finset.card_image_of_injective _ (Fin.succ_injective k),
    Finset.card_erase_of_mem hb',Finset.card_erase_of_mem ha] at hc
  rw [←commonTipSlots_card P Q,←commonStepSlots_card P Q]
  change T.card≤S.card-2
  change T.card≤S.card-1-1 at hc
  omega

theorem numberedSteps_disjoint_spokes {k l : ℕ} (P : NumberedTipPath V k) (Q : NumberedTipPath V l)
    (u v : V) (col : Fin (l+1)→Bool) (hu : u∉numberedTipSet P) (hv : v∉numberedTipSet P) :
    Disjoint (numberedSteps P) (numberedSpokes Q u v col) := by
  apply Finset.disjoint_left.mpr
  intro e he he'
  obtain ⟨i,_,h⟩ := Finset.mem_image.mp he'
  rw [←h] at he
  have hr := (numbered_step_endpoints_of_mem P (if col i then u else v) (Q.tip i) he).1
  rcases oneSpoke_root_tip Q u v col i with hh|hh
  · exact hu (hh ▸ hr)
  · exact hv (hh ▸ hr)

def numberedFullPath {k : ℕ} (P : NumberedTipPath V k) (u v : V) (col : Fin (k+1)→Bool) : Finset (Sym2 V) :=
  numberedSteps P∪numberedSpokes P u v col

theorem numberedFullPath_card {k : ℕ} (P : NumberedTipPath V k) (u v : V) (col : Fin (k+1)→Bool)
    (hu : u∉numberedTipSet P) (hv : v∉numberedTipSet P) :
    (numberedFullPath P u v col).card=2*k+1 := by
  rw [numberedFullPath,Finset.card_union_of_disjoint (numberedSteps_disjoint_spokes P P u v col hu hv),
    numberedSteps_card,numberedSpokes,Finset.card_image_of_injective _ (numberedSpoke_inj P u v col hu hv),
    Finset.card_univ,Fintype.card_fin]
  omega

theorem numberedFullPath_shared_bound {k l : ℕ} (P : NumberedTipPath V k) (Q : NumberedTipPath V l)
    (u v : V) (col : Fin (k+1)→Bool) (col' : Fin (l+1)→Bool)
    (hu : u∉numberedTipSet P) (hv : v∉numberedTipSet P)
    (hu' : u∉numberedTipSet Q) (hv' : v∉numberedTipSet Q) :
    (numberedFullPath P u v col∩numberedFullPath Q u v col').card ≤
      (numberedTipSet P∩numberedTipSet Q).card+((numberedTipSet P∩numberedTipSet Q).card-1) := by
  have hd₁ := numberedSteps_disjoint_spokes P Q u v col' hu hv
  have hd₂ := numberedSteps_disjoint_spokes Q P u v col hu' hv'
  have ht : numberedFullPath P u v col∩numberedFullPath Q u v col' ⊆
      (numberedSteps P∩numberedSteps Q)∪(numberedSpokes P u v col∩numberedSpokes Q u v col') := by
    intro e he
    obtain ⟨hp,hq⟩ := Finset.mem_inter.mp he
    rcases Finset.mem_union.mp hp with hp|hp <;> rcases Finset.mem_union.mp hq with hq|hq
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hp,hq⟩)
    · exact (Finset.disjoint_left.mp hd₁ hp hq).elim
    · exact (Finset.disjoint_left.mp hd₂ hq hp).elim
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hp,hq⟩)
  have hh := (Finset.card_le_card ht).trans (Finset.card_union_le _ _)
  have h1 := commonStep_forest_bound P Q
  have h2 := numberedSpokes_shared_bound P Q u v col col' hu hv
  omega

end JSP960.BookPrivateCavity.SameM

