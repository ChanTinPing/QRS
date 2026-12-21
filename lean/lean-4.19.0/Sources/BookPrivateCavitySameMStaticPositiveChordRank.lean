module


public import BookPrivateCavitySameMStaticPositivePathRank
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators

abbrev PositivePathVertex (L : ℕ) := Bool⊕Fin (L+1)
abbrev PositiveChordVertex (L : ℕ) := PositivePathVertex L ⊕ Unit

def positiveChordEndpoint {L : ℕ} (both : Bool) (x : PositivePathVertex L) : Prop :=
  x=.inr 0 ∨ both=true ∧ x=.inr (Fin.last L)

def positiveChordTemplateAdj {L : ℕ} (both : Bool) : PositiveChordVertex L→PositiveChordVertex L→Prop
  | .inl x,.inl y => positivePathTemplateAdj x y
  | .inl x,.inr _ => positiveChordEndpoint both x
  | .inr _,.inl x => positiveChordEndpoint both x
  | .inr _,.inr _ => False

def positiveChordRank {L : ℕ} (a : PositiveChordVertex L) : PositiveChordVertex L→ℕ :=
  match a with
  | .inl a => fun z => match z with
    | .inl x => positivePathRank a x
    | .inr _ => L+4
  | .inr _ => fun z => match z with
    | .inl x => 1+positivePathRank (.inl false) x
    | .inr _ => 0

theorem positivePathRank_bound {L : ℕ} (a v : PositivePathVertex L) : positivePathRank a v≤L+3 := by
  cases a <;> cases v <;> simp only [positivePathRank]
  · split <;> omega
  · rename_i c i
    have h := i.isLt
    omega
  · split <;> omega
  · rename_i s i
    have hi := i.isLt
    have hs := s.isLt
    unfold radialPathRank
    split <;> (try split) <;> omega

theorem positiveChordRank_start {L : ℕ} (a : PositiveChordVertex L) : positiveChordRank a a=0 := by
  cases a
  · exact positivePathRank_at_start _
  · rfl

theorem positiveChordRank_injective {L : ℕ} (a : PositiveChordVertex L) :
    Function.Injective (positiveChordRank a) := by
  intro x y h
  cases a with
  | inl a =>
    cases x <;> cases y
    · exact congrArg Sum.inl (positivePathRank_injective a h)
    · rename_i x y
      have hh := positivePathRank_bound a x
      change positivePathRank a x=L+4 at h
      omega
    · rename_i x y
      have hh := positivePathRank_bound a y
      change L+4=positivePathRank a y at h
      omega
    · congr
  | inr a =>
    cases x <;> cases y
    · simp only [positiveChordRank,Nat.add_left_cancel_iff] at h
      exact congrArg Sum.inl (positivePathRank_injective (.inl false) h)
    · simp [positiveChordRank] at h
    · simp [positiveChordRank] at h; omega
    · congr

def chordRankKeepLast {L : ℕ} : PositiveChordVertex L→Bool
  | .inl _ => true
  | .inr _ => false

noncomputable def chordEarlierRoster {L : ℕ} (a v : PositiveChordVertex L) :
    Finset (PositiveChordVertex L) := by
  classical
  exact Finset.univ.filter (fun x=>positiveChordTemplateAdj (chordRankKeepLast a) x v ∧
    positiveChordRank a x<positiveChordRank a v)

theorem chordEarlierRoster_mem {L : ℕ} (a v x : PositiveChordVertex L) :
    x∈chordEarlierRoster a v ↔ positiveChordTemplateAdj (chordRankKeepLast a) x v ∧
      positiveChordRank a x<positiveChordRank a v := by
  classical
  simp [chordEarlierRoster]

theorem positiveChordRank_earlier_card {L : ℕ} (a v : PositiveChordVertex L) :
    (chordEarlierRoster a v).card≤2 := by
  classical
  cases a with
  | inl a =>
    cases v with
    | inl v =>
      let E : Finset (PositivePathVertex L) := Finset.univ.filter
        (fun x=>positivePathTemplateAdj x v ∧ positivePathRank a x<positivePathRank a v)
      let j : PositivePathVertex L↪PositiveChordVertex L := ⟨Sum.inl,Sum.inl_injective⟩
      refine (Finset.card_le_card (t:=E.map j) ?_).trans ?_
      · intro x hx
        obtain ⟨hxA,hxR⟩ := (chordEarlierRoster_mem _ _ _).mp hx
        cases x with
        | inl x => exact Finset.mem_map.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hxA,hxR⟩,rfl⟩
        | inr x => change L+4<positivePathRank a v at hxR; have h := positivePathRank_bound a v; omega
      · rw [Finset.card_map]
        exact positivePathRank_earlier_card a v
    | inr v =>
      let x : PositiveChordVertex L := .inl (.inr 0)
      let y : PositiveChordVertex L := .inl (.inr (Fin.last L))
      refine (Finset.card_le_card (t:={x,y}) ?_).trans ?_
      · intro z hz
        have hz := ((chordEarlierRoster_mem _ _ _).mp hz).1
        cases z with
        | inl z =>
          change _ ∨ true=true ∧ _ at hz
          rcases hz with hz|⟨_,hz⟩ <;> simp [x,y,hz]
        | inr z => exact False.elim hz
      · by_cases he : x=y <;> simp [he]
  | inr a =>
    cases v with
    | inr v =>
      have he : chordEarlierRoster (.inr a : PositiveChordVertex L) (.inr v)=∅ := by
        apply Finset.eq_empty_iff_forall_not_mem.mpr
        intro z hz
        have hR := ((chordEarlierRoster_mem _ _ _).mp hz).2
        change positiveChordRank (.inr a) z<0 at hR
        omega
      rw [he,Finset.card_empty]
      decide
    | inl v =>
      by_cases hv : v=Sum.inr (0 : Fin (L+1))
      · subst v
        let z₀ : PositiveChordVertex L := .inl (.inl (alternatingPathSide (0 : Fin (L+1))))
        let z₁ : PositiveChordVertex L := .inr ()
        refine (Finset.card_le_card (t:={z₀,z₁}) ?_).trans ?_
        · intro t ht
          obtain ⟨hA,hR⟩ := (chordEarlierRoster_mem _ _ _).mp ht
          cases t with
          | inr t => cases t; simp [z₁]
          | inl t =>
            cases t with
            | inl b =>
              change alternatingPathSide (0 : Fin (L+1))=b at hA
              simp [z₀,hA]
            | inr i =>
              change 1+(i.val+2)<1+(0+2) at hR
              omega
        · simp [z₀,z₁]
      · let E : Finset (PositivePathVertex L) := Finset.univ.filter
          (fun x=>positivePathTemplateAdj x v ∧ positivePathRank (.inl false) x<positivePathRank (.inl false) v)
        let j : PositivePathVertex L↪PositiveChordVertex L := ⟨Sum.inl,Sum.inl_injective⟩
        refine (Finset.card_le_card (t:=E.map j) ?_).trans ?_
        · intro x hx
          obtain ⟨hxA,hxR⟩ := (chordEarlierRoster_mem _ _ _).mp hx
          cases x with
          | inl x =>
            apply Finset.mem_map.mpr
            exact ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hxA,Nat.lt_of_add_lt_add_left hxR⟩,rfl⟩
          | inr x =>
            change v=.inr 0 ∨ false=true ∧ _ at hxA
            exact False.elim (hv (hxA.resolve_right (fun h=>Bool.noConfusion h.1)))
        · rw [Finset.card_map]
          exact positivePathRank_earlier_card (.inl false) v

end JSP960.BookPrivateCavity.SameM

