module

public import TrueFourCycleNonincidentRecoveredRoster
@[expose] public section

namespace JSP960.TrueFourCycle
noncomputable section

def finiteDigitAt {ℓ : ℕ} (digits : List NonincidentStepDigit) (h : digits.length=ℓ)
    (i : Fin ℓ) : NonincidentStepDigit :=
  digits.get ⟨i.val,by simp [h]⟩

def nonincidentOldPositions {ℓ : ℕ} (digits : List NonincidentStepDigit) (h : digits.length=ℓ) :
    Finset (Fin ℓ) :=
  Finset.univ.filter fun i=>isOldDigit (finiteDigitAt digits h i).2=true

/-- Actual old/fresh digits with bounded rails admit the exact finite code
used by the moment sum. No choice of an accepting clock world is packed. -/
theorem nonincident_pack_exists {n ℓ b : ℕ} (digits : List NonincidentStepDigit)
    (hℓ : digits.length=ℓ) (hPos : (nonincidentOldPositions digits hℓ).card=b)
    (hOld : ((digits.map Prod.snd).filterMap asOldDigit).length=b)
    (hOldB : ∀ x∈(digits.map Prod.snd).filterMap asOldDigit,x<ℓ+4)
    (hNewB : ∀ x∈(digits.map Prod.snd).filterMap asFreshDigit,x<n) :
    ∃ c : NonincidentWordCode n ℓ b,unpackNonincidentDigits c=digits := by
  classical
  let S := nonincidentOldPositions digits hℓ
  let pos := S.orderIsoOfFin hPos
  let old := (digits.map Prod.snd).filterMap asOldDigit
  let fresh := (digits.map Prod.snd).filterMap asFreshDigit
  have hfresh : fresh.length=ℓ-b := by
    dsimp [fresh]
    rw [old_and_fresh_sizes,List.length_map,hℓ,hOld]
  let eo (i : Fin b) : Fin old.length := ⟨i.val,by simpa only [old,hOld] using i.isLt⟩
  let ef (i : Fin (ℓ-b)) : Fin fresh.length := ⟨i.val,by simp [hfresh]⟩
  let c : NonincidentWordCode n ℓ b :=
    (fun i=>(finiteDigitAt digits hℓ i).1, fun j=>(pos j).val,
     fun j=>⟨old.get (eo j),hOldB _ (List.get_mem _ _)⟩,
     fun j=>⟨fresh.get (ef j),hNewB _ (List.get_mem _ _)⟩)
  have hImg (i : Fin ℓ) : (∃ j : Fin b,(pos j).val=i) ↔ i∈S := by
    constructor
    · rintro ⟨j,rfl⟩
      exact (pos j).property
    · intro hi
      exact ⟨pos.symm ⟨i,hi⟩,congrArg Subtype.val (pos.apply_symm_apply ⟨i,hi⟩)⟩
  have hSel : List.ofFn c.1=digits.map Prod.fst := by
    apply List.ext_getElem (by simp [hℓ])
    intro i hi hj
    simp [c,finiteDigitAt]
  have hMask : (List.ofFn fun i : Fin ℓ => decide (∃ j : Fin b,c.2.1 j=i)) =
      (digits.map Prod.snd).map isOldDigit := by
    apply List.ext_getElem (by simp [hℓ])
    intro i hi hj
    simp only [List.getElem_ofFn,List.getElem_map]
    change decide (∃ j : Fin b,(pos j).val=⟨i,_⟩)=_
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,hImg]
    simp only [S,nonincidentOldPositions,Finset.mem_filter,Finset.mem_univ,true_and]
    rfl
  have hO : (List.ofFn fun i : Fin b=>(c.2.2.1 i).val)=old := by
    apply List.ext_getElem (by simp only [List.length_ofFn,old,hOld])
    intro i hi hj
    simp [c,eo]
  have hN : (List.ofFn fun i : Fin (ℓ-b)=>(c.2.2.2 i).val)=fresh := by
    apply List.ext_getElem (by simp [hfresh])
    intro i hi hj
    simp [c,ef]
  refine ⟨c,?_⟩
  unfold unpackNonincidentDigits
  rw [hSel,hMask,hO,hN]
  dsimp [old,fresh]
  rw [expand_old_fresh_labels_roundtrip]
  exact (List.zip_of_prod (xs:=digits) rfl rfl).symm

end
end JSP960.TrueFourCycle
