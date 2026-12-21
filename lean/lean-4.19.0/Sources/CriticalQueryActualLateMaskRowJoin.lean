module

public import CriticalQueryActualLateMaskPhysicalLaw
public import CriticalQueryActualLateMaskedReferenceTV
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section
variable {V E A : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype A] [DecidableEq A]

omit [Fintype V] [DecidableEq V] [DecidableEq A] in
theorem finite_option_law_eq_of_some (P Q : FiniteLaw (Option A))
    (h : ∀ a,P.mass (some a)=Q.mass (some a)) : P=Q := by
  have hP := P.total
  have hQ := Q.total
  rw [Fintype.sum_option] at hP hQ
  simp_rw [h] at hP
  have h0 : P.mass none=Q.mass none := by linarith
  apply eqLaw_of_mass
  funext a
  cases a with
  | none => exact h0
  | some a => exact h a

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem finite_option_embedding_mass_outside (P : FiniteLaw (Option E)) (e : E↪A) (a : A)
    (h : ∀ i,e i≠a) : (mapLaw P (Option.map e)).mass (some a)=0 := by
  classical
  change (∑ i : Option E,if Option.map e i=some a then P.mass i else 0)=0
  simp [Fintype.sum_option,h]

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem finite_option_embedding_mass_inside (P : FiniteLaw (Option E)) (e : E↪A) (i : E) :
    (mapLaw P (Option.map e)).mass (some (e i))=P.mass (some i) := by
  classical
  change (∑ j : Option E,if Option.map e j=some (e i) then P.mass j else 0)=_
  simp only [Fintype.sum_option,Option.map_none,reduceCtorEq,if_false,zero_add,Option.map_some,
    Option.some.injEq,e.injective.eq_iff]
  simp

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem finite_option_embedding_singleton_mark_push (P : FiniteLaw (Option E)) (e : E↪A) :
    mapLaw (mapLaw P (Option.map e)) singletonMark=
      mapLaw P (fun a=>(singletonMark a).map e) := by
  rw [map_comp_law]
  congr 1
  funext a
  cases a <;> simp [Function.comp_apply,singletonMark]

theorem literal_actual_mask_one_row_full_bill
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G)
    (T : CanonicalCursor V) (W depth radius : ℕ) (d : V) (D β : ℝ) (hD : 8≤D) (hβ : β≤1)
    (h : List (IntegerAction W×OrderedArrival W V)) (x : V) (xs : List V)
    (hNow : (orderedFineCursor G T W h).state.queue.current=x::xs)
    (hGen : 2≤(orderedFineCursor G T W h).state.queue.generation)
    (hInv : literalLatePhysicalInvariant G Wh T W d h)
    (hRoot : literalRootSafety G (orderedFineCursor G T W h).state)
    (hK : h.length≤Wh.K)
    (hRoom : D/4≤((hostHits G x (orderedFineCursor G T W h).state.unseen).card:ℝ))
    (m : Fin (W+3)) (hm : m.val≤(hostHits G x (orderedFineCursor G T W h).state.unseen).card)
    (hx : x=(chronologicalOrderedBirths h).getD (ordinalPopCount (h.map Prod.fst)) d)
    (hDiff : ∀ z : ↥(lateLocalRetainedMask Wh.r depth radius (h.map Prod.fst) m),
      x≠(chronologicalOrderedBirths h).getD z.val.2.val d)
    (hCap : ((lateOrdinalSurplusMask Wh.r depth radius (h.map Prod.fst) (some m)).card:ℝ)*
      Wh.B/D≤β) :
    let S := orderedFineCursor G T W h
    let P := orderedCursorUpdate G W (canonicalArrival S) (some m)
    let q := actualLateMaskRawLaw G W Wh.r depth radius d D β (by linarith : 0≤D) hβ h (some m)
    let E := lateLocalRetainedMask Wh.r depth radius (h.map Prod.fst) m
    let Y := fun i : Fin Wh.r=>(chronologicalOrderedBirths h).getD i.val d
    halfMassL1 (mapLaw P (actualLateMaskMarkSet G W Wh.r depth radius d h (some m))) (mapLaw q singletonMark)≤
        (∑ z : ↥E, ((4/D)*(∑ v∈S.state.processed,(tripleCodegree G x (Y z.val.2) v:ℝ))+
          (4*(Wh.B:ℝ)/D^2)*(|degreeReal G x-D|+((Wh.K*Wh.B+Wh.K:ℕ):ℝ))))+
        (3/2)*∑ e∈(univ : Finset ↥E).offDiag,
          if e.1.val.1=e.2.val.1 then
            (4/D)*(tripleCodegree G x (Y e.1.val.2) (Y e.2.val.2):ℝ)
          else 32*(Wh.B:ℝ)^2/D^2 := by
  classical
  let S := orderedFineCursor G T W h
  let P := orderedCursorUpdate G W (canonicalArrival S) (some m)
  let q := actualLateMaskRawLaw G W Wh.r depth radius d D β (by linarith : 0≤D) hβ h (some m)
  let E := lateLocalRetainedMask Wh.r depth radius (h.map Prod.fst) m
  let Y := fun i : Fin Wh.r=>(chronologicalOrderedBirths h).getD i.val d
  let code := lateLocalMaskCode m E
  let K := lateOrdinalSurplusMask Wh.r depth radius (h.map Prod.fst) (some m)
  have hMask : E.map (lateLocalPositionEmbedding m)=K :=
    late_local_mask_maps_to_ordinal_mask Wh.r depth radius (h.map Prod.fst) m
  have hCard : E.card=K.card := by rw [←hMask,card_map]
  have hMass : (E.card:ℝ)*Wh.B/D≤1 := by rw [hCard]; exact hCap.trans hβ
  have hFit : (∑ i,actualLateMaskRates G W Wh.r depth radius d D h (some m) i)≤β :=
    (actual_late_mask_rates_sum_bound G Wh W Wh.r depth radius d D (by linarith) h (some m)).trans hCap
  obtain ⟨raw,hRates,hCash⟩:=actual_late_ordinal_surplus_row_causal_interface G Wh T W d D hD h x xs
    hNow hGen hInv hRoot hK hRoom m hm E Y code hDiff hMass
  have hq : mapLaw raw (Option.map code)=q := by
    apply finite_option_law_eq_of_some
    intro a
    unfold q
    rw [actual_late_mask_raw_law_some G W Wh.r depth radius d D β (by linarith) hβ h (some m) hFit]
    by_cases ha : a∈K
    · rw [←hMask] at ha
      obtain ⟨i,hi,rfl⟩:=mem_map.mp ha
      let e : ↥E := ⟨i,hi⟩
      change (mapLaw raw (Option.map code)).mass (some (code e))=_
      rw [finite_option_embedding_mass_inside,hRates]
      have hE : code e∈K := hMask ▸ mem_map.mpr ⟨i,hi,rfl⟩
      unfold actualLateMaskRates
      dsimp only
      change _=maskedOrdinalRates K _ (code e)
      rw [maskedOrdinalRates,dif_pos hE]
      simp only [Y,hx,code,lateLocalMaskCode,lateLocalPositionEmbedding,
        Function.Embedding.trans_apply,Function.Embedding.refl_apply]
      rfl
    · have hOut (i : ↥E) : code i≠a := by
        intro hi
        apply ha
        rw [←hi,←hMask]
        exact mem_map.mpr ⟨i.val,i.property,rfl⟩
      rw [finite_option_embedding_mass_outside raw code a hOut]
      unfold actualLateMaskRates
      change 0=maskedOrdinalRates K _ a
      simp [maskedOrdinalRates,ha]
  have hEq := finite_option_embedding_singleton_mark_push raw code
  rw [hq] at hEq
  dsimp only
  rw [hEq]
  exact hCash

#print axioms literal_actual_mask_one_row_full_bill
end
end JSP960.CriticalQuery.FixedSample

