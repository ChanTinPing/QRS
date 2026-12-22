module

public import CriticalQueryActualLateNativeCyclicPGWQualifiedChart
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable
open scoped Classical
noncomputable section

private def nativePgwReplayRetarget {r : ℕ} {S S' : Finset (Fin r)}
    {B B' : Fin r→Finset (Fin r)} (D : NativePgwReplayData S B)
    (hS : S=S') (hB : B=B') : NativePgwReplayData S' B' := hB ▸ hS ▸ D

private theorem native_pgw_replay_retarget_fields {r : ℕ} {S S' : Finset (Fin r)}
    {B B' : Fin r→Finset (Fin r)} (D : NativePgwReplayData S B)
    (hS : S=S') (hB : B=B') :
    (nativePgwReplayRetarget D hS hB).roots=D.roots∧(nativePgwReplayRetarget D hS hB).rows=D.rows := by
  subst S'
  subst B'
  exact ⟨rfl,rfl⟩

set_option maxHeartbeats 7200000 in
theorem native_pgw_qualified_common_replay {r W T L : ℕ}
    (u : Fin L→Option (Fin r)) (C : NativeLabelledCycleBlock r)
    (d : Fin r) (base : NativePgwQualifiedTape (W:=W) (T:=T) u C) :
    let F := nativePgwQualifiedGraphChart (W:=W) (T:=T) u C
    let ls := nativeCyclicCanonicalSeedList u
    ∃ D : NativePgwQualifiedTape (W:=W) (T:=T) u C→NativePgwReplayData C.1 (F base).children,
      (∀ z,(D z).roots=(List.range' 0 (F z).ls.sum).map ((F z).labelNat d)) ∧
      (∀ z,(D z).roots.length=ls.sum) ∧
      (∀ z,nativePgwFifoCountList (D z).rows=nativePgwLiteralSizes W T z.val.1) ∧
      ∀ a b,(D a).roots=(D b).roots→(D a).rows=(D b).rows→a=b := by
  intro F ls
  let X := NativePgwQualifiedTape (W:=W) (T:=T) u C
  have hFrame (z : X) := native_pgw_qualified_chart_data u C z
  have hg (z : X) :
      ∃ Decl : NativePgwReplayData (nativePgwVisibleVertices (nativeGraphOfPairs C.2)) (F z).children,
      Decl.roots=(List.range' 0 (F z).ls.sum).map ((F z).labelNat d) ∧
      Decl.roots.length=ls.sum ∧
      nativePgwFifoCountList Decl.rows=nativePgwLiteralSizes W T z.val.1 ∧
      Decl.roots++nativePgwFifoBirthLabelList Decl.rows=
        (List.range' 0 C.1.card).map ((F z).labelNat d) := by
    have hZ := hFrame z
    have hLs : (F z).ls=ls := hZ.1
    have hD : (F z).D=forestPlantedOrdinalFromTape (F z).ls.sum W T z.val.1 := by
      rw [hLs]
      exact hZ.2.1
    have hQ : nativeCyclicCanonicalForestLegal r W T (F z).ls.sum z.val.1 := by
      rw [hLs]
      exact z.property.1
    obtain ⟨D,hR,_,hLen,hCount,hBirth⟩ := native_pgw_chart_replay_data (F z) d z.val.1 hQ hD
    exact ⟨D,hR,hLen.trans (congrArg List.sum hLs),hCount,by rw [hBirth,hZ.2.2.1]⟩
  let draw (z : X) := (hg z).choose
  let D (z : X) := nativePgwReplayRetarget (draw z) (hFrame z).2.2.2.2
    (funext ((F z).children_intrinsic (F base)))
  have he (z : X) : (D z).roots=(draw z).roots∧(D z).rows=(draw z).rows :=
    native_pgw_replay_retarget_fields _ _ _
  have hRoots (z : X) : (D z).roots=(List.range' 0 (F z).ls.sum).map ((F z).labelNat d) :=
    (he z).1.trans (hg z).choose_spec.1
  have hLen (z : X) : (D z).roots.length=ls.sum :=
    (congrArg List.length (he z).1).trans (hg z).choose_spec.2.1
  have hCount (z : X) : nativePgwFifoCountList (D z).rows=nativePgwLiteralSizes W T z.val.1 :=
    (congrArg nativePgwFifoCountList (he z).2).trans (hg z).choose_spec.2.2.1
  have hBirth (z : X) : (D z).roots++nativePgwFifoBirthLabelList (D z).rows=
      (List.range' 0 C.1.card).map ((F z).labelNat d) := by
    rw [(he z).1,(he z).2]
    exact (hg z).choose_spec.2.2.2
  refine ⟨D,hRoots,hLen,hCount,?_⟩
  intro a b hQ hR
  have hLetters (z : X) : nativePgwClosedWidthTape ls.sum (nativePgwTraceLetters W T z.val.1) := by
    have hGood : nativeCyclicCanonicalForestLegal r W T ls.sum z.val.1 := z.property.1
    exact native_pgw_closed_width_from_tape ls.sum W T [] z.val.1 hGood.1
      (native_pgw_closed_finish_width ls.sum W T r z.val.1 hGood)
  have hCnt : nativePgwCountLetters (nativePgwTraceLetters W T a.val.1)=
      nativePgwCountLetters (nativePgwTraceLetters W T b.val.1) := by
    rw [←native_pgw_literal_sizes_is_letters,←native_pgw_literal_sizes_is_letters,←hCount a,←hCount b,hR]
  have hTape : a.val.1=b.val.1 := native_pgw_trace_letters_injective W T
    (native_pgw_closed_padding_unique (hLetters a) (hLetters b)
      ((native_pgw_trace_letters_length _ _ _).trans (native_pgw_trace_letters_length _ _ _).symm) hCnt)
  have hRoster : (List.range' 0 C.1.card).map ((F a).labelNat d)=
      (List.range' 0 C.1.card).map ((F b).labelNat d) := by
    rw [←hBirth a,←hBirth b,hQ,hR]
  apply Subtype.ext
  refine Prod.ext hTape ?_
  apply Function.Embedding.ext
  intro i
  have hi : i.val<((List.range' 0 C.1.card).map ((F a).labelNat d)).length := by
    simp only [List.length_map,List.length_range']
    exact i.isLt
  have hj : i.val<((List.range' 0 C.1.card).map ((F b).labelNat d)).length := by
    simp only [List.length_map,List.length_range']
    exact i.isLt
  have hGet : ((List.range' 0 C.1.card).map ((F a).labelNat d))[i.val]'hi=
      ((List.range' 0 C.1.card).map ((F b).labelNat d))[i.val]'hj := by
    have h := congrArg (fun ys : List (Fin r)=>ys[i.val]?) hRoster
    change ((List.range' 0 C.1.card).map ((F a).labelNat d))[i.val]? =
      ((List.range' 0 C.1.card).map ((F b).labelNat d))[i.val]? at h
    rw [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj] at h
    exact Option.some.inj h
  simp only [List.getElem_map,List.getElem_range',Nat.one_mul,Nat.zero_add] at hGet
  have hApply (a : X) : (F a).labelNat d i.val=a.val.2 i := by
    have hR : i.val<r := i.isLt.trans_le (by simpa using card_le_univ C.1)
    unfold NativePgwGraphChart.labelNat
    rw [dite_eq_left hR]
    exact (hFrame a).2.2.2.1 i
  exact (hApply a).symm.trans (hGet.trans (hApply b))

#print axioms native_pgw_qualified_common_replay
end
end JSP960.CriticalQuery.FixedSample

