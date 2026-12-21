module

public import CriticalQueryTrueResidualForestNativeEarPhysicalChart
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

theorem ForestActualEarChart.short_endpoints_ne {G : SimpleGraph V} {n k : ℕ} [NeZero n] [NeZero k]
    {e : Fin n↪V} {D : Finset V}
    (A : ForestActualEarChart G (k:=k) e (fun x=>x∈D)) (hD : 3≤D.card)
    (i : Fin k) (hShort : (A.code i).outside.length=1) :
    (A.code i).departure≠(A.code i).reentry := by
  classical
  intro he
  let b := fun j : Fin k=>(⟨(A.code j).outside,e (A.code j).reentry,(A.tail j).map e⟩ : ForestEarBlock V)
  have hN : ((List.ofFn b).flatMap ForestEarBlock.word).Nodup := A.wordValid
  have hSupp : ((List.ofFn b).flatMap ForestEarBlock.word).toFinset=D := by
    ext x
    exact List.mem_toFinset.trans (A.readout x).symm
  have hDisj := (List.nodup_flatMap.mp hN).2
  rw [List.pairwise_ofFn] at hDisj
  have hp := A.hasArc (i-1)
  rw [sub_add_cancel] at hp
  have hEq : (b (i-1)).endSite=e (A.code i).reentry := by
    have h := congrArg e hp.2.2
    rw [←List.getLastD_map (f:=fun x=>e x) (l:=(A.code (i-1)).reentry::A.tail (i-1))
      (a:=(A.code (i-1)).reentry),he] at h
    exact h
  have hM₁ : e (A.code i).reentry∈(b (i-1)).word := by
    rw [←hEq]
    unfold ForestEarBlock.word ForestEarBlock.endSite
    rw [List.getLastD_cons]
    exact List.mem_append_right _ List.getLastD_mem_cons
  have hM₂ : e (A.code i).reentry∈(b i).word := by simp [b,ForestEarBlock.word]
  have hSame : i-1=i := by
    rcases lt_trichotomy (i-1) i with h|h|h
    · exact False.elim (hDisj h hM₁ hM₂)
    · exact h
    · exact False.elim (hDisj h hM₂ hM₁)
  have hOne : k=1 := by
    have hh : (1:Fin k)=0 := by
      have H := congrArg (fun j : Fin k=> i-j) hSame
      simpa only [show i-(i-1)=1 by abel,sub_self] using H
    have H := congrArg Fin.val hh
    have H' := Fin.val_natCast 1 k
    change (1:Fin k).val=1%k at H'
    rw [H'] at H
    have hk : 0<k := Nat.pos_of_ne_zero (NeZero.ne k)
    by_contra! hNe
    rw [Nat.mod_eq_of_lt (by omega : 1<k)] at H
    exact one_ne_zero H
  have hTail : A.tail i=[] := by
    have hI : i+1=i := by
      have H := congrArg (fun j : Fin k=>j+1) hSame
      simpa only [sub_add_cancel] using H.symm
    have hh := A.hasArc i
    rw [hI] at hh
    have hNil : (A.code i).arcSpec (A.code i) [] := by
      refine ⟨Nat.pos_of_ne_zero (NeZero.ne n),by simp,?_⟩
      exact he.symm
    exact forest_ear_arc_completion_unique _ _ hh hNil
  subst k
  have hi : i=0 := Fin.eq_zero _
  subst i
  have hLen : ((List.ofFn b).flatMap ForestEarBlock.word).length=2 := by
    rw [List.ofFn_succ]
    simp only [List.ofFn_zero,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    unfold ForestEarBlock.word b
    simp [hShort,hTail]
  have hh := List.toFinset_card_of_nodup hN
  rw [hSupp,hLen] at hh
  omega

#print axioms ForestActualEarChart.short_endpoints_ne
end
end JSP960.CriticalQuery.FixedSample
