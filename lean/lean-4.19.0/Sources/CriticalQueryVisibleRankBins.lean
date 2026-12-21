module

public import CriticalQueryTrueCommonOracleStep
@[expose] public section

/-! The common bins are consecutive positions in the current live
tail. A bin's size depends only on the visible width. No physical
label or graph information is encoded by the Poisson predictor. -/
namespace JSP960.CriticalQuery.Predictable
open Finset FIFO FixedSample
noncomputable section
variable {V : Type*} [DecidableEq V]

def rankBin (J B : ℕ) (A : List V) (x : V) : Fin (J+1) :=
  ⟨(A.idxOf x / B)%(J+1),Nat.mod_lt _ (Nat.succ_pos _)⟩

def rankBinPart {J : ℕ} (B : ℕ) (A : List V) (j : Fin (J+1)) : List V :=
  FIFO.segment A (j.val*B) B

def rankBinSize {J : ℕ} (B width : ℕ) (j : Fin (J+1)) : ℕ :=
  min B (width-j.val*B)

omit [DecidableEq V] in
theorem rankBinPart_length {J : ℕ} (B : ℕ) (A : List V) (j : Fin (J+1)) :
    (rankBinPart B A j).length=rankBinSize B A.length j := by
  simp only [rankBinPart,rankBinSize,FIFO.segment,List.length_take,List.length_drop]

omit [DecidableEq V] in
theorem rankBinPart_nodup {J : ℕ} (B : ℕ) (A : List V) (j : Fin (J+1)) (hA : A.Nodup) :
    (rankBinPart B A j).Nodup :=
  ((List.take_sublist _ _).trans (List.drop_sublist _ _)).nodup hA

private theorem mem_rank_segment (A : List V) (hA : A.Nodup) (B o : ℕ) (x : V) :
    x∈FIFO.segment A o B ↔ x∈A ∧ o≤A.idxOf x ∧ A.idxOf x<o+B := by
  constructor
  · intro hx
    obtain ⟨i,hi,h⟩ := List.mem_iff_getElem.mp hx
    have hi' : i<min B (A.length-o) := by simpa only [FIFO.segment,List.length_take,List.length_drop] using hi
    have hPos : o+i<A.length := by omega
    have hx' : A[o+i]=x := by
      simpa only [FIFO.segment,List.getElem_take,List.getElem_drop] using h
    refine ⟨hx' ▸ List.getElem_mem _,?_,?_⟩
    all_goals rw [←hx',List.idxOf_getElem hA]; omega
  · rintro ⟨hX,hI,hEnd⟩
    obtain ha := List.idxOf_lt_length_iff.mpr hX
    let i := A.idxOf x-o
    have hi' : i<min B (A.length-o) := by dsimp [i]; omega
    have hi : i<(FIFO.segment A o B).length := by
      simpa only [FIFO.segment,List.length_take,List.length_drop] using hi'
    apply List.mem_iff_getElem.mpr
    refine ⟨i,hi,?_⟩
    simp only [FIFO.segment,List.getElem_take,List.getElem_drop]
    have hEq : o+i=A.idxOf x := by dsimp [i]; omega
    have hOpt : A[o+i]?=some x := by rw [hEq,List.getElem?_idxOf hX]
    rw [List.getElem?_eq_getElem (h:=by dsimp [i]; omega)] at hOpt
    exact Option.some.inj hOpt

theorem rankBinPart_exact_color {J : ℕ} (B : ℕ) (hB : 0<B) (A : List V)
    (hA : A.Nodup) (hLen : A.length≤(J+1)*B) (j : Fin (J+1)) :
    (rankBinPart B A j).toFinset=colorClass (rankBin J B A) A.toFinset j := by
  ext x
  simp only [rankBinPart,List.mem_toFinset,mem_rank_segment A hA,colorClass,mem_filter]
  constructor
  · rintro ⟨hx,hL,hU⟩
    refine ⟨hx,Fin.ext ?_⟩
    change (A.idxOf x / B)%(J+1)=j.val
    have he : A.idxOf x / B=j.val := Nat.div_eq_of_lt_le hL (by
      rw [Nat.add_mul,one_mul]
      exact hU)
    rw [he,Nat.mod_eq_of_lt j.isLt]
  · rintro ⟨hx,hj⟩
    have hL : A.idxOf x < A.length := List.idxOf_lt_length_iff.mpr hx
    have hDiv : A.idxOf x / B<J+1 := (Nat.div_lt_iff_lt_mul hB).mpr (hL.trans_le hLen)
    have he : A.idxOf x / B=j.val := by
      have hVal := congrArg Fin.val hj
      change (A.idxOf x / B)%(J+1)=j.val at hVal
      rwa [Nat.mod_eq_of_lt hDiv] at hVal
    refine ⟨hx,(Nat.le_div_iff_mul_le hB).mp he.ge,?_⟩
    have hU := (Nat.div_lt_iff_lt_mul hB).mp (show A.idxOf x / B<j.val+1 by omega)
    simpa only [Nat.add_mul,one_mul] using hU

theorem rankBinParts_total {J : ℕ} (B : ℕ) (hB : 0<B) (A : List V)
    (hA : A.Nodup) (hLen : A.length≤(J+1)*B) :
    (∑ j : Fin (J+1),(rankBinPart B A j).length)=A.length := by
  have he (j : Fin (J+1)) : (rankBinPart B A j).length=(colorClass (rankBin J B A) A.toFinset j).card := by
    rw [←rankBinPart_exact_color B hB A hA hLen j,
      List.toFinset_card_of_nodup (rankBinPart_nodup B A j hA)]
  simp_rw [he]
  rw [←List.toFinset_card_of_nodup hA]
  apply Eq.symm
  exact card_eq_sum_card_fiberwise (t:=univ) (fun _ _ => mem_univ _)

#print axioms rankBinPart_exact_color
#print axioms rankBinParts_total

def occupiedRankBins (J B width : ℕ) : Finset (Fin (J+1)) :=
  univ.filter (fun j => j.val*B<width)

theorem occupiedRankBins_count (J B width : ℕ) (hB : 0<B) :
    (occupiedRankBins J B width).card≤(width+B-1)/B := by
  have hSub : (occupiedRankBins J B width).map ⟨Fin.val,Fin.val_injective⟩ ⊆
      range ((width+B-1)/B) := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hx
    rw [mem_range]
    have h := (mem_filter.mp hj).2
    have he := (Nat.le_div_iff_mul_le hB).mpr
      (show (j.val+1)*B≤width+B-1 by rw [Nat.add_mul,one_mul]; omega)
    exact Nat.lt_of_succ_le he
  simpa using card_le_card hSub

omit [DecidableEq V] in
theorem rankBinPart_empty_if_unoccupied {J : ℕ} (B : ℕ) (A : List V) (j : Fin (J+1))
    (hj : j∉occupiedRankBins J B A.length) : rankBinPart B A j=[] := by
  have hOff : A.length≤j.val*B := by
    exact le_of_not_gt (fun hl=>hj (mem_filter.mpr ⟨mem_univ _,hl⟩))
  simp only [rankBinPart,FIFO.segment,List.drop_eq_nil_of_le hOff,List.take_nil]

theorem remaining_rate_calibration (r : ℕ) (N D : ℝ) :
    ((r:ℝ)/N)*(D^2/N)=(r:ℝ)*(D/N)^2 := by ring

#print axioms occupiedRankBins_count

end
end JSP960.CriticalQuery.Predictable
