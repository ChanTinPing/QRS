module

-- Source-only reindex of the exact natural {0,1} OFF slot, before cyclic rotations.
public import TrueFourCycleAdjacentOccupiedPaidBin
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.IntegerCut
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM JSP960.CodegreeMomentAssembly Finset
open scoped BigOperators Classical
noncomputable section

def nativeAdjacentOccupiedFixedRim (n : ℕ) (g : Graph) (a b c d : Fin n) : ℝ :=
  if distinctCycle a b c d ∧ (edge a.val c.val∈g ∨ edge b.val d.val∈g) then
    suffixPartitionContribution (suffixLaw (physicalCompleteOffers n) g)
      (nativeRimOffReadout (physicalCompleteOffers n) g a b c d) (nativePrefixMeanDensity n g) {0,1}
  else 0

def prefixAdjacentOccupiedNumerator (n : ℕ) (g : Graph) : ℝ :=
  cycleFold (nativeAdjacentOccupiedFixedRim n g)

theorem adjacent_occupied_cell_exact {n : ℕ} (g : Graph) (v : HigherOffTuple n)
    (hg : Canonical g) :
    adjacentOccupiedInCell v ((higherOffNativeCell g v).image (higherOffSixEdges v)) ↔
      edge v.1.val v.2.2.1.val∈g ∨ edge v.2.1.val v.2.2.2.val∈g := by
  rw [higher_off_induced_cell_exact g v hg]
  have hEdge (a b : ℕ) (ha : a∈higherOffSeen v) (hb : b∈higherOffSeen v) :
      edge a b∈within (higherOffSeen v) g.toFinset ↔ edge a b∈g := by
    unfold JSP960.BookJointSurvival.within
    rw [Finset.mem_filter,List.mem_toFinset]
    constructor
    · exact And.left
    · intro he
      refine ⟨he,?_⟩
      rcases le_total a b with h|h
      · simpa only [edge_of_le h,Prod.fst,Prod.snd] using And.intro ha hb
      · have hEdge : edge a b=(b,a) := (edge_comm a b).trans (edge_of_le h)
        simpa only [hEdge,Prod.fst,Prod.snd] using And.intro hb ha
  unfold adjacentOccupiedInCell
  rw [hEdge _ _ (by simp [higherOffSeen]) (by simp [higherOffSeen]),
    hEdge _ _ (by simp [higherOffSeen]) (by simp [higherOffSeen])]

theorem adjacent_occupied_native_numerator_bin_exact (n : ℕ) (g : Graph) (hg : Canonical g) :
    prefixAdjacentOccupiedNumerator n g=
      ∑ v : HigherOffTuple n,∑ bin : HigherOffBin,
        adjacentOccupiedLiteralBinContribution n g (higherOffNativeCell g) v bin := by
  unfold prefixAdjacentOccupiedNumerator cycleFold
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  let v : HigherOffTuple n := (a,b,c,d)
  let pivot : HigherOffBin := ({0,1},higherOffNativeCell g v)
  let f (bin : HigherOffBin) := adjacentOccupiedLiteralBinContribution n g (higherOffNativeCell g) v bin
  have hJoin : (∑ bin : HigherOffBin,f bin) =
      ∑ I : Finset (Fin 4),∑ S : Finset (Fin 6),f (I,S) := Fintype.sum_prod_type f
  change (if distinctCycle a b c d then nativeAdjacentOccupiedFixedRim n g a b c d else 0) =
    ∑ I : Finset (Fin 4),∑ S : Finset (Fin 6),f (I,S)
  rw [←hJoin,Finset.sum_eq_single pivot]
  · have hh := adjacent_occupied_cell_exact g v hg
    by_cases hDist : distinctCycle a b c d
    · simp [nativeAdjacentOccupiedFixedRim,adjacentOccupiedLiteralBinContribution,pivot,hh,v,f,hDist]
    · simp [adjacentOccupiedLiteralBinContribution,pivot,v,f,hDist]
  · intro bin _ hNe
    unfold f adjacentOccupiedLiteralBinContribution
    split_ifs with h
    · exact (hNe (Prod.ext h.2.1 h.2.2.2)).elim
    · rfl
  · intro hNe
    exact (hNe (Finset.mem_univ pivot)).elim

theorem adjacent_occupied_native_guarded_numerator_of_paid_bins
    (n : ℕ) (hn : 1≤n)
    (keep : PrefixTrace (lowerCommonSteps n)→Bool)
    (hCanon : ∀ w : PrefixTrace (lowerCommonSteps n), Canonical (host (physicalCompleteGraph n) w))
    (hPaid : ∀ v bin,
      mean (prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n))
        (fun w=>if keep w then |adjacentOccupiedLiteralBinContribution n
          (host (physicalCompleteGraph n) w) (higherOffNativeCell (host (physicalCompleteGraph n) w)) v bin|
          else 0)≤2*(n:ℝ)^(-279/100:ℝ)) :
    mean (prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n))
      (fun w=>if keep w then
        |prefixAdjacentOccupiedNumerator n (host (physicalCompleteGraph n) w)| else 0) ≤
      2048*(n:ℝ)^(121/100:ℝ) := by
  let D := prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n)
  have hA := higher_off_accepted_abs_roster_aggregate D keep
    (fun w v bin=>adjacentOccupiedLiteralBinContribution n (host (physicalCompleteGraph n) w)
      (higherOffNativeCell (host (physicalCompleteGraph n) w)) v bin)
    (fun w=>prefixAdjacentOccupiedNumerator n (host (physicalCompleteGraph n) w))
    (fun (_ : HigherOffTuple n) (_ : HigherOffBin)=>2*(n:ℝ)^(-279/100:ℝ))
    (fun w _ _=>adjacent_occupied_native_numerator_bin_exact n _ (hCanon w)) hPaid
  refine hA.trans_eq ?_
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_finset,Nat.cast_mul,Nat.cast_pow]
  rw [show (n:ℝ)*(n*(n*n))=(n:ℝ)^4 by ring,←Real.rpow_natCast (n:ℝ) 4]
  calc
    _ = (2048:ℝ)*((n:ℝ)^(4:ℝ)*(n:ℝ)^(-279/100:ℝ)) := by norm_num; ring
    _ = _ := by rw [←Real.rpow_add hn0]; norm_num

#print axioms adjacent_occupied_native_numerator_bin_exact
#print axioms adjacent_occupied_native_guarded_numerator_of_paid_bins
end
end JSP960.TrueFourCycle
