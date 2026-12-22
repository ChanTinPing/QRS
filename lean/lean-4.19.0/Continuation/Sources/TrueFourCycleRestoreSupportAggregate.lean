module

public import TrueFourCycleRestoreDoubleDiagonalMean
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Finset Set MeasureTheory
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.PrefixMixture JSP960.CodegreeMomentAssembly
open JSP960.BookPrivateCavity.SameM
open scoped BigOperators Topology Classical
noncomputable section

def restoreDoubleDiagonalRaw (n : ℕ) (g : Graph) : ℝ :=
  cycleFold (fun (a b c d : Fin n)=>
    if edge a.val c.val∈g ∧ edge b.val d.val∈g then
      nativeRimRestoreTerm (physicalCompleteOffers n) g (nativePrefixMeanDensity n g) a b c d
    else 0)

theorem restore_double_raw_has_literal_bins (n : ℕ) (w : PrefixTrace (lowerCommonSteps n)) :
    restoreDoubleDiagonalRaw n (host (physicalCompleteGraph n) w) =
      ∑ v : HigherOffTuple n,∑ M : Finset (Fin 6),restoreDoubleLiteralCell n v M w := by
  unfold restoreDoubleDiagonalRaw cycleFold
  simp only [Fintype.sum_prod_type]
  refine sum_congr rfl fun a _=>sum_congr rfl fun b _=>sum_congr rfl fun c _=>sum_congr rfl fun d _=>?_
  let g := host (physicalCompleteGraph n) w
  let v : HigherOffTuple n := (a,b,c,d)
  let got := higherOffNativeCell g v
  rw [Finset.sum_eq_single got]
  · have hA : (1:Fin 6)∈got ↔ edge a.val c.val∈g := by
      simp [got,higherOffNativeCell,higherOffSixEdges,v]
    have hB : (4:Fin 6)∈got ↔ edge b.val d.val∈g := by
      simp [got,higherOffNativeCell,higherOffSixEdges,v]
    change (if distinctCycle a b c d then
        if edge a.val c.val∈g ∧ edge b.val d.val∈g then _ else 0 else 0) =
      restoreDoubleLiteralCell n v got w
    simp only [restoreDoubleLiteralCell,v,←hA,←hB,show got=higherOffNativeCell g v from rfl]
    by_cases hd : distinctCycle a b c d <;> simp [hd,g]
  · intro M _ hM
    have hL : ¬(distinctCycle v.1 v.2.1 v.2.2.1 v.2.2.2 ∧
        M=higherOffNativeCell g v ∧ 1∈M ∧ 4∈M) := fun h=>hM h.2.1
    change restoreDoubleLiteralCell n v M w=0
    exact ite_eq_right hL
  · simp

theorem eventually_restore_double_diagonal_mean :
    ∀ᶠ n : ℕ in atTop,
      mean (restorePrefixLaw n) (fun w=>if higherOffNativeKeep n w then
        |restoreDoubleDiagonalRaw n (host (physicalCompleteGraph n) w)| else 0)≤
        128*(n:ℝ)^(106/100:ℝ) := by
  filter_upwards [eventually_restore_native_double_diagonal_cell,eventually_ge_atTop (1:ℕ)]
    with n hCell hn
  have hN : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  refine (higher_off_accepted_abs_roster_aggregate (restorePrefixLaw n) (higherOffNativeKeep n)
    (fun w v M=>restoreDoubleLiteralCell n v M w)
    (fun w=>restoreDoubleDiagonalRaw n (host (physicalCompleteGraph n) w))
    (fun (_ : HigherOffTuple n) (_ : Finset (Fin 6))=>2*(n:ℝ)^(-294/100:ℝ))
    (fun w _ _=>restore_double_raw_has_literal_bins n w) hCell).trans_eq ?_
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_finset,Nat.cast_mul,Nat.cast_pow]
  have hPow : (n:ℝ)^4 * (n:ℝ)^(-294/100:ℝ) = (n:ℝ)^(106/100:ℝ) := by
    rw [←Real.rpow_natCast (n:ℝ) 4, ←Real.rpow_add hN]
    norm_num
  calc
    _ = 128*((n:ℝ)^4*(n:ℝ)^(-294/100:ℝ)) := by ring
    _ = _ := congrArg (128 * ·) hPow

/-- If the actual cell difference is ruled by its actual tape bad set,
    it pays the sixth power before summing over all masks. The bound
    on the positive first-excess bank is the unconditional actual
    `eventually_restore_actual_first_excess_cell_rate`, not an assumed
    conditional probability given the rare cell. -/
theorem restore_single_diagonal_compare_annealed_cell {H : Type*}
    {X : H→Type*} [∀ w,MeasurableSpace (X w)]
    (Λ : OutcomeLaw H) (clock : ∀ w,Measure (X w))
    (A B : ∀ w,Set (X w)) (keep : H→Bool) (b f : H→ℝ) {n : ℕ} (hn : 1≤n)
    (v : HigherOffTuple n) (F : Finset Edge) (p : ℝ)
    (hd : distinctCycle v.1 v.2.1 v.2.2.1 v.2.2.2) (hc : adjacentOccupiedInCell v F)
    (hp : 0≤p ∧ p≤(n:ℝ)^(-49/100:ℝ))
    (hb : ∀ w∈Λ.outcomes,keep w=true→0≤b w ∧ b w≤(n:ℝ)^(-49/100:ℝ))
    (hPoint : ∀ w∈Λ.outcomes,keep w=true →
      |f w|≤4*(b w)^((Finset.univ\higherOffCellLive v F).card)*
        ((clock w (A w)).toReal+(clock w (B w)).toReal))
    (hE : mixedClockMass Λ clock A≤(n:ℝ)^(3/100:ℝ)*p^(F.card+1))
    (hB : mixedClockMass Λ clock B≤(n:ℝ)^(-10:ℝ)) :
    mean Λ (fun w=>if keep w then |f w| else 0)≤8*(n:ℝ)^(-291/100:ℝ) := by
  let Q := (n:ℝ)^(-49/100:ℝ)
  let m := (Finset.univ\higherOffCellLive v F).card
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hQ : 0≤Q := by unfold Q; positivity
  have hQ1 : Q≤1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num)
  have hP := higher_off_accepted_paid_one_cell Λ clock A B keep b (fun w=>f w/4) Q m hQ hb
    (fun w hw hK=>by
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]
      exact (div_le_iff₀ (by norm_num : (0:ℝ)<4)).mpr ((hPoint w hw hK).trans_eq (by ring)))
  have hE' := restore_positive_extra_weighted_cell_rate hn v F hd hc p Q hp.1 hQ hp.2 le_rfl _ hE
  have hB' : Q^m*mixedClockMass Λ clock B≤(n:ℝ)^(-291/100:ℝ) := calc
    _ ≤ Q^m*(n:ℝ)^(-10:ℝ) := mul_le_mul_of_nonneg_left hB (pow_nonneg hQ _)
    _ ≤ 1*(n:ℝ)^(-10:ℝ) := mul_le_mul_of_nonneg_right
      (by simpa using pow_le_pow_left₀ hQ hQ1 m) (by positivity)
    _ ≤ _ := by
      rw [one_mul]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hScale : mean Λ (fun w=>if keep w then |f w| else 0) =
      4*mean Λ (fun w=>if keep w then |f w/4| else 0) := by
    unfold mean
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    dsimp only
    by_cases hs : keep w=true
    · rw [ite_eq_left hs,ite_eq_left hs,abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]
      ring
    · simp only [ite_eq_right hs,mul_zero]
  rw [hScale]
  refine (mul_le_mul_of_nonneg_left hP (by norm_num)).trans ?_
  rw [mul_add]
  linarith only [hE',hB']

end
end JSP960.TrueFourCycle
