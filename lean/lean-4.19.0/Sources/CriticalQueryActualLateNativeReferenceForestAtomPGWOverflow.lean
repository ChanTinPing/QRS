module

public import CriticalQueryActualLateNativeReferenceForestAtomPGWPoissonMean
public import CriticalQueryActualLateNativeCyclicJanossyPay
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Reference
open scoped Classical
noncomputable section
abbrev Mark (W : ℕ) := Option (Fin (W+3))

def nativePGWOverflow (W : ℕ) (x : Mark W) : Prop := ∃ y, x=some y ∧ y.val=W+2

def nativePGWTapeOverflow (W : ℕ) : (T : ℕ)→Path (Mark W) T→Prop
  | 0,_ => False
  | T+1,tr => nativePGWOverflow W tr.1 ∨ nativePGWTapeOverflow W T tr.2

theorem native_pgw_local_overflow (s W : ℕ) (μ : ℝ) (hμ : 0≤μ) (h : List (Mark W)) :
    eventProb (forestPlantedVisibleKernel s W μ hμ h) (nativePGWOverflow W)≤μ/((W:ℝ)+2) := by
  by_cases hh : forestPlantedVisibleWidth s W h=0
  · simp [forestPlantedVisibleKernel,hh,eventProb,dummy,nativePGWOverflow]; positivity
  · rw [forestPlantedVisibleKernel,ite_eq_right hh]
    apply (le_div_iff₀ (show 0<(W:ℝ)+2 by positivity)).mpr
    refine le_trans ?_ (native_pgw_count_mean W μ hμ)
    unfold eventProb pathMean
    rw [sum_mul]
    rw [show (∑ x : Mark W, (if nativePGWOverflow W x then
      (mapLaw (forestPlantedCountReference W μ hμ) some).mass x else 0)*((W:ℝ)+2)) =
       pathMean (mapLaw (forestPlantedCountReference W μ hμ) some)
        (fun x : Mark W=>if nativePGWOverflow W x then (W:ℝ)+2 else 0) from by
         unfold pathMean
         apply sum_congr rfl
         intro x _
         by_cases hx : nativePGWOverflow W x <;> simp [hx]]
    rw [pathMean_mapLaw]
    unfold pathMean
    apply sum_le_sum
    intro a _
    apply mul_le_mul_of_nonneg_left ?_ ((forestPlantedCountReference W μ hμ).nonneg _)
    change (if nativePGWOverflow W (some a) then (W:ℝ)+2 else 0)≤(a.val:ℝ)
    by_cases h : nativePGWOverflow W (some a)
    · obtain ⟨y,hy,hy'⟩:=h
      have ha : a.val=W+2 := (congrArg Fin.val (Option.some.inj hy)).trans hy'
      rw [ite_eq_left ⟨y,hy,hy'⟩,ha,Nat.cast_add,Nat.cast_ofNat]
    · simp only [ite_eq_right h,Nat.cast_nonneg]

theorem native_pgw_overflow_tail (s W T : ℕ) (μ : ℝ) (hμ : 0≤μ) (h : List (Mark W)) :
    eventProb (pathLaw (forestPlantedVisibleKernel s W μ hμ) h T) (nativePGWTapeOverflow W T) ≤
      (T:ℝ)*(μ/((W:ℝ)+2)) := by
  let K := forestPlantedVisibleKernel s W μ hμ
  induction T generalizing h with
  | zero => simp [nativePGWTapeOverflow,eventProb]
  | succ T ih =>
    rw [pathLaw]
    have hSplit := native_eventProb_join_exact (K h) (fun x=>pathLaw K (x::h) T)
      (nativePGWTapeOverflow W (T+1))
    erw [hSplit]
    unfold pathMean
    have hU (x : Mark W) : eventProb (pathLaw K (x::h) T)
        (fun tr=>nativePGWTapeOverflow W (T+1) (x,tr)) ≤
        (if nativePGWOverflow W x then (1:ℝ) else 0)+(T:ℝ)*(μ/((W:ℝ)+2)) := by
      by_cases hx : nativePGWOverflow W x
      · simp only [nativePGWTapeOverflow,hx,true_or,ite_eq_left,eventProb_true]
        exact le_add_of_nonneg_right (by positivity)
      · simpa only [nativePGWTapeOverflow,hx,false_or,ite_false,zero_add] using ih (x::h)
    refine (sum_le_sum (fun x _=>mul_le_mul_of_nonneg_left (hU x) ((K h).nonneg x))).trans ?_
    simp only [mul_add,sum_add_distrib,←sum_mul,(K h).total,one_mul,Nat.cast_succ,add_mul,one_mul]
    have hLoc := native_pgw_local_overflow s W μ hμ h
    unfold eventProb at hLoc
    exact (add_le_add_left (by simpa only [mul_ite,mul_one,mul_zero,K] using hLoc) _).trans_eq (add_comm _ _)

#print axioms native_pgw_overflow_tail
end
end JSP960.CriticalQuery.FixedSample
