module

public import CriticalQueryActualLateCountReflection
public import CriticalQueryAllSignedWindows
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section

theorem literal_reference_noise_score (W C r : ℕ) (p : ℝ) (hp : 0<p) (hp1 : p<1)
    (sign : ℝ) (n j : ℕ) (h : List (IntegerAction W)) (w : Path (IntegerAction W) n) :
    score (literalReferenceCountInnovation W C r p hp hp1 sign) (fun _=>true) n j h w =
      sign*(literalReferenceNoise W C r p hp hp1 (finalHistory n h w)-
        literalReferenceNoise W C r p hp hp1 h) := by
  induction n generalizing h j with
  | zero => simp [score,finalHistory]
  | succ n ih =>
    simp only [score,if_true,finalHistory,ih]
    have hw : ordinalCountNet (w.1::h)=ordinalCountNet h+ordinalIntegerIncrement w.1 := by
      cases ha : w.1 with
      | none => simp [ordinalCountNet,ordinalIntegerIncrement,ha]
      | some k => simp only [ha,ordinalCountNet,ordinalIntegerIncrement]; ring
    simp only [literalReferenceCountInnovation,literalReferenceNoise,literalReferenceMeanSum,hw]
    ring

theorem literal_reference_noise_score_on_prefix (W C r : ℕ) (p : ℝ) (hp : 0<p) (hp1 : p<1)
    (sign : ℝ) (n m : ℕ) (hm : m≤n) (h : List (IntegerAction W)) (w : Path (IntegerAction W) n) :
    score (literalReferenceCountInnovation W C r p hp hp1 sign) (intervalCheck 0 m) n 0 h w =
      sign*(literalReferenceNoise W C r p hp hp1 (finalHistory m h (takeTape n m hm w))-
        literalReferenceNoise W C r p hp hp1 h) := by
  let d := literalReferenceCountInnovation W C r p hp hp1 sign
  rw [observed_score_is_interval d n 0 m (by simpa using hm) h w,
    ←interval_scalar_of_takeTape d n m hm h w 0 m (by simp),
    ←observed_score_is_interval d m 0 m (by simp) h (takeTape n m hm w)]
  have hAll (v : Path (IntegerAction W) m) : score d (intervalCheck 0 m) m 0 h v =
      score d (fun _=>true) m 0 h v := by
    simp only [score_as_readOut_sum,Nat.zero_add,intervalCheck,zero_le,true_and,Fin.isLt,decide_true,if_true]
  rw [hAll]
  exact literal_reference_noise_score W C r p hp hp1 sign m 0 h _

theorem literal_reference_noise_prefix_tail (W C r n : ℕ)
    (p : ℝ) (hp : 0<p) (hp1 : p<1) (hn : 0<n) (ℓ : ℝ) (hℓ : 0≤ℓ) (hℓn : ℓ≤(n:ℝ)) :
    eventMass (pathLaw (cappedIntegerReference p hp hp1 C (literalReferenceRemaining r)) [] n)
      (fun w=>∃ m : Fin (n+1),
        intervalThreshold ((C:ℝ)+1) 1 (n:ℝ) ℓ≤
          |literalReferenceNoise W C r p hp hp1
            (finalHistory m.val [] (takeTape n m.val (Nat.le_of_lt_succ m.isLt) w))|)≤
      (2*((n:ℝ)+1))*Real.exp (-ℓ) := by
  classical
  let sign (i : Fin (n+1)×Bool) : ℝ := if i.2 then -1 else 1
  let check (i : Fin (n+1)×Bool) := intervalCheck 0 i.1.val
  have hs (i : Fin (n+1)×Bool) : |sign i|≤1 := by
    simp only [sign]
    split <;> norm_num
  have hcnt (i : Fin (n+1)×Bool) : (selectedCount (check i) n 0:ℝ)≤(n:ℝ) := by
    change (selectedCount (intervalCheck 0 i.1.val) n 0:ℝ)≤(n:ℝ)
    exact_mod_cast (interval_selected_count n 0 0 i.1.val).trans (Nat.le_of_lt_succ i.1.isLt)
  have H := literal_reference_simultaneous_integer_windows W C r p hp hp1 sign hs check n ℓ
    (Nat.cast_pos.mpr hn) hℓ hℓn n 0 [] hcnt
  have hCard : (Fintype.card (Fin (n+1)×Bool):ℝ)=2*((n:ℝ)+1) := by
    simp [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Nat.cast_mul,Nat.cast_add]
    ring
  rw [hCard] at H
  apply le_trans _ H
  unfold eventMass
  apply sum_le_sum_of_subset_of_nonneg _ (fun w _ _=>(pathLaw _ [] n).nonneg w)
  intro w hw
  obtain ⟨m,hm⟩:=(mem_filter.mp hw).2
  let v := literalReferenceNoise W C r p hp hp1
    (finalHistory m.val [] (takeTape n m.val (Nat.le_of_lt_succ m.isLt) w))
  change _≤|v| at hm
  have hz : literalReferenceNoise W C r p hp hp1 []=0 := by simp [literalReferenceNoise,ordinalCountNet,literalReferenceMeanSum]
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  by_cases hv : 0≤v
  · refine ⟨(m,false),?_⟩
    change _≤score (literalReferenceCountInnovation W C r p hp hp1 1) (intervalCheck 0 m.val) n 0 [] w
    rw [literal_reference_noise_score_on_prefix W C r p hp hp1 1 n m.val (Nat.le_of_lt_succ m.isLt)]
    change _≤1*(v-literalReferenceNoise W C r p hp hp1 [])
    simpa only [hz,sub_zero,one_mul,abs_of_nonneg hv] using hm
  · refine ⟨(m,true),?_⟩
    change _≤score (literalReferenceCountInnovation W C r p hp hp1 (-1)) (intervalCheck 0 m.val) n 0 [] w
    rw [literal_reference_noise_score_on_prefix W C r p hp hp1 (-1) n m.val (Nat.le_of_lt_succ m.isLt)]
    change _≤(-1)*(v-literalReferenceNoise W C r p hp hp1 [])
    simpa only [hz,sub_zero,neg_one_mul,abs_of_nonpos (le_of_not_ge hv)] using hm

#print axioms literal_reference_noise_prefix_tail
end
end JSP960.CriticalQuery.FixedSample
