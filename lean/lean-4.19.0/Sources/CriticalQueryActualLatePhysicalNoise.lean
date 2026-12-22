module

public import CriticalQueryActualLatePredictableDebtPath
public import CriticalQueryAllSignedWindows
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem ordered_guarded_score_negate
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V) (W : ℕ)
    (f : V→ℝ) (L : List (IntegerAction W)→FiniteLaw (IntegerAction W))
    (good : List (IntegerAction W×OrderedArrival W V)→Prop) [DecidablePred good]
    (h : List (IntegerAction W×OrderedArrival W V)) (o : IntegerAction W×OrderedArrival W V) :
    orderedGuardedPhysicalScore G T W (fun v=>-f v) L good h o=
      -orderedGuardedPhysicalScore G T W f L good h o := by
  unfold orderedGuardedPhysicalScore
  by_cases hG : good h
  · simp only [ite_eq_left hG]
    cases he : canonicalArrival (orderedFineCursor G T W h) with
    | inactive => simp [liftedCenteredPhysicalScore]
    | root => simp [liftedCenteredPhysicalScore]
    | pop =>
      simp only [liftedCenteredPhysicalScore,scoreSum,sum_neg_distrib]
      ring
  · simp [hG]

omit [Fintype V] in
theorem ordered_guarded_path_score_negate
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V) (W : ℕ)
    (f : V→ℝ) (L : List (IntegerAction W)→FiniteLaw (IntegerAction W))
    (good : List (IntegerAction W×OrderedArrival W V)→Prop) [DecidablePred good]
    (check : ℕ→Bool) (n j : ℕ) (h : List (IntegerAction W×OrderedArrival W V))
    (w : Path (IntegerAction W×OrderedArrival W V) n) :
    score (orderedGuardedPhysicalScore G T W (fun v=>-f v) L good) check n j h w=
      -score (orderedGuardedPhysicalScore G T W f L good) check n j h w := by
  induction n generalizing j h with
  | zero => simp [score]
  | succ n ih =>
    rw [score,score,ih,ordered_guarded_score_negate]
    cases ht : check j <;> simp [add_comm]

theorem actual_late_score_restrict_prefix {X : Type*} [Fintype X]
    (d : List X→X→ℝ) (n m : ℕ) (hm : m≤n) (h : List X) (w : Path X n) :
    score d (intervalCheck 0 m) n 0 h w =
      score d (fun _=>true) m 0 h (takeTape n m hm w) := by
  rw [observed_score_is_interval d n 0 m (by simpa using hm) h w,
    ←interval_scalar_of_takeTape d n m hm h w 0 m (by simp),
    ←observed_score_is_interval d m 0 m (by simp) h (takeTape n m hm w)]
  simp only [score_as_readOut_sum,Nat.zero_add,intervalCheck,zero_le,true_and,Fin.isLt,decide_true,ite_true]

theorem actual_literal_lift_all_signed_prefix_noise {I : Type*} [Fintype I]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G)
    (T : CanonicalCursor V) (W : ℕ) (d : V) (hW : Wh.Δ≤W+2)
    (p : ℝ) (hp : 0<p) (hp1 : p<1) (f : I→V→ℝ)
    (b ℓ : ℝ) (hb : 0<b) (hC : 0<Wh.cap) (n : ℕ) (hn : 0<n)
    (hℓ : 0≤ℓ) (hℓn : ℓ≤(n:ℝ)) (hf : ∀ i x,|f i x|≤b) :
    let L : List (IntegerAction W)→FiniteLaw (IntegerAction W) :=
      cappedIntegerReference p hp hp1 Wh.cap (literalReferenceRemaining Wh.r)
    haveI : DecidablePred (literalLateLiftGuard G Wh T W d) := Classical.decPred _
    eventMass (pathLaw (orderedLiftKernel G T W L) [] n)
      (fun w=>∃ (i : I) (m : Fin (n+1)),intervalThreshold ((Wh.cap:ℝ)*b) 1 (n:ℝ) ℓ≤
        |score (orderedGuardedPhysicalScore G T W (f i) L (literalLateLiftGuard G Wh T W d))
          (fun _=>true) m.val 0 [] (takeTape n m.val (Nat.le_of_lt_succ m.isLt) w)|)≤
      (2*(Fintype.card I:ℝ)*((n:ℝ)+1))*Real.exp (-ℓ) := by
  classical
  let L : List (IntegerAction W)→FiniteLaw (IntegerAction W) :=
      cappedIntegerReference p hp hp1 Wh.cap (literalReferenceRemaining Wh.r)
  let A := I×Fin (n+1)×Bool
  let fs (a : A) (x : V) := if a.2.2 then -f a.1 x else f a.1 x
  let chk (a : A) := intervalCheck 0 a.2.1.val
  have hfs (a : A) (x : V) : |fs a x|≤b := by
    simp only [fs]
    split
    · simpa only [abs_neg] using hf a.1 x
    · exact hf a.1 x
  have hcnt (a : A) : (selectedCount (chk a) n 0:ℝ)≤(n:ℝ) := by
    exact_mod_cast (interval_selected_count n 0 0 a.2.1.val).trans (Nat.le_of_lt_succ a.2.1.isLt)
  have H := actual_literal_lift_guarded_signed_drive G Wh T W d hW p hp hp1
    fs chk b n ℓ hb hC (Nat.cast_pos.mpr hn) hℓ hℓn n 0 [] hcnt hfs
  have hCard : (Fintype.card A:ℝ)=2*(Fintype.card I:ℝ)*((n:ℝ)+1) := by
    simp only [A,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Nat.cast_mul,Nat.cast_add,
      Nat.cast_one,Nat.cast_ofNat]
    ring
  rw [hCard] at H
  apply le_trans _ H
  unfold eventMass
  apply sum_le_sum_of_subset_of_nonneg _ (fun w _ _=>(pathLaw _ [] n).nonneg w)
  intro w hw
  obtain ⟨i,m,hm⟩:=(mem_filter.mp hw).2
  let g := orderedGuardedPhysicalScore G T W (f i) L (literalLateLiftGuard G Wh T W d)
  let z := score g (fun _=>true) m.val 0 [] (takeTape n m.val (Nat.le_of_lt_succ m.isLt) w)
  change _≤|z| at hm
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  by_cases hz : 0≤z
  · refine ⟨(i,m,false),?_⟩
    change _≤score g (intervalCheck 0 m.val) n 0 [] w
    rw [actual_late_score_restrict_prefix g n m.val (Nat.le_of_lt_succ m.isLt)]
    change _≤z
    rwa [abs_of_nonneg hz] at hm
  · refine ⟨(i,m,true),?_⟩
    change _≤score (orderedGuardedPhysicalScore G T W (fun v=>-f i v) L (literalLateLiftGuard G Wh T W d))
      (intervalCheck 0 m.val) n 0 [] w
    rw [ordered_guarded_path_score_negate,actual_late_score_restrict_prefix g n m.val (Nat.le_of_lt_succ m.isLt)]
    change _≤-z
    rwa [abs_of_nonpos (le_of_not_ge hz)] at hm

#print axioms actual_literal_lift_all_signed_prefix_noise
end
end JSP960.CriticalQuery.FixedSample
