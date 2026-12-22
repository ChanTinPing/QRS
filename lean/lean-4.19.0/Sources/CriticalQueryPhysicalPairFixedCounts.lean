module

public import CriticalQueryPhysicalPairRow
@[expose] public section

/-! The bounded error from the physical selected ranks now telescopes on
the actual fixed-count replay law, rather than a state-free walk surrogate. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def protectedPairHistory
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V) (W : ℕ)
    (A : PairArms V) (j : List (IntegerAction W)→IntegerAction W→Option (Bool×ℕ))
    (d : V) (D loss : ℝ) :
      List (IntegerAction W×OrderedArrival W V)→PairArms V
  | [] => A
  | (a,z)::h =>
    let C := protectedPairHistory G T W A j d D loss h
    let act := canonicalArrival (orderedFineCursor G T W h)
    pairRankArrival C (pairPhysicalSlot G act a C (j (h.map Prod.fst) a) D loss) d z

theorem pathMean_affine_simple {Z : Type*} [Fintype Z] (Q : FiniteLaw Z)
    (f g : Z→ℝ) (s c : ℝ) :
    pathMean Q (fun z=>s*f z+c*g z)=s*pathMean Q f+c*pathMean Q g := by
  simp only [pathMean,mul_add,sum_add_distrib]
  rw [mul_sum,mul_sum]
  congr 1 <;> apply sum_congr rfl <;> intros <;> ring

theorem protected_pair_fixed_count_value
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V) (W : ℕ)
    (hNear : ∀ x,(neighbors G x).Nonempty) (f : V→V→ℝ)
    (B : ℝ) (hB : 0≤B) (hF : ∀ x y,|f x y|≤B)
    (A : PairArms V) (j : List (IntegerAction W)→IntegerAction W→Option (Bool×ℕ))
    (d : V) (D loss : ℝ) (hD : 0<D) (hLoss : 0≤loss)
    (n : ℕ) (a : Path (IntegerAction W) n) (h : List (IntegerAction W×OrderedArrival W V)) :
    let C := protectedPairHistory G T W A j d D loss
    let P := ordinaryNeighborLaw G hNear
    let Q := orderedFixedReferenceCounts G T W n h a
    let F := fun z=>C (finalHistory n h (zipCountLabels n a z))
    |pathMean Q (fun z=>pairBackwardValue P f (F z))-pairBackwardValue P f (C h)|≤
      2*B*(loss/D)*((C h).remaining:ℝ) := by
  dsimp only
  let C := protectedPairHistory G T W A j d D loss
  let P := ordinaryNeighborLaw G hNear
  let Q := orderedFixedReferenceCounts G T W n h a
  let F := fun z=>C (finalHistory n h (zipCountLabels n a z))
  let c := 2*B*(loss/D)
  have hc : 0≤c := by dsimp only [c]; positivity
  have hRem : 0≤pathMean Q (fun z=>(F z).remaining) :=
    sum_nonneg (fun z _=>mul_nonneg (Q.nonneg z) (by positivity))
  have hmax (s : ℝ) (hs : |s|≤1) :
      s*pathMean Q (fun z=>pairBackwardValue P f (F z))≤
       s*pairBackwardValue P f (C h)+c*((C h).remaining:ℝ) := by
    let M := fun h=>s*pairBackwardValue P f (C h)+c*((C h).remaining:ℝ)
    have hStep (h : List (IntegerAction W×OrderedArrival W V)) (a : IntegerAction W) :
        pathMean (orderedCursorUpdate G W (canonicalArrival (orderedFineCursor G T W h)) a)
          (fun y=>M ((a,y)::h))≤M h := by
      exact pair_protected_row_potential G hNear f B hB hF W _ a (C h) (j (h.map Prod.fst) a)
        d D loss s hD hs
    have H := physical_fixed_count_terminal_potential G T W M hStep n a h
    change pathMean Q (fun z=>s*pairBackwardValue P f (F z)+c*((F z).remaining:ℝ))≤_ at H
    rw [pathMean_affine_simple] at H
    exact (le_add_of_nonneg_right (mul_nonneg hc hRem)).trans H
  apply abs_le.mpr
  constructor
  · have hneg := hmax (-1) (by norm_num)
    change -(c*((C h).remaining:ℝ))≤pathMean Q (fun z=>pairBackwardValue P f (F z))-
      pairBackwardValue P f (C h)
    linarith only [hneg]
  · have hpos := hmax 1 (by norm_num)
    change pathMean Q (fun z=>pairBackwardValue P f (F z))-
      pairBackwardValue P f (C h)≤c*((C h).remaining:ℝ)
    linarith only [hpos]

omit [DecidableEq V] in
theorem expected_bounded_payoff_change_on_bad
    {Z : Type*} [Fintype Z] (Q : FiniteLaw Z) (f g : Z→ℝ) (bad : Z→Prop)
    (B : ℝ) (hF : ∀ z,|f z|≤B) (hG : ∀ z,|g z|≤B)
    (hEq : ∀ z,¬bad z→f z=g z) :
    |pathMean Q f-pathMean Q g|≤2*B*probability Q bad := by
  classical
  unfold pathMean probability
  rw [←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro z _
  rw [←mul_sub,abs_mul,abs_of_nonneg (Q.nonneg z)]
  by_cases hz : bad z
  · rw [ite_eq_left hz,mul_comm (2*B)]
    apply mul_le_mul_of_nonneg_left _ (Q.nonneg z)
    have hAbs : |f z-g z|≤|f z|+|g z| := by
      simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (f z) (-g z)
    have A := hAbs.trans (add_le_add (hF z) (hG z))
    linarith only [A]
  · simp only [ite_eq_right hz,hEq z hz,sub_self,abs_zero,mul_zero,le_refl]

theorem protected_pair_fixed_count_endpoints
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V) (W : ℕ)
    (hNear : ∀ x,(neighbors G x).Nonempty) (f : V→V→ℝ)
    (B : ℝ) (hB : 0≤B) (hF : ∀ x y,|f x y|≤B)
    (A : PairArms V) (j : List (IntegerAction W)→IntegerAction W→Option (Bool×ℕ))
    (d : V) (D loss : ℝ) (hD : 0<D) (hLoss : 0≤loss)
    (n : ℕ) (a : Path (IntegerAction W) n) (h : List (IntegerAction W×OrderedArrival W V)) :
    let C := protectedPairHistory G T W A j d D loss
    let P := ordinaryNeighborLaw G hNear
    let Q := orderedFixedReferenceCounts G T W n h a
    let F := fun z=>C (finalHistory n h (zipCountLabels n a z))
    |pathMean Q (fun z=>f (F z).left (F z).right)-pairBackwardValue P f (C h)|≤
      2*B*(loss/D)*((C h).remaining:ℝ)+2*B*probability Q (fun z=>(F z).remaining≠0) := by
  dsimp only
  let C := protectedPairHistory G T W A j d D loss
  let P := ordinaryNeighborLaw G hNear
  let Q := orderedFixedReferenceCounts G T W n h a
  let F := fun z=>C (finalHistory n h (zipCountLabels n a z))
  refine (abs_sub_le _ (pathMean Q (fun z=>pairBackwardValue P f (F z))) _).trans ?_
  rw [add_comm (2*B*(loss/D)*((C h).remaining:ℝ))]
  apply add_le_add _ (protected_pair_fixed_count_value G T W hNear f B hB hF A j d D loss hD hLoss n a h)
  apply expected_bounded_payoff_change_on_bad Q _ _ _ B
    (fun z=>hF (F z).left (F z).right) (fun z=>pairBackwardValue_abs P f (F z) B hF)
  intro z hz
  exact (pairBackwardValue_terminal P f (F z) (not_not.mp hz)).symm

#print axioms protected_pair_fixed_count_endpoints
end
end JSP960.CriticalQuery.FixedSample
