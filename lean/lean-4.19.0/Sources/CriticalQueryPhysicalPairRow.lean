module

public import CriticalQueryPhysicalPairRankPayoff
@[expose] public section

/-! The protected-pair ledger runs on the actual ordered FIFO, including
dummy/inactive attempts. A gate can reject such a row without advancing
either arm; inability to complete the two designated arms is then charged
only as a terminal event, not assumed away. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def PairArms.focus (C : PairArms V) (side : Bool) : V :=
  if side then C.right else C.left

def PairArms.pending (C : PairArms V) (side : Bool) : ℕ :=
  if side then C.rightSteps else C.leftSteps

omit [Fintype V] [DecidableEq V] in
theorem pair_reveal_uses_one_step (C : PairArms V) (s : Bool) (x : V)
    (h : 0<PairArms.pending C s) : ((C.reveal (some s) x).remaining:ℝ)=(C.remaining:ℝ)-1 := by
  cases s <;> simp only [PairArms.pending,PairArms.reveal,PairArms.remaining,
    Bool.false_eq_true,if_false,if_true] at h ⊢ <;>
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_sub (Nat.succ_le_of_lt h),Nat.cast_one] <;> ring

def pairPhysicalSlot
    (G : SimpleGraph V) [DecidableRel G.Adj] {W : ℕ} (act : ArrivalAction V) (a : IntegerAction W)
    (C : PairArms V) (j : Option (Bool×ℕ)) (D loss : ℝ) : Option (Bool×ℕ) := by
  classical
  exact match act,a,j with
  | .pop x U _ _,some m,some (s,i) =>
    if m.val≤(hostHits G x U).card ∧ i<m.val ∧ 0<PairArms.pending C s ∧
      PairArms.focus C s=x ∧ D≤((neighbors G x).card:ℝ) ∧
      ((neighbors G x).card:ℝ)-((hostHits G x U).card:ℝ)≤loss then some (s,i) else none
  | _,_,_ => none

def pairRankArrival {W : ℕ} (C : PairArms V) (j : Option (Bool×ℕ))
    (d : V) (z : OrderedArrival W V) : PairArms V :=
  match j,z with
  | some (s,i),some (.inl ⟨m,w⟩) =>
    if h : i<m.val then C.reveal (some s) ((pathEquiv (Option V) m.val w ⟨i,h⟩).getD d)
    else C
  | _,_ => C


theorem pair_protected_row_potential
    (G : SimpleGraph V) [DecidableRel G.Adj] (hNear : ∀ x,(neighbors G x).Nonempty)
    (f : V→V→ℝ) (B : ℝ) (hB : 0≤B) (hF : ∀ x y,|f x y|≤B)
    (W : ℕ) (act : ArrivalAction V) (a : IntegerAction W) (C : PairArms V)
    (j : Option (Bool×ℕ)) (d : V) (D loss sigma : ℝ)
    (hD : 0<D) (hsigma : |sigma|≤1) :
    let P := ordinaryNeighborLaw G hNear
    let c := 2*B*(loss/D)
    let pay := fun C : PairArms V=>sigma*pairBackwardValue P f C+c*(C.remaining:ℝ)
    pathMean (orderedCursorUpdate G W act a)
      (fun z=>pay (pairRankArrival C (pairPhysicalSlot G act a C j D loss) d z))≤pay C := by
  dsimp only
  let P := ordinaryNeighborLaw G hNear
  let c := 2*B*(loss/D)
  let pay := fun C : PairArms V=>sigma*pairBackwardValue P f C+c*(C.remaining:ℝ)
  have hconst (M : FiniteLaw (OrderedArrival W V)) : pathMean M (fun _=>pay C)=pay C := by
    simp only [pathMean,←sum_mul,M.total,one_mul]
  cases act <;> cases a <;> cases j <;>
    first
    | solve | simpa only [pairPhysicalSlot,pairRankArrival] using (hconst _).le
    | rename_i x U k hk m j
      obtain ⟨s,i⟩:=j
      by_cases h : m.val≤(hostHits G x U).card ∧ i<m.val ∧ 0<PairArms.pending C s ∧
        PairArms.focus C s=x ∧ D≤((neighbors G x).card:ℝ) ∧
        ((neighbors G x).card:ℝ)-((hostHits G x U).card:ℝ)≤loss
      · obtain ⟨hm,hi,hPend,hX,hRoom,hLose⟩:=h
        have h' := And.intro hm (And.intro hi (And.intro hPend (And.intro hX (And.intro hRoom hLose))))
        simp only [pairPhysicalSlot,if_pos h',orderedCursorUpdate,dif_pos hm,physicalOrderedChildFiber,
          pathMean_mapLaw,Function.comp_apply,orderedChildPayload,pairRankArrival,dif_pos hi]
        let w := trueUniformOrderedDraw m.val (hostHits G x U) hm
        let z := fun row : Path (Option V) m.val => ((pathEquiv (Option V) m.val row ⟨i,hi⟩).getD d)
        have hK : hostHits G x U⊆neighbors G x := by
          intro y hy
          exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2⟩
        have M := physical_ordered_protected_one_rank_pair_payoff G hNear f B hB hF C s hPend
          (hostHits G x U) m.val hm ⟨i,hi⟩ d D loss hD
          (by simpa only [←hX,PairArms.focus] using hK)
          (by simpa only [←hX,PairArms.focus] using hRoom)
          (by simpa only [←hX,PairArms.focus] using hLose)
        change |pathMean w (fun row=>pairBackwardValue P f (C.reveal (some s) (z row)))-
          pairBackwardValue P f C|≤c at M
        have hMul : sigma*(pathMean w (fun row=>pairBackwardValue P f (C.reveal (some s) (z row)))-
            pairBackwardValue P f C)≤c := by
          calc
            _≤|sigma*(pathMean w (fun row=>pairBackwardValue P f (C.reveal (some s) (z row)))-
                 pairBackwardValue P f C)| := le_abs_self _
            _≤1*c := by rw [abs_mul]; exact mul_le_mul hsigma M (abs_nonneg _) (by norm_num)
            _=_ := one_mul _
        change pathMean w ((fun q=>pay (pairRankArrival C (some (s,i)) d q)) ∘
          orderedChildPayload m)≤pay C
        have he : ((fun (q : OrderedArrival W V)=>pay (pairRankArrival C (some (s,i)) d q)) ∘
            orderedChildPayload m)=(fun row=>pay (C.reveal (some s) (z row))) := by
          funext row
          simp only [Function.comp_apply,orderedChildPayload,pairRankArrival,dif_pos hi]
          rfl
        rw [he]
        rw [←sub_nonpos]
        rw [show pathMean w (fun row=>pay (C.reveal (some s) (z row)))-pay C =
            sigma*pathMean w (fun row=>pairBackwardValue P f (C.reveal (some s) (z row)))+
              c*((C.remaining:ℝ)-1)-pay C by
          unfold pay
          simp only [pathMean,pair_reveal_uses_one_step C s _ hPend,mul_add,sum_add_distrib,
            ←mul_sum,←sum_mul,w.total,one_mul]
          simp only [mul_left_comm _ sigma,←mul_sum]]
        dsimp only [pay]
        linarith only [hMul]
      · simpa only [pairPhysicalSlot,if_neg h,pairRankArrival] using (hconst _).le

#print axioms pair_protected_row_potential
end
end JSP960.CriticalQuery.FixedSample
