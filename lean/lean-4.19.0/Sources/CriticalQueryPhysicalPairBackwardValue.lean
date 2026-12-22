module

public import CriticalQueryActualMixedEndpointCodegree
public import CriticalQueryFixedOrderedPotential
@[expose] public section

/-! Two deterministic ancestry arms can be interleaved with arbitrary physical
reveals. At each protected reveal, the ordinary-neighbor backward payoff
changes in expectation by at most the local TV loss. Idle reveals leave
the payoff unchanged, and require no approximation. -/
namespace JSP960.CriticalQuery.Predictable
open Finset FixedSample
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

structure PairArms (V : Type*) where
  left : V
  right : V
  leftSteps : ℕ
  rightSteps : ℕ

def PairArms.remaining (C : PairArms V) : ℕ := C.leftSteps+C.rightSteps

def PairArms.reveal (C : PairArms V) (side : Option Bool) (x : V) : PairArms V :=
  match side with
  | none => C
  | some false => {C with left:=x,leftSteps:=C.leftSteps-1}
  | some true => {C with right:=x,rightSteps:=C.rightSteps-1}

def pairBackwardValue (P : V→FiniteLaw V) (f : V→V→ℝ) (C : PairArms V) : ℝ :=
  ∑ x,∑ y,targetReach P x C.leftSteps C.left*targetReach P y C.rightSteps C.right*f x y

theorem targetReach_probability_sum (P : V→FiniteLaw V) (s : ℕ) (x : V) :
    (∑ y,targetReach P y s x)=1 := by
  induction s generalizing x with
  | zero =>
    classical
    have h : (univ : Finset V).filter (fun y=>x=y)={x} := by ext y; simp [eq_comm]
    simp only [targetReach]
    rw [←sum_filter,h,sum_singleton]
  | succ s ih =>
    simp only [targetReach,pathMean]
    rw [sum_comm]
    simp only [←mul_sum,ih,mul_one,(P x).total]

theorem pairBackwardValue_abs (P : V→FiniteLaw V) (f : V→V→ℝ) (C : PairArms V)
    (B : ℝ) (hF : ∀ x y,|f x y|≤B) : |pairBackwardValue P f C|≤B := by
  unfold pairBackwardValue
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _≤∑ x,∑ y,(targetReach P x C.leftSteps C.left*targetReach P y C.rightSteps C.right)*B := by
      apply sum_le_sum
      intro x _
      refine (abs_sum_le_sum_abs _ _).trans ?_
      apply sum_le_sum
      intro y _
      have h : 0≤targetReach P x C.leftSteps C.left*targetReach P y C.rightSteps C.right :=
        mul_nonneg (targetReach_nonnegative ..) (targetReach_nonnegative ..)
      rw [abs_mul,abs_of_nonneg h]
      exact mul_le_mul_of_nonneg_left (hF x y) h
    _=_ := by simp only [mul_assoc,←mul_sum,←sum_mul,targetReach_probability_sum,one_mul]

theorem pairBackwardValue_reveal_left_exact (P : V→FiniteLaw V) (f : V→V→ℝ)
    (C : PairArms V) (h : C.leftSteps>0) :
    pathMean (P C.left) (fun x=>pairBackwardValue P f (C.reveal (some false) x))=
      pairBackwardValue P f C := by
  obtain ⟨u,v,_|s,t⟩ := C
  · simp at h
  simp only [pairBackwardValue,PairArms.reveal,Nat.succ_sub_one,pathMean]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  simp only [targetReach,pathMean,sum_mul,mul_assoc]

theorem pairBackwardValue_reveal_right_exact (P : V→FiniteLaw V) (f : V→V→ℝ)
    (C : PairArms V) (h : C.rightSteps>0) :
    pathMean (P C.right) (fun x=>pairBackwardValue P f (C.reveal (some true) x))=
      pairBackwardValue P f C := by
  obtain ⟨u,v,s,_|t⟩ := C
  · simp at h
  simp only [pairBackwardValue,PairArms.reveal,Nat.succ_sub_one,pathMean]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  simp only [targetReach,pathMean,sum_mul,mul_sum]
  apply sum_congr rfl
  intro z _
  ring

theorem pairBackwardValue_terminal (P : V→FiniteLaw V) (f : V→V→ℝ)
    (C : PairArms V) (h : C.remaining=0) :
    pairBackwardValue P f C=f C.left C.right := by
  classical
  obtain ⟨x,y,s,t⟩ := C
  have hst : s+t=0 := h
  have hs : s=0:= by omega
  have ht : t=0:= by omega
  subst s
  subst t
  have hx : (univ : Finset V).filter (fun z=>x=z)={x} := by ext z; simp [eq_comm]
  have hy : (univ : Finset V).filter (fun z=>y=z)={y} := by ext z; simp [eq_comm]
  unfold pairBackwardValue
  simp only [targetReach]
  calc
    _ = ∑ z,(if x=z then (1:ℝ) else 0)*f z y := by
      apply sum_congr rfl
      intro z _
      simp only [mul_ite,ite_mul,zero_mul,mul_zero,mul_one]
      rw [←sum_filter,hy,sum_singleton]
    _=_ := by
      simp only [ite_mul,one_mul,zero_mul]
      rw [←sum_filter,hx,sum_singleton]

theorem pairBackwardValue_physical_reveal
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hNeighbors : ∀ x,(neighbors G x).Nonempty)
    (f : V→V→ℝ) (B : ℝ) (hB : 0≤B) (hF : ∀ x y,|f x y|≤B)
    (C : PairArms V) (side : Bool)
    (hS : 0<(if side then C.rightSteps else C.leftSteps))
    (U H : Finset V) (hUH : (U\H).Nonempty)
    (D loss siblings : ℝ) (hD : 0<D)
    (hSub : U⊆neighbors G (if side then C.right else C.left))
    (hRoom : D≤((neighbors G (if side then C.right else C.left)).card:ℝ))
    (hLoss : ((neighbors G (if side then C.right else C.left)).card:ℝ)-(U.card:ℝ)≤loss)
    (hSiblings : (H.card:ℝ)≤siblings) :
    let P := ordinaryNeighborLaw G hNeighbors
    |pathMean (uniformRootLaw (U\H) hUH) (fun x=>pairBackwardValue P f (C.reveal (some side) x))-
      pairBackwardValue P f C|≤2*B*((loss+siblings)/D) := by
  let P := ordinaryNeighborLaw G hNeighbors
  cases side
  all_goals
    simp only [Bool.false_eq_true,ite_false,ite_true] at hS hSub hRoom hLoss
    dsimp only
  · rw [←pairBackwardValue_reveal_left_exact P f C hS]
    apply bounded_expectation_of_halfMassL1 _ _ _ _ _ hB (fun x=>pairBackwardValue_abs P f _ B hF)
    exact protected_child_step_after_earlier_siblings _ _ _ hSub hUH _ _ _ _ hD hRoom hLoss hSiblings
  · rw [←pairBackwardValue_reveal_right_exact P f C hS]
    apply bounded_expectation_of_halfMassL1 _ _ _ _ _ hB (fun x=>pairBackwardValue_abs P f _ B hF)
    exact protected_child_step_after_earlier_siblings _ _ _ hSub hUH _ _ _ _ hD hRoom hLoss hSiblings

#print axioms pairBackwardValue_physical_reveal
end
end JSP960.CriticalQuery.Predictable
