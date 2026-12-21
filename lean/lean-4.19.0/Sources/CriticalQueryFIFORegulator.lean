module

public import CriticalQueryTrueFIFOTranscript
public import CriticalQueryPerronSmoothing
@[expose] public section

/-!
# Actual Perron queue weight and the finite root regulator
No assumption on independence or offspring law enters the regulator
bound. Real roots are added only at an empty queue. The coarse root
count can be bootstrapped using a sharper lower signed depletion
estimate, without controlling triple overlap in that bound.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO
noncomputable section
variable {V : Type*} [DecidableEq V]

def queueWeight (φ : V→ℝ) (T : LiveState V) : ℝ :=
  weight φ (active T.queue)

theorem queueWeight_pop (G : SimpleGraph V) [DecidableRel G.Adj] (φ : V→ℝ)
    (T : LiveState V) (x : V) (rest born : List V) (h : T.queue.current=x::rest) :
    queueWeight φ (actualPop G T x born) =
      queueWeight φ T+weight φ born-φ x := by
  have hh : active T.queue=x::(rest++T.queue.next) := by simp [active,h]
  have hP : active (actualPop G T x born).queue=(rest++T.queue.next)++born := by
    change active (afterPop T.queue born) = _
    rw [fifo_exact_pop _ _ (by simp [h]),hh]
    rfl
  unfold queueWeight
  rw [hh,hP,weight_append]
  simp only [weight,List.map_cons,List.sum_cons]
  ring

theorem queueWeight_restart (φ : V→ℝ) (T : LiveState V) (x : V) :
    queueWeight φ (actualRestart T x)=φ x := by
  simp [queueWeight,actualRestart,fifo_exact_restart,weight]

/-- The right endpoint is the pathwise reflection of X up to one root
jump. This remains valid even if the root count itself is still crude. -/
theorem regulator_upper (X L : ℕ→ℝ) (B W : ℝ)
    (hX : ∀ i, -W≤X i) (hB : 0≤B) (hW : 0≤W)
    (hInit : L 0=0)
    (hstep : ∀ i, L (i+1)=L i ∨
      (X i+L i=0 ∧ L (i+1)≤L i+B)) (i : ℕ) :
    L i≤W+B := by
  induction i with
  | zero => rw [hInit]; positivity
  | succ i ih =>
    rcases hstep i with same | jump
    · exact same ▸ ih
    · linarith [jump.1,jump.2,hX i]

theorem root_count_from_regulator (X L : ℕ→ℝ) (K : ℕ→ℕ)
    (B W g : ℝ) (hg : 0<g)
    (hX : ∀ i, -W≤X i) (hB : 0≤B) (hW : 0≤W)
    (hInit : L 0=0) (hK0 : K 0=0)
    (hstep : ∀ i, (L (i+1)=L i ∧ K (i+1)=K i) ∨
      (X i+L i=0 ∧ L i+g≤L (i+1) ∧ L (i+1)≤L i+B ∧ K (i+1)=K i+1)) (i : ℕ) :
    (K i:ℝ) ≤ (W+B)/g := by
  have hK (i : ℕ) : g*(K i:ℝ)≤L i := by
    induction i with
    | zero => simp [hInit,hK0]
    | succ j ih =>
      rcases hstep j with hh | hh
      · simpa only [hh.1,hh.2] using ih
      · rw [hh.2.2.2,Nat.cast_add,Nat.cast_one,mul_add,mul_one]
        linarith [hh.2.1]
  apply (le_div_iff₀ hg).mpr
  rw [mul_comm]
  apply (hK i).trans
  exact regulator_upper X L B W hX hB hW hInit
    (fun j => (hstep j).imp And.left (fun h => ⟨h.1,h.2.2.1⟩)) i

/-- A single-sided control on net drift is already enough for queue
width: after the last restart, use the increment relative to that
start, never the lower bound that is needed to count roots. -/
theorem queue_width_one_sided (X L : ℕ→ℝ) (B W : ℝ)
    (hB : 0≤B)
    (hInit : L 0=0) (hX0 : X 0≤0)
    (hX : ∀ i j, i≤j → X j-X i≤W)
    (hstep : ∀ i, L (i+1)=L i ∨ (X i+L i=0 ∧ L (i+1)≤L i+B)) (i : ℕ) :
    X i+L i≤W+B := by
  have hlast (i : ℕ) : L i=0 ∨ ∃ j < i, L i≤B-X j := by
    induction i with
    | zero => exact Or.inl hInit
    | succ k ih =>
      rcases hstep k with hSame | hNew
      · rw [hSame]
        exact ih.imp id (fun ⟨j,hj,hL⟩ => ⟨j,hj.trans (Nat.lt_succ_self _),hL⟩)
      · exact Or.inr ⟨k,Nat.lt_succ_self _,by linarith[hNew.1,hNew.2]⟩
  rcases hlast i with hL | ⟨j,hj,hL⟩
  · rw [hL,add_zero]
    linarith [hX 0 i (Nat.zero_le _)]
  · linarith [hX j i hj.le]

#print axioms queueWeight_pop
#print axioms root_count_from_regulator
#print axioms queue_width_one_sided
end
end JSP960.CriticalQuery.FixedSample
