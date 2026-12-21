module

public import ERGraphFee
public import ERGraphPrice
public import ERStarHistory
@[expose] public section

/-! The symmetric whole-list guard removes the ordering term. The
remaining comparison only involves actual marked and enlarged outputs. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool
open scoped Classical Topology

variable {d : ℝ} {k : ℕ} {C : ℕ → Type} [∀ l, Fintype (C l)]
    (hd : 0 < d) (rev : ∀ l, C l → C l) (P : ∀ l, Stars l (C l) k)

def markedStep (l i n : ℕ)
    (b : Buffer hd (P l) (rev l) n (n*B l-hiddenPairs l i) (hiddenPairs l i) (radius i))
    (e : Fin (B l) ↪ Fin (n*B l-hiddenPairs l i)) (t : ℕ) :=
  entropy (b.marked t e) + entropy (tag hd l) -
    entropy (withPins (tag hd l) (reports hd rev P l i)
      (publicPins hd (P l) (rev l) (hiddenPairs l i)) (n+1) t)

def MarkedSteps :=
  ∀ ε > 0, ∀ᶠ l in atTop, ∀ᶠ i in atTop,
    ∀ n : ℕ, start (B l) (earlyPairs l i) ≤ n → n < N d l i →
      ∀ b, ∃ e, (∑ t ∈ range (depths i), markedStep hd rev P l i n b e t) ≤
        (depths i:ℝ)*(ε*B l)

theorem steps_of_marked (paid : MarkedSteps hd rev P) : Steps hd rev P := by
  intro ε he
  filter_upwards [paid (ε/2) (half_pos he)] with l pay
  have pos : 0 < (B l:ℝ) := by exact_mod_cast B_pos l
  filter_upwards [pay,fee_small hd l (C l),(guardAllowance_zero (C l)).eventually
    (gt_mem_nhds (show (0:ℝ) < ε/2*B l by positivity))] with i read fee tiny
  intro n lo hi b
  obtain ⟨e,price⟩ := read n lo hi b
  have size := (start_bounds (h:=earlyPairs l i) (B_pos l)).1.trans (Nat.mul_le_mul_right _ lo)
  have hearly := (window_sizes l i).1
  have hb := B_pos l
  have lt : hiddenPairs l i < n*B l := by omega
  unfold stepCost
  refine le_trans (b:=∑ t ∈ range (depths i), (markedStep hd rev P l i n b e t +
    ε/2*B l)) (sum_le_sum fun t ht => ?_) ?_
  · have a := (b.mark_le t e (speed_pos i).le).trans (add_le_add le_rfl
      ((fee n t hi.le (mem_range.mp ht) lt).trans tiny.le))
    unfold pinnedIncrement markedStep reports
    unfold starStage at a
    linarith only [a]
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  linarith only [price]

#print axioms steps_of_marked
end Response.ERLower.Macro
