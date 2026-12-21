module

public import ERBandDepth
public import ERBandGuard
@[expose] public section

/-! Only the per-row comparison remains in the entropy criterion.
The degree tape, threshold, band, pin distribution and range of
pin depths are all fixed here. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool
open scoped Classical Topology

variable {d : ℝ} {k : ℕ} {C : ℕ → Type} [∀ l, Fintype (C l)]
    (hd : 0 < d) (rev : ∀ l, C l → C l) (P : ∀ l, Stars l (C l) k)

def stepCost (l i n : ℕ) :=
  ∑ t ∈ range (depths i), pinnedIncrement (tag hd l) (reports hd rev P l i)
    (publicPins hd (P l) (rev l) (hiddenPairs l i)) n t

def Steps :=
  ∀ ε > 0, ∀ᶠ l in atTop, ∀ᶠ i in atTop,
    ∀ n : ℕ, start (B l) (earlyPairs l i) ≤ n → n < N d l i →
      Buffer hd (P l) (rev l) n (n*B l-hiddenPairs l i) (hiddenPairs l i) (radius i) →
      stepCost hd rev P l i n ≤ (depths i:ℝ)*(ε*B l)

theorem late_of_steps (hr : ∀ l, Function.Involutive (rev l))
    (sym : ∀ᶠ l in atTop, ∀ a, supply hd (P l) (rev l a) = supply hd (P l) a)
    (pos : ∀ᶠ l in atTop, ∀ a, 0 < supply hd (P l) a)
    (steps : Steps hd rev P) : Late hd hiddenPairs (reports hd rev P) earlyPairs := by
  intro ε he
  filter_upwards [sym,pos,steps ε he] with l sy hp pay
  filter_upwards [terminal_cost hd (C l) l,late_buffer hd (P l) (rev l) (hr l) sy hp,pay]
    with i cost guard step
  exact ⟨publicPins hd (P l) (rev l) (hiddenPairs l i),depths i,(depth_bounds l i).1,cost,
    fun n lo hi => step n lo hi (guard n lo hi).1⟩

#print axioms late_of_steps
end Response.ERLower.Macro
