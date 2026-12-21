module

public import ERHistoryFixed
public import ERStockFactory
@[expose] public section

/-! A concrete choice at every cutoff. The finitely many cutoffs for
which a small fixed law is unavailable may use a dummy scalar. The
depth can vary independently of the cutoff. -/
noncomputable section
namespace Response.ERLower.WordKernel
open MeasureTheory Real Filter Response.ER Macro
open scoped Classical Topology

variable {k : ℕ} {d : ℝ} (hd : 0 < d) (hk : 2 ≤ k)

def SmallFixed (l : ℕ) (P : ER.Law) := Fixed hk hd P l ∧ wild P ≤ 1/((k:ℝ)-1)

def scalar (l : ℕ) :=
  if h : ∃ P : ER.Law, SmallFixed hd hk l P then Classical.choose h else hard

def chosen (D : ℕ → ℕ) (l : ℕ) := tree hk hd (scalar hd hk l) l (D l)

def population (D : ℕ → ℕ) := wordStock hd hk
  (fun l => (chosen hd hk D l).ν) (fun l => (chosen hd hk D l).U)
  (fun l => (chosen hd hk D l).build)

def reversal (D : ℕ → ℕ) := wordRev hd hk
  (fun l => (chosen hd hk D l).ν) (fun l => (chosen hd hk D l).U)
  (fun l => (chosen hd hk D l).build)

variable (size : 100000000000001 ≤ k) (hl : 129 ≤ log k)
  (hw : d ∈ Set.Icc (ER.left k) (ER.right k))

include size hl hw in
theorem scalar_fixed : ∀ᶠ l in atTop, SmallFixed hd hk l (scalar hd hk l) := by
  filter_upwards [eventual_fixed hd (by omega : 10000 ≤ k) (by linarith) hw] with l ok
  have he : ∃ P : ER.Law, SmallFixed hd hk l P := ok
  rw [scalar,dite_eq_left he]
  exact Classical.choose_spec he

include size hl hw in
theorem chosen_exact (D : ℕ → ℕ) :
    ∀ᶠ l in atTop, Exact hk hd (scalar hd hk l) (chosen hd hk D l) :=
  (scalar_fixed hd hk size hl hw).mono fun l h => tree_exact hk hd h.1 (D l)

include size hl hw in
theorem repair_of_tree [NeZero k] (D : ℕ → ℕ)
    (paid : MarkedSteps hd (reversal hd hk D) (population hd hk D)) : RawRepair k d := by
  have ok := chosen_exact hd hk size hl hw D
  refine repair_of_words hd hk (fun l => (chosen hd hk D l).ν) (fun l => (chosen hd hk D l).U)
    (fun l => (chosen hd hk D l).build) (soft_window size hl hw)
    (ok.mono fun _ h => h.2) ?_ paid
  filter_upwards [ok,scalar_fixed hd hk size hl hw] with l good low
  exact ⟨_,good.1,low.2⟩

#print axioms repair_of_tree
end Response.ERLower.WordKernel
