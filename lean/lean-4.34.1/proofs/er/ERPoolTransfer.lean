module

public import ERPoolMean
public import ERPoolLegal
@[expose] public section

/-! No spatial convergence hypothesis remains after the matching
estimate and iid concentration. The final finite test is an incidence
matrix calculation on a single macro. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Real Response.ER Response.ER.Profile Response.ER.Probe PortPool
open scoped Classical Topology

variable {d : ℝ} {k : ℕ} (hd : 0 < d) (H : ℕ → ℕ → ℕ)
    {A : ℕ → Type} [∀ l, Fintype (A l)] (rev : ∀ l, A l → A l)
    (κ : ∀ l, Z l → Probe.Law (Tape l (A l) k))
    {R : ℕ → ℕ → Type} [∀ l i, Fintype (R l i)] (req : ∀ l i, Probe.Law (R l i))
    (shuffle : ∀ l i, (Slots (M d l i) → A l) → R l i → Probe.Law (Shuffle (M d l i)))

def finiteTest (l i r : ℕ) :=
  withDraws hd (κ l) (req l i) i (fun z p =>
    sheetTest (d:=d) (K:=fun _ => l) (i:=i) z
      (tapeSheet (shuffle l i) p.1 p.2) (rev l) (H l i) r)

set_option maxHeartbeats 600000 in
theorem finiteTest_bound (l i r : ℕ) (send : A l → Option (Fin k))
    (hon : honest (rev l) send (κ l)) :
    finiteTest hd H rev κ req shuffle l i r ≤ errorProb κ req shuffle hd H rev l i +
      withDraws hd (κ l) (req l i) i (fun z p => independent (names z)
        (fun x => (tapeRead p.1 x).incoming) (tapeTag p.1) (rev l) r) := by
  unfold finiteTest withDraws errorProb
  rw [← Probe.add]
  apply Probe.mono
  intro z
  rw [← Probe.add]
  apply sum_le_sum
  intro p _
  by_cases hp : (draws (κ l) (req l i) z).w p = 0
  · simp [hp]
  apply mul_le_mul_of_nonneg_left _ ((draws (κ l) (req l i) z).nonneg p)
  dsimp only
  by_cases good : feasible (H l i) (rev l) (tapeTag p.1) (shuffle l i (tapeTag p.1) p.2)
  · have ok := ready_of_feasible (rev l) send (κ l) (req l i) (shuffle l i)
      hon z p hp (H l i) good
    rw [sheetTest,ite_eq_left ok,ite_eq_left good,zero_add]
    exact min_le_right _ _
  rw [ite_eq_right good]
  have nn : 0 ≤ independent (names z) (fun x => (tapeRead p.1 x).incoming)
      (tapeTag p.1) (rev l) r :=
    div_nonneg (sum_nonneg fun x _ => power_nonneg _ _ _ _ le_rfl _ x) (Nat.cast_nonneg _)
  refine le_trans ?_ (le_add_of_nonneg_right nn)
  unfold sheetTest
  split
  · exact min_le_left _ _
  exact le_rfl

def MatrixDecay :=
  ∀ ε > 0, ∃ r : ℕ, ∀ᶠ l in atTop, ∃ v : ℕ → Mark (A l) k → ℝ,
    (∀ s, v 0 s = 1) ∧ centered hd (κ l) (rev l) v ∧
      avg (joint hd (κ l)) (rootValue v r) / (B l:ℝ) ≤ ε

theorem finite_decay (hr : ∀ l, Function.Involutive (rev l))
    (send : ∀ l, A l → Option (Fin k)) (hon : ∀ᶠ l in atTop, honest (rev l) (send l) (κ l))
    (fail : RareFailure κ req shuffle hd H rev) (test : MatrixDecay hd rev κ) :
    ∀ ε > 0, ∃ r : ℕ, ∀ᶠ l in atTop, ∀ᶠ i in atTop, finiteTest hd H rev κ req shuffle l i r ≤ ε := by
  intro ε he
  obtain ⟨r,h⟩ := test (ε/2) (half_pos he)
  refine ⟨r,?_⟩
  filter_upwards [h,hon,fail] with l hl ok no
  obtain ⟨v,start,hv,small⟩ := hl
  have lim := no.add (mean_limit hd l (avg (joint hd (κ l)) (rootValue v r))
    (noise hd (κ l) (rev l) v r))
  rw [zero_add] at lim
  filter_upwards [lim.eventually (gt_mem_nhds (small.trans_lt (half_lt_self he)))] with i hi
  exact (finiteTest_bound hd H rev κ req shuffle l i r (send l) ok).trans
    ((add_le_add le_rfl (independent_mean hd (κ l) (rev l) v (hr l) start hv
      (req l i) i r)).trans hi.le)

theorem decay_of_matrix (hr : ∀ l, Function.Involutive (rev l))
    {a : ℝ} (ha : 1/2 ≤ a) (lt : a < 1)
    (reserve : ∀ᶠ l in atTop, ∀ᶠ i in atTop, (H l i:ℝ) ≤ (host i:ℝ)^a)
    (send : ∀ l, A l → Option (Fin k)) (hon : ∀ᶠ l in atTop, honest (rev l) (send l) (κ l))
    (fail : RareFailure κ req shuffle hd H rev) (test : MatrixDecay hd rev κ) :
    Decay hd H (markedLaw κ req shuffle) :=
  decay_of_pool hd H rev
    (X:=fun l i _ => (I d l i → Tape l (A l) k) × R l i)
    (fun l i => draws (κ l) (req l i)) (fun l i _ x => tapeSheet (shuffle l i) x.1 x.2)
    hr ha lt reserve (finite_decay hd H rev κ req shuffle hr send hon fail test)

#print axioms decay_of_matrix
end Response.ERLower.Macro
