module

public import ERPrefixPrice
@[expose] public section

/-! Isolate the actual physical comparison and the price of the
new degree. Both use the same prefix and ordered port layout. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool
open scoped Classical Topology

variable {d : ℝ} {k : ℕ} {C : ℕ → Type} [∀ l, Fintype (C l)]
    (hd : 0 < d) (rev : ∀ l, C l → C l) (P : ∀ l, Stars l (C l) k)

def Billing :=
  ∀ ε > 0, ∀ᶠ l in atTop, ∃ p₀ : ℝ, ∃ h₀ : 0 < p₀,
    ∃ hp₀ : ∀ a, p₀ ≤ (marginal hd (P l)).w a, ∀ᶠ i in atTop,
      ∀ n : ℕ, ∀ lo : start (B l) (earlyPairs l i) ≤ n, n < N d l i →
        ∀ b : LateRow hd (P l) (rev l) i n,
          b.prefixBill lo h₀ hp₀ ≤ (depths i:ℝ)*(ε*B l)

def freshGap (l i n : ℕ) (b : LateRow hd (P l) (rev l) i n)
    (lo : start (B l) (earlyPairs l i) ≤ n) (t : ℕ) :=
  b.prefixAdd lo t - entropy (withPins (tag hd l) (reports hd rev P l i)
    (publicPins hd (P l) (rev l) (hiddenPairs l i)) (n+1) t)

def Addition :=
  ∀ ε > 0, ∀ᶠ l in atTop, ∀ᶠ i in atTop,
    ∀ n : ℕ, ∀ lo : start (B l) (earlyPairs l i) ≤ n, n < N d l i →
      ∀ b : LateRow hd (P l) (rev l) i n,
        (∑ t ∈ range (depths i), freshGap hd rev P l i n b lo t) ≤
          (depths i:ℝ)*(ε*B l)

theorem marked_of_billing_addition (bill : Billing hd rev P) (fresh : Addition hd rev P) :
    MarkedSteps hd rev P := by
  intro ε he
  have pos : 0 < ε/4 := by positivity
  filter_upwards [bill _ pos,fresh _ pos] with l price add
  obtain ⟨p₀,h₀,hp₀,price⟩ := price
  have hb : 0 < (B l:ℝ) := by exact_mod_cast B_pos l
  have fine : 0 < ε/4*B l := by positivity
  let : Nonempty (C l) := by
    obtain ⟨a,_,_⟩ := exists_ne_zero_of_sum_ne_zero
      (show (∑ a, (marginal hd (P l)).w a) ≠ 0 by rw [Probe.Law.total]; norm_num)
    exact ⟨a⟩
  filter_upwards [price,add,clip_cost hd l (marginal hd (P l)) h₀ hp₀ fine,
    stitch_vanish hd l (C l) fine] with i pay grow clip stitch
  intro n lo hi b
  let := b.coordinates
  let := reserve_ne l i
  let j : Z l := 0
  let u := tapes (P l) j
  let a := b.shorter (suffix_size lo)
  let e := SingleStage.lastEdges (splitEdges (suffix_size lo))
  let cost := fun t => a.trial.repairEntropy u starTags (portLayout l) t +
    entropy (tag hd l) - b.prefixAdd lo t
  have mid : (∑ t ∈ range (depths i), cost t) ≤ b.prefixBill lo h₀ hp₀ +
      (depths i:ℝ)*(ε/4*B l) :=
    clip n hi.le a.trial starTags (portLayout l) (tag hd l) (tapes (P l)) (b.prefix_near lo) j
  refine ⟨e,le_trans (b:=∑ t ∈ range (depths i),
    (cost t + freshGap hd rev P l i n b lo t + ε/4*B l)) (sum_le_sum fun t ht => ?_) ?_⟩
  · have cmp : entropy (b.marked t e) ≤
        a.trial.repairEntropy u starTags (portLayout l) t + ε/4*B l :=
      (b.packet_le u starTags (portLayout l) (suffix_size lo) t (speed_pos i).le).trans
        (add_le_add le_rfl (stitch n lo hi t ht))
    unfold cost markedStep freshGap
    linarith only [cmp]
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  linarith only [mid,pay n lo hi b,grow n lo hi b]

#print axioms marked_of_billing_addition
end Response.ERLower.Macro
