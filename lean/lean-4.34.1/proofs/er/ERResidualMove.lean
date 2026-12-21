module

public import ERResidualModulus
public import ERReportCommonOffer
@[expose] public section

/-! Uniform replacement of the multiplier before the actual offer.
No conditioning on a single location or division by its probability
appears in the bound. The observation and hidden spaces may vary. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool ReportFixed MeasureTheory
open scoped Classical Topology BoundedContinuousFunction

variable {A : Type} [Fintype A]
local instance : MeasurableSpace (Channel A) := borel _
local instance : BorelSpace (Channel A) := ⟨rfl⟩

open Response.ER.Pins
section
variable {I S L W U V O : Type} {rev : A → A} {h : ℕ}
  [Fintype I] [Fintype S] [Fintype W] [Fintype U] [Fintype V] [Fintype O]
  [Nonempty A] [Nonempty I] [Nonempty S]
  (M : SingleWindowData rev I S L W U V h)
  (K : W → Probe.Law O)

def paidGap (T : ℕ) [NeZero T] (g : C(Channel A,ℝ)) :=
  avg (pinHistory M T) fun a => avg (mix (pinBelief M a) K) fun o =>
    |g (uncentered M (pinBelief M a)) -
      g (uncentered M (Response.SATGraph.posterior (pinBelief M a) K o))|

end

theorem multiplier_move [Nonempty A] {d : ℝ} (hd : 0 < d) (l : ℕ) {C : ℝ} (hC : 0 < C)
    (g : C(Channel A,ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ n ≤ N d l i, ∀ {I S L W U V O : Type} {rev : A → A} {h : ℕ}
      [Fintype I] [Fintype S] [Fintype L] [Fintype W] [Fintype U] [Fintype V] [Fintype O]
      [Nonempty I] [Nonempty S] [NeZero (depths i)]
      (M : SingleWindowData rev I S L W U V h) (K : W → Probe.Law O) (ν : Probe.Law O),
      ∀ (_ : ∀ o, 0 < ν.w o) (_ : ∀ o w, (K w).w o ≤ ν.w o * C),
      (Fintype.card (S × A) : ℝ)/Fintype.card I ≤
        (Fintype.card (Slots (n*B l) × A) : ℝ)/reserveSlots l i →
      paidGap M K (depths i) g < ε := by
  filter_upwards [paid_modulus hd l hC g hε] with i step
  intro n hn I S L W U V O rev h _ _ _ _ _ _ _ _ _ _ M K ν hν hK bound
  let μ := paidCoupling M K ν hC hν hK (depths i)
  have drift (j : A →₀ ℕ) :
      (∫ x, |momentRead j x.1 - momentRead j x.2| ∂μ.val) ≤
        testSize j * (Fintype.card A * (C * Real.sqrt (Real.sqrt
          (((Fintype.card (Slots (n*B l) × A):ℝ)/reserveSlots l i) / depths i)))) := by
    refine (coupling_bound M K ν hC hν hK j (depths i)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (testSize_pos j).le
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply mul_le_mul_of_nonneg_left _ hC.le
    exact Real.sqrt_le_sqrt (Real.sqrt_le_sqrt
      (div_le_div_of_nonneg_right bound (Nat.cast_nonneg _)))
  have close := step n hn μ drift
  unfold μ at close
  rw [coupling_read] at close
  simp only [paid_relative_is_real_posterior] at close
  exact close

#print axioms multiplier_move
end Response.ERLower.Macro
