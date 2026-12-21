module

public import ERPoolIID
public import ERRequestLaw
@[expose] public section

/-! Socket counts decompose as sums of single-macro supplies and
two-ended request counts. The same formula handles a fixed point of reversal. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Real Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool
open scoped Classical Topology

variable {d : ℝ} {k l i : ℕ} {A : Type} [Fintype A] (rev : A → A)

def gives (s : A) (p : Z l × Tape l A k) : ℝ :=
  ∑ x, if (p.2 x).tag = s then (1:ℝ) else 0

def needs (s x : A) : ℝ :=
  ∑ b : Bool, if rev (if b then x else rev x) = s then (1:ℝ) else 0

omit [Fintype A] in
theorem stock_sum (s : A) (z : I d l i → Z l) (t : I d l i → Tape l A k) :
    ((Pairing.blank rev (tapeTag t)).stock s : ℝ) = ∑ j, gives s (z j,t j) := by
  unfold Pairing.stock Pairing.Supply
  rw [Fintype.card_subtype,card_filter]
  push_cast
  rw [← Equiv.sum_comp (slots d l i),Fintype.sum_prod_type]
  simp [Pairing.Hole,Pairing.blank,tapeTag,tapeRead,gives]

omit [Fintype A] in
theorem demand_sum {n : ℕ} (s : A) (a : Fin n → A) :
    (Pairing.demand rev (Pairing.asks rev a) s : ℝ) = ∑ j, needs rev s (a j) := by
  unfold Pairing.demand Pairing.Requests
  rw [Fintype.card_subtype,card_filter]
  push_cast
  rw [Fintype.sum_prod_type]
  simp [needs,Pairing.asks]

end Response.ERLower.Macro
