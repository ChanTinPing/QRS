module

public import ZigzagTransIndependent
public import ZigzagRepairNextCompletion
public import ZigzagMarkCubic
@[expose] public section

/-! Complete the Bernoulli lower estimate with the actual bad-
completion bound. The normalizer uses the exact finite denominator
x². Its difference from x(x−1) is charged separately. -/
open Finset Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue
variable {n b k : ℕ} {Y : Finset (Label n b)} {E F : ER.Edges n}
  {X : Graph n} {w : Graph n → ℝ}


open Hazard Slots
variable {V S D : Block n} {P : Finset (Block n)} {H : ER.Edges n}
  {τ σ : Equiv.Perm V} {m : ℕ}

variable {M R : ℕ} {d : ℝ}

def mean (V : Block n) (P : Finset (Block n)) (H : ER.Edges n) :=
  ((H.card*(2*(internal P).card) : ℕ):ℝ) * markOdds V.card

def lowerLoss (x L R : ℕ) (D : ℝ) :=
  markLoss x L R D + L*(markOdds x)^2

theorem exp_mass (x L : ℕ) :
    (1-L*(markOdds x)^2)*exp (L*markOdds x) ≤ (1+markOdds x)^L := by
  let p := markOdds x
  have nn : 0 ≤ p := by unfold p markOdds; positivity
  have lg := (abs_le.mp (log_near_one (show 1 ≤ 1+p by linarith))).1
  rw [add_sub_cancel_left] at lg
  have lg' := mul_le_mul_of_nonneg_left lg (Nat.cast_nonneg (α := ℝ) L)
  have hp : 0 < 1+p := by positivity
  calc
    _ ≤ exp (-(L:ℝ)*p^2)*exp (L*p) :=
      mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp (-(L:ℝ)*p^2)]) (exp_pos _).le
    _ ≤ exp (L*log (1+p)) := by rw [← exp_add]; exact exp_le_exp.mpr (by linarith)
    _ = _ := by rw [exp_natCast_mul,exp_log hp]

theorem actual_completion (hp : P ∈ parts V b k) (hv : H ⊆ inside V) (hd : Degree H d)
    (dn : 0 ≤ d) (hr : 2*R < V.card) (hm : 0 < M)
    {ε : ℝ} (fee : ∀ s ≤ 2*R, finishError b k s H.card (V.card-s) M d ≤ ε) :
    completionGood V P H M R ε := by
  intro S sv hs τ sparse
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left (fee S.card hs) _)
    (by positivity)).trans (completion_lower hp hv sv τ sparse hd dn (by omega) hm)

theorem weight_lower (hp : P ∈ parts V b k) (hv : H ⊆ inside V) (hd : Degree H d)
    (dn : 0 ≤ d) (hr : 2*R < V.card) (hm : 0 < M)
    {ε : ℝ} (es : ε ≤ 1)
    (fee : ∀ s ≤ 2*R, finishError b k s H.card (V.card-s) M d ≤ ε)
    (loss : lowerLoss V.card (H.card*(2*(internal P).card)) R (degreeBound b P H d) ≤ ε) :
    (1-2*ε) * V.card.factorial * exp (mean V P H) ≤ weightSum V P H M := by
  let x := V.card
  let L := H.card*(2*(internal P).card)
  let D := degreeBound b P H d
  let z := markLoss x L R D
  let y := L*(markOdds x)^2
  have pD : 0 ≤ D := by unfold D degreeBound; positivity
  have nz : 0 ≤ z := by unfold z markLoss markOdds; positivity
  have ny : 0 ≤ y := by unfold y; positivity
  have lo : z+y ≤ ε := loss
  have sz : 0 ≤ 1-z := by linarith
  have h : 1-2*ε ≤ (1-ε)*((1-y)*(1-z)) := by
    have p : 1-ε ≤ (1-y)*(1-z) := by nlinarith
    nlinarith only [sq_nonneg ε,mul_le_mul_of_nonneg_left p (sub_nonneg.mpr es)]
  have c := actual_completion hp hv hd dn hr hm fee
  have hc := independent_marks hp hv (by omega) es hd c
  refine le_trans ?_ hc
  have px : 0 ≤ (x.factorial:ℝ) := by positivity
  have m := mul_le_mul_of_nonneg_right (exp_mass x L) sz
  refine le_trans ?_ (mul_le_mul_of_nonneg_left m (mul_nonneg (sub_nonneg.mpr es) px))
  have eq : mean V P H = L*markOdds x := rfl
  rw [eq]
  calc
    _ ≤ (1-ε)*((1-y)*(1-z))*x.factorial*exp (L*markOdds x) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h px) (exp_pos _).le
    _ = _ := by unfold y; ring
#print axioms weight_lower

end Response.Zigzag.Replica.FibreRepair.Transition
end
