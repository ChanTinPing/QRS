module

public import RegularScreen
public import RegularSockets
@[expose] public section

/-! Project a screened ensemble with a distinguished assignment onto
its actual pairing. The two-assignment estimate only uses an upper bound. -/
open Filter Real Finset
open scoped Classical Topology
noncomputable section
namespace Response.Regular.PairingLimit


structure Ensemble where
  Sample : ℕ → Type
  finite : ∀ n, Fintype (Sample n)
  weight : (n : ℕ) → Sample n → ℝ
  nonneg : ∀ n ω, 0 ≤ weight n ω
  count : (n : ℕ) → Sample n → ℕ → ℕ
  keep : (n : ℕ) → Sample n → Prop
  clear : ∀ n ω, keep n ω → ∀ i, count n ω i = 0

attribute [instance] Ensemble.finite

namespace Ensemble
variable (E : Ensemble) {l : Filter ℕ}

def kept (n : ℕ) (ω : E.Sample n) := if E.keep n ω then E.weight n ω else 0

def Tail (l : Filter ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ J : ℕ in atTop, ∀ᶠ n in l,
    (∑ ω, if (∀ i < J, E.count n ω i = 0) ∧ ¬E.keep n ω then E.weight n ω else 0) < ε

def Moments (b : ℕ → ℝ) (l : Filter ℕ) : Prop :=
  ∀ J : ℕ, FactorialLimits E.weight (fun n ω (i : Fin J) => E.count n ω i)
    (fun i : Fin J => b i) l

variable {d : ℕ} (project : (n : ℕ) → E.Sample n → Config d n)
    (X : (m n : ℕ) → Config d n → Fin m → ℕ)

/-- Before screening, count allowed cycles separately from banned cycles.
Only on retained samples do allowed counts agree with the total counts
of the projected pairing. -/
def Joint (r b : ℕ → ℝ) (l : Filter ℕ) : Prop :=
  ∀ m : ℕ, ∃ U : (n : ℕ) → E.Sample n → Fin m → ℕ,
    (∀ᶠ n in l, ∀ ω, E.keep n ω → U n ω = X m n (project n ω)) ∧
    ∀ J : ℕ, FactorialLimits E.weight
      (fun n ω => Sum.elim (U n ω) (fun i : Fin J => E.count n ω i))
      (Sum.elim (firstN r m) (fun i : Fin J => b i)) l

def fibre (n : ℕ) (σ : Config d n) := ∑ ω, if project n ω = σ then E.kept n ω else 0

theorem biased_limit {r b : ℕ → ℝ} {A : ℝ} (hb : HasSum b A)
    (mom : E.Joint project X r b l) (tail : E.Tail l)
    (w Y : (n : ℕ) → Config d n → ℝ) (C : ℝ)
    (count : ∀ᶠ n in l, ∀ σ, w n σ * Y n σ = C * E.fibre project n σ)
    (m : ℕ) (x : Fin m → ℕ) :
    Tendsto (fun n => biased (w n) (Y n) (X m n) x) l
      (𝓝 (C * exp (-A) * atom (firstN r m) x)) := by
  obtain ⟨U,agree,joint⟩ := mom m
  have hu := screen_limit E.weight E.nonneg U E.count E.keep
    (firstN r m) b hb joint E.clear tail x
  have h : Tendsto (fun n => cell (fun ω => if E.keep n ω then E.weight n ω else 0)
      (fun ω => X m n (project n ω)) x) l (𝓝 (exp (-A) * atom (firstN r m) x)) := by
    refine hu.congr' ?_
    filter_upwards [agree] with n hn
    refine sum_congr rfl fun ω _ => ?_
    by_cases hw : E.keep n ω
    · rw [hn ω hw]
    · simp [hw]
  rw [mul_assoc]
  refine (h.const_mul C).congr' ?_
  filter_upwards [count] with n hn
  unfold biased cell
  simp_rw [hn]
  have step (σ : Config d n) :
      (if X m n σ = x then C * E.fibre project n σ else 0) =
      ∑ ω, if project n ω = σ then (if X m n (project n ω) = x then C * E.kept n ω else 0) else 0 := by
    unfold fibre
    by_cases h : X m n σ = x
    · rw [ite_eq_left h, mul_sum]
      apply sum_congr rfl
      intro ω _
      by_cases hσ : project n ω = σ <;> simp [hσ, h]
    · rw [ite_eq_right h]
      symm
      apply sum_eq_zero
      intro ω _
      by_cases hσ : project n ω = σ <;> simp [hσ, h]
  simp_rw [step]
  rw [sum_comm]
  simp [kept, mul_sum]

theorem second_upper {b : ℕ → ℝ} {B : ℝ} (hb : HasSum b B)
    (mom : E.Moments b l) {C : ℝ} (hc : 0 < C) (err : ℕ → ℝ) (he : Tendsto err l (𝓝 0))
    (w Y : (n : ℕ) → Config d n → ℝ)
    (bound : ∀ᶠ n in l, second (w n) (Y n) ≤ C * (∑ ω, E.kept n ω) + err n) :
    ∀ z > C * exp (-B), ∀ᶠ n in l, second (w n) (Y n) < z := by
  intro z hz
  obtain ⟨u,hu,hu'⟩ := exists_between hz
  have h := screen_upper E.weight E.nonneg E.count E.keep b hb mom E.clear (u/C)
    ((lt_div_iff₀' hc).mpr hu)
  filter_upwards [bound, h, he.eventually (gt_mem_nhds (sub_pos.mpr hu'))] with n hn h₁ h₂
  exact hn.trans_lt ((add_lt_add ((lt_div_iff₀' hc).mp h₁) h₂).trans_eq (add_sub_cancel _ _))

end Ensemble
#print axioms Ensemble.biased_limit
#print axioms Ensemble.second_upper
end Response.Regular.PairingLimit
