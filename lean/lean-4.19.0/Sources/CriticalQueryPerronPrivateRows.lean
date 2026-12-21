module

public import CriticalQueryPerronSmoothing
@[expose] public section

/-!
# True host point-to-point transition powers
These statements identify the unpruned occurrence first moment on a
fixed host. They do not take independence between different child arms
for granted. Off the Perron direction the host spectral input is stated
in the exact norm used by the proof.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset
variable {V : Type*} [Fintype V]
noncomputable section

def rowSeed [DecidableEq V] (y x : V) : ℝ := if x=y then 1 else 0

theorem hostStep_add_scaled (G : SimpleGraph V) [DecidableRel G.Adj] (p c : ℝ)
    (u v : V → ℝ) (x : V) :
    hostStep G p (fun z => u z+c*v z) x =
      hostStep G p u x+c * hostStep G p v x := by
  unfold hostStep
  rw [sum_add_distrib, ← mul_sum]
  ring

theorem hostIterate_split (G : SimpleGraph V) [DecidableRel G.Adj]
    (p ξ c : ℝ) (u φ : V → ℝ) (hφ : ∀ x, hostStep G p φ x = ξ*φ x) (s : ℕ) :
    (hostStep G p)^[s] (fun z => u z+c*φ z) =
      fun x => (hostStep G p)^[s] u x+c*ξ^s*φ x := by
  induction s with
  | zero => funext x; simp
  | succ s ih =>
    funext x
    simp only [Function.iterate_succ_apply']
    rw [ih,hostStep_add_scaled,hφ,pow_succ]
    ring

variable [DecidableEq V]

theorem dot_rowSeed (φ : V → ℝ) (y : V) : hostDot (rowSeed y) φ = φ y := by
  classical
  unfold hostDot rowSeed
  simp only [ite_mul,one_mul,zero_mul]
  simp

/-- The row delta minus its exact Perron projection has Euclidean norm at
most one. In particular the pointwise mixing error has no factor √n. -/
theorem rowResidual (φ : V → ℝ) (y : V) (hφ : 0 < hostDot φ φ) :
    let c := φ y/hostDot φ φ
    let u := fun x => rowSeed y x-c*φ x
    hostDot u φ = 0 ∧ euclid u ≤ 1 := by
  dsimp
  let N := hostDot φ φ
  let c := φ y/N
  change hostDot (fun x => rowSeed y x-c*φ x) φ = 0 ∧
    euclid (fun x => rowSeed y x-c*φ x) ≤ 1
  have hN : 0 < N := hφ
  have hdot : hostDot (fun x => rowSeed y x-c*φ x) φ = (φ y)-c*N := by
    calc
      _ = ∑ x, (rowSeed y x*φ x-c*(φ x*φ x)) := by
        unfold hostDot
        exact sum_congr rfl fun x _ => by dsimp; ring
      _ = _ := by
        rw [sum_sub_distrib, ← mul_sum]
        change hostDot (rowSeed y) φ-c*N = _
        rw [dot_rowSeed]
  have hc : c*N = φ y := div_mul_cancel₀ _ hN.ne'
  refine ⟨by rw [hdot,hc,sub_self], ?_⟩
  have hr : (∑ x, (rowSeed y x)^2) = 1 := by
    unfold rowSeed
    simp [apply_ite (fun z : ℝ => z^2)]
  have ht : (∑ x, (rowSeed y x-c*φ x)^2) = 1-2*c*φ y+c^2*N := by
    calc
      _ = ∑ x, ((rowSeed y x)^2 - (2*c)*(rowSeed y x*φ x) + c^2*(φ x*φ x)) := by
        exact sum_congr rfl fun x _ => by ring
      _ = _ := by
        rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,hr]
        change 1-2*c*hostDot (rowSeed y) φ+c^2*N = _
        rw [dot_rowSeed]
  unfold euclid
  have hc' : c*φ y = c^2*N := by rw [← hc]; ring
  rw [ht]
  have hup : 1-2*c*φ y+c^2*N ≤ 1 := by
    nlinarith [mul_nonneg (sq_nonneg c) hN.le]
  exact (Real.sqrt_le_sqrt hup).trans_eq Real.sqrt_one

/-- Exact point-to-point spectral error for all powers (including zero).
The calibrated Perron rank one term will multiply the real triple row sum. -/
theorem perron_row_error (G : SimpleGraph V) [DecidableRel G.Adj] (p ξ ω : ℝ)
    (φ : V → ℝ) (hN : 0 < hostDot φ φ) (hω : 0 ≤ ω)
    (hφ : ∀ x, hostStep G p φ x = ξ*φ x)
    (hcontract : ∀ h, hostDot h φ = 0 → euclid (hostStep G p h) ≤ ω*euclid h)
    (s : ℕ) (x y : V) :
    |(hostStep G p)^[s] (rowSeed y) x -
      (φ y/hostDot φ φ)*ξ^s*φ x| ≤ ω^s := by
  let c := φ y/hostDot φ φ
  let u := fun x => rowSeed y x-c*φ x
  have hrow : rowSeed y = fun x => u x+c*φ x := by
    funext x
    dsimp [u]
    ring
  have ⟨ho,hn⟩ : hostDot u φ = 0 ∧ euclid u ≤ 1 := rowResidual φ y hN
  change |(hostStep G p)^[s] (rowSeed y) x-c*ξ^s*φ x| ≤ _
  rw [hrow,hostIterate_split G p ξ c u φ hφ s]
  simp only [add_sub_cancel_right]
  exact (centered_iterates_uniform G p ξ ω φ u hω hφ ho hcontract s x).trans
    ((mul_le_mul_of_nonneg_left hn (pow_nonneg hω s)).trans_eq (mul_one _))

/-- Convenient long-arm uniform envelope. In applications
`ω^s≤ξ^s/N` is the fixed number of host mixing generations. -/
theorem perron_row_long_upper (G : SimpleGraph V) [DecidableRel G.Adj] (p ξ ω : ℝ)
    (φ : V → ℝ) (hN : 0 < hostDot φ φ) (hξ : 0 ≤ ξ) (hω : 0 ≤ ω)
    (hφ : ∀ x, hostStep G p φ x = ξ*φ x)
    (hcontract : ∀ h, hostDot h φ = 0 → euclid (hostStep G p h) ≤ ω*euclid h)
    (s : ℕ) (x y : V) (N : ℝ) (hN' : 0 < N) (hnorm : N ≤ hostDot φ φ)
    (hx : 0 ≤ φ x) (hX : φ x ≤ 2) (hY : φ y ≤ 2)
    (hmix : ω^s ≤ ξ^s/N) :
    (hostStep G p)^[s] (rowSeed y) x ≤ 5*ξ^s/N := by
  have he := perron_row_error G p ξ ω φ hN hω hφ hcontract s x y
  have h1 := (le_abs_self _).trans he
  have hp : φ y*φ x ≤ 4 := by nlinarith [mul_le_mul hY hX hx (by norm_num : (0:ℝ)≤2)]
  have hd : φ y*φ x/hostDot φ φ ≤ 4/N := by
    exact ((div_le_div_iff_of_pos_right hN).2 hp).trans
      (div_le_div_of_nonneg_left (by norm_num) hN' hnorm)
  have hf : (φ y/hostDot φ φ)*ξ^s*φ x ≤ 4*(ξ^s/N) := by
    calc
      _ = ξ^s*(φ y*φ x/hostDot φ φ) := by ring
      _ ≤ ξ^s*(4/N) := mul_le_mul_of_nonneg_left hd (pow_nonneg hξ _)
      _ = _ := by ring
  calc
    _ ≤ (φ y/hostDot φ φ)*ξ^s*φ x+ω^s := by
      exact (sub_le_iff_le_add.mp h1).trans_eq (add_comm _ _)
    _ ≤ 4*(ξ^s/N)+(ξ^s/N) := add_le_add hf hmix
    _ = _ := by ring

#print axioms perron_row_error
#print axioms perron_row_long_upper
end
end JSP960.CriticalQuery.FixedSample
