module

public import Response.ER.Within
public import Response.ER.Paired
@[expose] public section
open Equiv Finset Real Response.Regular
noncomputable section
namespace Response.ER.Profile
open Probe
variable {V A D I P : Type} [Fintype V] [DecidableEq V]
  [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
  [Fintype I] [DecidableEq I] [Fintype P] [DecidableEq P]

def assignments (a : V → A) (degree : A → D) (port : (V → A) → I × Bool → P)
    (τ : P → P) (σ : Perm (I × Bool)) :=
  ∑ w : V → A, if histogram w = histogram a ∧ degree ∘ w = degree ∘ a then
    fit τ (port w ∘ σ) else 0

def expected (a : V → A) (degree : A → D) (port : (V → A) → I × Bool → P)
    (τ : P → P) :=
  (∑ σ, assignments a degree port τ σ) / (Fintype.card (Perm (I × Bool)):ℝ)

omit [Fintype P] [Fintype D] in
theorem factor (a : V → A) (degree : A → D) (port : (V → A) → I × Bool → P)
    (τ : P → P)
    (hp : ∀ w, histogram w = histogram a → degree ∘ w = degree ∘ a →
      histogram (port w) = histogram (port a)) :
    expected a degree port τ =
      within (degree ∘ a) degree (histogram a) * matching τ (port a) := by
  simp only [expected,assignments]
  rw [sum_comm,Finset.sum_div,within,sum_mul]
  apply sum_congr rfl
  intro w _
  by_cases h : histogram w = histogram a ∧ degree ∘ w = degree ∘ a
  · obtain ⟨equi,hequi⟩ := same_counts (hp w h.1 h.2).symm
    simp only [h,and_self,ite_true,one_mul,matching,← hequi]
    congr 1
    exact Equiv.sum_comp (Equiv.mulLeft equi) (fun σ : Perm (I × Bool) => fit τ (port a ∘ σ))
  simp [h]

omit [Fintype A] [Fintype D] [Fintype P] [DecidableEq V] [DecidableEq D] [DecidableEq I] in
theorem local_counts (a : V → A) (degree : A → D) (port : (V → A) → I × Bool → P)
    (row : A → P → ℕ)
    (hrow : ∀ w, degree ∘ w = degree ∘ a → ∀ x,
      histogram (port w) x = ∑ v, row (w v) x) :
    ∀ w, histogram w = histogram a → degree ∘ w = degree ∘ a →
      histogram (port w) = histogram (port a) := by
  intro w hw hd
  obtain ⟨equi,hequi⟩ := same_counts hw.symm
  funext x
  rw [hrow w hd,hrow a rfl,← hequi]
  exact Equiv.sum_comp equi (fun v => row (a v) x)

theorem profile (a : V → A) (degree : A → D) (port : (V → A) → I × Bool → P)
    (τ : P → P) (p : Probe.Law A) (q : Probe.Law D) (s : Probe.Law P)
    (hp : Typical V p (histogram a)) (hq : Typical V q (histogram (degree ∘ a)))
    (hs : Typical (I × Bool) s (histogram (port a)))
    (ht : Function.Involutive τ) (hr : ∀ x, s.w (τ x) = s.w x)
    (row : A → P → ℕ)
    (hrow : ∀ w, degree ∘ w = degree ∘ a → ∀ x,
      histogram (port w) x = ∑ v, row (w v) x) :
    let n := (Fintype.card V:ℝ)
    let m := (Fintype.card I:ℝ)
    let Z := expected a degree port τ
    let R := n*(entropy p - entropy q) - m*entropy s
    Z ≤ (n+1)^Fintype.card D * (2*m+1)^Fintype.card P * exp R ∧
      ∀ u, Typical I s u →
        exp R ≤ (n+1)^Fintype.card A * (m+1)^Fintype.card P * Z := by
  obtain ⟨hl,hu⟩ := within_bounds a degree p q hp hq
  obtain ⟨hl',hu'⟩ := match_bounds s τ ht hr (port a) hs
  dsimp only
  rw [factor a degree port τ (local_counts _ _ _ row hrow),sub_eq_add_neg
    (_ * (entropy p - entropy q)),← neg_mul,exp_add]
  constructor
  · apply (mul_le_mul hu hl' (matching_nonneg _ _) (by positivity)).trans_eq
    ring
  intro u he
  apply (mul_le_mul hl (hu' u he) (exp_pos _).le
    (mul_nonneg (by positivity) (within_nonneg _ _ _))).trans_eq
  ring
end Response.ER.Profile
