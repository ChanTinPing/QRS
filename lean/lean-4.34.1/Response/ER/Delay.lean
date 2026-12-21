module

public import Response.ER.Shift
@[expose] public section
open Finset Real
noncomputable section
namespace Response.ER.Delay
variable {X : Type} (T : Step X) (f : X → ℝ)

def H (u : ℕ) := ((T.L : Op X)^u) f

theorem H_step (u : ℕ) : H T f (u+1) = T.L (H T f u) := by
  rw [H,pow_succ',_root_.mul_apply_eq_comp]; rfl

theorem H_nonneg (hf : 0 ≤ f) (u : ℕ) : 0 ≤ H T f u := by
  simpa [H] using plain_mono T u hf

theorem H_le (hf : f ≤ 1) (u : ℕ) : H T f u ≤ 1 :=
  fun y => by simpa [H] using upper T le_rfl hf u y

theorem H_anti (hm : T.L f ≤ f) : Antitone (H T f) := by
  apply antitone_nat_of_succ_le
  intro u
  rw [H,pow_succ,_root_.mul_apply_eq_comp]
  exact plain_mono T u hm

abbrev Test (X : Type) := (X → ℝ) →ₗ[ℝ] ℝ

/-- The prefix functional includes failure on the full graph.
The argument of that functional depends only on the remaining base family. -/
def Controlled (x : X) (bad : ℕ → Test X) (M : ℕ) (p : ℝ) (A B : ℕ → ℝ) :=
  ∀ m < M, ∀ u ≤ M, ∀ g : X → ℝ, 0 ≤ g → g ≤ H T f u →
    (g = H T f u ∨ g = H T f u - H T f (u+1)) →
    bad m g ≤ A u * (weight T p ^ m) g x + B u * ((T.L : Op X)^m) (f-H T f u) x

theorem integrated (x : X) (bad : ℕ → Test X) {M : ℕ} {p : ℝ} (hp : 0 ≤ p)
    (A B : ℕ → ℝ) (ha : ∀ u, 0 ≤ A u) (hb : ∀ u, 0 ≤ B u)
    (hf : 0 ≤ f) (hf' : f ≤ 1) (hm : T.L f ≤ f)
    (hc : Controlled T f x bad M p A B) {r : ℕ} (hr : r ≤ M) :
    ∑ m ∈ range M, bad m (H T f r) ≤
      (∑ u ∈ Ico r M, (A u * (1+p)^M + B u * u)) +
      (A M * ((M:ℝ) * (1+p)^M) + B M * M) := by
  let D (u : ℕ) := ∑ m ∈ range M, bad m (H T f u)
  have help (u : ℕ) (hu : u ≤ M) (g : X → ℝ) (h0 : 0 ≤ g) (hle : g ≤ H T f u)
      (ht : g = H T f u ∨ g = H T f u - H T f (u+1)) :
      ∑ m ∈ range M, bad m g ≤
      A u * (∑ m ∈ range M, (weight T p ^ m) g x) + B u * u := by
    apply le_trans (sum_le_sum fun m h => hc m (mem_range.mp h) u hu g h0 hle ht)
    rw [sum_add_distrib,← mul_sum,← mul_sum]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (unweighted T hf hf' u M x) (hb u))
  have hterm : D M ≤ A M * ((M:ℝ) * (1+p)^M) + B M * M := by
    apply (help M le_rfl _ (H_nonneg T f hf M) le_rfl (Or.inl rfl)).trans
    apply add_le_add _ le_rfl
    apply mul_le_mul_of_nonneg_left _ (ha M)
    apply le_trans (b := ∑ _m ∈ range M, (1+p)^M)
    · apply sum_le_sum
      intro m hm'
      exact (upper T hp (H_le T f hf' M) m x).trans
        (pow_le_pow_right₀ (by linarith) (mem_range.mp hm').le)
    simp
  have hdiff (u : ℕ) (hu : u ∈ Ico r M) :
      D u - D (u+1) ≤ A u * (1+p)^M + B u * u := by
    have h := H_anti T f hm (Nat.le_succ u)
    unfold D
    rw [← sum_sub_distrib]
    simp only [← map_sub]
    apply (help u (mem_Ico.mp hu).2.le _ (sub_nonneg.mpr h)
      (sub_le_self _ (H_nonneg T f hf _)) (Or.inr rfl)).trans
    rw [H_step]
    exact add_le_add (mul_le_mul_of_nonneg_left (weighted T hp
      (H_nonneg T f hf u) (H_le T f hf' u) M x) (ha u)) le_rfl
  have ht := sum_le_sum hdiff
  have hs := sum_Ico_sub (fun n => -D n) hr
  simp only [neg_sub_neg] at hs
  rw [hs] at ht
  exact (sub_le_iff_le_add.mp ht).trans (add_le_add le_rfl hterm)
end Response.ER.Delay
