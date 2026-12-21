module

public import Response.ER.PriorPrice
public import Response.ER.NearReport
@[expose] public section
open Real Finset
noncomputable section
namespace Response.ER.Channel
variable {I : Type} [Fintype I] {k : ℕ} (μ : Probe.Law I) (P : I → Letter k)

def run : ℕ → (List I → ℝ) → ℝ
  | 0, f => f []
  | n+1, f => run n (fun l => Probe.avg μ (fun i => f (i::l)))

theorem use_mean (n : ℕ) (g : List (Letter k) → ℝ) :
    run μ n (fun l => g (l.map P)) = mean μ P n g := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    simp only [run,mean,List.map_cons]
    exact ih (fun ps => Probe.avg μ fun i => g (P i :: ps))

theorem upper_run (n : ℕ) (f g : List I → ℝ) (c : ℝ)
    (h : ∀ l, l.length = n → f l ≤ c*g l) : run μ n f ≤ c * run μ n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    apply ih
    intro l hl
    rw [← Probe.scale]
    exact Probe.mono μ fun i => h _ (by simp [hl])

def score (U : I → ℝ) (a : Fin k) (l : List I) :=
  let ps := l.map P
  let t := X ps a / Z ps
  (Z ps / ER.Z k (l.map U)) * √(t*(1-t))

variable {μ P} {U : I → ℝ}
theorem Near.output (h : Near μ P) (hu : ∀ i, 0 ≤ U i ∧ U i ≤ 1) (a : Fin k) (n : ℕ) :
    run μ n (score P U a) ≤ (1+invbase k ^ n/k) *
      (n*(1-1.97/(k:ℝ))^(n-1) * ∑ b ∈ univ.erase a, input μ P b) := by
  have hc : 0 ≤ invbase k := (inv_pos.mpr (base_pos h.size)).le
  apply le_trans _ (mul_le_mul_of_nonneg_left (h.finite n a) (by positivity :
    0 ≤ 1+invbase k ^ n/k))
  rw [← use_mean]
  apply upper_run
  intro l hl
  have he := prior_bound h.size (l.map U) (by
    intro u hm
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
    exact hu i)
  rw [List.length_map,hl] at he
  unfold score
  dsimp only
  rw [div_eq_mul_inv,mul_comm (Z _),mul_assoc,cancel]
  exact mul_le_mul_of_nonneg_right he (sqrt_nonneg _)
end Response.ER.Channel
