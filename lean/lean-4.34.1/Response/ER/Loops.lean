module

public import Response.ER.Edges
@[expose] public section
open Real Finset
noncomputable section
namespace Response.ER.Delay
open Probe
variable {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]

variable (V) in
def rho := ((Fintype.card V:ℝ)-1) / Fintype.card V

omit [DecidableEq V] in
theorem rho_pos : 0 < rho V := div_pos (sub_pos.mpr size) (by positivity)

omit [DecidableEq V] in
theorem rho_le : rho V ≤ 1 := by
  have h := size (V := V)
  unfold rho
  exact (div_le_one (by positivity)).mpr (by linarith)

theorem drop_loop (x : V) (f g : V → ℝ) (hf : ∀ y, 0 ≤ f y)
    (h : ∀ y, y ≠ x → g y ≤ f y) :
    rho V * avg (off x) g ≤ avg (uniform V) f := by
  rw [avg,avg,mul_sum]
  apply sum_le_sum
  intro y _
  by_cases hy : y = x
  · simp [off,hy]; exact mul_nonneg ((uniform V).nonneg _) (hf _)
  rw [← mul_assoc]
  have he : rho V * (off x).w y = (uniform V).w y := by
    have hh := sub_pos.mpr (size (V := V))
    simp only [rho,off,hy,ite_false,uniform]
    field_simp
  rw [he]
  exact mul_le_mul_of_nonneg_left (h y hy) ((uniform V).nonneg _)

omit [DecidableEq V] [Nontrivial V] in
theorem cons_avg (μ : Probe.Law V) (k : ℕ) (f : (Fin (k+1) → V) → ℝ) :
    avg (iid μ (Fin (k+1))) f = avg μ (fun x =>
      avg (iid μ (Fin k)) (fun a => f (Fin.cons x a))) := by
  rw [refresh μ 0]
  apply congrArg (avg _)
  funext x
  rw [← marginal μ Fin.succ (Fin.succ_injective k) (fun a => f (Fin.cons x a))]
  apply congrArg (avg _)
  funext a
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  simp

def graft (v : V) : (k : ℕ) → (Fin k → V) → Graph V → Graph V
  | 0, _, G => G
  | k+1, a, G => graft v k (a ∘ Fin.succ) (if a 0 = v then G else edge v (a 0) G)

theorem neighbours (v : V) (f : Graph V → ℝ) (hf : 0 ≤ f) (G : Graph V) (k : ℕ) :
    rho V ^ k * (((star v).L : Op _)^k) f G ≤
      avg (iid (uniform V) (Fin k)) (fun a => f (graft v k a G)) := by
  induction k generalizing G with
  | zero => simp [graft]
  | succ k ih =>
    rw [cons_avg,pow_succ' (rho V),pow_succ',_root_.mul_apply_eq_comp,mul_assoc]
    change rho V * (rho V^k * avg (off v) (fun y =>
      (((star v).L : Op _)^k) f (edge v y G))) ≤ _
    rw [← scale]
    apply drop_loop v _ _ (fun y => Probe.nonneg _ (fun _ => hf _))
    intro y hy
    have he (a : Fin k → V) : graft v (k+1) (Fin.cons y a) G = graft v k a (edge v y G) := by
      rw [graft]
      have h : (Fin.cons y a : Fin (k+1) → V) ∘ Fin.succ = a := by ext; simp
      simp [h,hy]
    simp_rw [he]
    exact ih _
end Response.ER.Delay
