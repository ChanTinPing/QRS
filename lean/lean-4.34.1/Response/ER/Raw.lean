module

public import Response.ER.Repair
public import Response.ER.Reciprocal
@[expose] public section
open Finset Real
noncomputable section
namespace Response.ER.Delay
open Probe
variable {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]

/-- Independent uniform endpoints, allowing loops. -/
def raw (V : Type) [Fintype V] [DecidableEq V] [Nontrivial V] : Step (Graph V) where
  L := {
    toFun := fun f G => avg (uniform V) (fun x => avg (uniform V) (fun y => f (edge x y G)))
    map_add' := by intro f g; ext G; simp only [Pi.add_apply, add]
    map_smul' := by intro a f; ext G; simp only [Pi.smul_apply,smul_eq_mul,scale,RingHom.id_apply] }
  mono := fun _ _ h _ => Probe.mono _ (fun _ => Probe.mono _ (fun _ => h _))
  total := by
    ext G
    change avg (uniform V) (fun _ => avg (uniform V) (fun _ => (1:ℝ))) = 1
    simp

theorem split_loop (f : V → ℝ) (x : V) :
    avg (uniform V) f = rho V * avg (off x) f + (Fintype.card V:ℝ)⁻¹ * f x := by
  have h (y : V) : (uniform V).w y * f y = rho V * ((off x).w y * f y) +
      if y = x then (Fintype.card V:ℝ)⁻¹*f x else 0 := by
    by_cases hy : y = x
    · simp [hy,off,uniform]
    have hh := sub_pos.mpr (size (V := V))
    simp only [rho,off,hy,ite_false,uniform,add_zero]
    field_simp
  simp only [avg,h,sum_add_distrib,← mul_sum,sum_ite_eq',mem_univ,ite_true]

theorem raw_bound {g : Graph V → ℝ} (_hg : 0 ≤ g)
    (h : ∀ G x y, g (edge x y G) ≤ g G ∧ g G ≤ (1+(1:ℝ))*g (edge x y G))
    (G : Graph V) : (raw V).L g G ≤ (1+(Fintype.card V:ℝ)⁻¹) * (draw V).L g G := by
  change avg (uniform V) (fun x => avg (uniform V) (fun y => g (edge x y G))) ≤
    _ * avg (uniform V) (fun x => (star x).L g G)
  rw [← scale]
  apply Probe.mono
  intro x
  rw [split_loop _ x]
  have he : g (edge x x G) ≤ (1+(1:ℝ))*(star x).L g G := by
    apply (h G x x).1.trans
    change g G ≤ _ * avg (off x) (fun y => g (edge x y G))
    rw [← scale]
    exact (avg_const (off x) _).symm.le.trans (Probe.mono _ (fun y => (h G x y).2))
  have hr : rho V = 1 - (Fintype.card V:ℝ)⁻¹ := by unfold rho; field_simp
  rw [hr]
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left he (by positivity))).trans
  change _ * (star x).L g G + _ ≤ _
  exact le_of_eq (by ring)

theorem raw_iter {g : Graph V → ℝ} (hg : 0 ≤ g)
    (h : ∀ G x y, g (edge x y G) ≤ g G ∧ g G ≤ (1+(1:ℝ))*g (edge x y G))
    (m : ℕ) (G : Graph V) :
    H (raw V) g m G ≤ (1+(Fintype.card V:ℝ)⁻¹)^m * H (draw V) g m G := by
  induction m generalizing G with
  | zero => simp [H]
  | succ m ih =>
    have ht (F : Graph V) (x y : V) :
        H (draw V) g m (edge x y F) ≤ H (draw V) g m F ∧
        H (draw V) g m F ≤ (1+(1:ℝ))*H (draw V) g m (edge x y F) := by
      rw [iterate_edge]
      refine ⟨plain_mono _ _ (fun A => (h A x y).1) F,?_⟩
      have hh := plain_mono (draw V) m (a := g) (b := (1+(1:ℝ)) • (fun A => g (edge x y A)))
        (fun A => (h A x y).2) F
      rwa [map_smul,Pi.smul_apply,smul_eq_mul] at hh
    rw [H_step,H_step,pow_succ,mul_assoc]
    have hh := (raw V).mono (b := (1+(Fintype.card V:ℝ)⁻¹)^m • H (draw V) g m) ih G
    rw [map_smul,Pi.smul_apply,smul_eq_mul] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (raw_bound (H_nonneg _ _ hg m) ht G) (by positivity))
end Response.ER.Delay
