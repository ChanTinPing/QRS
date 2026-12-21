module

public import Response.ER.Deletion
@[expose] public section
open Real Finset
noncomputable section
namespace Response.ER.Delay
variable {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]

theorem on_edges {f g : Graph V → ℝ} (G : Graph V)
    (h : ∀ x y, f (edge x y G) ≤ g (edge x y G)) :
    (draw V).L f G ≤ (draw V).L g G :=
  Probe.mono _ fun x => Probe.mono _ (h x)

theorem iterate_edge (f : Graph V → ℝ) (m : ℕ) (G : Graph V) (x y : V) :
    H (draw V) f m (edge x y G) = H (draw V) (fun F => f (edge x y F)) m G := by
  induction m generalizing G with
  | zero => rfl
  | succ m ih =>
    rw [H_step,H_step]
    change Probe.avg (Probe.uniform V) (fun a => Probe.avg (off a)
      (fun b => H (draw V) f m (edge a b (edge x y G)))) = _
    simp_rw [edge_comm _ _ x y,ih]
    rfl

theorem draw_const (a : ℝ) (G : Graph V) : (draw V).L (fun _ => a) G = a := by
  change Probe.avg (Probe.uniform V) (fun a' => Probe.avg (off a') (fun _ => a)) = _
  simp

theorem step_pair {s D : ℝ} (hl : 0 ≤ s) {f g : Graph V → ℝ}
    (hf : 0 ≤ f) (_hg : 0 ≤ g)
    (h : ∀ G, f G * g G ≤ D) (G : Graph V)
    (h1 : ∀ x y, f G ≤ f (edge x y G) ∧ f (edge x y G) ≤ (1+s)*f G)
    (h2 : ∀ x y, g (edge x y G) ≤ g G ∧ g G ≤ (1+s)*g (edge x y G)) :
    (draw V).L f G * (draw V).L g G ≤ (1+s^2)*D := by
  have hc (x y) : ((g G) • f + (f G) • g) (edge x y G) ≤
      (1+s^2)*D + f G*g G := by
    have ha := (h1 x y).1
    have hb := (h2 x y).1
    have hs := mul_le_mul
      (show f (edge x y G)-f G ≤ s*f G by linarith [(h1 x y).2])
      (show g G-g (edge x y G) ≤ s*g G by
        linarith [(h2 x y).2,mul_le_mul_of_nonneg_left hb hl])
      (sub_nonneg.mpr hb) (mul_nonneg hl (hf G))
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linarith only [hs,h (edge x y G),mul_le_mul_of_nonneg_left (h G) (sq_nonneg s)]
  have he := on_edges (g := fun _ => (1+s^2)*D + f G*g G) G hc
  rw [draw_const,map_add,map_smul,map_smul,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,
    smul_eq_mul,smul_eq_mul] at he
  have ha := on_edges (f := fun _ => f G) (g := f) G (fun x y => (h1 x y).1)
  have hb := on_edges (f := g) (g := fun _ => g G) G (fun x y => (h2 x y).1)
  rw [draw_const] at ha hb
  linarith only [he,mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]

theorem product_bound {s : ℝ} (hs : 0 ≤ s) {f g : Graph V → ℝ}
    (hf : 0 ≤ f) (hg : 0 ≤ g) (h : ∀ G, f G * g G ≤ 1)
    (h1 : ∀ G x y, f G ≤ f (edge x y G) ∧ f (edge x y G) ≤ (1+s)*f G)
    (h2 : ∀ G x y, g (edge x y G) ≤ g G ∧ g G ≤ (1+s)*g (edge x y G))
    (m : ℕ) (G : Graph V) :
    H (draw V) f m G * H (draw V) g m G ≤ (1+s^2)^m := by
  induction m generalizing G with
  | zero => rw [pow_zero]; exact h G
  | succ m ih =>
    rw [H_step,H_step,pow_succ']
    apply step_pair hs (H_nonneg _ _ hf m) (H_nonneg _ _ hg m) ih
    · intro x y
      rw [iterate_edge]
      refine ⟨plain_mono _ _ (fun A => (h1 A x y).1) G,?_⟩
      have hh := plain_mono (draw V) m (a := fun A => f (edge x y A)) (b := (1+s) • f)
        (fun A => (h1 A x y).2) G
      rwa [map_smul,Pi.smul_apply,smul_eq_mul] at hh
    · intro x y
      rw [iterate_edge]
      refine ⟨plain_mono _ _ (fun A => (h2 A x y).1) G,?_⟩
      have hh := plain_mono (draw V) m (a := g) (b := (1+s) • (fun A => g (edge x y A)))
        (fun A => (h2 A x y).2) G
      rwa [map_smul,Pi.smul_apply,smul_eq_mul] at hh
end Response.ER.Delay
