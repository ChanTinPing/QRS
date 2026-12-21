module

public import Response.Regular.SquareCost
@[expose] public section

open Real
noncomputable section
namespace Response.Regular

/-- Both square estimates of Warning II (3) and an absolute bound
in (4). No entropy-feasibility or reversal-symmetry requirement. -/
def PortSquares (C : Type*) [Fintype C] [DecidableEq C] (d : ℕ) (p η : ℝ) : Prop :=
  ∀ (ν : TwoWords C d → ℝ) (H : Labels C → Labels C → ℝ),
    PortLaw ν wordPorts H → (∀ x, 0 ≤ ν x) → Coupling p ν →
    let k := (Fintype.card C:ℝ)
    let r := fun a => ∑ b, H a b
    let μ := pairPort (C:=C) p
    let D := ∑ a, cost (r a) (μ a)
    (∑ a, (r a-μ a)^2) ≤ 4*cellScale k 1 * D ∧
    |massForm (tensor (q p (Fintype.card C)) p) r - 1| ≤ 2*hardSquare r μ ∧
    ((∀ i j : C, fiber centres ν (some i,some j) ≤ η/(k-1)) →
      hardSquare r μ ≤ 4*cellScale k η * D)

theorem derive_squares {C : Type*} [Fintype C] [DecidableEq C] {d k : ℕ}
    (card : Fintype.card C = k) {p η : ℝ}
    (hk : 2 ≤ (k:ℝ)) (large : 4 ≤ log k)
    (fp : (1-k*p)*Z p k d = Y p k d) (hz : 0 < Z p k d)
    (hp : 0 < p) (small : k*p < 1) (hl : p < 1)
    (bl : Balanced k (d+1) p)
    (e : 0 < η) (l : log k ^ 2 / (k:ℝ) ≤ 1^2) (s : log k ^ 2 / (k:ℝ) ≤ η^2)
    (kcap : (q p k/(1-p)^2)^2 ≤ 2) :
    PortSquares C d p η := by
  subst k
  intro ν H law pos c k r μ D
  have h : 0 < (Fintype.card C:ℝ) := by linarith
  have hq : 0 < q p (Fintype.card C) := by unfold q; nlinarith
  have z : 0 < Z p (Fintype.card C) (d+1) := by rw [valid_step fp]; exact mul_pos hq hz
  have n : 0 < ((d+1:ℕ):ℝ) := by positivity
  have a := word_margins fp hz law c
  have b := port_bounds h bl
  have rn (a : Labels C) : 0 ≤ r a := Finset.sum_nonneg fun b _ => table_pos law n pos a b
  have v := port_pos hp hl small
  have mp (a : Labels C) : 0 < μ a := mul_pos (v a.1) (v a.2)
  have cap (a : Labels C) : μ a ≤ 4/k^2 := by
    have w := mul_le_mul (b a.1) (b a.2) (v a.2).le ((v a.1).le.trans (b a.1))
    exact w.trans_eq (by dsimp [k]; rw [div_mul_div_comm]; ring)
  have rc (x : Labels C) : r x ≤ 2/k := by
    exact (Finset.single_le_sum (f:=fun j => r (x.1,j)) (fun _ _ => rn _)
      (Finset.mem_univ x.2)).trans ((a x.1).1.trans_le (b x.1))
  refine ⟨square_cost h large l rn mp cap rc,?_,?_⟩
  · have u := table_unit law n (coupling_sum c z)
    exact (hard_excess hp hl small u (fun i => (a i).1) (fun j => (a j).2)).trans
      (mul_le_mul_of_nonneg_right kcap (Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _))
  · intro cutoff
    refine hard_square_cost h large e s rn mp cap fun i j =>
      (hard_domination law pos i j).trans ((cutoff i j).trans ?_)
    dsimp [k]
    rw [div_le_div_iff₀ (by linarith) h]
    nlinarith

end Response.Regular
