module

public import Response.Regular.HardProfile
public import Response.Regular.FullNormalizer
@[expose] public section

noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C] {k : ℝ}

theorem normalized_lines {x : Labels C → ℝ} (hk : 0 < k)
    (lo : 1/16 ≤ ∑ b, x b) (nx : ∀ i, 0 ≤ x i)
    (rows : ∀ i, (∑ j, x (i,j)) ≤ 4/k)
    (cols : ∀ i, (∑ j, x (j,i)) ≤ 4/k) :
    (∀ b, 0 ≤ normalized x b) ∧ (∑ b, normalized x b = 1) ∧
      hardLines (normalized x) (64/k) := by
  have p : 0 < ∑ b, x b := by linarith
  refine ⟨fun i => div_nonneg (nx i) p.le,?_,?_⟩
  · simp only [normalized,div_eq_mul_inv,← Finset.sum_mul,mul_inv_cancel₀ p.ne']
  · have s (u : ℝ) (h : u ≤ 4/k) : u / ∑ b, x b ≤ 64/k := by
      rw [div_le_iff₀ p]
      exact h.trans ((show 4/k = 64/k*(1/16) by ring).trans_le
        (mul_le_mul_of_nonneg_left lo (by positivity)))
    intro i _
    simp only [normalized,div_eq_mul_inv,← Finset.sum_mul]
    simp only [div_eq_mul_inv] at s
    exact ⟨s _ (rows i),s _ (cols i)⟩

theorem reference_profile {r μ : Labels C → ℝ} (a : Labels C)
    (hk : 16 ≤ k) (card : (Fintype.card C:ℝ) = k)
    (nr : ∀ b, 0 ≤ r b) (nm : ∀ b, 0 ≤ μ b) (unit : ∑ b, r b = 1)
    (er : ∀ i, ∑ j, r (i,j) = ∑ j, μ (i,j))
    (ec : ∀ j, ∑ i, r (i,j) = ∑ i, μ (i,j))
    (rows : ∀ i, (∑ j, r (i,j)) ≤ 2/k)
    (cols : ∀ i, (∑ j, r (j,i)) ≤ 2/k)
    {p q : ℝ} (hp : 0 ≤ p) (hl : p < 1)
    (hq : 1/2 ≤ q) (cap : (q/(1-p)^2)^2 ≤ 2)
    (n : ∑ x, tensor q p a x*μ x = 1) :
    let y := fun x => tensor q p a x*r x
    let P := fun x => tensor q p a x*μ x
    let f := normalized y - P
    let D := ∑ x, (r x-μ x)^2
    (1/16 ≤ ∑ x, y x) ∧
    (∀ i, 0 ≤ normalized y i) ∧ (∑ i, normalized y i = 1) ∧
    hardLines (normalized y) (64/k) ∧
    lineSquare f ≤ 73728*D ∧ colSquare f ≤ 73728*D ∧ tableSquare f ≤ 73728*D := by
  intro y P f D
  have pos : 0 < k := by linarith
  have u : 2/k ≤ 1/8 := (div_le_iff₀ pos).mpr (by linarith)
  have v : 0 ≤ q := by linarith
  have ny (i) : 0 ≤ y i := mul_nonneg (tensor_range hp hl v a i).1 (nr i)
  have np (i) : 0 ≤ P i := mul_nonneg (tensor_range hp hl v a i).1 (nm i)
  have floor := hard_normalizer a hp hl hq nr unit
    (fun i => (rows i).trans u) (fun i => (cols i).trans u) ny (fun i _ => half_le_self (ny i))
  have t := tensor_lines a hp hl v cap nr nm er ec rows cols
  have l (i) : (∑ j, y (i,j)) ≤ 4/k ∧ (∑ j, P (i,j)) ≤ 4/k := by
    have e := t Prod.fst (Or.inl rfl) i
    simp only [(coord_lines _ i).1] at e
    exact ⟨e.1.trans_eq (by ring),e.2.1.trans_eq (by ring)⟩
  have r' (i) : (∑ j, y (j,i)) ≤ 4/k ∧ (∑ j, P (j,i)) ≤ 4/k := by
    have e := t Prod.snd (Or.inr rfl) i
    simp only [(coord_lines _ i).2] at e
    exact ⟨e.1.trans_eq (by ring),e.2.1.trans_eq (by ring)⟩
  obtain ⟨n',u',w⟩ := normalized_lines pos floor ny (fun i => (l i).1) (fun i => (r' i).1)
  obtain ⟨s,b,c⟩ := tensor_squares r μ a er ec hp hl v cap
  have size : (Fintype.card (Option C):ℝ) ≤ 2*k := by
    rw [Fintype.card_option,Nat.cast_add,Nat.cast_one,card]; linarith
  exact ⟨floor,n',u',w,normalized_squares pos size n np (fun i => (l i).2)
    (fun i => (r' i).2) floor s b c⟩

end Response.Regular
