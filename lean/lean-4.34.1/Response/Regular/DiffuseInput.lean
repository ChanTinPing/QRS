module

public import Response.Regular.DiffuseStrip
@[expose] public section

noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C] {k p q : ℝ}

theorem diffuse_input (hk : 0 < k) (hp : 0 ≤ p) (hl : p < 1) (hq : 0 ≤ q)
    (floor : 1-1/10^9 ≤ q^2) (cap : (q/(1-p)^2)^2 ≤ 1+1/10^9)
    (a : Labels C) (hard : hardPair a = true) (r : Labels C → ℝ)
    (nr : ∀ i, 0 ≤ r i) (unit : ∑ i, r i = 1) (d : diffuseTable r k)
    (f : 1/16 ≤ ∑ x, tensor q p a x*r x) :
    RegularInput a (normalized (fun x => tensor q p a x*r x))
      ((1-1/10000000)/k) ((1/10^10)/k) := by
  let y := fun x => tensor q p a x*r x
  have e : a.1 ∈ hardSet C ∧ a.2 ∈ hardSet C := by
    rcases a with ⟨i,j⟩
    cases i <;> cases j <;> simp [hardPair,hardSet] at hard ⊢
  have n (x) : 0 ≤ y x := mul_nonneg (tensor_range hp hl hq a x).1 (nr x)
  have u (x) : tensor q p a x ≤ 1+1/10^9 := (tensor_range hp hl hq a x).2.1.trans cap
  have upper : (∑ x, y x) ≤ 1+1/10^9 := by
    refine (Finset.sum_le_sum (s := Finset.univ) fun x _ =>
      mul_le_mul_of_nonneg_right (u x) (nr x)).trans_eq ?_
    rw [← Finset.mul_sum,unit,mul_one]
  have t : 0 < ∑ x, y x := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/16) f
  refine regular_rows_iff.mpr ⟨fun x => div_nonneg (n x) t.le,?_,?_,?_,?_⟩
  · change (∑ x, y x/(∑ x, y x)) = 1
    simp only [div_eq_mul_inv,← Finset.sum_mul,mul_inv_cancel₀ t.ne']
  · intro i hi
    have h := (Finset.mem_erase.mp hi).2
    exact diffuse_strip hk hp hl hq floor a.1 a.2 i hi (fun j => r (i,j))
      (fun _ => nr _) (d.1 i h) (d.2.2 _ _ h e.2) t upper
  · intro j hj
    have h := (Finset.mem_erase.mp hj).2
    change (1-1/10000000)/k ≤ ∑ i, tensor q p a (i,j)*r (i,j) / ∑ x, y x
    simp only [tensor,mul_comm (kernel q p a.1 _)]
    exact diffuse_strip hk hp hl hq floor a.2 a.1 j hj (fun i => r (i,j))
      (fun _ => nr _) (d.2.1 j h) (d.2.2 _ _ e.1 h) t upper
  · intro i hi j hj
    have h := d.2.2 i j (Finset.mem_erase.mp hi).2 (Finset.mem_erase.mp hj).2
    change y (i,j)/(∑ x, y x) ≤ _
    rw [div_le_iff₀ t]
    refine (mul_le_mul ((u (i,j)).trans (by norm_num : (1:ℝ)+1/10^9 ≤ 2)) h
      (nr _) (by norm_num)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left f (by positivity))
    rw [← mul_div_assoc,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by norm_num) hk.le

end Response.Regular
