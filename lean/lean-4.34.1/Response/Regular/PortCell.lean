module

public import Response.Regular.LocalLimit
@[expose] public section

noncomputable section
namespace Response.Regular

variable {C : Type*} [Fintype C] [DecidableEq C] {d : ℕ} {p : ℝ}
variable {ν : TwoWords C d → ℝ} {H : Labels C → Labels C → ℝ}

theorem port_cell (law : PortLaw ν wordPorts H) (pos : ∀ x, 0 ≤ ν x)
    (c : Coupling p ν) (a b : Labels C) :
    H a b ≤ headTable p d a.1 b.1 := by
  let f := siteCount (portPair (C:=C) (d:=d)) a.1 b.1
  have step (x : TwoWords C d) : siteCount wordPorts a b x ≤ f x.1.val := by
    unfold f siteCount
    apply Finset.sum_le_sum
    intro i _
    split
    next h =>
      have v := congrArg (fun t : Labels C × Labels C => (t.1.1,t.2.1)) h
      exact le_of_eq (ite_eq_left (show portPair x.1.val i = (a.1,b.1) from v)).symm
    next => split <;> norm_num
  apply le_of_mul_le_mul_left _ (show 0 < ((d+1:ℕ):ℝ) by positivity)
  rw [← table_entry law,← table_entry (star_ports (C:=C) (d:=d) p)]
  refine (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (step x) (pos x)).trans_eq ?_
  exact (c (fun x => f x.val)).1.trans (good_sum p f)

theorem port_cell_bound
    (fp : (1-Fintype.card C*p)*Z p (Fintype.card C) d = Y p (Fintype.card C) d)
    (hz : 0 < Z p (Fintype.card C) d)
    (hp : 0 ≤ p) (small : Fintype.card C*p ≤ 1)
    (soft : 1-Fintype.card C*p ≤ 2/(Fintype.card C:ℝ))
    (hk : 0 < (Fintype.card C:ℝ)) (hq : 1/2 ≤ q p (Fintype.card C))
    (law : PortLaw ν wordPorts H) (pos : ∀ x, 0 ≤ ν x)
    (c : Coupling p ν) (a b : Labels C) :
    H a b ≤ 8/(Fintype.card C:ℝ)^2 := by
  have e (i) : 0 ≤ plantedLetter C p i ∧ plantedLetter C p i ≤ 2/(Fintype.card C:ℝ) := by
    cases i
    · exact ⟨sub_nonneg.mpr small,soft⟩
    · refine ⟨hp,?_⟩
      change p ≤ _
      rw [le_div_iff₀ hk]
      linarith only [small]
  refine (port_cell law pos c a b).trans ?_
  rw [head_formula fp hz]
  split
  · have u : 0 < q p (Fintype.card C) := by linarith
    rw [div_le_iff₀ u]
    refine le_trans (mul_le_mul (e a.1).2 (e b.1).2 (e _).1 (by positivity))
      (le_trans ?_ (mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 8/(Fintype.card C:ℝ)^2)))
    exact le_of_eq (by field_simp; ring)
  · positivity

end Response.Regular
