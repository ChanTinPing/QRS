module

public import Response.Regular.SelectedBounds
@[expose] public section

open Real
noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C] {d : ℕ} {p t : ℝ}

omit [DecidableEq C] in
theorem mass_square_bound {k : ℝ} (hk : 0 < k) (r : Labels C → ℝ)
    (n : ∀ i, 0 ≤ r i) (unit : ∑ i, r i = 1)
    (h : ∀ i, ∑ j, r (i,j) ≤ 2/k) :
    k*(∑ i, (r i)^2) ≤ 2 := by
  have m (i : Labels C) : k*(r i)^2 ≤ 2*r i := by
    have e : r i ≤ 2/k :=
      (Finset.single_le_sum (f := fun j => r (i.1,j)) (fun _ _ => n _)
        (Finset.mem_univ i.2)).trans (h i.1)
    rw [le_div_iff₀ hk] at e
    linarith only [mul_le_mul_of_nonneg_right e (n i)]
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ => m i).trans_eq ?_
  rw [← Finset.mul_sum,unit,mul_one]

theorem bounded_sizes (H : Labels C → Labels C → ℝ) (shift : ShiftBounds H p t)
    (data : PreparedTest H p d) (cap : (q p (Fintype.card C)/(1-p)^2)^2 ≤ 2) :
    let k := Fintype.card C
    let E := rowError H (tensor (q p k) p)
    let V := basicSize (squarePrice p H) E
    ∀ a, E a ≤ 3 ∧ V a ≤ 3 ∧ maskSize (reciprocalRoot k) V a ≤ 12 := by
  intro k E V
  obtain ⟨hk,hp,hh,_,hq,_,_,_,_⟩ := shift
  obtain ⟨bl,er,_,unit,s,_⟩ := data
  have h : 0 < (Fintype.card C:ℝ) := by linarith
  have qp : 0 < q p (Fintype.card C) := by linarith
  have e (a) : E a ≤ 3 := (row_error_bound s.hx s.jp
    (fun i j => (tensor_range hp.le (by linarith) qp.le i j).2.1.trans cap) unit a).2
  have pb := port_bounds h bl
  have x := mass_square_bound h (out H) (out_nn s.hx) unit (fun i => (er i).trans_le (pb i))
  have y := mass_square_bound h (pairPort p) (fun i => (s.mp i).le) (pair_unit qp.ne') (by
    intro i
    simp only [pairPort,← Finset.mul_sum,port_unit qp.ne',mul_one]
    exact pb i)
  have z : squarePrice p H ≤ 4 := by
    have le (i) : (out H i-pairPort p i)^2 ≤ (out H i)^2 + (pairPort p i)^2 := by
      nlinarith only [mul_nonneg (out_nn s.hx i) (s.mp i).le]
    have m := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ)
      fun i _ => le i) h.le
    rw [Finset.sum_add_distrib,mul_add] at m
    exact m.trans (by linarith)
  have v (a) : V a ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith [e a]⟩
  intro a
  refine ⟨e a,v a,?_⟩
  have b := mul_le_of_le_one_left (show 0 ≤ V (none,none) from sqrt_nonneg _)
    (root_scale (show 1 ≤ (k:ℝ) by unfold k; linarith)).2.1
  unfold maskSize
  linarith only [v a,v (none,a.2),v (a.1,none),v (none,none),b]

end Response.Regular
