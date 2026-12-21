module

public import TrueFourCycleEffectiveOccupiedClosedOrdinaryBlock
public import TrueFourCycleEffectiveOrderedWalkMatrix
public import TrueFourCycleEffectiveOccupiedClosureFlat
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset
open scoped BigOperators
noncomputable section
variable {I X : Type*} [Fintype I] [DecidableEq I]

theorem effective_closed_repeating_word_exact
    (A L B : List (Matrix I I ℝ)) (C : Matrix I I ℝ) :
    (∑ i,∑ j,∑ x,C j i*effectiveOrderedWalkEntry A i x*
      effectiveOrderedWalkEntry L x x*effectiveOrderedWalkEntry B x j) =
      ∑ x,L.prod x x*(B.prod*C*A.prod) x x := by
  simp only [effective_ordered_walk_entry_eq_product]
  rw [←effective_closed_repeat_two_loop_formula]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [effective_repeat_contracted_loop_formula,Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _=>by ring

theorem effective_list_marginal_bound (X : List (Matrix I I ℝ)) {p : ℝ} (hp : 0≤p)
    (hRow : ∀ A∈X,∀ i,rowAbs A i≤p) (hCol : ∀ A∈X,∀ j,columnAbs A j≤p) :
    (∀ i,rowAbs X.prod i≤p^X.length) ∧ (∀ j,columnAbs X.prod j≤p^X.length) := by
  induction X with
  | nil =>
    simp [rowAbs,columnAbs,Matrix.one_apply,abs_ite,eq_comm]
  | cons A X ih =>
    obtain ⟨hr,hc⟩ := ih (fun B hB=>hRow B (by simp [hB])) (fun B hB=>hCol B (by simp [hB]))
    constructor
    · intro i
      simpa only [List.prod_cons,List.length_cons,pow_succ',rowAbs] using
        effective_row_budget_matrix_mul A X.prod (pow_nonneg hp _) (hRow A (by simp)) hr i
    · intro j
      simpa only [List.prod_cons,List.length_cons,pow_succ',columnAbs] using
        effective_column_budget_matrix_mul A X.prod hp (hCol A (by simp)) hc j

theorem effective_list_nonempty_entry_bound (X : List (Matrix I I ℝ)) {p q : ℝ}
    (hp : 0≤p) (hq : 0≤q) (hX : X≠[])
    (hRow : ∀ A∈X,∀ i,rowAbs A i≤p) (hCol : ∀ A∈X,∀ j,columnAbs A j≤p)
    (hE : ∀ A∈X,∀ i j,|A i j|≤q) (i j : I) :
    |X.prod i j|≤q*p^(X.length-1) := by
  cases X with
  | nil => exact (hX rfl).elim
  | cons A X =>
    have hc := (effective_list_marginal_bound X hp (fun B hB=>hRow B (by simp [hB]))
      (fun B hB=>hCol B (by simp [hB]))).2
    simpa using effective_product_flat_entry_col A X.prod hq (hE A (by simp)) hc i j

theorem effective_list_with_ordinary_block_flat (ord : X→Bool) (W : X→Matrix I I ℝ)
    (K r : ℕ) (xs : List X) {d p : ℝ} (hd : 0≤d) (hp : 0≤p)
    (hBad : (xs.filter (fun x=>!ord x)).length≤r)
    (hLen : (r+1)*K≤xs.length)
    (hRow : ∀ x∈xs,∀ i,rowAbs (W x) i≤p) (hCol : ∀ x∈xs,∀ j,columnAbs (W x) j≤p)
    (hFlat : ∀ B : List X,B.length=K → (∀ x∈B,ord x=true) →
      ∀ i j,|((B.map W).prod) i j|≤d) (i j : I) :
    |(xs.map W).prod i j|≤d*p^(xs.length-K) := by
  obtain ⟨a,b,c,habc,hb,hO⟩ := effective_consecutive_ordinary_block ord K r xs hBad hLen
  have hra : ∀ j,rowAbs (a.map W).prod j≤p^a.length := by
    have h := effective_list_marginal_bound (a.map W) hp
      (fun M hM=>by obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hM; exact hRow x (by simp [habc,hx]))
      (fun M hM=>by obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hM; exact hCol x (by simp [habc,hx]))
    simpa only [List.length_map] using h.1
  have hcc : ∀ j,columnAbs (c.map W).prod j≤p^c.length := by
    have h := effective_list_marginal_bound (c.map W) hp
      (fun M hM=>by obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hM; exact hRow x (by simp [habc,hx]))
      (fun M hM=>by obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hM; exact hCol x (by simp [habc,hx]))
    simpa only [List.length_map] using h.2
  have hAB (i j) : |((a.map W).prod*(b.map W).prod) i j|≤d*p^a.length :=
    effective_product_flat_entry_row _ _ hd (hFlat b hb hO) hra i j
  rw [habc,List.map_append,List.map_append,List.prod_append,List.prod_append]
  refine (effective_product_flat_entry_col _ _ (mul_nonneg hd (pow_nonneg hp _)) hAB hcc i j).trans_eq ?_
  rw [List.length_append,List.length_append,hb,show a.length+K+c.length-K=a.length+c.length by omega,
    pow_add,mul_assoc]

#print axioms effective_list_with_ordinary_block_flat
end
end JSP960.TrueFourCycle

