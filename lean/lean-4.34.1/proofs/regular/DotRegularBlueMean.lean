module

public import DotRegularBlueSwitch
@[expose] public section

/-! To feed the finite switching estimate, only the probabilities of
one or two specified disjoint blue partners are needed. This is a
counting inequality, not a Poisson limit. -/
open Finset Equiv
open scoped Classical
noncomputable section
namespace Response.Regular.DotOuter.Blue

variable {n : ℕ} (R : Fin n → Fin n → Prop)

private def badTargets (x : Port n) : Finset (Port n) :=
  univ.filter fun y => y.1 ∈ insert x.1 (univ.filter (R x.1))

private theorem badTargets_size (x : Port n) {d : ℕ}
    (reddeg : ∀ v, #(univ.filter (R v)) ≤ d) :
    #(badTargets R x) ≤ 2*(d+1) := by
  unfold badTargets
  rw [port_preimage_card]
  exact Nat.mul_le_mul_left _ ((card_insert_le _ _).trans (Nat.add_le_add_right (reddeg x.1) _))

theorem one_site_bad_bound
    {F₁ F₂ d : ℕ} (x : Port n)
    (reddeg : ∀ v, #(univ.filter (R v)) ≤ d)
    (one : ∀ x y : Port n, x ≠ y → #(univ.filter (fun P : Pairing n => mate P x = y)) ≤ F₁)
    (two : ∀ x y : Port n, x.1 ≠ y.1 →
      #(univ.filter (fun P : Pairing n => mate P x = y ∧ mate P (other x) = other y)) ≤ F₂) :
    #(univ.filter (fun P : Pairing n => clash R P x)) ≤ 2*(d+1)*F₁+2*n*F₂ := by
  let A := (badTargets R x).erase x
  let B := univ.filter (fun y : Port n => x.1 ≠ y.1)
  let F (y : Port n) := univ.filter (fun P : Pairing n => mate P x = y)
  let G (y : Port n) := univ.filter (fun P : Pairing n =>
    mate P x = y ∧ mate P (other x) = other y)
  have cover : univ.filter (fun P => clash R P x) ⊆ A.biUnion F ∪ B.biUnion G := by
    intro P hP
    let y := mate P x
    have simple (h : x.1 = y.1 ∨ R x.1 y.1) : P ∈ A.biUnion F := by
      have hy : y ∈ A := by
        refine mem_erase.mpr ⟨mate_ne P x,?_⟩
        simpa only [badTargets,mem_filter,mem_univ,true_and,mem_insert,eq_comm] using h
      exact mem_biUnion.mpr ⟨y,hy,by simp only [F,mem_filter,mem_univ,true_and,y]⟩
    have h := (mem_filter.mp hP).2
    rcases h with e|r|dup
    · exact mem_union_left _ (simple (.inl e))
    · exact mem_union_left _ (simple (.inr r))
    by_cases e : x.1 = y.1
    · exact mem_union_left _ (simple (.inl e))
    rcases eq_or_eq_other dup with eq|eq
    · exact False.elim (other_ne x ((mate P).injective eq))
    · exact mem_union_right _ (mem_biUnion.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,e⟩,
        mem_filter.mpr ⟨mem_univ _,rfl,eq⟩⟩)
  have cA : #A ≤ 2*(d+1) := (card_le_card (erase_subset _ _)).trans (badTargets_size R x reddeg)
  have cB : #B ≤ 2*n := by
    trans #(univ : Finset (Port n))
    · exact card_le_card (subset_univ _)
    · simp [mul_comm,Fintype.card_prod]
  have hA : #(A.biUnion F) ≤ (2*(d+1))*F₁ := by
    refine (Finset.card_biUnion_le).trans ?_
    calc
      ∑ y ∈ A, #(F y) ≤ ∑ _y ∈ A, F₁ := by
        apply sum_le_sum
        intro y hy
        exact one x y ((mem_erase.mp hy).1.symm)
      _ ≤ _ := by rw [sum_const_nat (fun _ _ => rfl)]; exact Nat.mul_le_mul_right F₁ cA
  have hB : #(B.biUnion G) ≤ (2*n)*F₂ := by
    refine (Finset.card_biUnion_le).trans ?_
    calc
      ∑ y ∈ B, #(G y) ≤ ∑ _y ∈ B, F₂ := by
        apply sum_le_sum
        intro y hy
        exact two x y (mem_filter.mp hy).2
      _ ≤ _ := by rw [sum_const_nat (fun _ _ => rfl)]; exact Nat.mul_le_mul_right F₂ cB
  exact (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add hA hB))

theorem actual_mean_from_pair_counts
    {F₁ F₂ d : ℕ} (hn : 2 ≤ n)
    (reddeg : ∀ v, #(univ.filter (R v)) ≤ d)
    (one : ∀ x y : Port n, x ≠ y → #(univ.filter (fun P : Pairing n => mate P x = y)) ≤ F₁)
    (two : ∀ x y : Port n, x.1 ≠ y.1 →
      #(univ.filter (fun P : Pairing n => mate P x = y ∧ mate P (other x) = other y)) ≤ F₂)
    (scale₁ : (2*n-1)*F₁ ≤ Fintype.card (Pairing n))
    (scale₂ : (2*n-1)*(2*n-3)*F₂ ≤ Fintype.card (Pairing n)) :
    ∑ P : Pairing n, defect R P ≤ (4*(d+1)+6)*Fintype.card (Pairing n) := by
  let M := Fintype.card (Pairing n)
  have k₁ : 2*n ≤ 2*(2*n-1) := by omega
  let t := 2*n-3
  have tl : 1 ≤ t := by unfold t; omega
  have e₁ : 2*n = t+3 := by unfold t; omega
  have e₂ : 2*n-1 = t+2 := by unfold t; omega
  have k₂ : (2*n)^2 ≤ 6*((2*n-1)*(2*n-3)) := by
    change (2*n)^2 ≤ 6*((2*n-1)*t)
    rw [e₂,e₁]
    nlinarith only [tl,Nat.mul_self_le_mul_self tl]
  have f₁ : 2*n*F₁ ≤ 2*M := by
    calc
      _ ≤ (2*(2*n-1))*F₁ := Nat.mul_le_mul_right _ k₁
      _ ≤ _ := by simpa only [mul_assoc] using Nat.mul_le_mul_left 2 scale₁
  have f₂ : (2*n)^2*F₂ ≤ 6*M := by
    calc
      _ ≤ (6*((2*n-1)*(2*n-3)))*F₂ := Nat.mul_le_mul_right _ k₂
      _ ≤ _ := by simpa only [mul_assoc] using Nat.mul_le_mul_left 6 scale₂
  have sum_eq : (∑ P : Pairing n, defect R P) =
      ∑ x : Port n, #(univ.filter (fun P => clash R P x)) :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s:=univ) (t:=univ) (clash R)
  have sum_lb : (∑ x : Port n, #(univ.filter (fun P => clash R P x))) ≤
      (2*n)*(2*(d+1)*F₁+2*n*F₂) := by
    calc
      _ ≤ ∑ _x : Port n, (2*(d+1)*F₁+2*n*F₂) := sum_le_sum (fun x _ => one_site_bad_bound R x reddeg one two)
      _ = _ := by simp [Fintype.card_prod,mul_comm,mul_assoc,mul_left_comm]
  rw [sum_eq]
  refine sum_lb.trans ?_
  change (2*n)*(2*(d+1)*F₁+2*n*F₂) ≤ (4*(d+1)+6)*M
  have p := Nat.mul_le_mul_left (2*(d+1)) f₁
  nlinarith only [p,f₂]

theorem clean_avoids_from_pair_counts
    {F₁ F₂ d : ℕ} (hn : 2*(4*(d+1)+6)+8*(d+3) ≤ n)
    (reddeg : ∀ v, #(univ.filter (R v)) ≤ d)
    (sym : ∀ ⦃i j : Fin n⦄, R i j → R j i)
    (one : ∀ x y : Port n, x ≠ y → #(univ.filter (fun P : Pairing n => mate P x = y)) ≤ F₁)
    (two : ∀ x y : Port n, x.1 ≠ y.1 →
      #(univ.filter (fun P : Pairing n => mate P x = y ∧ mate P (other x) = other y)) ≤ F₂)
    (scale₁ : (2*n-1)*F₁ ≤ Fintype.card (Pairing n))
    (scale₂ : (2*n-1)*(2*n-3)*F₂ ≤ Fintype.card (Pairing n)) :
    Fintype.card (Pairing n) ≤
      (2*(4*(d+3)+1)^(2*(4*(d+1)+6))) * #(univ.filter (fun P : Pairing n => ∀ x, ¬clash R P x)) :=
  clean_from_mean R sym reddeg hn (by omega)
    (actual_mean_from_pair_counts R (by omega) reddeg one two scale₁ scale₂)

#print axioms actual_mean_from_pair_counts
#print axioms clean_avoids_from_pair_counts
end Response.Regular.DotOuter.Blue
