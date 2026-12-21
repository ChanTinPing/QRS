module

public import CriticalQueryTrueResidualOverlap
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]

theorem residual_degree_real_decomposition
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V) (D θ : ℝ)
    (x : V) (hx : x∈residualClosedHole G univ P) :
    ((hostHits G x (residualClosedHole G univ P)).card:ℝ)-(D-θ*P.card) =
      (degreeReal G x-D) -(∑ y∈P, (codegreeOff G y x-θ)) -
      (((neighbors G x∩P)\neighborUnion G univ P).card:ℝ) + residualOvercount G P x := by
  classical
  have h := exact_fresh_depletion G univ P P x
  have hxP : x∉P := (mem_residualClosedHole_iff G univ P x).mp hx |>.2.1
  have hRaw : (∑ y∈P,codegreeOff G y x)=(∑ y∈P,(hostHits G y (neighbors G x)).card:ℕ) := by
    rw [Nat.cast_sum]
    apply sum_congr rfl
    intro y hy
    simp [codegreeOff,show y≠x from fun he=>hxP (he▸hy)]
  have hR :
      ((hostHits G x (residualClosedHole G univ P)).card:ℝ)+
        (∑ y∈P,(hostHits G y (neighbors G x)).card:ℕ)+
        (((neighbors G x∩P)\neighborUnion G univ P).card:ℝ) =
      degreeReal G x+residualOvercount G P x := by
    have H :
        (hostHits G x (residualClosedHole G univ P)).card+
          (∑ y∈P,(hostHits G y (neighbors G x)).card)+
          ((neighbors G x∩P)\neighborUnion G univ P).card =
        (neighbors G x).card+residualOvercount G P x := h
    unfold degreeReal
    exact_mod_cast H
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,hRaw]
  linarith only [hR]

/-- Deterministic squared relative-degree numerator for the actual late
host. The four terms retain their natural scales: inherited variance,
centered pair loss, processed-neighbor deletion, and overlap correction. -/
theorem true_residual_degree_variance_budget
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V) (D θ A B' : ℝ)
    (Δ B L : ℕ) (hΔ : ∀ x,(neighbors G x).card≤Δ)
    (hCodeg : ∀ x y,x≠y → (hostHits G x (neighbors G y)).card≤B)
    (hL : ∀ x∈residualClosedHole G univ P,(hostHits G x P).card≤L)
    (hB' : 0≤B')
    (hDiag : ∀ x,residualColumnGram (fun u z=>codegreeOff G z u-θ) x x≤A)
    (hOff : ∀ x y,x≠y → residualColumnGram (fun u z=>codegreeOff G z u-θ) x y≤B') :
    let U := residualClosedHole G univ P
    ∑ x∈U,(((hostHits G x U).card:ℝ)-(D-θ*P.card))^2 ≤
      4*((∑ x,(degreeReal G x-D)^2)+
          ((P.card:ℝ)*A+(P.card:ℝ)^2*B')+(U.card:ℝ)*(L:ℝ)^2+
          ((P.card*B*(Δ*(P.card.choose 2*B)):ℕ):ℝ)) := by
  classical
  dsimp only
  let U := residualClosedHole G univ P
  let C x := ∑ y∈P,(codegreeOff G y x-θ)
  let H x := (((neighbors G x∩P)\neighborUnion G univ P).card:ℝ)
  let O x := (residualOvercount G P x:ℝ)
  have hUp (x : V) (hx : x∈U) : (((hostHits G x U).card:ℝ)-(D-θ*P.card))^2 ≤
      4*((degreeReal G x-D)^2+(C x)^2+(H x)^2+(O x)^2) := by
    rw [residual_degree_real_decomposition G P D θ x hx]
    change ((degreeReal G x-D)-C x-H x+O x)^2≤_
    set a := degreeReal G x-D
    set b := C x
    set c := H x
    set d := O x
    nlinarith only [sq_nonneg (a+b),sq_nonneg (a+c),sq_nonneg (a-d),
      sq_nonneg (b-c),sq_nonneg (b+d),sq_nonneg (c+d)]
  have hU : Disjoint U P := by
    apply disjoint_left.mpr
    intro x hx hP
    exact (mem_residualClosedHole_iff G univ P x).mp hx |>.2.1 hP
  have h1 : (∑ x∈U,(degreeReal G x-D)^2)≤∑ x,(degreeReal G x-D)^2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ U) (fun x _ _=>sq_nonneg _)
  have h2 : (∑ x∈U,(C x)^2)≤(P.card:ℝ)*A+(P.card:ℝ)^2*B' :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ U) (fun x _ _=>sq_nonneg (C x))).trans
      (residual_centered_column_sum_bound _ P A B' hB' hDiag hOff)
  have hL' (x : V) (hx : x∈U) : H x≤L := by
    have hSub : (neighbors G x∩P)\neighborUnion G univ P⊆hostHits G x P := by
      intro u hu
      have h := mem_inter.mp (mem_sdiff.mp hu).1
      exact mem_filter.mpr ⟨h.2,(mem_filter.mp h.1).2⟩
    have hB := (card_le_card hSub).trans (hL x hx)
    unfold H
    exact_mod_cast hB
  have h3 : (∑ x∈U,(H x)^2)≤(U.card:ℝ)*(L:ℝ)^2 := by
    have H₁ := (sum_le_sum (s:=U) (fun x hx=>pow_le_pow_left₀
      (by unfold H; positivity) (hL' x hx) 2))
    rwa [sum_const,nsmul_eq_mul] at H₁
  have h4 : (∑ x∈U,(O x)^2)≤((P.card*B*(Δ*(P.card.choose 2*B)):ℕ):ℝ) := by
    unfold O
    exact_mod_cast residual_overcount_square_bound G U P Δ B hU hΔ hCodeg
  apply (sum_le_sum (s:=U) (fun x hx=>hUp x hx)).trans
  simp only [←mul_sum,sum_add_distrib]
  linarith only [h1,h2,h3,h4]

end
end JSP960.CriticalQuery.FixedSample
