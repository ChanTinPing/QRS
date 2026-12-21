module

public import TrueFourCycleNonincidentFixedTemplateBudget
public import TrueFourCycleNonincidentActualMarkov
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.WitnessMass JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.CodegreeMomentAssembly MeasureTheory Set Filter
open scoped BigOperators
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P

/-- An upper bound on centered nonincident changes can use a deterministic
envelope for the actual (possibly random) terminal density. Actual absent
rim factors are bounded by this envelope before averaging. -/
theorem annealed_nonincident_sum_commute
    {X H : Type*} (T : Finset X) (Q : OutcomeLaw H) (good : H→Prop)
    (p : ℝ) (L : ℕ) (d : X→H→ℝ) :
    (∑ h∈Q.outcomes,Q.weight h*(if good h then ∑ x∈T,p^(4-L)*d x h else 0)) =
    ∑ x∈T,p^(4-L)*(∑ h∈Q.outcomes,Q.weight h*(if good h then d x h else 0)) := by
  classical
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h hh
  by_cases hg : good h <;> simp [hg,Finset.mul_sum,mul_comm,mul_left_comm,mul_assoc]

/-- Finish a labelled group with exactly L live queried rim edges. The
finite case data impose only the deterministic number of placements and
the already priced per-placement annealed bound. No new random estimates. -/
theorem nonincident_native_fixed_group_expected
    {X H : Type*} (T : Finset X) (Q : OutcomeLaw H) (good : H→Prop)
    (n L J k : ℕ) (hn : 1≤n) (hL : L≤4) (hT : T.card≤J*n^4)
    (q p c D β : ℝ) (hq : 0≤q) (hp : 0≤p) (hp₁ : p≤1)
    (hc : 0≤c) (hQ : q≤3*(n:ℝ)^(-(1:ℝ)/2+1/10000000000))
    (hP : p≤c*(n:ℝ)^(-(1:ℝ)/2)) (hD : 0<D)
    (hPool : (n:ℝ)*q^2≤(11/10:ℝ)*D) (hβ : β≤16)
    (hK : ((k+4:ℕ):ℝ)≤(n:ℝ)^(1/8000:ℝ))
    (hC : 1+2*D≤(n:ℝ)^(1/8000:ℝ))
    (d : X→H→ℝ)
    (hU : ∀ x∈T,
      (∑ h∈Q.outcomes,Q.weight h*(if good h then d x h else 0)) ≤
      2*q^(L+2)*(81*((1521*(k+1)^1520:ℕ):ℝ)*((k+4:ℕ):ℝ)^160*
        (1+2*D)^1520*Real.exp (3*((n:ℝ)*q^2)*(β*timeBudget D)))+
        8*(n:ℝ)^(-20:ℝ)+4*(n:ℝ)^(-16:ℝ)) :
    (∑ h∈Q.outcomes,Q.weight h*(if good h then ∑ x∈T,p^(4-L)*d x h else 0)) ≤
      2*(J:ℝ)*((81*1521*3^(L+2)*c^(4-L))*(n:ℝ)^(71/50:ℝ)+6*(n:ℝ)^(-12:ℝ)) := by
  classical
  let P (x : X) := (∑ h∈Q.outcomes,Q.weight h*(if good h then d x h else 0))/2
  have hB := nonincident_native_weighted_sum_bound T n L J k hn hL hT q p c D β hq hp hp₁ hc
    hQ hP hD hPool hβ hK hC P (by
      intro x hx
      apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
      have hFactor (P X Y Z A B : ℝ) :
          2*P*(X*Y*Z)+8*A+4*B = (4*A+2*B+X*P*Y*Z)*2 := by ring
      exact (hU x hx).trans_eq (hFactor _ _ _ _ _ _))
  rw [annealed_nonincident_sum_commute]
  calc
    _ = 2*(∑ x∈T,p^(4-L)*P x) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      dsimp [P]
      ring
    _ ≤ _ := by rw [mul_assoc 2 (J:ℝ)]; exact mul_le_mul_of_nonneg_left hB (by norm_num)


/-- Encode all ordered labelled four-root placements and their finitely
many mask/queried-rim patterns without imposing further probabilistic
restrictions on the physical host. -/
theorem labelled_four_root_cells_card {X : Type*} (n J : ℕ)
    (T : Finset X) (enc : {x // x∈T}↪((Fin 4→Fin n)×Fin J)) :
    T.card≤J*n^4 := by
  have h := Fintype.card_le_of_injective enc enc.injective
  simpa [Nat.mul_comm] using h

theorem sum_nonincident_five_live_groups
    {H : Type*} (Q : OutcomeLaw H) (good : H→Prop) (n : ℕ) (s : Fin 5→H→ℝ)
    (C : Fin 5→ℝ)
    (hS : ∀ L,∑ h∈Q.outcomes,Q.weight h*(if good h then s L h else 0)≤
      C L*((n:ℝ)^(71/50:ℝ)+(n:ℝ)^(-12:ℝ))) :
    (∑ h∈Q.outcomes,Q.weight h*(if good h then ∑ L,s L h else 0))≤
      (∑ L,C L)*((n:ℝ)^(71/50:ℝ)+(n:ℝ)^(-12:ℝ)) := by
  classical
  have hEq :
      (∑ h∈Q.outcomes,Q.weight h*(if good h then ∑ L,s L h else 0)) =
      ∑ L,∑ h∈Q.outcomes,Q.weight h*(if good h then s L h else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro h _
    by_cases hg : good h <;> simp [hg,Finset.mul_sum]
  rw [hEq,Finset.sum_mul]
  exact Finset.sum_le_sum fun L _=>hS L

end
end JSP960.TrueFourCycle
