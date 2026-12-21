module

-- Source-only: occupied fourth labels in the private signed Gram correction.
public import TrueFourCycleAdjacentOpenCompareLedger
public import TrueFourCycleAdjacentTripleGuardGeometry
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.BookJointSurvival Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

/-- On the physical occupied fourth-label mask, both passive estimates
can be large only on the literal triple neighbourhood. The one-large
terms pay pair counts and the zero-large term just one vertex degree. -/
theorem adjacent_open_private_occupied_mask_bill {n : ℕ}
    (g : Graph) (w : AdjacentWedgeKey n) (B : Fin n→Fin n→ℝ)
    {β c D₀ D₂ : ℝ} (hβ : 0≤β) (hc : 0≤c)
    (hEntry : ∀ x y,|B x y|≤c+(if edge x.val y.val∈g then β else 0))
    (hDeg : ((univ.filter (fun z : Fin n=>edge w.v.val z.val∈g)).card:ℝ)≤D₀)
    (hPair : ∀ u : Fin n,(u=w.a ∨ u=w.c) →
      ((univ.filter (fun z : Fin n=>edge w.v.val z.val∈g ∧ edge u.val z.val∈g)).card:ℝ)≤D₂)
    (J : ℕ) (hTriple : ∀ r : Fin 3↪Fin n,(tripleNeighbourFinset g r).card≤J) :
    (∑ z : Fin n,if edge w.v.val z.val∈g then |B w.c z*B z w.a| else 0) ≤
      c^2*D₀+2*c*β*D₂+β^2*(J:ℝ) := by
  let P (a : Fin n) (z : Fin n) := edge a.val z.val∈g
  let h (a : Fin n) (z : Fin n) := if P a z then (1:ℝ) else 0
  let R : Fin 3↪Fin n := ⟨![w.v,w.a,w.c],by
    have h₁ : w.v≠w.a := w.property.1
    have h₂ : w.v≠w.c := w.property.2.1
    have h₃ : w.a≠w.c := w.property.2.2
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [h₁,h₂,h₃,Ne.symm h₁,Ne.symm h₂,Ne.symm h₃]⟩
  have hCard (p : Fin n→Prop) [DecidablePred p] :
      (∑ z,if p z then (1:ℝ) else 0)=((univ.filter p).card:ℝ) := by
    rw [←sum_filter]
    simp
  have hA (z : Fin n) : |B w.c z|≤c+β*h w.c z := by
    by_cases hZ : edge w.c.val z.val∈g <;> simpa [h,P,hZ] using hEntry w.c z
  have hB (z : Fin n) : |B z w.a|≤c+β*h w.a z := by
    have ht := hEntry z w.a
    rw [edge_comm z.val w.a.val] at ht
    by_cases hZ : edge w.a.val z.val∈g <;> simpa [h,P,hZ] using ht
  have hh (u z : Fin n) : 0≤h u z := by unfold h; split <;> norm_num
  have ht (z : Fin n) :
      (if P w.v z then |B w.c z*B z w.a| else 0) ≤
        h w.v z*(c^2+c*β*h w.a z+c*β*h w.c z+β^2*h w.a z*h w.c z) := by
    by_cases hz : P w.v z
    · rw [if_pos hz,abs_mul]
      simp only [h,hz,if_true,one_mul]
      refine (mul_le_mul (hA z) (hB z) (abs_nonneg _) (add_nonneg hc (mul_nonneg hβ (hh _ _)))).trans_eq ?_
      ring
    · simp [h,hz]
  have hTwo (u : Fin n) (hu : u=w.a ∨ u=w.c) :
      (∑ z,h w.v z*h u z)≤D₂ := by
    have he (z : Fin n) : h w.v z*h u z=(if P w.v z ∧ P u z then 1 else 0) := by
      by_cases hz : P w.v z <;> by_cases hu : P u z <;> simp [h,hz,hu]
    simp_rw [he]
    rw [hCard]
    exact hPair u hu
  have hThree : (∑ z,h w.v z*h w.a z*h w.c z)≤(J:ℝ) := by
    have he (z : Fin n) : h w.v z*h w.a z*h w.c z=
        (if P w.v z ∧ P w.a z ∧ P w.c z then 1 else 0) := by
      by_cases hv : P w.v z <;> by_cases ha : P w.a z <;> by_cases hc : P w.c z <;> simp [h,hv,ha,hc]
    simp_rw [he]
    rw [hCard]
    have hs : univ.filter (fun z=>P w.v z ∧ P w.a z ∧ P w.c z) =
        tripleNeighbourFinset g R := by
      ext z
      simp only [tripleNeighbourFinset,mem_filter,mem_univ,true_and]
      constructor
      · intro hz j
        fin_cases j
        · exact hz.1
        · exact hz.2.1
        · exact hz.2.2
      · intro hz
        exact ⟨hz 0,hz 1,hz 2⟩
    rw [hs]
    exact_mod_cast (hTriple R)
  have hOne : (∑ z,h w.v z)≤D₀ := by unfold h; rw [hCard]; exact hDeg
  change (∑ z,if P w.v z then |B w.c z*B z w.a| else 0)≤_
  refine (sum_le_sum (fun z _=>ht z)).trans ?_
  have hrw (z : Fin n) :
      h w.v z*(c^2+c*β*h w.a z+c*β*h w.c z+β^2*h w.a z*h w.c z)=
        c^2*h w.v z+(c*β)*(h w.v z*h w.a z)+(c*β)*(h w.v z*h w.c z)+
          β^2*(h w.v z*h w.a z*h w.c z) := by ring
  simp_rw [hrw]
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,←mul_sum,←mul_sum]
  have h1 := mul_le_mul_of_nonneg_left hOne (sq_nonneg c)
  have h2 := mul_le_mul_of_nonneg_left (hTwo _ (Or.inl rfl)) (mul_nonneg hc hβ)
  have h3 := mul_le_mul_of_nonneg_left (hTwo _ (Or.inr rfl)) (mul_nonneg hc hβ)
  have h4 := mul_le_mul_of_nonneg_left hThree (sq_nonneg β)
  nlinarith only [h1,h2,h3,h4]

#print axioms adjacent_open_private_occupied_mask_bill
end
end JSP960.TrueFourCycle
