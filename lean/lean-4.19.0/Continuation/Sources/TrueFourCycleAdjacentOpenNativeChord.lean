module

-- Source-only: literal triple-codegree charge for an induced chord on a real anchored word.
public import TrueFourCycleAdjacentOpenMarkedWord
public import TrueFourCycleAdjacentTripleGuardGeometry
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [Fintype V]

theorem adjacent_real_spoke_restricted_landing_row {n : ℕ}
    (G : Graph) (hG : Canonical G) (v : Fin n) (l : V↪Fin n)
    (hS : ∀ y,edge v.val (l y).val∈G)
    (M : AdjacentOpenPositiveStep V) {P : ℝ} (hP : 0≤P)
    (he : ∀ x y,M.weight x y≤P)
    (hSupport : ∀ x y,edge (l x).val (l y).val∉G → M.weight x y=0)
    (J : ℕ) (hTriple : ∀ r : Fin 3↪Fin n,(tripleNeighbourFinset G r).card≤J)
    (x u : V) (hux : u≠x) :
    (∑ y,if edge (l x).val (l y).val∈G then M.weight u y else 0)≤(J:ℝ)*P := by
  classical
  have hNo (y : V) : v≠l y := by
    intro h
    have hc := hG _ (hS y)
    rw [h,edge_of_le (le_refl (l y).val)] at hc
    exact (lt_irrefl _ hc).elim
  have hOld : l u≠l x := fun h=>hux (l.injective h)
  let r : Fin 3↪Fin n := ⟨![v,l u,l x],by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      simp_all [hNo u,hNo x,Ne.symm (hNo u),Ne.symm (hNo x),Ne.symm hOld]⟩
  let F : Finset V := Finset.univ.filter
    (fun y=>edge (l x).val (l y).val∈G ∧ edge (l u).val (l y).val∈G)
  have hSub : F.map l⊆tripleNeighbourFinset G r := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hz
    have hY := (Finset.mem_filter.mp hy).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    intro j
    fin_cases j
    · exact hS y
    · exact hY.2
    · exact hY.1
  have hCard : (F.card:ℝ)≤J := by
    have h := (Finset.card_le_card hSub).trans (hTriple r)
    rw [Finset.card_map] at h
    exact_mod_cast h
  calc
    _≤∑ y,if y∈F then P else 0 := by
      apply Finset.sum_le_sum
      intro y _
      by_cases hx : edge (l x).val (l y).val∈G <;>
        by_cases hu : edge (l u).val (l y).val∈G
      · simpa [F,hx,hu] using he u y
      · simp [F,hx,hu,hSupport u y hu]
      · simp [F,hx]
      · simp [F,hx]
    _=(F.card:ℝ)*P := by
      rw [←Finset.sum_filter]
      simp [Finset.sum_const,nsmul_eq_mul]
    _≤_ := mul_le_mul_of_nonneg_right hCard hP

theorem adjacent_real_induced_chord_word_charge {n : ℕ}
    (G : Graph) (hG : Canonical G) (v : Fin n) (l : V↪Fin n)
    (hS : ∀ y,edge v.val (l y).val∈G)
    (w₀ w₁ : List (AdjacentOpenPositiveStep V)) (M : AdjacentOpenPositiveStep V)
    (w₂ : List (AdjacentOpenPositiveStep V)) (x₀ : V) {P : ℝ} (hP : 0≤P)
    (he : ∀ x y,M.weight x y≤P)
    (hSupport : ∀ x y,edge (l x).val (l y).val∉G → M.weight x y=0)
    (J : ℕ) (hTriple : ∀ r : Fin 3↪Fin n,(tripleNeighbourFinset G r).card≤J) :
    adjacentOpenLaterLanding (fun x y=>edge (l x).val (l y).val∈G) w₀ w₁ M w₂ x₀≤
      adjacentPositiveWordCap w₀*adjacentPositiveWordCap w₁*((J:ℝ)*P)*adjacentPositiveWordCap w₂ := by
  apply adjacent_positive_later_landing_bound _ _ _ _ _ _ (by positivity)
  intro x u hux
  refine le_of_eq_of_le ?_ (adjacent_real_spoke_restricted_landing_row G hG v l hS M hP he hSupport J hTriple x u hux)
  refine Finset.sum_congr rfl fun y _=>?_
  by_cases hx : edge (l x).val (l y).val∈G
  · rw [ite_eq_left hx,ite_eq_left hx]
  · rw [ite_eq_right hx,ite_eq_right hx]

#print axioms adjacent_real_induced_chord_word_charge
end
end JSP960.TrueFourCycle
