module

public import CriticalQueryTrueResidualForestNativeChordCap
public import CriticalQueryTrueResidualForestNativeJansonHole
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem forest_induced_ring_sharp_relative (G : SimpleGraph V) (P : V→V→ℝ) (w : V→ℝ)
    (b c D δ E F₃ : ℝ) (hδ : 0≤δ) (hb : 0≤b) (hc : 0≤c)
    (hP : ∀ x y,0≤P x y) (hCap : ∀ x y,P x y≤b)
    (hD : ∀ x,(∑ y,if G.Adj x y then (1:ℝ) else 0)≤D)
    (hLong : ∀ x y : V,x≠y→∀ j≥2,forestKernelIterate univ P (forestPointAtom y) j x≤c)
    (hRow : ∀ x,∑ y,P x y=1) (hStat : ∀ y,∑ x,w x*P x y=w y)
    (hw : ∀ x,0<w x) (hwt : ∑ x,w x=1)
    (hDB : ∀ x y,w x*P x y=w y*P y x)
    (hL2 : ∀ f : V→ℝ,(∑ x,w x*(forestKernelApply univ (fun a b=>P a b-w b) f x)^2)≤
      δ*(∑ x,w x*(f x)^2))
    (hTrace3 : ∀j,3≤j→forestWalkTrace univ P j≤1+F₃) (hF₃ : 0≤F₃)
    (hSix : forestWalkTrace univ P 6-1≤E) (m : ℕ) (hm : 6≤m+1) :
    |(∑ g : (Fin (m+1)→V),if forestInducedTape G g then forestCyclicTapeWeight P g else 0)-1|≤
      Real.sqrt (δ^(m+1-6))*E+((m+1:ℕ):ℝ)^2*(b*(1+F₃)+(Fintype.card V:ℝ)*D*c^2) := by
  classical
  let A := ∑ g : (Fin (m+1)→V),if forestInducedTape G g then forestCyclicTapeWeight P g else 0
  let B := forestInjectiveCycleWeight (n:=m+1) P
  let C := ∑ g : (Fin (m+1)→V),if Function.Injective g ∧
      (∃ i j,forestTapeNonadjacent i j ∧ G.Adj (g i) (g j))
    then forestCyclicTapeWeight P g else 0
  have hC : 0≤C := sum_nonneg (fun g _=>by
    split
    · exact prod_nonneg (fun _ _=>hP _ _)
    · exact le_rfl)
  have hSum : B=A+C := by
    unfold B A C forestInjectiveCycleWeight forestInducedTape
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro g _
    by_cases hg : Function.Injective g <;> by_cases hq : ∃ i j,forestTapeNonadjacent i j ∧ G.Adj (g i) (g j) <;> simp [hg,hq]
  have hD0 : 0≤D := by
    by_cases h : Nonempty V
    · obtain ⟨x⟩ := h
      exact (sum_nonneg (fun y _=>by split <;> positivity)).trans (hD x)
    · exfalso
      have hW := hwt
      letI : IsEmpty V := not_nonempty_iff.mp h
      simp at hW
  have hCh := forest_cyclic_chord_union_bound G P hP ((Fintype.card V:ℝ)*D*c^2) (by positivity)
    (forest_chord_mass_from_return_cap G P c D hc hP hD hLong (m+1))
  have hCB : C≤((m+1:ℕ):ℝ)^2*((Fintype.card V:ℝ)*D*c^2) := by
    refine le_trans ?_ hCh
    unfold C
    apply sum_le_sum
    intro g _
    by_cases hg : Function.Injective g <;> by_cases hq : ∃ i j,forestTapeNonadjacent i j ∧ G.Adj (g i) (g j)
      <;> simp [hg,hq,forestCyclicTapeWeight,prod_nonneg (fun _ _=>hP _ _)]
  have hR := forest_reversible_medium_cycle_relative P w b δ E F₃ hδ hb hP hCap hRow hStat hw hwt hDB hL2 hTrace3 hF₃ hSix m hm
  change |B-1|≤_ at hR
  change |A-1|≤_
  rw [show A-1=(B-1)+(-C) by rw [hSum]; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg,abs_of_nonneg hC]
  exact (add_le_add hR hCB).trans_eq (by ring)

#print axioms forest_induced_ring_sharp_relative
end
end JSP960.CriticalQuery.FixedSample
