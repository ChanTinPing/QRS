module

public import CriticalQueryTrueResidualActualNativeLateRMS0795
public import CriticalQueryTrueResidualActualNativeGram
public import CriticalQueryActualLateNativeStoppedHoleDensity
public import CriticalQueryTrueResidualForestNativeCodegreeSecond
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Filter Predictable Poissonization FIFO JSP960.BookJointSurvival.Timeline
open JSP960.TerminalDegreeAdaptive
open scoped Topology Classical
noncomputable section

theorem forest_gram_diagonal_from_off_cap {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) (D B : ℝ)
    (hx : degreeReal G x≤D)
    (hOff : ∀y,y≠x → residualRawTwoWalks G y x≤B) :
    residualColumnGram (residualMeanCenteredCodegree G) x x≤D^2+(Fintype.card V:ℝ)*B^2 := by
  let A := fun y=>residualRawTwoWalks G y x
  let N := (Fintype.card V:ℝ)
  let M := (∑ y,A y)/N
  have hN : 0<N := by unfold N; positivity
  have hm : N*M=∑ y,A y := by unfold M; field_simp
  have he : residualColumnGram (residualMeanCenteredCodegree G) x x = ∑ y,(A y-M)^2 := by
    unfold residualColumnGram
    apply sum_congr rfl
    intro y _
    change (A y-M)*(A y-M)=_
    ring
  rw [he]
  have hCenter : (∑ y,(A y-M)^2)≤∑ y,(A y)^2 := by
    have hE : (∑ y,(A y-M)^2)=(∑ y,(A y)^2)-N*M^2 := by
      simp_rw [show ∀ x : ℝ,(x-M)^2=x^2-2*M*x+M^2 from fun _=>by ring]
      rw [sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul,card_univ]
      change _ + N*M^2 = _
      rw [←hm]
      ring
    rw [hE]
    exact sub_le_self _ (by positivity)
  refine hCenter.trans ?_
  rw [←sum_erase_add _ _ (mem_univ x)]
  have hDx : A x=degreeReal G x := by
    unfold A residualRawTwoWalks degreeReal
    have hEq : hostHits G x (neighbors G x)=neighbors G x := by
      ext y; simp [neighbors,hostHits]
    rw [hEq]
  rw [hDx]
  have hd0 : 0≤degreeReal G x := by unfold degreeReal; positivity
  have hDiag := pow_le_pow_left₀ hd0 hx 2
  have hOff' : (∑ y∈(univ : Finset V).erase x,(A y)^2)≤N*B^2 := by
    calc
      _ ≤ ∑ _y∈(univ : Finset V).erase x,B^2 := by
        apply sum_le_sum
        intro y hy
        exact pow_le_pow_left₀ (by unfold residualRawTwoWalks; positivity) (hOff y (mem_erase.mp hy).1) 2
      _ ≤ ∑ _y : V,B^2 := sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _=>sq_nonneg _)
      _ = _ := by simp [N]
  linarith only [hDiag,hOff']

#print axioms forest_gram_diagonal_from_off_cap
end
end JSP960.CriticalQuery.FixedSample
