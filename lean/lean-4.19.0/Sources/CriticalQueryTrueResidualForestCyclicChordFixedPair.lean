module

public import CriticalQueryTrueResidualForestCyclicChordExact
public import CriticalQueryTrueResidualForestCyclicChordKernel
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem forest_arc_chord_bilinear_budget
    (G : SimpleGraph V) (P : V→V→ℝ) (w : V→ℝ) (b c δ R : ℝ)
    (hc : 0≤c) (hδ : 0≤δ)
    (hP : ∀ x y,0≤P x y) (hCap : ∀ x y,P x y≤b) (hRow : ∀ x,∑ y,P x y=1)
    (hCD : ∀ x y,x≠y → (∑ z,if G.Adj y z then P x z else 0)≤c)
    (hStat : ∀ y,∑ x,w x*P x y=w y)
    (hw : ∀ x,0<w x) (hwt : ∑ x,w x=1) (hwR : ∀ x y,w x/w y≤R)
    (hL2 : ∀ f : V→ℝ,(∑ x,w x*(forestKernelApply univ (fun a b=>P a b-w b) f x)^2)≤
      δ*(∑ x,w x*(f x)^2)) (s l : ℕ) :
    (∑ x,∑ y,(if G.Adj x y then forestKernelIterate univ P (forestPointAtom y) (s+2) x else 0)*
      forestKernelIterate univ P (forestPointAtom x) l y)≤
      (b+c)*(1+(Fintype.card V:ℝ)*Real.sqrt (δ^l*R)) := by
  classical
  let E := Real.sqrt (δ^l*R)
  let Q := fun (x y : V)=>if G.Adj x y then
    forestKernelIterate univ P (forestPointAtom y) (s+2) x else 0
  have hQ (x y : V) : 0≤Q x y := by
    unfold Q
    split
    · exact forest_kernel_atom_iterate_nonneg univ P (fun x _ y _=>hP x y) y (s+2) x (mem_univ x)
    · exact le_rfl
  have hLong (x y : V) : forestKernelIterate univ P (forestPointAtom x) l y≤w x+E := by
    have h := forest_kernel_pointwise_mix P w δ hδ hRow hStat hw hwt hL2 l y x
    have hE : Real.sqrt (δ^l*w x/w y)≤E := by
      unfold E
      apply Real.sqrt_le_sqrt
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hwR x y) (pow_nonneg hδ _)
    linarith only [(abs_le.mp (h.trans hE)).2]
  change (∑ x,∑ y,Q x y*forestKernelIterate univ P (forestPointAtom x) l y)≤_
  calc
    _ ≤ ∑ x,∑ y,Q x y*(w x+E) :=
      sum_le_sum (fun x _=>sum_le_sum (fun y _=>mul_le_mul_of_nonneg_left (hLong x y) (hQ x y)))
    _ ≤ ∑ x,(b+c)*(w x+E) := by
      apply sum_le_sum
      intro x _
      rw [←sum_mul]
      exact mul_le_mul_of_nonneg_right (forest_arc_chord_short_mass G P b c hc hP hCap hRow hCD s x)
        (add_nonneg (hw x).le (Real.sqrt_nonneg _))
    _ = _ := by rw [←mul_sum,sum_add_distrib,hwt,sum_const,card_univ,nsmul_eq_mul]

theorem forest_chord_cycle_fixed_pair
    (G : SimpleGraph V) (P : V→V→ℝ) (w : V→ℝ) (b c δ R : ℝ)
    (hc : 0≤c) (hδ : 0≤δ)
    (hP : ∀ x y,0≤P x y) (hCap : ∀ x y,P x y≤b) (hRow : ∀ x,∑ y,P x y=1)
    (hCD : ∀ x y,x≠y → (∑ z,if G.Adj y z then P x z else 0)≤c)
    (hStat : ∀ y,∑ x,w x*P x y=w y)
    (hw : ∀ x,0<w x) (hwt : ∑ x,w x=1) (hwR : ∀ x y,w x/w y≤R)
    (hL2 : ∀ f : V→ℝ,(∑ x,w x*(forestKernelApply univ (fun a b=>P a b-w b) f x)^2)≤
      δ*(∑ x,w x*(f x)^2)) (s l : ℕ) :
    (∑ g : (Fin ((s+2)+(l+1))→V),
        if G.Adj (g 0) (g (Fin.natAdd (s+2) (0 : Fin (l+1)))) then forestCyclicTapeWeight P g else 0)≤
      (b+c)*(1+(Fintype.card V:ℝ)*Real.sqrt (δ^(l+1)*R)) := by
  classical
  let F := fun x y=>if G.Adj x y then (1:ℝ) else 0
  have he := forest_cyclic_weighted_chord_exact P F (s+1) l
  have he' :
      (∑ g : (Fin ((s+2)+(l+1))→V),
        if G.Adj (g 0) (g (Fin.natAdd (s+2) (0 : Fin (l+1)))) then forestCyclicTapeWeight P g else 0)=
      ∑ g : (Fin ((s+2)+(l+1))→V),F (g 0) (g (Fin.natAdd (s+2) (0 : Fin (l+1))))*
        forestCyclicTapeWeight P g := by
    apply sum_congr rfl
    intro g _
    unfold F
    split <;> simp
  rw [he',he]
  unfold F
  simp only [ite_mul,one_mul,zero_mul]
  simpa only [ite_mul,zero_mul] using
    forest_arc_chord_bilinear_budget G P w b c δ R hc hδ hP hCap hRow hCD hStat hw hwt hwR hL2 s (l+1)

end
end JSP960.CriticalQuery.FixedSample

