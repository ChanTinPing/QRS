module

public import BookPrivateCavitySameMStaticTrueDegreeGatePolynomial
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped Classical
noncomputable section
variable {ι : Type*} [DecidableEq ι]

def degreeGateSelectionWeight (a : ℝ) (A X : Finset ι) : ℝ :=
  ∏ i∈A,(if i∈X then a else 1-a)

/-- The polynomial gate mean is literally the sum over all independent
Bernoulli outcomes with their correct product weights. -/
theorem degree_gate_mean_is_bernoulli_sum (q : Finset ι→ℝ) (A : List ι) (hA : A.Nodup)
    (S : Finset ι) (a : ℝ) :
    degreeGateMean q A S a =
      ∑ X∈A.toFinset.powerset,degreeGateSelectionWeight a A.toFinset X*q (S∪X) := by
  induction A generalizing S with
  | nil => simp [degreeGateMean,degreeGateSelectionWeight]
  | cons t A ih =>
    let F := A.toFinset
    have h := List.nodup_cons.mp hA
    have ht : t∉F := fun hh=>h.1 (List.mem_toFinset.mp hh)
    simp only [List.toFinset_cons,degreeGateMean]
    change (1-a)*degreeGateMean q A S a+a*degreeGateMean q A (insert t S) a =
      ∑ X∈(insert t F).powerset,degreeGateSelectionWeight a (insert t F) X*q (S∪X)
    have hDis : Disjoint F.powerset (F.powerset.image (insert t)) := by
      apply disjoint_left.mpr
      intro X hX hI
      obtain ⟨Y,hY,rfl⟩ := mem_image.mp hI
      exact ht ((mem_powerset.mp hX) (mem_insert_self _ _))
    have hInj : Set.InjOn (insert t) (↑(F.powerset) : Set (Finset ι)) := by
      intro X hX Y hY hEq
      have hx : t∉X := fun h=>(ht ((mem_powerset.mp hX) h))
      have hy : t∉Y := fun h=>(ht ((mem_powerset.mp hY) h))
      have H := congrArg (fun R : Finset ι=>R.erase t) hEq
      dsimp only at H
      rwa [erase_insert hx,erase_insert hy] at H
    have hFilter (X : Finset ι) (hX : X∈F.powerset) :
        degreeGateSelectionWeight a (insert t F) X=(1-a)*degreeGateSelectionWeight a F X := by
      have hn : t∉X := fun h=>(ht ((mem_powerset.mp hX) h))
      simp [degreeGateSelectionWeight,prod_insert,ht,hn]
    have hInsert (X : Finset ι) :
        degreeGateSelectionWeight a (insert t F) (insert t X)=a*degreeGateSelectionWeight a F X := by
      rw [degreeGateSelectionWeight,prod_insert ht]
      simp only [mem_insert_self,if_true]
      rw [degreeGateSelectionWeight]
      congr 1
      apply prod_congr rfl
      intro u hu
      have hut : u≠t := fun heq=>ht (heq ▸ hu)
      simp [hut]
    rw [ih h.2 S, ih h.2 (insert t S), powerset_insert,sum_union hDis]
    rw [sum_image (fun _ hx _ hy H=>hInj hx hy H)]
    rw [mul_sum,mul_sum]
    congr 1
    · apply sum_congr rfl
      intro X hX
      rw [hFilter X hX]
      ring
    · apply sum_congr rfl
      intro X _
      rw [hInsert]
      have hU : insert t S∪X=S∪insert t X := by ext u; simp
      rw [hU]
      ring
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
