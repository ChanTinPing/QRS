module

public import CriticalQueryTrueResidualForestChordNeighborGeometry
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {I V : Type*} [Fintype I] [Fintype V] [DecidableEq I]

theorem forest_count_fixed_near_coordinate (A : V→Finset V) (R B : ℕ)
    (hB : ∀ v,(forestStepBall A v R).card≤B)
    (i j : I) (hij : i≠j) :
    ({f : I→V | f j∈forestStepBall A (f i) R} : Finset (I→V)).card ≤
      Fintype.card V^(Fintype.card I-1)*B := by
  classical
  let S : Finset (I→V) := univ.filter (fun f=>f j∈forestStepBall A (f i) R)
  let U := {x : I // x≠j}
  let c (v : V) := Fintype.equivFin ↥(forestStepBall A v R)
  have hCode (v w : V) (a : forestStepBall A v R) (d : forestStepBall A w R)
      (h : v=w) (he : (c v a).val=(c w d).val) : a.val=d.val := by
    cases h
    exact congrArg Subtype.val ((c v).injective (Fin.ext he))
  let e (f : S) : ((U→V) × Fin B) :=
    (fun z=>f.1 z.1,
      Fin.castLE ((Fintype.card_coe _).symm ▸ hB (f.1 i))
        (c (f.1 i) ⟨f.1 j,(mem_filter.mp f.2).2⟩))
  have he : Function.Injective e := by
    intro f g he
    have hR : (e f).1=(e g).1 := congrArg Prod.fst he
    have hC : f.1 i=g.1 i := congrFun hR ⟨i,hij⟩
    apply Subtype.ext
    funext k
    by_cases hk : k=j
    · subst k
      have hs := congrArg (fun x=>x.2.val) he
      change (c (f.1 i) ⟨f.1 j,(mem_filter.mp f.2).2⟩).val =
        (c (g.1 i) ⟨g.1 j,(mem_filter.mp g.2).2⟩).val at hs
      exact hCode _ _ _ _ hC hs
    · exact congrFun hR ⟨k,hk⟩
  have hCard := Fintype.card_le_of_injective e he
  have hU : Fintype.card U=Fintype.card I-1 := by
    rw [Fintype.card_subtype_compl]
    simp
  rw [Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,hU] at hCard
  exact hCard
theorem forest_count_any_near_coordinate (A : V→Finset V) (R B : ℕ)
    (hB : ∀ v,(forestStepBall A v R).card≤B) :
    ({f : I→V | ∃ i j, i≠j ∧ f j∈forestStepBall A (f i) R} : Finset (I→V)).card ≤
      Fintype.card I^2*(Fintype.card V^(Fintype.card I-1)*B) := by
  classical
  let P : Finset (I×I) := univ.filter (fun ij=>ij.1≠ij.2)
  let S := fun ij : I×I=> ({f : I→V | f ij.2∈forestStepBall A (f ij.1) R} : Finset (I→V))
  have hx : ({f : I→V | ∃ i j, i≠j ∧ f j∈forestStepBall A (f i) R} : Finset (I→V)) =
      P.biUnion S := by
    ext f
    simp only [mem_filter,mem_univ,true_and,mem_biUnion,P,S]
    constructor
    · rintro ⟨i,j,hn,h⟩; exact ⟨(i,j),hn,h⟩
    · rintro ⟨⟨i,j⟩,hn,h⟩; exact ⟨i,j,hn,h⟩
  have hP : P.card≤Fintype.card I^2 := by
    simpa [Fintype.card_prod,pow_two] using (card_filter_le (s:=univ) (fun ij : I×I=>ij.1≠ij.2))
  rw [hx]
  calc
    _ ≤ ∑ ij∈P,(S ij).card := card_biUnion_le
    _ ≤ ∑ _ij∈P,Fintype.card V^(Fintype.card I-1)*B := sum_le_sum (by
      intro ij h
      exact forest_count_fixed_near_coordinate A R B hB ij.1 ij.2 (mem_filter.mp h).2)
    _ = P.card*(Fintype.card V^(Fintype.card I-1)*B) := by simp [mul_comm]
    _ ≤ _ := Nat.mul_le_mul_right _ hP
end
end JSP960.CriticalQuery.FixedSample
