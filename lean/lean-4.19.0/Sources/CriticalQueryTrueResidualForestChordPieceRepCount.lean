module

public import CriticalQueryTrueResidualForestChordActualLevels
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {I V : Type*} [Fintype I] [Fintype V] [DecidableEq I]

/-- Assign a label to each representative, then assign every other
marked slot within a physical radius R of its representative. This
charges k^q only for the q pieces, not for all the marked slots. -/
theorem forest_count_piece_representatives (A : V→Finset V) (R B : ℕ)
    (hB : ∀ v,(forestStepBall A v R).card≤B)
    (S : Finset I) (r : I→I) (hr : ∀ j∉S,r j∈S) :
    ({f : I→V | ∀ j∉S,f j∈forestStepBall A (f (r j)) R} : Finset (I→V)).card ≤
      Fintype.card V^S.card*B^(Fintype.card I-S.card) := by
  classical
  let Good : Finset (I→V) := univ.filter (fun f=>∀ j∉S,f j∈forestStepBall A (f (r j)) R)
  let U := {x : I // x∉S}
  let c (v : V) := Fintype.equivFin ↥(forestStepBall A v R)
  have hCode (v w : V) (a : forestStepBall A v R) (d : forestStepBall A w R)
      (h : v=w) (he : (c v a).val=(c w d).val) : a.val=d.val := by
    cases h
    exact congrArg Subtype.val ((c v).injective (Fin.ext he))
  let e (f : Good) : ((S→V) × (U→Fin B)) :=
    (fun z=>f.1 z.1,fun z=>
      Fin.castLE ((Fintype.card_coe _).symm ▸ hB (f.1 (r z.1)))
        (c (f.1 (r z.1)) ⟨f.1 z.1,(mem_filter.mp f.2).2 z.1 z.2⟩))
  have he : Function.Injective e := by
    intro f g he
    have hR : (e f).1=(e g).1 := congrArg Prod.fst he
    apply Subtype.ext
    funext j
    by_cases hj : j∈S
    · exact congrFun hR ⟨j,hj⟩
    · have hC : f.1 (r j)=g.1 (r j) := congrFun hR ⟨r j,hr j hj⟩
      have hs := congrArg (fun x=> (x.2 ⟨j,hj⟩).val) he
      change (c (f.1 (r j)) ⟨f.1 j,(mem_filter.mp f.2).2 j hj⟩).val =
        (c (g.1 (r j)) ⟨g.1 j,(mem_filter.mp g.2).2 j hj⟩).val at hs
      exact hCode _ _ _ _ hC hs
  have hCard := Fintype.card_le_of_injective e he
  have hU : Fintype.card U=Fintype.card I-S.card := by
    rw [Fintype.card_subtype_compl]
    exact congrArg (fun x=>Fintype.card I-x) (Fintype.card_coe S)
  rw [Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_coe,hU] at hCard
  exact hCard
end
end JSP960.CriticalQuery.FixedSample
