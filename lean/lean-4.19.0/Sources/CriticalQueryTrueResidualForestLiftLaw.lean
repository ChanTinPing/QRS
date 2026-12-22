module

public import CriticalQueryTrueResidualForestLiftDown
public import CriticalQueryRealMarkedPoisson
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset
open scoped Classical
noncomputable section
variable {E : Type*} [Fintype E] [DecidableEq E]

abbrev ForestLiftTop (F : Finset E→Prop) (m : ℕ) :=
  {x : forestLiftRoster F m // x.1.val.card+x.2.card=m}

def forestDummyPick (m j : ℕ) (hj : j≤m) : Finset (Fin m) :=
  let B := (univ : Finset (Fin m)).powersetCard j
  have hB : B.Nonempty := by
    apply Finset.card_pos.mp
    rw [card_powersetCard,card_univ,Fintype.card_fin]
    exact Nat.choose_pos hj
  hB.choose

theorem forest_dummy_pick_card (m j : ℕ) (hj : j≤m) : (forestDummyPick m j hj).card=j := by
  unfold forestDummyPick
  exact (mem_powersetCard.mp (Exists.choose_spec _)).2

def forestLiftNormalize (F : Finset E→Prop) (m : ℕ) (hm : Fintype.card E≤m)
    (x : forestLiftRoster F m) : ForestLiftTop F m :=
  if hx : x.1.val.card+x.2.card=m then ⟨x,hx⟩ else
    ⟨(x.1,forestDummyPick m (m-x.1.val.card) (Nat.sub_le _ _)),by
      dsimp only
      rw [forest_dummy_pick_card]
      have hh := Finset.card_le_univ x.1.val
      omega⟩

theorem forest_lift_normalize_preserves_real (F : Finset E→Prop) (m : ℕ) (hm : Fintype.card E≤m)
    (x : forestLiftRoster F m) :
    (forestLiftNormalize F m hm x).val.1=x.1 := by
  unfold forestLiftNormalize
  split <;> rfl

def forestLiftDummyLaw (F : Finset E→Prop) (m : ℕ) (x : FeasibleEdgeState E F) :
    FiniteLaw (Finset (Fin m)) :=
  FixedSample.retainedSliceLaw (univ : Finset (Fin m)) (m-x.val.card) (by simp)

def forestPolarizedLift (F : Finset E→Prop) (m : ℕ) (hm : Fintype.card E≤m)
    (q : FiniteLaw (FeasibleEdgeState E F)) : FiniteLaw (ForestLiftTop F m) :=
  mapLaw (join q (forestLiftDummyLaw F m)) (forestLiftNormalize F m hm)

theorem forest_polarized_lift_real_marginal (F : Finset E→Prop) (m : ℕ) (hm : Fintype.card E≤m)
    (q : FiniteLaw (FeasibleEdgeState E F)) :
    mapLaw (forestPolarizedLift F m hm q) (fun x=>x.val.1)=q := by
  classical
  unfold forestPolarizedLift
  rw [Poissonization.map_comp_law]
  have he : (fun x=>(forestLiftNormalize F m hm x).val.1)=(Prod.fst : forestLiftRoster F m→FeasibleEdgeState E F) :=
    funext (forest_lift_normalize_preserves_real F m hm)
  change mapLaw _ (fun x=>(forestLiftNormalize F m hm x).val.1)=q
  rw [he]
  apply eqLaw_of_mass
  funext x
  change (∑ y : forestLiftRoster F m,if y.1=x then (join q (forestLiftDummyLaw F m)).mass y else 0)=_
  rw [Fintype.sum_prod_type]
  dsimp only [join]
  have hRow (y : FeasibleEdgeState E F) :
      (∑ d : Finset (Fin m),if y=x then q.mass y*(forestLiftDummyLaw F m y).mass d else 0)=
        if y=x then q.mass y else 0 := by
    by_cases h : y=x <;> simp [h,←mul_sum,FiniteLaw.total]
  simp_rw [hRow]
  simp

theorem forest_polarized_lift_mass_exact (F : Finset E→Prop) (m : ℕ) (hm : Fintype.card E≤m)
    (q : FiniteLaw (FeasibleEdgeState E F)) (x : ForestLiftTop F m) :
    (forestPolarizedLift F m hm q).mass x=q.mass x.val.1/(m.choose x.val.1.val.card:ℝ) := by
  classical
  change (∑ y,if forestLiftNormalize F m hm y=x then (join q (forestLiftDummyLaw F m)).mass y else 0)=_
  rw [sum_eq_single x.val]
  · have hx : forestLiftNormalize F m hm x.val=x := by simp [forestLiftNormalize,x.property]
    have hC : x.val.2.card=m-x.val.1.val.card := by have h := x.property; omega
    have hM : x.val.2∈(univ : Finset (Fin m)).powersetCard (m-x.val.1.val.card) :=
      mem_powersetCard.mpr ⟨subset_univ _,hC⟩
    simp only [hx,ite_true,join,forestLiftDummyLaw,FixedSample.retainedSliceLaw,ite_eq_left hM,
      card_powersetCard,card_univ,Fintype.card_fin,mul_one_div]
    rw [Nat.choose_symm (le_trans (card_le_univ x.val.1.val) hm)]
  · intro y _ hy
    by_cases h : y.1.val.card+y.2.card=m
    · have hn : forestLiftNormalize F m hm y≠x := by
        intro he
        exact hy (by simpa [forestLiftNormalize,h] using congrArg Subtype.val he)
      exact ite_eq_right hn
    · have hh : y.2∉(univ : Finset (Fin m)).powersetCard (m-y.1.val.card) := by
        intro hr
        have hi := (mem_powersetCard.mp hr).2
        have hh := le_trans (card_le_univ y.1.val) hm
        exact h (by omega)
      have hz : (join q (forestLiftDummyLaw F m)).mass y=0 := by
        change q.mass y.1*(if y.2∈(univ : Finset (Fin m)).powersetCard (m-y.1.val.card) then
          1/(((univ : Finset (Fin m)).powersetCard (m-y.1.val.card)).card:ℝ) else 0)=_
        rw [ite_eq_right hh,mul_zero]
      simp [hz]
  · simp
end
end JSP960.CriticalQuery.Predictable
