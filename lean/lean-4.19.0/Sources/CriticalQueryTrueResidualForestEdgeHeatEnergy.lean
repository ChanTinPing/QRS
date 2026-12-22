module

public import CriticalQueryTrueResidualForestLiftDown
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset
open scoped Classical
noncomputable section
variable {E : Type*} [Fintype E] [DecidableEq E]

theorem forest_edge_deletion_energy_eq
    (F : Finset E→Prop) (hDC : ∀ x y : Finset E,y⊆x → F x→F y)
    (hF : F ∅) (p : ℝ) (hp : 0<p) (hp1 : p<1)
    (f : FeasibleEdgeState E F→ℝ) :
    let q := edgeProductConditionedLaw F hF p hp hp1
    (1/2:ℝ)*∑ x,∑ y,q.mass x*edgeHeatBathRate p x.val y.val*(f x-f y)^2 =
      (1-p)*∑ x,q.mass x*(∑ e∈x.val,(f x-f (forestFeasibleErase F hDC x e))^2) := by
  classical
  let A := FeasibleEdgeState E F
  let q := edgeProductConditionedLaw F hF p hp hp1
  let B := fun (x y : A)=>if edgeBirthNeighbor y.val x.val then q.mass x*(1-p)*(f x-f y)^2 else 0
  let DD := ∑ x : A,∑ y : A,B x y
  have hD (x : A) :
      (∑ y,B x y)=q.mass x*(1-p)*(∑ e∈x.val,(f x-f (forestFeasibleErase F hDC x e))^2) := by
    let g := forestFeasibleErase F hDC x
    have hImage : x.val.image g=univ.filter (fun y : A=>edgeBirthNeighbor y.val x.val) := by
      ext y
      rw [mem_image,mem_filter]
      constructor
      · rintro ⟨e,he,rfl⟩
        exact ⟨mem_univ _,⟨e,notMem_erase _ _,(insert_erase he).symm⟩⟩
      · rintro ⟨_,e,he,hx⟩
        refine ⟨e,?_,Subtype.ext ?_⟩
        · rw [hx]
          exact mem_insert_self _ _
        · change x.val.erase e=y.val
          rw [hx,erase_insert he]
    have hg : Set.InjOn g (↑x.val) := by
      intro e he a ha h
      have heq := congrArg Subtype.val h
      change x.val.erase e=x.val.erase a at heq
      by_contra hne
      have hm : e∈x.val.erase a := mem_erase.mpr ⟨hne,he⟩
      exact (notMem_erase _ _) (heq ▸ hm)
    unfold B
    rw [←sum_filter,←hImage,sum_image hg,mul_sum]
  have hPoint (x y : A) :
      q.mass x*edgeHeatBathRate p x.val y.val*(f x-f y)^2=B x y+B y x := by
    have hEx : edgeBirthNeighbor x.val y.val → ¬edgeBirthNeighbor y.val x.val := fun h h' => by
      have ha := edge_birth_size h
      have hb := edge_birth_size h'
      omega
    by_cases hxy : edgeBirthNeighbor x.val y.val
    · have hyx := hEx hxy
      have hBal := edge_heat_bath_detailed_balance F hF p hp hp1 x y
      dsimp only at hBal
      simp only [edgeHeatBathRate,ite_eq_left hxy,ite_eq_right hyx] at hBal
      change q.mass x*p=q.mass y*(1-p) at hBal
      simp only [B,edgeHeatBathRate,ite_eq_left hxy,ite_eq_right hyx,zero_add,hBal]
      ring
    · by_cases hyx : edgeBirthNeighbor y.val x.val
      · simp [B,edgeHeatBathRate,hxy,hyx]
      · simp [B,edgeHeatBathRate,hxy,hyx]
  have hSw : (∑ x : A,∑ y : A,B y x)=DD := sum_comm
  change (1/2:ℝ)*∑ x : A,∑ y : A,q.mass x*edgeHeatBathRate p x.val y.val*(f x-f y)^2=_
  simp only [hPoint,sum_add_distrib,hSw]
  change (1/2:ℝ)*(DD+DD)=_
  rw [show (1/2:ℝ)*(DD+DD)=DD by ring]
  unfold DD
  simp_rw [hD]
  rw [mul_sum]
  exact sum_congr rfl (fun x _=>by ring)

end
end JSP960.CriticalQuery.Predictable
