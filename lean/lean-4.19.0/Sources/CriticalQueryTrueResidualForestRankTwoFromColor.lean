module

public import CriticalQueryTrueResidualForestRankTwoRaw
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset
open scoped Classical
noncomputable section
variable {E C : Type*} [Fintype E] [DecidableEq E] [Fintype C] [DecidableEq C]

theorem forest_rank_two_negative_of_parallel_chart
    (F : Finset E→Prop) (hF : F ∅) (hDC : ∀ x y : Finset E,y⊆x → F x → F y)
    (m : ℕ) (hm : Fintype.card E≤m)
    (p : ℝ) (hp : 0<p) (hp1 : p<1) (S : Finset (E⊕Fin m)) (hRank : S.card+2=m)
    (hS : 0<uniformFaceMass (forestCondTop F hF m hm p hp hp1) S)
    (κ : ForestFreeRealSite F m S→C) (hC : Fintype.card C≤m-S.toLeft.card)
    (hChart : ∀ x y : ForestFreeRealSite F m S, x≠y→
      (F (insert y.val (insert x.val S.toLeft)) ↔ κ x≠κ y)) :
    uniformFaceNegative (forestCondTop F hF m hm p hp hp1) m S := by
  classical
  let q := edgeProductConditionedLaw F hF p hp hp1
  let Q := forestCondTop F hF m hm p hp hp1
  let u := p/(1-p)
  let D₀ := uniformFaceMass Q S
  let a := 1/(2*D₀*edgeLawNorm F u)
  let R := ForestFreeRealSite F m S
  let B := ForestFreeDummy m S
  let s := S.toLeft.card
  let w₀ := forestPolarizedCoefficient m s u
  let w₁ := forestPolarizedCoefficient m (s+1) u
  let w₂ := forestPolarizedCoefficient m (s+2) u
  let W : (R⊕B)→(R⊕B)→ℝ := forestTwoBlockPairWeight κ w₀ w₁ w₂
  let hq := edge_product_conditioned_positive F hF p hp hp1
  have hFs : F S.toLeft :=
    ((forest_lift_supported_face_iff F m hDC hm q hq S).mp hS).2
  let e : R⊕B ≃ UniformFaceSites Q S :=
    forest_lift_split_real_dummy F m hDC hm q hq S (by omega) hFs
  have heL (x : R) : (e (Sum.inl x)).val=Sum.inl x.val := rfl
  have heR (x : B) : (e (Sum.inr x)).val=Sum.inr x.val := rfl
  have hRD := card_toLeft_add_card_toRight (u:=S)
  have hS' : s+2≤m := by unfold s; omega
  have hB : Fintype.card B=s+2 := by unfold s B; rw [forest_free_dummy_card]; omega
  have hu : 0<u := div_pos hp (sub_pos.mpr hp1)
  have ha : 0<a := one_div_pos.mpr (mul_pos (mul_pos (by norm_num) hS) (edge_law_norm_pos F hF u hu.le))
  have hExact (x y : R⊕B) :
      uniformFaceStepMass Q m S (e x)*uniformFacePairStep Q m S (e x) (e y)=a*W x y := by
    rw [forest_rank_two_pair_exact_raw F hF m hm p hp hp1 S hRank hS (e x) (e y)]
    change a*(if e x≠e y ∧ F (insert (e y).val (insert (e x).val S)).toLeft then
      forestPolarizedCoefficient m (insert (e y).val (insert (e x).val S)).toLeft.card u else 0)=_
    have hn (r : R) : r.val∉S.toLeft := fun h=>r.property.1 (mem_toLeft.mp h)
    have hCard1 (r : R) : (insert r.val S.toLeft).card=s+1 := card_insert_of_not_mem (hn r)
    rcases x with x|x <;> rcases y with y|y
    · rw [heL,heL]
      simp only [toLeft_insert_inl]
      by_cases hxy : x=y
      · subst y
        simp [W,forestTwoBlockPairWeight]
      · have hexy : e (Sum.inl x)≠e (Sum.inl y) := fun h=>hxy (Sum.inl.inj (e.injective h))
        have hy : y.val∉insert x.val S.toLeft :=
          fun h=>(mem_insert.mp h).elim (fun h'=>hxy (Subtype.ext h'.symm)) (hn y)
        rw [card_insert_of_not_mem hy,hCard1]
        simp only [hexy,true_and,hChart x y hxy,W,forestTwoBlockPairWeight,w₂]
        by_cases hK : κ x=κ y <;> simp [hK,hxy,show s+1+1=s+2 by omega]
    · rw [heL,heR]
      have hexy : e (Sum.inl x)≠e (Sum.inr y) := fun h=>Sum.noConfusion (e.injective h)
      simp [hexy,x.property.2,hCard1,W,forestTwoBlockPairWeight,w₁]
    · rw [heR,heL]
      have hexy : e (Sum.inr x)≠e (Sum.inl y) := fun h=>Sum.noConfusion (e.injective h)
      simp [hexy,y.property.2,hCard1,W,forestTwoBlockPairWeight,w₁]
    · rw [heR,heR]
      by_cases hxy : x=y
      · subst y
        simp [W,forestTwoBlockPairWeight]
      · have hexy : e (Sum.inr x)≠e (Sum.inr y) := fun h=>hxy (Sum.inr.inj (e.injective h))
        simp [hexy,hxy,hFs,W,forestTwoBlockPairWeight,w₀,s]
  have h2 : S.card+1<m := by omega
  have hr := forest_lift_top_flat_supported_rank F m (forestPolarizedLift F m hm q)
  have hpTot := uniform_face_step_mass_total Q m hr S (by omega) hS
  have hRows := uniform_face_pair_rows Q m hr S h2
  have hSt := forest_link_stationarity_of_reversible _ _ hRows (uniform_face_pair_reversible Q m S h2 hS)
  intro f
  exact forest_link_negative_of_weighted_isom _ _ hpTot hRows hSt e W a ha hExact
    (forest_two_block_centered_nonpositive κ m s hS' hC hB u hu) f

end
end JSP960.CriticalQuery.Predictable
