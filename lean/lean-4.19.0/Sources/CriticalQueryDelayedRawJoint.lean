module

public import CriticalQueryCausalMaximalPaths
public import CriticalQueryRawMultiMarkBound
@[expose] public section

/-! The recent-record delay estimate is implemented as a joint law.
Latent fine labels can be integrated *before* paying conditional TV;
null mark cells are never divided by in the estimate. -/
namespace JSP960.CriticalQuery.Predictable
open Finset FixedSample
noncomputable section
variable {A H Z X Y : Type*} [Fintype A] [Fintype H] [Fintype Z]
  [Fintype X] [Fintype Y]

def conditionalRecentHazard [DecidableEq Z] (R : FiniteLaw (Z×X)) (x0 : X)
    (v : X→A→ℝ) (z : Z) : A→ℝ :=
  hazardMean (fiberUpdate R x0 z) v

omit [Fintype A] in
theorem conditional_recent_hazard_tower [DecidableEq Z] [DecidableEq X]
    (R : FiniteLaw (Z×X)) (x0 : X) (v : X→A→ℝ) :
    hazardMean (mapLaw R Prod.fst) (conditionalRecentHazard R x0 v)=
      hazardMean (mapLaw R Prod.snd) v := by
  funext i
  change pathMean (mapLaw R Prod.fst) (fun z=>pathMean (fiberUpdate R x0 z) (fun x=>v x i))=
     pathMean (mapLaw R Prod.snd) (fun x=>v x i)
  calc
    _=pathMean (join (mapLaw R Prod.fst) (fiberUpdate R x0)) (fun zx=>v zx.2 i) :=
      (pathMean_join_exact _ _ _).symm
    _=_ := by rw [join_fiberUpdate,pathMean_mapLaw]; rfl

omit [Fintype A] in
theorem conditional_recent_hazard_nonnegative [DecidableEq Z]
    (R : FiniteLaw (Z×X)) (x0 : X) (v : X→A→ℝ) (hv : ∀ x i,0≤v x i) :
    ∀ z i,0≤conditionalRecentHazard R x0 v z i := by
  intro z i
  exact sum_nonneg (fun x _=>mul_nonneg ((fiberUpdate R x0 z).nonneg x) (hv x i))

theorem conditional_recent_hazard_mass [DecidableEq Z]
    (R : FiniteLaw (Z×X)) (x0 : X) (v : X→A→ℝ) (β : ℝ) (hβ : ∀ x,(∑ i,v x i)≤β) :
    ∀ z,(∑ i,conditionalRecentHazard R x0 v z i)≤β := by
  intro z
  let Q := fiberUpdate R x0 z
  change (∑ i,∑ x,Q.mass x*v x i)≤β
  rw [sum_comm]
  simp only [←mul_sum]
  exact (sum_le_sum (fun x _=>mul_le_mul_of_nonneg_left (hβ x) (Q.nonneg x))).trans_eq
    (by rw [←sum_mul,Q.total,one_mul])

omit [Fintype Z] in
theorem mixed_cat_eq_cat_mean
    (P : FiniteLaw X) (w : X→A→ℝ)
    (hw : ∀ x i,0≤w x i) (h1 : ∀ x,(∑ i,w x i)≤1)
    (hNon : ∀ i,0≤hazardMean P w i)
    (hOne : (∑ i,hazardMean P w i)≤1) (f : Option A→ℝ) :
    pathMean P (fun x=>pathMean (categoricalHazard (w x) (hw x) (h1 x)) f)=
      pathMean (categoricalHazard (hazardMean P w) hNon hOne) f := by
  unfold pathMean
  simp only [Fintype.sum_option,categoricalHazard,hazardMean]
  simp only [sub_mul,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]
  have hMain : (∑ x,P.mass x*(∑ i,w x i)*f none)=
      (∑ i,∑ x,P.mass x*w x i)*f none := by
    simp only [mul_sum,←sum_mul]
    rw [sum_comm]
  have hSide : (∑ x,P.mass x*(∑ i,w x i*f (some i)))=
      ∑ i,(∑ x,P.mass x*w x i)*f (some i) := by
    simp only [mul_sum]
    rw [sum_comm]
    simp only [←mul_assoc,←sum_mul]
  rw [←sum_mul,P.total,one_mul]
  have hM : (∑ x,P.mass x*((∑ i,w x i)*f none)) =
      (∑ i,∑ x,P.mass x*w x i)*f none := by simpa only [mul_assoc] using hMain
  rw [hM,hSide]

theorem recent_visible_raw_step_law [DecidableEq Z] [DecidableEq A]
    (R : FiniteLaw (Z×X)) (x0 : X) (v : X→A→ℝ)
    (hv : ∀ x i,0≤v x i) (h1 : ∀ x,(∑ i,v x i)≤1) :
    mapLaw (join R (fun zx=>categoricalHazard (v zx.2) (hv zx.2) (h1 zx.2)))
      (fun zxm=>(zxm.1.1,zxm.2)) =
      join (mapLaw R Prod.fst) (fun z=>categoricalHazard (conditionalRecentHazard R x0 v z)
        (conditional_recent_hazard_nonnegative R x0 v hv z)
        (conditional_recent_hazard_mass R x0 v 1 h1 z)) := by
  apply finite_law_eq_of_path_means
  intro f
  rw [pathMean_mapLaw,pathMean_join_exact,pathMean_join_exact]
  change pathMean R (fun zx=>pathMean (categoricalHazard (v zx.2) (hv zx.2) (h1 zx.2)) (fun i=>f (zx.1,i)))=_
  have hR : R=join (mapLaw R Prod.fst) (fiberUpdate R x0) := (join_fiberUpdate R x0).symm
  conv_lhs => rw [hR]
  rw [pathMean_join_exact]
  unfold pathMean
  apply sum_congr rfl
  intro z _
  congr 1
  change pathMean (fiberUpdate R x0 z)
      (fun x=>pathMean (categoricalHazard (v x) (hv x) (h1 x)) (fun i=>f (z,i)))=_
  exact mixed_cat_eq_cat_mean (fiberUpdate R x0 z) v hv h1
    (conditional_recent_hazard_nonnegative R x0 v hv z)
    (conditional_recent_hazard_mass R x0 v 1 h1 z) (fun i=>f (z,i))

theorem real_delayed_raw_step_projected_tv [DecidableEq Z] [DecidableEq X] [DecidableEq A] [DecidableEq Y]
    (P : FiniteLaw H) (R : H→FiniteLaw (Z×X)) (x0 : X) (z0 : Z)
    (v : H→X→A→ℝ) (target : A→ℝ) (readout : H×(Z×Option A)→Y)
    (β η : ℝ) (hβ1 : β≤1) (hv : ∀ h x i,0≤v h x i)
    (hCap : ∀ h x,(∑ i,v h x i)≤β) (ht : ∀ i,0≤target i) (hT : (∑ i,target i)≤1)
    (hBias : ∀ h,hazardL1 (hazardMean (mapLaw (R h) Prod.snd) (v h)) target≤η) :
    let raw h := mapLaw (join (R h) (fun zx=>categoricalHazard (v h zx.2) (hv h zx.2) ((hCap h zx.2).trans hβ1)))
        (fun zxm=>(zxm.1.1,zxm.2))
    let iid h := join (mapLaw (R h) Prod.fst) (fun _=>categoricalHazard target ht hT)
    halfMassL1 (mapLaw (join P raw) readout) (mapLaw (join P iid) readout)≤
      η+4*β*(∑ h,P.mass h*(∑ z∈univ.erase z0,(mapLaw (R h) Prod.fst).mass z)) := by
  dsimp only
  apply (halfMassL1_mapLaw_contraction _ _ readout).trans
  let Q := fun h=>mapLaw (R h) Prod.fst
  let a := fun h=>conditionalRecentHazard (R h) x0 (v h)
  have ha : ∀ h z i,0≤a h z i := fun h=>conditional_recent_hazard_nonnegative (R h) x0 (v h) (hv h)
  have hM : ∀ h z,(∑ i,a h z i)≤β := fun h=>conditional_recent_hazard_mass (R h) x0 (v h) β (hCap h)
  have hB : ∀ h,hazardL1 (hazardMean (Q h) (a h)) target≤η := by
    intro h
    rw [conditional_recent_hazard_tower (R h) x0 (v h)]
    exact hBias h
  have H := delayed_categorical_expected_cost P Q z0 a target β η ha hM hβ1 ht hT hB
  refine ((halfMassL1_join P P _ _).trans ?_)
  have e : halfMassL1 P P=0 := by simp [halfMassL1]
  rw [e,zero_add]
  apply (show _≤∑ h,P.mass h*(∑ z,(Q h).mass z*halfMassL1
      (categoricalHazard (a h z) (ha h z) ((hM h z).trans hβ1))
      (categoricalHazard target ht hT)) from ?_).trans H
  unfold pathMean
  apply sum_le_sum
  intro h _
  apply mul_le_mul_of_nonneg_left _ (P.nonneg h)
  change halfMassL1 (mapLaw (join (R h) (fun zx=>categoricalHazard (v h zx.2) (hv h zx.2)
    ((hCap h zx.2).trans hβ1))) (fun zxm=>(zxm.1.1,zxm.2)))
    (join (Q h) (fun _=>categoricalHazard target ht hT))≤_
  rw [recent_visible_raw_step_law (R h) x0 (v h) (hv h) (fun x=>(hCap h x).trans hβ1)]
  refine (halfMassL1_join (Q h) (Q h) _ _).trans_eq ?_
  simp only [halfMassL1,pathMean,sub_self,abs_zero,sum_const_zero,zero_div,zero_add]
  rfl

#print axioms real_delayed_raw_step_projected_tv
end
end JSP960.CriticalQuery.Predictable
