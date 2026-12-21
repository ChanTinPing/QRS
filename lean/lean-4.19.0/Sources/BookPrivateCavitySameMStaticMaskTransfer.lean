module

public import BookPrivateCavitySameMStaticChordBudget
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators

variable {G M W : Type*} [Fintype G] [Fintype M]

noncomputable def weightedTest (mass : M→ℝ) (c : M→Bool) : ℝ :=
  ∑ m, if c m then mass m else 0

theorem weightedTest_mono (mass : M→ℝ) (h : ∀ m,0≤mass m) (a b : M→Bool)
    (hab : ∀ m,a m=true → b m=true) : weightedTest mass a≤weightedTest mass b := by
  apply Finset.sum_le_sum
  intro m _
  cases ha : a m
  · cases hb : b m <;> simp [ha,hb,h]
  · simp [ha,hab m ha]

theorem weightedTest_of_noBad (mass : M→ℝ) (hm : (∑ m,mass m)=1)
    (good : M→Bool) (η : ℝ) (hη : weightedTest mass (fun m => !good m)≤η) :
    1-η≤weightedTest mass good := by
  have hsum : weightedTest mass good+weightedTest mass (fun m => !good m)=1 := by
    unfold weightedTest
    rw [←Finset.sum_add_distrib,←hm]
    exact Finset.sum_congr rfl fun m _ => by cases h : good m <;> simp [h]
  linarith

theorem weightedTest_union_bound (mass : M→ℝ) (hm : ∀ m,0≤mass m)
    {E : Type*} (pins : Finset E) (bad : E→M→Bool) :
    weightedTest mass (fun m => decide (∃ e∈pins,bad e m=true))≤
      ∑ e∈pins,weightedTest mass (bad e) := by
  unfold weightedTest
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro m _
  cases h : decide (∃ e∈pins,bad e m=true)
  · simp only [h,Bool.false_eq_true,ite_false]
    exact Finset.sum_nonneg fun e _ => by split <;> simp [hm]
  · obtain ⟨j,hj,hbad⟩ := of_decide_eq_true h
    simp only [h,if_true]
    have hs := Finset.single_le_sum (s:=pins) (f:=fun e => if bad e m then mass m else 0)
      (fun e _ => by
        change 0≤(if bad e m then mass m else 0)
        split <;> simp [hm]) hj
    simpa [hbad] using hs

theorem weighted_test_mask_transfer (gMass : G→ℝ) (mMass : G→M→ℝ)
    (witness : G→Finset W) (value : G→W→ℝ) (ok : G→W→M→Bool) (a : ℝ)
    (hg : ∀ g,0≤gMass g) (hw : ∀ g w, w∈witness g → 0≤value g w)
    (ha : ∀ g w,w∈witness g → a≤weightedTest (mMass g) (ok g w)) :
    a*(∑ g,gMass g*(∑ w∈witness g,value g w)) ≤
    ∑ g,gMass g*(∑ w∈witness g,value g w*weightedTest (mMass g) (ok g w)) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun g _ => ?_
  rw [mul_left_comm,Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w hw' => ?_) (hg g)
  rw [mul_comm a (value g w)]
  exact mul_le_mul_of_nonneg_left (ha g w hw') (hw g w hw')

theorem finite_unmask_probability (mass : M→ℝ) (hm : ∀ m,0≤mass m)
    (hTotal : (∑ m,mass m)=1) {E : Type*} (pins : Finset E) (badEdge : E→M→Bool)
    (exposed : M→Bool) (q ε : ℝ)
    (hPins : ∀ e∈pins,weightedTest mass (badEdge e)≤q)
    (hExposure : weightedTest mass (fun m => !exposed m)≤ε) :
    1-(pins.card:ℝ)*q-ε≤weightedTest mass
      (fun m => exposed m && !(decide (∃ e∈pins,badEdge e m=true))) := by
  let fails (m : M) := decide (∃ e∈pins,badEdge e m=true)
  have hq : weightedTest mass fails≤(pins.card:ℝ)*q := by
    apply (weightedTest_union_bound mass hm pins badEdge).trans
    simpa [nsmul_eq_mul] using Finset.sum_le_sum hPins
  let ok (m : M) := exposed m && !fails m
  have hn : weightedTest mass (fun m => !ok m)≤
      weightedTest mass fails + weightedTest mass (fun m => !exposed m) := by
    unfold weightedTest
    rw [←Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun m _ => ?_
    by_cases h : fails m=true <;> by_cases h' : exposed m=true <;> simp [ok,h,h',hm]
  have hh := weightedTest_of_noBad mass hTotal ok _ (hn.trans (add_le_add hq hExposure))
  change _ ≤ weightedTest mass ok
  linarith

theorem good_exterior_retain_half {E : Type*} (gMass : G→ℝ) (mMass : G→M→ℝ)
    (witness : G→Finset W) (value : G→W→ℝ)
    (edgeSet : G→W→Finset E) (masked : E→M→Bool) (exposed : G→M→Bool)
    (q ε : ℝ) (hg : ∀ g,0≤gMass g) (hm : ∀ g m,0≤mMass g m)
    (hMass : ∀ g,(∑ m,mMass g m)=1)
    (hw : ∀ g w,w∈witness g → 0≤value g w)
    (hPins : ∀ g w,w∈witness g → ∀ e∈edgeSet g w,weightedTest (mMass g) (masked e)≤q)
    (hExposure : ∀ g, weightedTest (mMass g) (fun m => !(exposed g m))≤ε)
    (hbudget : ∀ g w,w∈witness g → ((edgeSet g w).card:ℝ)*q+ε≤1/2) :
    (∑ g,gMass g*(∑ w∈witness g,value g w)) ≤
    2*(∑ g,gMass g*(∑ w∈witness g,value g w*weightedTest (mMass g)
      (fun m => exposed g m && !(decide (∃ e∈edgeSet g w,masked e m=true))))) := by
  let ok (g : G) (w : W) (m : M) := exposed g m && !(decide (∃ e∈edgeSet g w,masked e m=true))
  have ha (g : G) (w : W) (hwG : w∈witness g) : (1/2:ℝ)≤weightedTest (mMass g) (ok g w) := by
    have hb := finite_unmask_probability (mMass g) (hm g) (hMass g) (edgeSet g w) masked
      (exposed g) q ε (hPins g w hwG) (hExposure g)
    change 1-((edgeSet g w).card:ℝ)*q-ε≤weightedTest (mMass g) (ok g w) at hb
    linarith only [hb,hbudget g w hwG]
  have hh := weighted_test_mask_transfer gMass mMass witness value ok (1/2) hg hw ha
  change _≤2*(∑ g,gMass g*(∑ w∈witness g,value g w*weightedTest (mMass g) (ok g w)))
  linarith only [hh]

end JSP960.BookPrivateCavity.SameM
