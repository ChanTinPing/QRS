module

public import SATNullSchurPolynomialTable
public import SATNullBernsteinTableCheck
@[expose] public section

/-! Connect the materialized integer checker to the original chart polynomial. -/

namespace Response.SATSign
open Finset Set

def nullSchurControlWeights (n : ℕ) : List (List ℤ) :=
  List.ofFn fun i : Fin (n+1) => List.ofFn fun k : Fin (i.val+1) =>
    (i.val.descFactorial k.val:ℤ)*((n-k.val).factorial:ℤ)

private def factorialControl (n : ℕ) (f : ℕ→ℤ) (i : ℕ) : ℤ :=
  ∑ k∈range (n+1), f k*(i.descFactorial k:ℤ)*((n-k).factorial:ℤ)

private theorem casteljau_factorialControl (n : ℕ) (f : ℕ→ℤ) (t : ℝ) :
    casteljau n (fun i => (factorialControl n f i:ℝ)) t =
      (n.factorial:ℝ)*(∑ k∈range (n+1), (f k:ℝ)*t^k) := by
  simp only [factorialControl, Int.cast_sum, Int.cast_mul, Int.cast_natCast,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  rw [casteljau_sum,mul_sum]
  apply sum_congr rfl
  intro k hk
  have h : (n.choose k:ℝ)*(k.factorial:ℝ)*((n-k).factorial:ℝ)=n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by have := Finset.mem_range.mp hk; omega : k≤n)
  have hE (i : ℕ) : (f k:ℝ)*((k.factorial:ℝ)*(i.choose k:ℝ))*((n-k).factorial:ℝ) =
      ((f k:ℝ)*(k.factorial:ℝ)*((n-k).factorial:ℝ))*(i.choose k:ℝ) := by ring
  simp_rw [hE]
  rw [casteljau_scale,casteljau_choose]
  linear_combination (f k:ℝ)*t^k*h

private def factorialControlRect (n m : ℕ) (f : ℕ→ℕ→ℤ) (i j : ℕ) : ℤ :=
  factorialControl n (fun k=>factorialControl m (f k) j) i

private theorem casteljauRect_factorialControl (n m : ℕ) (f : ℕ→ℕ→ℤ) (x y : ℝ) :
    casteljauRect n m (fun i j=>(factorialControlRect n m f i j:ℝ)) x y =
      ((n.factorial:ℝ)*(m.factorial:ℝ))*nullMonomialRect n m f x y := by
  rw [casteljauRect_swap]
  unfold casteljauRect factorialControlRect
  calc
    _ = casteljau m (fun j=>(n.factorial:ℝ)*
        (∑ k∈range (n+1), (factorialControl m (f k) j:ℝ)*x^k)) y := by
      apply casteljau_congr
      intro j _
      exact casteljau_factorialControl n _ x
    _ = (n.factorial:ℝ)*∑ k∈range (n+1),
        x^k*casteljau m (fun j=>(factorialControl m (f k) j:ℝ)) y := by
      rw [casteljau_scale,casteljau_sum]
      congr 1
      apply sum_congr rfl
      intro k _
      have h := casteljau_scale m (fun j=>(factorialControl m (f k) j:ℝ)) (x^k) y
      simpa only [mul_comm (x^k)] using h
    _ = _ := by
      simp_rw [casteljau_factorialControl]
      unfold nullMonomialRect
      simp_rw [mul_sum]
      apply sum_congr rfl
      intro k _
      apply sum_congr rfl
      intro l _
      ring

private def applyControlWeights (n : ℕ) (w : List (List ℤ)) (f : ℕ→ℤ) : List ℤ :=
  let coefficients := List.ofFn fun i : Fin (n+1) => f i.val
  w.map fun weights => (List.zipWith (·*·) coefficients weights).sum

def nullSchurControlRows (n m : ℕ) (weights : List (List ℤ)) (f : ℕ→ℕ→ℤ) : List (List ℤ) :=
  List.ofFn fun i : Fin (n+1) => applyControlWeights m weights (f i.val)

def nullSchurTranspose (n m : ℕ) (tab : List (List ℤ)) : List (List ℤ) :=
  List.ofFn fun i : Fin (n+1) => List.ofFn fun j : Fin (m+1) => nullRectCoeff tab j.val i.val

def nullSchurControlTable (n m : ℕ) (tab : SchurIntTable) : List (List ℤ) :=
  let wn := nullSchurControlWeights n
  let wm := nullSchurControlWeights m
  let rows := nullSchurControlRows n m wm tab.coeff
  let cols := nullSchurControlRows m n wn (fun i j=>nullRectCoeff rows j i)
  nullSchurTranspose n m cols

private theorem getD_table_ofFn {A : Type*} {n : ℕ} (f : Fin n→A) (d : A) {i : ℕ} (hi : i<n) :
    (List.ofFn f).getD i d=f ⟨i,hi⟩ := by
  rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using hi),List.getElem_ofFn]

private theorem applyControlWeights_getD (n : ℕ) (f : ℕ→ℤ) {i : ℕ} (hi : i≤n) :
    (applyControlWeights n (nullSchurControlWeights n) f).getD i 0=factorialControl n f i := by
  unfold applyControlWeights nullSchurControlWeights
  simp only [List.map_ofFn]
  rw [getD_table_ofFn _ _ (by omega : i<n+1)]
  change (List.zipWith (·*·) (List.ofFn fun k : Fin (n+1)=>f k.val)
    (List.ofFn fun k : Fin (i+1)=>(i.descFactorial k.val:ℤ)*((n-k.val).factorial:ℤ))).sum=_
  have hZip : List.zipWith (·*·) (List.ofFn fun k : Fin (n+1)=>f k.val)
      (List.ofFn fun k : Fin (i+1)=>(i.descFactorial k.val:ℤ)*((n-k.val).factorial:ℤ)) =
      List.ofFn (fun k : Fin (i+1)=>f k.val*((i.descFactorial k.val:ℤ)*((n-k.val).factorial:ℤ))) := by
    apply List.ext_getElem
    · simp [List.length_zipWith,hi]
    · intro k hk hl
      simp only [List.getElem_zipWith,List.getElem_ofFn]
  rw [hZip,List.sum_ofFn,Fin.sum_univ_eq_sum_range
    (fun k=>f k*((i.descFactorial k:ℤ)*((n-k).factorial:ℤ)))]
  unfold factorialControl
  calc
    _ = ∑ k ∈ range (i+1), f k*(i.descFactorial k:ℤ)*((n-k).factorial:ℤ) := by
      apply sum_congr rfl
      intro k _
      ring
    _ = _ := by
      apply sum_subset (range_mono (by omega))
      intro k _ hk
      have hki : i<k := by simp only [Finset.mem_range] at hk; omega
      simp [Nat.descFactorial_eq_factorial_mul_choose, Nat.choose_eq_zero_of_lt hki]

private theorem nullSchurControlTable_getD (n m : ℕ) (tab : SchurIntTable) {i j : ℕ} (hi : i≤n) (hj : j≤m) :
    nullRectCoeff (nullSchurControlTable n m tab) i j=factorialControlRect n m tab.coeff i j := by
  unfold nullRectCoeff nullSchurControlTable nullSchurControlRows nullSchurTranspose
  dsimp only
  rw [getD_table_ofFn _ _ (by omega : i<n+1),getD_table_ofFn _ _ (by omega : j<m+1)]
  change nullRectCoeff (List.ofFn fun j' : Fin (m+1) => applyControlWeights n (nullSchurControlWeights n)
    (fun k=>nullRectCoeff (List.ofFn fun k' : Fin (n+1) =>
      applyControlWeights m (nullSchurControlWeights m) (tab.coeff k'.val)) k j'.val)) j i=_
  unfold nullRectCoeff
  rw [getD_table_ofFn _ _ (by omega : j<m+1),applyControlWeights_getD n _ hi]
  unfold factorialControlRect factorialControl
  apply sum_congr rfl
  intro k hk
  dsimp only
  rw [getD_table_ofFn _ _ (mem_range.mp hk),applyControlWeights_getD m _ hj]
  rfl

theorem nullSchurControlTable_sound (row : SchurNullNodeRow) (three : Bool) {d n m : ℕ}
    (hn : (nullSchurChartTable row three).rows.length≤n+1)
    (hm : ∀ i∈range (n+1), ((nullSchurChartTable row three).rows.getD i []).length≤m+1)
    (h : schurBernsteinTableCheck d n m (nullSchurControlTable n m (nullSchurChartTable row three))=true)
    (hY : row.yUnits<10^6) {s x : ℝ} (hs : s∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    nullSchurChartRead three row.q s x≤row.chartPrice s x := by
  let tab := nullSchurChartTable row three
  have hB := schurBernsteinTableCheck_sound h hs hx
  have hEq :
      casteljauRect n m (fun i j=>(nullRectCoeff (nullSchurControlTable n m tab) i j:ℝ)) s x =
      casteljauRect n m (fun i j=>(factorialControlRect n m tab.coeff i j:ℝ)) s x :=
    casteljauRect_congr (fun _ hi _ hj=>by rw [nullSchurControlTable_getD n m tab hi hj])
  rw [hEq,casteljauRect_factorialControl] at hB
  apply nullSchurChartPolynomial_sound row three hY hs hx
  rw [← nullSchurChartTable_eval,SchurIntTable.eval_eq_monomialRect _ hn hm]
  have hScale (k : ℕ) : 0<(k.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  exact nonneg_of_mul_nonneg_right hB (mul_pos (hScale n) (hScale m))

def SchurIntTable.fits (tab : SchurIntTable) (n m : ℕ) : Bool :=
  decide (tab.rows.length≤n+1) && tab.rows.all (fun row=>decide (row.length≤m+1))

theorem SchurIntTable.fits_sound {tab : SchurIntTable} {n m : ℕ} (h : tab.fits n m=true) :
    tab.rows.length≤n+1 ∧ ∀ i∈range (n+1), (tab.rows.getD i []).length≤m+1 := by
  rw [SchurIntTable.fits,Bool.and_eq_true] at h
  refine ⟨of_decide_eq_true h.1,fun i _=>?_⟩
  by_cases hi : i<tab.rows.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact of_decide_eq_true (List.all_eq_true.mp h.2 _ (List.getElem_mem hi))
  · rw [List.getD_eq_default _ _ (le_of_not_gt hi)]
    simp

/-- A checked polynomial table supplies a proper true node bound,
including both the pointwise comparison and the signed integral budget. -/
theorem nullSchurNode_response_of_table_check (row : SchurNullNodeRow) (three : Bool)
    (hRow : row∈nullSchurNodeRows2 ∨ row∈nullSchurNodeRows3) (hY : row.yUnits<10^6)
    {d n m : ℕ} (hFit : (nullSchurChartTable row three).fits n m=true)
    (hCheck : schurBernsteinTableCheck d n m (nullSchurControlTable n m (nullSchurChartTable row three))=true) :
    nullSchurActualResponse three row.q≤(row.boundUnits:ℝ)/10^7 := by
  have hb : (row.yUnits:ℝ)≤10^6 := by exact_mod_cast hY.le
  have hq : row.q∈Icc (0:ℝ) 1 := by
    unfold SchurNullNodeRow.q
    exact ⟨sub_nonneg.mpr ((div_le_one (by norm_num)).mpr hb),sub_le_self _ (by positivity)⟩
  obtain ⟨hn,hm⟩ := SchurIntTable.fits_sound hFit
  exact nullSchurNode_response_of_chart row three hRow hq (fun _ hs _ hx =>
    nullSchurControlTable_sound row three hn hm hCheck hY hs hx)

end Response.SATSign
