module

public import SATNullBernsteinRect
public import SATNullCasteljauTable
@[expose] public section

/-! Materialized row subdivision for the tensor Bernstein checker. -/

namespace Response.SATSign

def nullRectCoeff (tab : List (List ℤ)) (i j : ℕ) : ℤ := (tab.getD i []).getD j 0

private theorem getD_ofFn {A : Type*} {n : ℕ} (f : Fin n→A) (d : A) {i : ℕ} (hi : i<n) :
    (List.ofFn f).getD i d=f ⟨i,hi⟩ := by
  rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using hi),List.getElem_ofFn]

private def rectColumn (n : ℕ) (tab : List (List ℤ)) (j : ℕ) : List ℤ :=
  List.ofFn fun i : Fin (n+1)=>nullRectCoeff tab i.val j

def nullRectLeftTable (n m : ℕ) (tab : List (List ℤ)) : List (List ℤ) :=
  List.ofFn fun j : Fin (m+1)=>casteljauLeftList n (rectColumn n tab j.val)

def nullRectRightTable (n m : ℕ) (tab : List (List ℤ)) : List (List ℤ) :=
  List.ofFn fun j : Fin (m+1)=>casteljauRightList n (rectColumn n tab j.val)

theorem nullRectLeftTable_getD (n m : ℕ) (tab : List (List ℤ)) {i j : ℕ} (hi : i≤n) (hj : j≤m) :
    nullRectCoeff (nullRectLeftTable n m tab) j i=casteljauRectLeftInt (nullRectCoeff tab) i j := by
  unfold nullRectCoeff nullRectLeftTable
  rw [getD_ofFn _ _ (by omega : j<m+1)]
  rw [casteljauLeftList_getD (by simp [rectColumn]) hi]
  apply casteljauInt_congr
  intro k hk
  exact getD_ofFn _ _ (by omega)

theorem nullRectRightTable_getD (n m : ℕ) (tab : List (List ℤ)) {i j : ℕ} (hi : i≤n) (hj : j≤m) :
    nullRectCoeff (nullRectRightTable n m tab) j i=casteljauRectRightInt n (nullRectCoeff tab) i j := by
  unfold nullRectCoeff nullRectRightTable
  rw [getD_ofFn _ _ (by omega : j<m+1)]
  rw [casteljauRightList_getD (by simp [rectColumn]) hi]
  apply casteljauInt_congr
  intro k hk
  exact getD_ofFn _ _ (by omega)

def schurBernsteinTableCheck : ℕ→ℕ→ℕ→List (List ℤ)→Bool
  | 0,n,m,tab => rectCoeffsNonneg n m (nullRectCoeff tab)
  | d+1,n,m,tab =>
    if rectCoeffsNonneg n m (nullRectCoeff tab) then true
    else schurBernsteinTableCheck d m n (nullRectLeftTable n m tab) &&
      schurBernsteinTableCheck d m n (nullRectRightTable n m tab)

theorem schurBernsteinTableCheck_sound {d n m : ℕ} {tab : List (List ℤ)}
    (h : schurBernsteinTableCheck d n m tab=true) {x y : ℝ}
    (hx : x∈Set.Icc (0:ℝ) 1) (hy : y∈Set.Icc (0:ℝ) 1) :
    0≤casteljauRect n m (fun i j=>(nullRectCoeff tab i j:ℝ)) x y := by
  induction d generalizing n m tab x y with
  | zero => exact schurBernsteinRectCheck_sound (d:=0) h hx hy
  | succ d ih =>
    by_cases hh : rectCoeffsNonneg n m (nullRectCoeff tab)=true
    · exact schurBernsteinRectCheck_sound (d:=0) hh hx hy
    · rw [schurBernsteinTableCheck,ite_eq_right hh,Bool.and_eq_true] at h
      by_cases hHalf : x≤1/2
      · let t := 2*x
        have ht : t∈Set.Icc (0:ℝ) 1 := ⟨by unfold t; linarith only [hx.1],by unfold t; linarith only [hHalf]⟩
        have hL := ih h.1 hy ht
        rw [casteljauRect_swap] at hL
        have he : casteljauRect n m (fun i j=>(nullRectCoeff (nullRectLeftTable n m tab) j i:ℝ)) t y =
            casteljauRect n m (fun i j=>(casteljauRectLeftInt (nullRectCoeff tab) i j:ℝ)) t y :=
          casteljauRect_congr (fun _ hi _ hj=>by rw [nullRectLeftTable_getD n m tab hi hj])
        rw [he] at hL
        exact hL.trans (by
          have h' := casteljauRect_left_le n m (nullRectCoeff tab) ht hy
          rwa [show t/2=x by unfold t; ring] at h')
      · let t := 2*x-1
        have ht : t∈Set.Icc (0:ℝ) 1 :=
          ⟨by unfold t; linarith only [lt_of_not_ge hHalf],by unfold t; linarith only [hx.2]⟩
        have hR := ih h.2 hy ht
        rw [casteljauRect_swap] at hR
        have he : casteljauRect n m (fun i j=>(nullRectCoeff (nullRectRightTable n m tab) j i:ℝ)) t y =
            casteljauRect n m (fun i j=>(casteljauRectRightInt n (nullRectCoeff tab) i j:ℝ)) t y :=
          casteljauRect_congr (fun _ hi _ hj=>by rw [nullRectRightTable_getD n m tab hi hj])
        rw [he] at hR
        exact hR.trans (by
          have h' := casteljauRect_right_le n m (nullRectCoeff tab) ht hy
          rwa [show (1+t)/2=x by unfold t; ring] at h')

end Response.SATSign
