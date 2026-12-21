module

public import SATNullCasteljau
@[expose] public section

/-! A signed two-dimensional Bernstein subdivision checker with
kernel-proved soundness of its downward rounding. -/

noncomputable section
namespace Response.SATSign

def casteljauRect (n m : ℕ) (f : ℕ→ℕ→ℝ) (x y : ℝ) : ℝ :=
  casteljau n (fun i=>casteljau m (f i) y) x

theorem casteljauRect_swap (n m : ℕ) (f : ℕ→ℕ→ℝ) (x y : ℝ) :
    casteljauRect n m f x y=casteljauRect m n (fun j i=>f i j) y x := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    let g (i j : ℕ) := (1-x)*f i j+x*f (i+1) j
    unfold casteljauRect
    simp only [casteljau]
    calc
      _ = casteljau n (fun i=>casteljau m (g i) y) x := by
        apply casteljau_congr
        intro i _
        unfold casteljauStep g
        rw [casteljau_mix]
      _ = _ := ih g

theorem casteljauRect_congr {n m : ℕ} {f g : ℕ→ℕ→ℝ} {x y : ℝ}
    (h : ∀ i≤n, ∀ j≤m, f i j=g i j) : casteljauRect n m f x y=casteljauRect n m g x y := by
  apply casteljau_congr
  intro i hi
  exact casteljau_congr (h i hi)

theorem casteljauRect_mono {n m : ℕ} {f g : ℕ→ℕ→ℝ} {x y : ℝ}
    (hx : x∈Set.Icc (0:ℝ) 1) (hy : y∈Set.Icc (0:ℝ) 1) (h : ∀ i≤n, ∀ j≤m, f i j≤g i j) :
    casteljauRect n m f x y≤casteljauRect n m g x y := by
  apply casteljau_mono hx.1 hx.2
  exact fun i hi=>casteljau_mono hy.1 hy.2 (h i hi)

theorem casteljauRect_nonneg {n m : ℕ} {f : ℕ→ℕ→ℝ} {x y : ℝ}
    (hx : x∈Set.Icc (0:ℝ) 1) (hy : y∈Set.Icc (0:ℝ) 1) (h : ∀ i≤n, ∀ j≤m, 0≤f i j) :
    0≤casteljauRect n m f x y :=
  casteljau_nonneg hx.1 hx.2 (fun i hi=>casteljau_nonneg hy.1 hy.2 (h i hi))

def casteljauRectLeftInt (f : ℕ→ℕ→ℤ) (i j : ℕ) : ℤ := casteljauInt i (fun k=>f k j)

def casteljauRectRightInt (n : ℕ) (f : ℕ→ℕ→ℤ) (i j : ℕ) : ℤ :=
  casteljauInt (n-i) (fun k=>f (i+k) j)

theorem casteljauRect_left_le (n m : ℕ) (f : ℕ→ℕ→ℤ) {x y : ℝ}
    (hx : x∈Set.Icc (0:ℝ) 1) (hy : y∈Set.Icc (0:ℝ) 1) :
    casteljauRect n m (fun i j=>(casteljauRectLeftInt f i j:ℝ)) x y≤
      casteljauRect n m (fun i j=>(f i j:ℝ)) (x/2) y := by
  calc
    _ ≤ casteljauRect n m (fun i j=>casteljauLeft (fun k=>(f k j:ℝ)) i) x y :=
      casteljauRect_mono hx hy (fun i _ j _=>casteljauInt_le i (fun k=>f k j))
    _ = _ := by
      rw [casteljauRect_swap,casteljauRect_swap n m (fun i j=>(f i j:ℝ))]
      apply casteljau_congr
      intro j _
      exact casteljau_left n _ x

theorem casteljauRect_right_le (n m : ℕ) (f : ℕ→ℕ→ℤ) {x y : ℝ}
    (hx : x∈Set.Icc (0:ℝ) 1) (hy : y∈Set.Icc (0:ℝ) 1) :
    casteljauRect n m (fun i j=>(casteljauRectRightInt n f i j:ℝ)) x y≤
      casteljauRect n m (fun i j=>(f i j:ℝ)) ((1+x)/2) y := by
  calc
    _ ≤ casteljauRect n m (fun i j=>casteljauRight n (fun k=>(f k j:ℝ)) i) x y :=
      casteljauRect_mono hx hy (fun i _ j _=>casteljauInt_le (n-i) (fun k=>f (i+k) j))
    _ = _ := by
      rw [casteljauRect_swap,casteljauRect_swap n m (fun i j=>(f i j:ℝ))]
      apply casteljau_congr
      intro j _
      exact casteljau_right n _ x

def rectCoeffsNonneg (n m : ℕ) (f : ℕ→ℕ→ℤ) : Bool :=
  (List.range (n+1)).all fun i=>(List.range (m+1)).all fun j=>decide (0≤f i j)

private theorem rectCoeffsNonneg_sound {n m : ℕ} {f : ℕ→ℕ→ℤ}
    (h : rectCoeffsNonneg n m f=true) : ∀ i≤n, ∀ j≤m, 0≤f i j := by
  intro i hi j hj
  unfold rectCoeffsNonneg at h
  exact of_decide_eq_true
    (List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_range.mpr (by omega))) j (List.mem_range.mpr (by omega)))

/-- Split the first axis and transpose on each recursive call to alternate
axes. Both halves of a split must pass. -/
def schurBernsteinRectCheck : ℕ→ℕ→ℕ→(ℕ→ℕ→ℤ)→Bool
  | 0,n,m,f => rectCoeffsNonneg n m f
  | d+1,n,m,f =>
    if rectCoeffsNonneg n m f then true
    else schurBernsteinRectCheck d m n (fun j i=>casteljauRectLeftInt f i j) &&
      schurBernsteinRectCheck d m n (fun j i=>casteljauRectRightInt n f i j)

/-- A successful finite subdivision certifies nonnegativity of the
real tensor Bernstein evaluation on the whole unit square. -/
theorem schurBernsteinRectCheck_sound {d n m : ℕ} {f : ℕ→ℕ→ℤ}
    (h : schurBernsteinRectCheck d n m f=true) {x y : ℝ}
    (hx : x∈Set.Icc (0:ℝ) 1) (hy : y∈Set.Icc (0:ℝ) 1) :
    0≤casteljauRect n m (fun i j=>(f i j:ℝ)) x y := by
  induction d generalizing n m f x y with
  | zero =>
    exact casteljauRect_nonneg hx hy (fun i hi j hj => by exact_mod_cast rectCoeffsNonneg_sound h i hi j hj)
  | succ d ih =>
    by_cases hh : rectCoeffsNonneg n m f=true
    · exact casteljauRect_nonneg hx hy (fun i hi j hj => by exact_mod_cast rectCoeffsNonneg_sound hh i hi j hj)
    · rw [schurBernsteinRectCheck, ite_eq_right hh, Bool.and_eq_true] at h
      by_cases hHalf : x≤1/2
      · let t := 2*x
        have ht : t∈Set.Icc (0:ℝ) 1 := ⟨by unfold t; linarith only [hx.1],by unfold t; linarith only [hHalf]⟩
        have hL := ih h.1 hy ht
        rw [casteljauRect_swap] at hL
        exact hL.trans (by
          have h' := casteljauRect_left_le n m f ht hy
          rwa [show t/2=x by unfold t; ring] at h')
      · let t := 2*x-1
        have ht : t∈Set.Icc (0:ℝ) 1 :=
          ⟨by unfold t; linarith only [lt_of_not_ge hHalf],by unfold t; linarith only [hx.2]⟩
        have hR := ih h.2 hy ht
        rw [casteljauRect_swap] at hR
        exact hR.trans (by
          have h' := casteljauRect_right_le n m f ht hy
          rwa [show (1+t)/2=x by unfold t; ring] at h')

end Response.SATSign
