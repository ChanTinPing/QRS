module

public import Response.SATSign.Interval
@[expose] public section

/-! Real de Casteljau evaluation and the soundness of downward integer
rounding at subdivision. -/

noncomputable section
namespace Response.SATSign

def casteljauStep (f : ℕ→ℝ) (t : ℝ) (i : ℕ) : ℝ := (1-t)*f i+t*f (i+1)

def casteljau : ℕ→(ℕ→ℝ)→ℝ→ℝ
  | 0, f, _ => f 0
  | n+1, f, t => casteljau n (casteljauStep f t) t

theorem casteljau_congr {n : ℕ} {f g : ℕ→ℝ} {t : ℝ} (h : ∀ i≤n, f i=g i) :
    casteljau n f t=casteljau n g t := by
  induction n generalizing f g with
  | zero => exact h 0 (by decide)
  | succ n ih =>
    apply ih
    intro i hi
    simp only [casteljauStep,h i (by omega),h (i+1) (by omega)]

theorem casteljau_mono {n : ℕ} {f g : ℕ→ℝ} {t : ℝ} (ht₀ : 0≤t) (ht₁ : t≤1)
    (h : ∀ i≤n, f i≤g i) : casteljau n f t≤casteljau n g t := by
  induction n generalizing f g with
  | zero => exact h 0 (by decide)
  | succ n ih =>
    apply ih
    intro i hi
    exact add_le_add (mul_le_mul_of_nonneg_left (h i (by omega)) (sub_nonneg.mpr ht₁))
      (mul_le_mul_of_nonneg_left (h (i+1) (by omega)) ht₀)

theorem casteljau_mix (n : ℕ) (f g : ℕ→ℝ) (a b t : ℝ) :
    casteljau n (fun i=>a*f i+b*g i) t=a*casteljau n f t+b*casteljau n g t := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [casteljau]
    rw [← ih]
    apply casteljau_congr
    intro i _
    unfold casteljauStep
    ring

private theorem casteljau_zero (n : ℕ) (t : ℝ) : casteljau n (fun _=>0) t=0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [casteljau, show casteljauStep (fun _=>0) t=(fun _=>0) by funext i; simp [casteljauStep]]
    exact ih

theorem casteljau_nonneg {n : ℕ} {f : ℕ→ℝ} {t : ℝ}
    (ht₀ : 0≤t) (ht₁ : t≤1) (h : ∀ i≤n, 0≤f i) : 0≤casteljau n f t := by
  rw [← casteljau_zero n t]
  exact casteljau_mono ht₀ ht₁ h

def casteljauLeft (f : ℕ→ℝ) (i : ℕ) : ℝ := casteljau i f (1/2)

def casteljauRight (n : ℕ) (f : ℕ→ℝ) (i : ℕ) : ℝ :=
  casteljau (n-i) (fun j=>f (i+j)) (1/2)

theorem casteljau_left (n : ℕ) (f : ℕ→ℝ) (t : ℝ) :
    casteljau n (casteljauLeft f) t=casteljau n f (t/2) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [casteljau]
    have he : casteljauStep (casteljauLeft f) t=casteljauLeft (casteljauStep f (t/2)) := by
      funext i
      change (1-t)*casteljau i f (1/2)+t*casteljau i (casteljauStep f (1/2)) (1/2)=_
      rw [← casteljau_mix]
      apply casteljau_congr
      intro j _
      unfold casteljauStep
      ring
    rw [he, ih]

private def reverseCasteljau (n : ℕ) (f : ℕ→ℝ) (i : ℕ) : ℝ := f (n-i)

private theorem casteljau_reverse (n : ℕ) (f : ℕ→ℝ) (t : ℝ) :
    casteljau n (reverseCasteljau n f) t=casteljau n f (1-t) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [casteljau]
    rw [← ih]
    apply casteljau_congr
    intro i hi
    unfold casteljauStep reverseCasteljau
    rw [show n+1-i=n-i+1 by omega, show n+1-(i+1)=n-i by omega]
    ring

theorem casteljau_right (n : ℕ) (f : ℕ→ℝ) (t : ℝ) :
    casteljau n (casteljauRight n f) t=casteljau n f ((1+t)/2) := by
  have h := calc
    casteljau n (reverseCasteljau n (casteljauLeft (reverseCasteljau n f))) t =
        casteljau n (casteljauLeft (reverseCasteljau n f)) (1-t) := casteljau_reverse _ _ _
    _ = casteljau n (reverseCasteljau n f) ((1-t)/2) := casteljau_left _ _ _
    _ = casteljau n f ((1+t)/2) := by rw [casteljau_reverse]; congr 1; ring
  rw [← h]
  apply casteljau_congr
  intro i hi
  unfold casteljauRight reverseCasteljau casteljauLeft
  rw [show (1/2:ℝ)=1-1/2 by norm_num, ← casteljau_reverse]
  rw [show (1:ℝ)-1/2=1/2 by norm_num]
  apply casteljau_congr
  intro k hk
  unfold reverseCasteljau
  change f (i+(n-i-k))=f (n-k)
  rw [show i+(n-i-k)=n-k by omega]

def casteljauInt : ℕ→(ℕ→ℤ)→ℤ
  | 0, f => f 0
  | n+1, f => casteljauInt n (fun i => (f i+f (i+1))/2)

theorem casteljauInt_le (n : ℕ) (f : ℕ→ℤ) :
    (casteljauInt n f:ℝ)≤casteljau n (fun i => (f i:ℝ)) (1/2) := by
  induction n generalizing f with
  | zero => exact le_rfl
  | succ n ih =>
    simp only [casteljauInt,casteljau]
    refine (ih _).trans (casteljau_mono (by norm_num) (by norm_num) (fun i _ => ?_))
    have h := floor_le_div (f i+f (i+1)) (show (0:ℤ)<2 by decide)
    unfold casteljauStep
    push_cast at h
    linarith only [h]

end Response.SATSign
