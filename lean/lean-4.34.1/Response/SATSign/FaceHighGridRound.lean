module

public import Response.SATSign.FaceHighRelax
public import Mathlib.Algebra.Order.Floor.Ring
@[expose] public section

namespace Response.SATSign.WarningGrid

/-- Fixed-point outward power bounds. All integers in the certificate
are natural, and divisors are positive. -/
def loPow (D l : ℕ) : ℕ→ℕ→ℕ
  | 0, a => a
  | n+1, a => loPow D l n (a*l/D)
def hiPow (D u : ℕ) : ℕ→ℕ→ℕ
  | 0, a => a
  | n+1, a => hiPow D u n ((a*u+D-1)/D)

theorem ratio_floor {n k : ℕ} (hk : 0<k) :
    ((n/k:ℕ):ℝ)≤(n:ℝ)/k ∧ (n:ℝ)/k<((n/k:ℕ):ℝ)+1 := by
  have hp : 0<(k:ℝ) := by exact_mod_cast hk
  refine ⟨(le_div_iff₀ hp).2 ?_,(div_lt_iff₀ hp).2 ?_⟩
  · exact_mod_cast Nat.div_mul_le_self n k
  · exact_mod_cast (Nat.div_lt_iff_lt_mul hk).1 (Nat.lt_succ_self (n/k))

theorem ratio_ceil {n k : ℕ} (hk : 0<k) : (n:ℝ)/k≤(((n+k-1)/k:ℕ):ℝ) := by
  apply (div_le_iff₀ (by exact_mod_cast hk : 0<(k:ℝ))).2
  exact_mod_cast (show n≤((n+k-1)/k)*k by
    by_contra! h
    have h' := (Nat.div_lt_iff_lt_mul hk).1
      (Nat.lt_succ_self ((n+k-1)/k))
    rw [Nat.succ_mul] at h'
    omega)

theorem loPow_le {D l a : ℕ} (hD : 0<D) {x y : ℝ} (_hx : 0≤x)
    (hl : (l:ℝ)/D≤x) (ha : (a:ℝ)/D≤y) (n : ℕ) :
    ((loPow D l n a:ℕ):ℝ)/D≤y*x^n := by
  induction n generalizing a y with
  | zero => simpa [loPow] using ha
  | succ n ih =>
    have h : (((a*l/D:ℕ):ℕ):ℝ)/D≤y*x := by
      have hD' : 0<(D:ℝ) := by exact_mod_cast hD
      have K := div_le_div_of_nonneg_right ((ratio_floor (n:=a*l) hD).1) hD'.le
      simp only [Nat.cast_mul] at K
      have H := mul_le_mul ha hl (by positivity : 0≤(l:ℝ)/D) ((by positivity : 0≤(a:ℝ)/D).trans ha)
      exact K.trans ((le_of_eq (by ring)).trans H)
    simpa only [loPow,pow_succ',mul_assoc] using (ih (a:=a*l/D) (y:=y*x) h)

theorem hiPow_ge {D u a : ℕ} (hD : 0<D) {x y : ℝ} (hx : 0≤x)
    (hu : x≤(u:ℝ)/D) (ha : y≤(a:ℝ)/D) (hy : 0≤y) (n : ℕ) :
    y*x^n≤((hiPow D u n a:ℕ):ℝ)/D := by
  induction n generalizing a y with
  | zero => simpa [hiPow] using ha
  | succ n ih =>
    have h : y*x≤(((a*u+D-1)/D:ℕ):ℝ)/D := by
      have hD' : 0<(D:ℝ) := by exact_mod_cast hD
      have K := div_le_div_of_nonneg_right (ratio_ceil (n:=a*u) hD) hD'.le
      simp only [Nat.cast_mul] at K
      have H := mul_le_mul ha hu hx (by positivity : 0≤(a:ℝ)/D)
      exact H.trans ((le_of_eq (by ring)).trans K)
    simpa only [hiPow,pow_succ',mul_assoc] using (ih (a:=(a*u+D-1)/D) (y:=y*x) h (mul_nonneg hy hx))

/-- A rational survival atom is (numerator, denominator, weight). -/
structure Atom where
  num : ℕ
  den : ℕ
  weight : ℕ

def PosAtom (a : Atom) := 0<a.num ∧ a.num≤a.den

noncomputable def surv (a : Atom) : ℝ := a.num/a.den

def denAB (a b : Atom) : ℕ := a.num*b.den+(a.den-a.num)*b.num

def numK (a b : Atom) : ℕ := a.num*b.num
def numV (a b : Atom) : ℕ := a.num*(b.den-b.num)

theorem denAB_pos {a b : Atom} (ha : PosAtom a) (hb : PosAtom b) :
    0<denAB a b := by
  unfold denAB
  have H := mul_pos ha.1 (hb.1.trans_le hb.2)
  omega

noncomputable def atomPrice (t : ℕ) (a b : Atom) : ℝ :=
  ((numK a b:ℝ)/denAB a b)*((numV a b:ℝ)/denAB a b)^t

theorem atomPrice_eq {a b : Atom} (ha : PosAtom a) (hb : PosAtom b)
    (A B : Response.ER.UnitInterval) (hA : A.val=surv a) (hB : B.val=surv b) (t : ℕ) :
    highPriceTest t A B=atomPrice t a b := by
  have hAn : 0<(a.den:ℝ) := by exact_mod_cast ha.1.trans_le ha.2
  have hBn : 0<(b.den:ℝ) := by exact_mod_cast hb.1.trans_le hb.2
  have hD : 0<(denAB a b:ℝ) := by exact_mod_cast denAB_pos ha hb
  have h : Response.SAT.W A.val B.val=(denAB a b:ℝ)/(a.den*b.den) := by
    unfold Response.SAT.W
    rw [hA,hB]
    unfold surv denAB
    push_cast [Nat.cast_sub ha.2]
    field_simp [hAn.ne',hBn.ne']
    ring
  unfold highPriceTest atomPrice highCommonK highCommonV numK numV
  rw [h,hA,hB]
  unfold surv
  push_cast [Nat.cast_sub hb.2]
  have he : (a.num:ℝ)/a.den*((b.num:ℝ)/b.den)/((denAB a b:ℝ)/(a.den*b.den))=
      (a.num:ℝ)*b.num/(denAB a b:ℝ) := by field_simp [hAn.ne',hBn.ne',hD.ne']
  have he' : (a.num:ℝ)/a.den*(1-(b.num:ℝ)/b.den)/((denAB a b:ℝ)/(a.den*b.den))=
      (a.num:ℝ)*(b.den-b.num)/(denAB a b:ℝ) := by field_simp [hAn.ne',hBn.ne',hD.ne']
  rw [he,he']

def atomLo (D t : ℕ) (a b : Atom) : ℕ :=
  loPow D (D * numV a b / denAB a b) t (D * numK a b / denAB a b)
def atomHi (D t : ℕ) (a b : Atom) : ℕ :=
  hiPow D (D * numV a b / denAB a b+1) t (D * numK a b / denAB a b+1)

theorem atom_bounds {D : ℕ} (hD : 0<D) {a b : Atom} (ha : PosAtom a) (hb : PosAtom b) (t : ℕ) :
    ((atomLo D t a b:ℕ):ℝ)/D≤atomPrice t a b ∧
      atomPrice t a b≤((atomHi D t a b:ℕ):ℝ)/D := by
  have hN := denAB_pos ha hb
  have hDr : 0<(D:ℝ) := by exact_mod_cast hD
  have hNr : 0<(denAB a b:ℝ) := by exact_mod_cast hN
  have low (z : ℕ) : ((D*z/denAB a b:ℕ):ℝ)/D≤(z:ℝ)/denAB a b := by
    apply (div_le_iff₀ hDr).2
    have H := (ratio_floor (n:=D*z) hN).1
    push_cast at H
    rw [show (D:ℝ)*z/(denAB a b:ℝ)=(z:ℝ)/denAB a b*D by ring] at H
    exact H
  have high (z : ℕ) : (z:ℝ)/denAB a b≤((D*z/denAB a b+1:ℕ):ℝ)/D := by
    apply (le_div_iff₀ hDr).2
    simp only [Nat.cast_add,Nat.cast_one]
    have H := (ratio_floor (n:=D*z) hN).2.le
    push_cast at H
    rw [show (D:ℝ)*z/(denAB a b:ℝ)=(z:ℝ)/denAB a b*D by ring] at H
    exact H
  exact ⟨loPow_le hD (by positivity) (low _) (low _) t,
    hiPow_ge hD (by positivity) (high _) (high _) (by positivity) t⟩

end Response.SATSign.WarningGrid
