module

public import SATDotRayLaw
@[expose] public section

/-! Certified fixed-point geometric increments. One floor at the seed,
then one floor per step, so the error after j steps is ≤ (j+1)/K. -/
namespace Response.SATSign.Middle.NorthFinite.Atom.Markov
open Pack Arms Finset
set_option exponentiation.threshold 2000
set_option maxHeartbeats 700000

def geoN (a b z : ℕ) : ℕ → ℕ
  | 0 => z
  | j+1 => geoN a b z j * a / b

def inc (x : Arms.Idx) : ℕ → ℕ
  | 0 => un x * K58 / den x
  | j+1 => geoN (vn x) (den x)
      ((den x-un x)*(den x-vn x)*K58/(den x)^2) j

def outer0 (x : Arms.Idx) :=
  geoN (vn x) (den x) ((den x-vn x)*K58/den x)

def inner1 (x : Arms.Idx) : ℕ → ℕ
  | 0 => (scale-(raw x.1).1) * K58 / scale
  | 1 => (raw x.1).1 * K58 / scale
  | _+2 => 0

noncomputable section

def des (z : ℕ) := (z:ℝ) / K58

structure Close (z : ℕ) (a e : ℝ) : Prop where
  lo : des z ≤ a
  hi : a - des z ≤ e/K58

theorem ratio_floor {b : ℕ} (a : ℕ) (hb : 0 < b) :
    Close (a*K58/b) ((a:ℝ)/b) 1 := by
  have he : ((a*K58/b:ℕ):ℝ)*b ≤ (a:ℝ)*K58 := by exact_mod_cast Nat.div_mul_le_self _ b
  have hu : (a:ℝ)*K58 < ((a*K58/b:ℕ):ℝ)*b+b := by
    exact_mod_cast (show a*K58 < a*K58/b*b+b by
      have h := Nat.mod_add_div (a*K58) b
      have hm := Nat.mod_lt (a*K58) hb
      rw [mul_comm b] at h
      omega)
  have hp := K_pos
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  constructor <;> unfold des <;> field_simp <;> linarith only [he,hu]

theorem geo_close {a b z : ℕ} (ha : a ≤ b) (hb : 0 < b) {w : ℝ} (hz : Close z w 1)
    (j : ℕ) : Close (geoN a b z j) (w*((a:ℝ)/b)^j) (j+1) := by
  induction j with
  | zero => simpa [geoN] using hz
  | succ j ih =>
    have hb' : (0:ℝ) < b := by exact_mod_cast hb
    have hr : (a:ℝ)/b ≤ 1 := (div_le_one hb').mpr (by exact_mod_cast ha)
    have ht : 0 ≤ (a:ℝ)/b := by positivity
    let p := geoN a b z j
    have he : ((p*a/b:ℕ):ℝ)*b ≤ (p:ℝ)*a := by exact_mod_cast Nat.div_mul_le_self _ b
    have hu : (p:ℝ)*a < ((p*a/b:ℕ):ℝ)*b+b := by
      exact_mod_cast (show p*a < p*a/b*b+b by
        have h := Nat.mod_add_div (p*a) b
        have hm := Nat.mod_lt (p*a) hb
        rw [mul_comm b] at h
        omega)
    have hp := K_pos
    have h₁ : des (p*a/b) ≤ des p*((a:ℝ)/b) := by
      unfold des
      field_simp
      linarith only [he]
    have h₂ : des p*((a:ℝ)/b) - des (p*a/b) ≤ 1/K58 := by
      unfold des
      field_simp
      linarith only [hu]
    have h₃ := (mul_le_mul_of_nonneg_right ih.hi ht).trans
      (mul_le_of_le_one_right (by positivity) hr)
    rw [geoN,pow_succ,←mul_assoc,Nat.cast_succ]
    refine ⟨h₁.trans (mul_le_mul_of_nonneg_right ih.lo ht),?_⟩
    unfold p at h₂
    linarith only [h₂,h₃]

theorem inc_close (x : Arms.Idx) (j : ℕ) :
    Close (inc x j) (kernel (u x) (v x) j) (j+1) := by
  cases j with
  | zero => simpa [inc,kernel,u] using ratio_floor (un x) (den_pos x)
  | succ j =>
    have h : Close ((den x-un x)*(den x-vn x)*K58/(den x)^2)
        ((1-u x)*(1-v x)) 1 := by
      have hr := ratio_floor ((den x-un x)*(den x-vn x)) (pow_pos (den_pos x) 2)
      have hp : (0:ℝ) < den x := by exact_mod_cast den_pos x
      rw [Nat.cast_mul,Nat.cast_sub (un_lt x).le,Nat.cast_sub (vn_lt x).le,Nat.cast_pow] at hr
      convert! hr using 1
      unfold u v
      field_simp
    have h' := geo_close (vn_lt x).le (den_pos x) h j
    rw [inc,kernel,Nat.cast_succ]
    exact ⟨h'.lo,h'.hi.trans (div_le_div_of_nonneg_right (by linarith) K_pos.le)⟩

theorem outer_close (x : Arms.Idx) (j : ℕ) :
    Close (outer0 x j) (geom (v x) j) (j+1) := by
  have h : Close ((den x-vn x)*K58/den x) (1-v x) 1 := by
    have hr := ratio_floor (den x-vn x) (den_pos x)
    have hp : (0:ℝ) < den x := by exact_mod_cast den_pos x
    rw [Nat.cast_sub (vn_lt x).le] at hr
    rw [v,one_sub_div hp.ne']
    exact hr
  exact geo_close (vn_lt x).le (den_pos x) h j

def write (r : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => ((r n) <<< (144*n)) + write r n

theorem write_bound (r : ℕ → ℕ) (n : ℕ) (hr : ∀ j<n, r j < M144) :
    write r n < M144^n := by
  induction n with
  | zero => simp [write]
  | succ n ih =>
    rw [write,Nat.shiftLeft_eq,pow_mul, pow_succ' M144 n]
    have hh : r n+1 ≤ M144 := hr n (Nat.lt_succ_self _)
    apply lt_of_lt_of_le _ (Nat.mul_le_mul_right (M144^n) hh)
    rw [add_mul,one_mul]
    exact Nat.add_lt_add_left (ih fun j hj => hr j (by omega)) _

theorem write_digit (r : ℕ → ℕ) (m i : ℕ) (hr : ∀ j<m, r j < M144) (hi : i < m) :
    digit M144 (write r m) i = r i := by
  induction m with
  | zero => omega
  | succ n ih =>
    rw [write,Nat.shiftLeft_eq,pow_mul]
    by_cases ha : i=n
    · subst i
      rw [digit,add_comm,Nat.add_mul_div_right _ _ (by positivity),
        Nat.div_eq_of_lt (write_bound r n fun j hj => hr j (by omega)),
        zero_add,Nat.mod_eq_of_lt (hr n hi)]
    · apply Eq.trans _ (ih (fun j hj => hr j (by omega)) (by omega))
      apply digit_reduce
      rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd
        (dvd_mul_of_dvd_right (pow_dvd_pow M144 (show i+1 ≤ n by omega)) _),
        zero_add,Nat.mod_mod]

theorem triangle (n : ℕ) :
    ∑ i ∈ range n, ((i:ℝ)+1) = (n:ℝ)*(n+1)/2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih,Nat.cast_succ]; ring

theorem under_geom {x : ℕ → ℝ} (hx : Prob x) (r : ℕ → ℕ)
    (h : ∀ j, Close (r j) (x j) (j+1)) (m : ℕ) :
    Under x (dec (write r m)) m ((m:ℝ)*(m+1)/2/K58) := by
  have cap (j : ℕ) (hj : j < m) : r j < M144 := by
    have ht : x j ≤ 1 :=
      (single_le_sum (f:=x) (fun i _ => hx.nonneg i) (mem_range.mpr hj)).trans (hx.sub m)
    have hs := (h j).lo.trans ht
    rw [des,div_le_one K_pos] at hs
    have hs' : r j ≤ K58 := by exact_mod_cast hs
    exact hs'.trans_lt (by decide +kernel)
  have hh (i : ℕ) (hi : i < m) : dec (write r m) i = des (r i) := by
    rw [dec,write_digit r m i cap hi,des]
  refine ⟨hx,fun i _ => dec_nn _ _,fun i hi => by rw [hh i hi]; exact (h i).lo,?_⟩
  unfold mass
  rw [←sum_sub_distrib,←triangle,sum_div]
  apply sum_le_sum
  intro i hi
  rw [hh i (mem_range.mp hi)]
  exact (h i).hi

#print axioms under_geom
#print axioms inc_close
#print axioms outer_close
end
end Response.SATSign.Middle.NorthFinite.Atom.Markov
