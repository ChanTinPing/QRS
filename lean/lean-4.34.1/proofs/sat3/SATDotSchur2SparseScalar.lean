module

public import SATNullLinearGrid
public import SATNullFiniteRows
@[expose] public section

/-! The sparse scalar order-two Schur envelope, verified on a dyadic cover.
The selected proper knots are inherited from the original response grid. -/

noncomputable section
namespace Response.SATSign.DotSparse2
open Finset Set

def firstSchurKnot : ℚ×ℚ := (0, 1728266/10^7)
def schurKnots : List (ℚ×ℚ) :=
  [(153600/10^6, 2007707/10^7), (221312/10^6, 2159987/10^7), (340918/10^6, 2490714/10^7), (393645/10^6, 2669547/10^7),
    (486781/10^6, 3055047/10^7), (600363/10^6, 3705322/10^7), (661747/10^6, 4188419/10^7), (713703/10^6, 4712240/10^7),
    (736606/10^6, 4989587/10^7), (777064/10^6, 5575192/10^7), (811307/10^6, 6201632/10^7), (840290/10^6, 6867835/10^7),
    (875636/10^6, 7937611/10^7), (910906/10^6, 9481551/10^7), (954275/10^6, 12894138/10^7), (990525/10^6, 21411609/10^7),
    (1,5)]

def nullSchurTwoEnvelope (x : ℝ) : ℝ :=
  nullLinearGrid x (castNullKnot firstSchurKnot) (schurKnots.map castNullKnot)

private theorem schurGrid_monotone : Monotone nullSchurTwoEnvelope :=
  nullGrid_mono (nullGridOrdered_cast (show nullGridOrdered firstSchurKnot schurKnots by decide +kernel))

private theorem schurGrid_nonneg {x : ℝ} (hx : 0≤x) : 0≤nullSchurTwoEnvelope x := by
  have h := schurGrid_monotone hx
  have hz : nullSchurTwoEnvelope 0 = (firstSchurKnot.2:ℝ) := by
    simpa only [nullSchurTwoEnvelope, castNullKnot, firstSchurKnot, Rat.cast_zero] using
      nullGrid_head (nullGridOrdered_cast (show nullGridOrdered firstSchurKnot schurKnots by decide +kernel))
  rw [hz] at h
  exact (by norm_num [firstSchurKnot] : 0≤(firstSchurKnot.2:ℝ)).trans h

private def schurAtom (i : Fin 11) : ℤ×ℤ := nullSpectralAtoms.getD i.val (0,0)
private def atomSite {K : Type*} [Field K] (i : Fin 11) : K := (schurAtom i).1/1000
private def atomWeight {K : Type*} [Field K] (i : Fin 11) : K := (schurAtom i).2/10^8

private theorem schurAtomBounds (i : Fin 11) :
    0≤(schurAtom i).1 ∧ (schurAtom i).1≤1000 ∧ 0≤(schurAtom i).2 := by
  fin_cases i <;> decide +kernel

private theorem atomSite_mem (i : Fin 11) : atomSite i ∈ Icc (0:ℝ) 1 := by
  have h₀ : (0:ℝ)≤((schurAtom i).1:ℝ) := by exact_mod_cast (schurAtomBounds i).1
  have h₁ : ((schurAtom i).1:ℝ)≤(1000:ℝ) := by exact_mod_cast (schurAtomBounds i).2.1
  unfold atomSite
  exact ⟨div_nonneg h₀ (by norm_num), (div_le_one (by norm_num)).mpr h₁⟩

private theorem atomWeight_nonneg (i : Fin 11) : 0≤(atomWeight i:ℝ) := by
  unfold atomWeight
  exact div_nonneg (by exact_mod_cast (schurAtomBounds i).2.2) (by norm_num)

private def nullSchurShare {K : Type*} [Field K] [LinearOrder K] (a p : K) : K :=
  if a=1 then 1 else (1-p)/(1-a*p)

private theorem schurShare_den {a p : ℝ} (ha : a∈Icc (0:ℝ) 1)
    (hp : p∈Icc (0:ℝ) 1) (h : a≠1) : 0<1-a*p :=
  sub_pos.mpr ((mul_le_of_le_one_right ha.1 hp.2).trans_lt (lt_of_le_of_ne ha.2 h))

private theorem schurShare_nonneg {a p : ℝ} (ha : a∈Icc (0:ℝ) 1) (hp : p∈Icc (0:ℝ) 1) :
    0≤nullSchurShare a p := by
  unfold nullSchurShare
  split
  · norm_num
  · rename_i h
    exact div_nonneg (sub_nonneg.mpr hp.2) (schurShare_den ha hp h).le

private theorem schurShare_anti {a p q : ℝ} (ha : a∈Icc (0:ℝ) 1) (hp : p∈Icc (0:ℝ) 1)
    (hq : q∈Icc (0:ℝ) 1) (hpq : p≤q) : nullSchurShare a q≤nullSchurShare a p := by
  unfold nullSchurShare
  by_cases h : a=1
  · rw [ite_eq_left h, ite_eq_left h]
  rw [ite_eq_right h, ite_eq_right h]
  apply (div_le_div_iff₀ (schurShare_den ha hq h) (schurShare_den ha hp h)).mpr
  nlinarith only [mul_nonneg (sub_nonneg.mpr hpq) (sub_nonneg.mpr ha.2)]

def nullSchurTwoP {K : Type*} [Field K] (p : K) : K :=
  (9999/10000)*(1-(602/1000)*(1-p)+(215/1000)*(1-p)^2)

private theorem schurTwoP_mono {p q : ℝ} (hp : p∈Icc (0:ℝ) 1)
    (hq : q∈Icc (0:ℝ) 1) (hpq : p≤q) : nullSchurTwoP p≤nullSchurTwoP q := by
  unfold nullSchurTwoP
  have h : (0:ℝ)≤0.602-0.215*((1-p)+(1-q)) := by linarith only [hp.1, hq.1]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hpq) h]

private def nullSchurTwoCostRat (l h : ℚ) : ℚ :=
  (1280036/100000)*(∑ i : Fin 11, atomWeight i*nullSchurShare (atomSite i) l*
    nullLinearGrid (atomSite i*h) firstSchurKnot schurKnots)

def nullSchurTwoCost (l h : ℝ) : ℝ :=
  12.80036*(∑ i : Fin 11, atomWeight i*nullSchurShare (atomSite i) l*nullSchurTwoEnvelope (atomSite i*h))

def nullSchurTwoCostOf (F : ℝ→ℝ) (p : ℝ) : ℝ :=
  12.80036*(∑ i : Fin 11, atomWeight i*nullSchurShare (atomSite i) p*F (atomSite i*p))

theorem nullSchurTwoCostOf_le {F : ℝ→ℝ}
    (hF : ∀ x∈Icc (0:ℝ) 1, F x≤nullSchurTwoEnvelope x) {p : ℝ} (hp : p∈Icc (0:ℝ) 1) :
    nullSchurTwoCostOf F p≤nullSchurTwoCost p p := by
  unfold nullSchurTwoCostOf nullSchurTwoCost
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply sum_le_sum
  intro i _
  have ha := atomSite_mem i
  exact mul_le_mul_of_nonneg_left
    (hF _ ⟨mul_nonneg ha.1 hp.1,(mul_le_of_le_one_left hp.1 ha.2).trans hp.2⟩)
    (mul_nonneg (atomWeight_nonneg i) (schurShare_nonneg ha hp))

private theorem nullSchurShare_cast (a p : ℚ) :
    ((nullSchurShare a p : ℚ):ℝ) = nullSchurShare (a:ℝ) (p:ℝ) := by
  unfold nullSchurShare
  by_cases h : a=1
  · have h' : (a:ℝ)=1 := by exact_mod_cast h
    rw [ite_eq_left h, ite_eq_left h', Rat.cast_one]
  · have h' : (a:ℝ)≠1 := by exact_mod_cast h
    rw [ite_eq_right h, ite_eq_right h']
    push_cast
    rfl

private theorem nullSchurTwoCost_cast (l h : ℚ) :
    (nullSchurTwoCostRat l h:ℝ) = nullSchurTwoCost (l:ℝ) (h:ℝ) := by
  unfold nullSchurTwoCostRat nullSchurTwoCost
  push_cast [Rat.cast_sum, nullSchurShare_cast, nullLinearGrid_cast]
  rw [show (1280036/100000:ℝ)=12.80036 by norm_num]
  congr 1
  apply sum_congr rfl
  intro i _
  unfold atomWeight atomSite nullSchurTwoEnvelope
  push_cast
  rfl

private theorem schurTwoCost_mono_cells {l p h : ℝ} (hl : l∈Icc (0:ℝ) 1) (hp : p∈Icc (0:ℝ) 1)
    (hlp : l≤p) (hph : p≤h) : nullSchurTwoCost p p≤nullSchurTwoCost l h := by
  unfold nullSchurTwoCost
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine sum_le_sum fun i _=>?_
  apply mul_le_mul
  · exact mul_le_mul_of_nonneg_left (schurShare_anti (atomSite_mem i) hl hp hlp) (atomWeight_nonneg i)
  · exact schurGrid_monotone (mul_le_mul_of_nonneg_left hph (atomSite_mem i).1)
  · exact schurGrid_nonneg (mul_nonneg (atomSite_mem i).1 hp.1)
  · exact mul_nonneg (atomWeight_nonneg i) (schurShare_nonneg (atomSite_mem i) hl)

private def nullSchurTwoCheck : ℕ → ℚ → ℚ → Bool
  | 0, l, h => decide (nullSchurTwoCostRat l h≤nullSchurTwoP l)
  | k+1, l, h =>
    if nullSchurTwoCostRat l h≤nullSchurTwoP l then true
    else nullSchurTwoCheck k l ((l+h)/2) && nullSchurTwoCheck k ((l+h)/2) h

private theorem schurTwoCheck_sound (k : ℕ) {l h : ℚ} (hC : nullSchurTwoCheck k l h = true)
    {x : ℝ} (hx : x∈Icc (0:ℝ) 1) (hl₀ : 0≤l) (hh₁ : h≤1) (hl : (l:ℝ)≤x) (hh : x≤(h:ℝ)) :
    nullSchurTwoCost x x≤nullSchurTwoP x := by
  have pay {l h : ℚ} (hB : nullSchurTwoCostRat l h≤nullSchurTwoP l)
      (hl₀' : 0≤l) (hl' : (l:ℝ)≤x) (hh' : x≤(h:ℝ)) : nullSchurTwoCost x x≤nullSchurTwoP x := by
    have hL : (l:ℝ)∈Icc (0:ℝ) 1 := ⟨by exact_mod_cast hl₀', hl'.trans hx.2⟩
    have hB' : (nullSchurTwoCostRat l h:ℝ)≤((nullSchurTwoP l:ℚ):ℝ) := by exact_mod_cast hB
    rw [nullSchurTwoCost_cast] at hB'
    unfold nullSchurTwoP at hB'
    push_cast at hB'
    exact (schurTwoCost_mono_cells hL hx hl' hh').trans (hB'.trans (schurTwoP_mono hL hx hl'))
  induction k generalizing l h with
  | zero => exact pay (of_decide_eq_true hC) hl₀ hl hh
  | succ k ih =>
    unfold nullSchurTwoCheck at hC
    split at hC
    · rename_i H
      exact pay H hl₀ hl hh
    · rw [Bool.and_eq_true] at hC
      rcases le_total x (((l+h)/2:ℚ):ℝ) with hmid | hmid
      · have ht : (l+h)/2≤1 := by
          have hLH : l≤h := by exact_mod_cast hl.trans hh
          linarith only [hLH, hh₁]
        exact ih hC.1 hl₀ ht hl hmid
      · have ht : 0≤(l+h)/2 := by
          have hLH : l≤h := by exact_mod_cast hl.trans hh
          linarith only [hLH, hl₀]
        exact ih hC.2 ht hh₁ hmid hh


/-- A chart cell is checked separately to bound the kernel's arithmetic cache. -/
def Cell (i : ℕ) : Prop :=
  nullSchurTwoCheck 5 ((i:ℚ)/128) (((i:ℚ)+1)/128) = true

def GridChecks : Prop := ∀ i : ℕ, i < 128 → Cell i

/-- Join the checked cells by attaching the interval to its clamped floor. -/
theorem nullSchurTwo_scalar (cells : GridChecks) {p : ℝ} (hp : p∈Icc (0:ℝ) 1) :
    nullSchurTwoCost p p≤nullSchurTwoP p := by
  let z := ⌊128*p⌋₊
  let i := min 127 z
  have hi : i < 128 := (min_le_left 127 z).trans_lt (by decide)
  have hc : Cell i := cells i hi
  have nz : (0:ℝ) ≤ 128*p := mul_nonneg (by norm_num) hp.1
  have lo : (i:ℝ)/128 ≤ p := by
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<128)).mpr
    have iz : (i:ℝ) ≤ (z:ℝ) := by exact_mod_cast min_le_right 127 z
    linarith only [iz.trans (Nat.floor_le nz)]
  have up : p ≤ ((i:ℝ)+1)/128 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<128)).mpr
    by_cases hz : 127 ≤ z
    · have ie : i = 127 := min_eq_left hz
      rw [ie]
      norm_num only [Nat.cast_ofNat, show (127:ℝ)+1=128 by norm_num]
      have step := mul_le_mul_of_nonneg_right hp.2 (show (0:ℝ) ≤ 128 by norm_num)
      linarith only [step]
    · have ie : i = z := min_eq_right (Nat.le_of_lt (lt_of_not_ge hz))
      rw [ie]
      have e := Nat.lt_floor_add_one (128*p)
      change 128*p < (z:ℝ)+1 at e
      simpa only [mul_comm] using e.le
  unfold Cell at hc
  refine schurTwoCheck_sound 5 hc hp (by positivity) ?_ ?_ ?_
  · apply (div_le_one (by norm_num : (0:ℚ)<128)).mpr
    exact_mod_cast (show i+1 ≤ 128 by omega)
  · simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using lo
  · simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_add, Rat.cast_ofNat,
      Rat.cast_one] using up
#print axioms nullSchurTwo_scalar
end Response.SATSign.DotSparse2
