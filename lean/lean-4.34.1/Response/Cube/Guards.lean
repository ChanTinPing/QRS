module

public import Response.Cube.TreeLaw
public import Response.Cube.Work
@[expose] public section

noncomputable section
open Set MeasureTheory
namespace Response.Cube.Ideal

def protectedAt (T : Tree) (n : ℕ) (s : ℝ) :
    Set (ℝ × (Fin n → Fin 3 → T.X.Ω)) :=
  {x | x.2 ∈ pass T.X n (T.atTime (min s x.1))}

theorem protected_meas (T : Tree) (n : ℕ) (s : ℝ) :
    MeasurableSet (protectedAt T n s) :=
  (safe_meas T n).preimage ((measurable_const.min measurable_fst).prodMk measurable_snd)

def guard (T : Tree) (n : ℕ) (s t : ℝ) :=
  {x : ℝ × (Fin n → Fin 3 → T.X.Ω) | x.1 ≤ t} ∩ protectedAt T n s

theorem guard_measure (T : Tree) (n : ℕ) (s t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) :
    (timed (iid n (iid 3 T.X))).μ.real (guard T n s t) =
      ∫ z in (0:ℝ)..t, (1-T.cdf (min s z)^3)^n := by
  refine node_cdf (iid n (iid 3 T.X)) (protectedAt T n s) (protected_meas T n s)
    (fun z => (1-T.cdf (min s z)^3)^n) lo hi ?_
  intro z _
  have eq : Prod.mk z ⁻¹' protectedAt T n s = pass T.X n (T.atTime (min s z)) := rfl
  rw [eq]
  change (iid n (iid 3 T.X)).μ.real (pass T.X n (T.atTime (min s z))) =
    (1-(T.X.μ.real (T.atTime (min s z)))^3)^n
  exact survival T.X n (T.meas (min s z))

def survivalAt (d : ℕ) (s : ℝ) := (1-cavityA d s ^ 3)^(d-2)
def J (d : ℕ) (s t : ℝ) := cavityA d s + (t-s)*survivalAt d s

/-- An off-path sibling has arrived by t, and has not yet been
blocked when the merged scan reaches the next path event at s. -/
theorem sibling_guard (d depth : ℕ) {s t : ℝ} (hs : 0 ≤ s) (st : s ≤ t)
    (ht : t ≤ 1) (small : t^3 ≤ 1/2) :
    let T := subtree d depth
    (timed (iid (d-2) (iid 3 T.X))).μ.real (guard T (d-2) s t) = J d s t := by
  intro T
  have l := hs.trans st
  rw [guard_measure _ _ _ _ l ht]
  have cont : Continuous (cavityA d) := (clockIso d).symm.continuous
  let f := fun z => survivalAt d (min s z)
  have c : Continuous f := by unfold f survivalAt; fun_prop
  calc
    _ = ∫ z in (0:ℝ)..t, f z := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le l]
      intro z hz
      have a := le_min hs hz.1
      have b := (min_le_left s z).trans st
      dsimp only [T,f,survivalAt]
      rw [subtree_cdf _ _ a (b.trans ht) ((pow_le_pow_left₀ a b 3).trans small)]
    _ = _ := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (c.intervalIntegrable 0 s) (c.intervalIntegrable s t)]
      have e : (∫ z in (0:ℝ)..s, f z) = cavityA d s := by
        rw [← primitive_eq d hs ((pow_le_pow_left₀ hs st 3).trans small)]
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hs]
        intro z hz
        simp only [f,min_eq_right hz.2,survivalAt]
      have b : (∫ z in s..t, f z) = (t-s)*survivalAt d s := by
        calc
          _ = ∫ _ in s..t, survivalAt d s := by
            apply intervalIntegral.integral_congr
            rw [uIcc_of_le st]
            intro z hz
            simp only [f,min_eq_left hz.1]
          _ = _ := by simp
      rw [e,b,J]

theorem survive_average (d : ℕ) {s : ℝ} (hs : 0 ≤ s) (small : s^3 ≤ 1/2) :
    s * survivalAt d s ≤ cavityA d s := by
  by_cases p : 0 < s
  · have h := cavity_law d small
    obtain ⟨x,hx,e⟩ := exists_hasDerivAt_eq_slope (cavityA d) (survivalAt d) p
      (fun t ht => (h.derivative t ht).continuousAt.continuousWithinAt)
      (fun t ht => h.derivative t (Ioo_subset_Icc_self ht))
    rw [cavity_zero,sub_zero,sub_zero] at e
    have a := h.cumulative small (Ioo_subset_Icc_self hx) (right_mem_Icc.mpr hs) hx.2.le
    have b := cavity_range d hx.1.le
    have c := cavity_range d hs
    have l : 0 ≤ 1-cavityA d s ^ 3 := by
      linarith [(pow_le_pow_left₀ c.1 c.2 3).trans small]
    rw [mul_comm,← le_div_iff₀ p,← e]
    unfold survivalAt
    exact pow_le_pow_left₀ l (sub_le_sub_left (pow_le_pow_left₀ b.1 a 3) _) _
  · have z : s = 0 := le_antisymm (le_of_not_gt p) hs
    simp [z,cavity_zero]

theorem parent_guard (d depth m : ℕ) (hm : d-2 ≤ m+1)
    {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 1) (small : t^3 ≤ 1/2) :
    let T := subtree d depth
    (iid m (iid 3 T.X)).μ.real (pass T.X m (T.atTime t)) ≤ 2*survivalAt d t := by
  intro T
  rw [survival T.X m (T.meas t)]
  change (1 - (subtree d depth).cdf t ^ 3)^m ≤ _
  rw [subtree_cdf _ _ lo hi small]
  obtain ⟨a,b⟩ := cavity_range d lo
  have l : 1/2 ≤ 1-cavityA d t ^ 3 := by linarith [(pow_le_pow_left₀ a b 3).trans small]
  have p : 0 ≤ 1-cavityA d t ^ 3 := by linarith
  have u : 1-cavityA d t ^ 3 ≤ 1 := by linarith [pow_nonneg a 3]
  have e := pow_le_pow_of_le_one p u hm
  rw [pow_succ _ m] at e
  unfold survivalAt
  linarith [mul_le_mul_of_nonneg_left l (pow_nonneg p m)]

theorem survival_range (d : ℕ) {s : ℝ} (lo : 0 ≤ s) (small : s^3 ≤ 1/2) :
    0 ≤ survivalAt d s ∧ survivalAt d s ≤ 1 := by
  obtain ⟨a,b⟩ := cavity_range d lo
  have p : 0 ≤ 1-cavityA d s ^ 3 := by linarith [(pow_le_pow_left₀ a b 3).trans small]
  exact ⟨pow_nonneg p _,pow_le_one₀ p (by linarith [pow_nonneg a 3])⟩

theorem guard_envelope (d : ℕ) {s t r : ℝ} (hr : 0 < r)
    (hs : 0 ≤ s) (hst : s ≤ t) (small : t^3 ≤ 1/2) :
    0 ≤ J d s t ∧ J d s t ≤ (r+t)/(r+s)*(r+cavityA d t) := by
  have l := (pow_le_pow_left₀ hs hst 3).trans small
  obtain ⟨a,b⟩ := survival_range d hs l
  have u := survive_average d hs l
  have e := (cavity_law d small).cumulative small
    (show s ∈ Icc 0 t from ⟨hs,hst⟩) (right_mem_Icc.mpr (hs.trans hst)) hst
  unfold J
  constructor
  · exact add_nonneg (cavity_range d hs).1 (mul_nonneg (sub_nonneg.mpr hst) a)
  · apply le_trans (b := (r+t)/(r+s)*(r+cavityA d s))
    · rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      have h : (r+s) * survivalAt d s ≤ r+cavityA d s := by nlinarith
      linarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hst),sq_nonneg r,
        mul_nonneg hr.le hs]
    · have ht := hs.trans hst
      gcongr

end Response.Cube.Ideal
