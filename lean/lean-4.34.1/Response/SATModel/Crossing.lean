module

public import Response.SATModel.Signs
@[expose] public section

/-!
# Selection, crossing and the actual threshold interfaces

There is one numerical premise for the upper side, split into the input
seed, a low-block test and two strictly signed endpoint estimates. Neither
the premise nor the proof assumes a half-initialized orbit or a root.
-/
noncomputable section
namespace Response.SATModel.Field
open Real Filter Set Upper
open ER (Law)
open scoped Topology NNReal

def lower : ℝ := 4.2667842939638
def upper : ℝ := 4.2667842940245
def lo : ℝ := 3*lower/2
def hi : ℝ := 3*upper/2
def Rates := Set.Icc lo hi

theorem ordered : lo < hi := by norm_num [lo,hi,lower,upper]
theorem rates_band : Rates ⊆ Band := by
  apply Set.Icc_subset_Icc <;> norm_num [lo,hi,lower,upper]

structure GridCertificate (c : ℝ → Law) : Prop where
  seed : ∀ d ∈ Rates, Seed d (c d)
  screen : ∀ d ∈ Rates, Screen d
  left : reciprocal (c lo) ≤ 5 ∧ flatScore lo (c lo) < -0.0000000000054
  right : reciprocal (c hi) ≤ 5 ∧ 0.000000000000004 < flatScore hi (c hi)

variable {c : ℝ → Law} {d e : ℝ} {P Q : Law}

theorem grid_secant (h : GridCertificate c) (hd : d ∈ Rates) (he : e ∈ Rates)
    (hp : P ∈ Box) (hq : Q ∈ Box) (hx : SAT.scalar d P = P) (hy : SAT.scalar e Q = Q)
    (hle : d ≤ e) :
    0.03*(e-d) ≤ score e Q - score d P ∧ score e Q - score d P ≤ 4*(e-d) :=
  steady_gap hp hq (rates_band hd) (rates_band he) (h.screen d hd) hx hy hle (by
    have hWidth : hi-lo ≤ 0.000001 := by norm_num [lo,hi,lower,upper]
    linarith only [hd.1, he.2,hWidth])

theorem grid_zero (h : GridCertificate c) :
    ∃ d ∈ Set.Ioo lo hi, ∃ P ∈ Box, SAT.scalar d P = P ∧ score d P = 0 := by
  classical
  have hg (d : ℝ) (hd : d ∈ Rates) : ∃ P ∈ Box, SAT.scalar d P = P := by
    obtain ⟨P,hp,hx,_⟩ := selected_cell (h.seed d hd) (rates_band hd) (h.screen d hd)
    exact ⟨P,hp.1,hx⟩
  let f (d : ℝ) : Law := if hv : d ∈ Rates then (hg d hv).choose else idle
  let g (d : ℝ) := score d (f d)
  have hf (d : ℝ) (hd : d ∈ Rates) : f d ∈ Box ∧ SAT.scalar d (f d) = f d := by
    simpa only [f,dite_eq_left hd] using (hg d hd).choose_spec
  have hg' (d : ℝ) (hd : d ∈ Rates) (e : ℝ) (he : e ∈ Rates) (hle : d ≤ e) :
      dist (g e) (g d) ≤ 4 * dist e d := by
    obtain ⟨hu,hv⟩ := grid_secant h hd he (hf d hd).1 (hf e he).1
      (hf d hd).2 (hf e he).2 hle
    have hh : 0 ≤ score e (f e) - score d (f d) :=
      le_trans (mul_nonneg (by norm_num) (sub_nonneg.mpr hle)) hu
    rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hle),abs_of_nonneg hh]
    exact hv
  have hgcont : ContinuousOn g Rates := by
    apply LipschitzOnWith.continuousOn (K := (4:ℝ≥0))
    apply LipschitzOnWith.of_dist_le_mul
    intro d hd e he
    push_cast
    rcases le_total e d with hle|hle
    · exact hg' e he d hd hle
    · rw [dist_comm,dist_comm d]
      exact hg' d hd e he hle
  have ha : lo ∈ Rates := left_mem_Icc.mpr ordered.le
  have hb : hi ∈ Rates := right_mem_Icc.mpr ordered.le
  have hl : g lo < 0 := by
    have hu := (h.seed lo ha).prices (rates_band ha) (h.screen lo ha)
      h.left.1 (hf lo ha).1 (hf lo ha).2
    unfold g
    linarith only [hu.2,h.left.2]
  have hr : 0 < g hi := by
    have hu := (h.seed hi hb).prices (rates_band hb) (h.screen hi hb)
      h.right.1 (hf hi hb).1 (hf hi hb).2
    unfold g
    linarith only [hu.1,h.right.2]
  obtain ⟨d,hd,hz⟩ := intermediate_value_Icc ordered.le hgcont (show (0:ℝ) ∈ Icc (g lo) (g hi)
    from ⟨hl.le,hr.le⟩)
  exact ⟨d,⟨hd.1.lt_of_ne (by intro he; exact hl.ne (he ▸ hz)),
    hd.2.lt_of_ne (by intro he; exact hr.ne' (he ▸ hz))⟩,f d,(hf d hd).1,(hf d hd).2,hz⟩

theorem chosen_zero (h : GridCertificate c) :
    ∃ a ∈ Ioo lower upper, ∃ P ∈ Box, ZeroAt a P := by
  obtain ⟨d,hd,P,hp,hx,hz⟩ := grid_zero h
  have he : 3*(2*d/3)/2 = d := by ring
  have ha : 0 ≤ 2*d/3 := by have h₀ := pad_pos (rates_band (Ioo_subset_Icc_self hd)); positivity
  have hl : 3*lower/2 < d := hd.1
  have hu : d < 3*upper/2 := hd.2
  exact ⟨2*d/3,⟨by linarith, by linarith⟩,P,hp,ha,hp.2.1,
    lt_trans (by norm_num) (grid_first hp),by rw [he,hx],
    by rw [← score_trial hp.2.1 ha, he,hz]⟩

theorem stationary_unique (h : GridCertificate c) (hd : d ∈ Rates) (he : e ∈ Rates)
    (hp : P ∈ Box) (hq : Q ∈ Box) (hx : SAT.scalar d P = P) (hy : SAT.scalar e Q = Q)
    (hz : score d P = score e Q) : d = e ∧ P = Q := by
  have hh : d=e := by
    rcases le_total d e with hl|hl
    · linarith only [hl,hz,(grid_secant h hd he hp hq hx hy hl).1]
    · linarith only [hl,hz,(grid_secant h he hd hq hp hy hx hl).1]
  subst e
  exact ⟨rfl,cell_unique grid_pos (by norm_num : (0.925:ℝ) < 1)
    (fun _ h₁ _ h₂ => (h.screen d hd).contract (rates_band hd) h₁ h₂) hp hq hx hy⟩

theorem true_upper (h : GridCertificate c) :
    ∃ b ∈ Ioo lower upper, ∃ P ∈ Box, ZeroAt b P ∧
      ∀ a : ℝ, b < a → ∀ m : ℕ → ℕ,
        Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 a) →
          ∃ r k : ℝ, 0 < r ∧ 0 < k ∧ ∀ᶠ n in atTop,
            scarce n (m n) r ≤ exp (-k*n) ∧
            ∀ u, properScarce u n (m n) r ≤ exp (-k*n + 8*(a+1)) := by
  obtain ⟨b,hb,P,hp,hz⟩ := chosen_zero h
  exact ⟨b,hb,P,hp,hz,fun _ ha _ hm => hz.strict_upper ha hm⟩

/-- The energy reduction is needed only at an in-box stationary zero. -/
theorem true_sides (h : GridCertificate c)
    (hz : ∀ b ∈ Ioo lower upper, ∀ P ∈ Box,
      ZeroAt b P → Tendsto (fun n => Response.SATModel.energy n b) atTop (𝓝 0)) :
    ∃ b ∈ Ioo lower upper, ∃ P ∈ Box, ZeroAt b P ∧
      ∀ a : ℝ, 0 ≤ a → ∀ m : ℕ → ℕ, Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 a) →
      (a < b → Tendsto (fun n => fixedSat n (m n)) atTop (𝓝 1) ∧
        ∀ u, Tendsto (fun n => properSat u n (m n)) atTop (𝓝 1)) ∧
      (b < a → Tendsto (fun n => fixedSat n (m n)) atTop (𝓝 0) ∧
        ∀ u, Tendsto (fun n => properSat u n (m n)) atTop (𝓝 0)) := by
  obtain ⟨b,hb,P,hp,h⟩ := chosen_zero h
  have hu : b < 8 := hb.2.trans (by norm_num [upper])
  exact ⟨b,hb,P,hp,h,fun _ ha _ hm => strict_sides h hu (hz b hb P hp h) ha hm⟩

#print axioms true_sides
#print axioms true_upper
#print axioms chosen_zero
#print axioms stationary_unique
end Response.SATModel.Field
