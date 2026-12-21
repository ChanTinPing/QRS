module

public import ERPathTable
@[expose] public section

/-! Terminal and two-port prices for the one-sided history. After
selecting the child and paying the two-colour exterior probability,
the parent history may have any conditional distribution. Summing
over that history removes this kernel exactly. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe PortPool
open scoped Classical Topology

variable {d : ℝ} {k l : ℕ} {A J : Type} [Fintype A] [Fintype J]
    (hd : 0 < d) (π : Stars l A k)
    (rev : A → A) (send : A → Option (Fin k)) (side : A → J)
    (μ : J → ℝ) (left : A → ℝ)

def pathEndPrice (T : Z l → Probe.Law J) (i : J) :=
  2 * avg (tag hd l) (fun j => (j.val:ℝ) * (T j).w i)

def nextPrice (k : ℕ) (μ : J → ℝ) (P : ER.Law)
    (G : Z l → J → Probe.Law J) (i z : J) :=
  4 * μ z * avg (tag hd l) (fun j =>
    (j.val:ℝ) * outsideCost k P (j.val-1) * (G j z).w i)

def Exterior (P : ER.Law) :=
  ∃ (T : Z l → Probe.Law J) (G : Z l → J → Probe.Law J),
    (∀ a, emptyPort rev send a → terminalRead hd π rev a ≤ left a * pathEndPrice hd T (side a)) ∧
    ∀ a, emptyPort rev send a → ∀ x y, x ≠ y → ∀ z,
      pairRead hd π rev side a x y (unitAt z) ≤ left a * nextPrice hd k μ P G (side a) z

variable (win : SoftWindow ((k:ℝ)-1) d) (cut : 1/2 ≤ normalizer d l)
    {P : ER.Law} (small : wild P ≤ 1/((k:ℝ)-1))

include cut in
theorem end_total (T : Z l → Probe.Law J) : (∑ i, pathEndPrice hd T i) ≤ 4*d := by
  unfold pathEndPrice
  rw [← mul_sum,← avg_finset_sum']
  simp only [← mul_sum,Probe.Law.total,mul_one]
  have est := shifted_pay hd cut (fun _ => 1) (fun _ => le_rfl.trans zero_le_one)
    (v:=1) (by simpa using mass_total hd.le)
  simp only [mul_one] at est
  linarith only [est]

include cut small win in
theorem next_total (nn : ∀ i, 0 ≤ μ i) (G : Z l → J → Probe.Law J) (z : J) :
    (∑ i, nextPrice hd k μ P G i z) ≤ 24*d/((k:ℝ)-1)^3 * μ z := by
  unfold nextPrice
  rw [← mul_sum,← avg_finset_sum']
  simp only [← mul_sum,Probe.Law.total,mul_one]
  refine (mul_le_mul_of_nonneg_left (shifted_outside hd cut win small)
    (mul_nonneg (by norm_num) (nn z))).trans_eq ?_
  ring

include cut small win in
theorem columns_of_exterior (nn : ∀ i, 0 ≤ μ i)
    (read : Exterior hd π rev send side μ left P) :
    ColumnBound hd π rev send side μ left (4*d) (24*d/((k:ℝ)-1)^3) := by
  obtain ⟨T,G,a,b⟩ := read
  have hk : 2 ≤ k := by exact_mod_cast (show (2:ℝ) ≤ k by linarith [win.size])
  exact columns_of_table hd π rev send side (pathEndPrice hd T) (nextPrice hd k μ P G)
    (fun i => mul_nonneg (by norm_num) (Probe.nonneg _ fun j =>
      mul_nonneg (Nat.cast_nonneg _) ((T j).nonneg i)))
    (fun i z => mul_nonneg (mul_nonneg (by norm_num) (nn z))
      (Probe.nonneg _ fun j => mul_nonneg
        (mul_nonneg (Nat.cast_nonneg _) (outside_nonneg hk P _)) ((G j z).nonneg i)))
    (end_total hd cut T) (next_total hd μ win cut small nn G) a b

variable {X Y : ℕ → Type} [∀ l, Fintype (X l)] [∀ l, Fintype (Y l)]
    (τ : ∀ l, X l → X l) (stars : ∀ l, Stars l (X l) k)
    (out : ∀ l, X l → Option (Fin k)) (key : ∀ l, X l → Y l)

def HistoryBound :=
  ∀ᶠ l in atTop, ∃ (u : Y l → ℝ) (p : X l → ℝ) (m : ℝ) (Q : ER.Law),
    wild Q ≤ 1/((k:ℝ)-1) ∧ Marginals hd (stars l) (τ l) (out l) (key l) u p m ∧
    Exterior hd (stars l) (τ l) (out l) (key l) u p Q

include win in
theorem paths_of_history
    (valid : ∀ᶠ l in atTop, starRules (τ l) (out l) (stars l))
    (sym : ∀ᶠ l in atTop, ∀ b, supply hd (stars l) (τ l b) = supply hd (stars l) b)
    (bounds : HistoryBound hd τ stars out key) : PathDecay hd τ stars := by
  have pos : 0 < (k:ℝ)-1 := by linarith [win.size]
  apply path_of_sides hd τ stars out key (C:=2*(4*d)) (by positivity)
    (subcritical win) valid
  filter_upwards [sym,bounds,(normalizer_tendsto hd).eventually
    (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num))] with l sy data big
  obtain ⟨u,p,m,Q,low,law,read⟩ := data
  exact side_of_columns hd (stars l) (τ l) (out l) (key l) sy law (by positivity)
    (columns_of_exterior hd (stars l) (τ l) (out l) (key l) u p win big.le low law.nn read)

#print axioms paths_of_history
end Response.ERLower.Macro
