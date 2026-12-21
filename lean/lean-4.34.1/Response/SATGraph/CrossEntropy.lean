module

public import Response.SATGraph.Normalization
public import Response.SATGraph.Offers
@[expose] public section

/-!
# Observable entropy from a surrogate density

No positive lower bound on either the exact or approximate likelihood is
assumed. The logarithmic price involves the alphabet of the *observation*
and an arbitrary smoothing tolerance, never the number of hidden states.
-/

open scoped Classical
open Real Finset Response.ER Response.ER.Probe Response.ER.Pins
noncomputable section
namespace Response.SATGraph

def cash (z : ℝ) := z * log z
def price (C r : ℝ) := 1 + |log C| + |log r|

theorem price_nonneg (C r : ℝ) : 0 ≤ price C r := by unfold price; positivity

private theorem log_tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x * (log y - log x) ≤ y - x := by
  rcases hx.eq_or_lt with hx|hx
  · simpa [← hx] using hy.le
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hy hx)) hx.le
  rwa [log_div hy.ne' hx.ne',mul_sub x (_ / _),mul_div_cancel₀ _ hx.ne',mul_one] at h

private theorem cash_ascending {x y C r : ℝ} (hx : 0 ≤ x) (h : x ≤ y)
    (hy : y ≤ C) (hr : 0 < r) :
    |cash x - cash y| ≤ price C r * |x-y| + r := by
  rcases (hx.trans h).eq_or_lt with h₀|h₀
  · have e := le_antisymm (h.trans h₀.ge) hx
    simp [← h₀,e,hr.le]
  have hd := sub_nonneg.mpr h
  rw [abs_of_nonpos (sub_nonpos.mpr h),neg_sub,abs_le]
  unfold price cash
  have he : y * log y - x * log x ≤ (y-x)*(1 + |log C|) := by
    have hl := (Real.log_le_log h₀ hy).trans (le_abs_self _)
    linarith [mul_le_mul_of_nonneg_left hl hd,log_tangent hx h₀]
  have he' : x * log x ≤ x * log y := by
    rcases hx.eq_or_lt with e|hx
    · simp [← e]
    · exact mul_le_mul_of_nonneg_left (log_le_log hx h) hx.le
  have hl : (y-x) * (log r - log y) ≤ r := by
    by_cases hz : y ≤ r
    · have hle := sub_nonneg.mpr (log_le_log h₀ hz)
      exact (mul_le_mul_of_nonneg_right (sub_le_self _ hx) hle).trans
        ((log_tangent h₀.le hr).trans (sub_le_self _ h₀.le))
    exact (mul_nonpos_of_nonneg_of_nonpos hd
      (sub_nonpos.mpr (log_le_log hr (le_of_not_ge hz)))).trans hr.le
  have h₁ := mul_nonneg hd (abs_nonneg (log r))
  have h₂ := mul_le_mul_of_nonneg_left (neg_le_abs (log r)) hd
  have h₃ := mul_nonneg hd (abs_nonneg (log C))
  constructor <;> linarith

theorem cash_change {x y C r : ℝ} (hx : x ∈ Set.Icc (0:ℝ) C)
    (hy : y ∈ Set.Icc (0:ℝ) C) (hr : 0 < r) :
    |cash x - cash y| ≤ price C r * |x-y| + r := by
  rcases le_total x y with h|h
  · exact cash_ascending hx.1 h hy.2 hr
  rw [abs_sub_comm,abs_sub_comm x]
  exact cash_ascending hy.1 h hx.2 hr

variable {X W I : Type} [Fintype X] [Fintype W] [Fintype I]

theorem avg_closed (q : Probe.Law X) {g : X → ℝ} {C : ℝ} (h : ∀ x, g x ∈ Set.Icc (0:ℝ) C) :
    avg q g ∈ Set.Icc (0:ℝ) C :=
  ⟨Probe.nonneg _ (fun i => (h i).1),
   (Probe.mono _ (g := fun _ => C) (fun i => (h i).2)).trans_eq (avg_const _ _)⟩

theorem abs_avg_sub (p : Probe.Law X) (f g : X → ℝ) :
    |avg p f - avg p g| ≤ avg p (fun x => |f x - g x|) := by rw [← avg_sub]; exact abs_avg _ _

theorem scan_avg (μ : Probe.Law I) (x : I → Query W) (T : ℕ) (p : Probe.Law W)
    (ν : Probe.Law X) (f : Probe.Law W → X → ℝ) :
    scan μ x (fun q => avg ν (f q)) T p =
      avg ν (fun i => scan μ x (fun q => f q i) T p) := by
  induction T generalizing p with
  | zero => simp [scan]
  | succ T ih =>
    simp only [scan,draw,observe,ih]
    simp only [← Probe.scale,← Probe.add]
    rw [Probe.swap μ ν,← Probe.add]

variable [Nonempty X]

theorem unit_le_card (q : Probe.Law X) (x : X) :
    likelihood q (uniform X) x ≤ Fintype.card X := by
  have hx : q.w x ≤ 1 := (single_le_sum (fun i _ => q.nonneg i) (mem_univ x)).trans_eq q.total
  simp only [likelihood,uniform,div_inv_eq_mul]
  exact mul_le_of_le_one_left (Nat.cast_nonneg _) hx

theorem flat_cash (q : Probe.Law X) :
    flatCost q = avg (uniform X) (fun x => cash (likelihood q (uniform X) x)) := by
  rw [← divergence_uniform]
  exact (avg_change (dominated_uniform q) (fun x => log (likelihood q (uniform X) x))).symm

theorem cash_error (q : Probe.Law X) (Z : X → ℝ) {C r : ℝ} (hc : (Fintype.card X:ℝ) ≤ C)
    (hz : ∀ x, Z x ∈ Set.Icc (0:ℝ) C) (hr : 0 < r) :
    |flatCost q - avg (uniform X) (fun x => cash (Z x))| ≤
      price C r * avg (uniform X) (fun x => |likelihood q (uniform X) x - Z x|) + r := by
  rw [flat_cash]
  apply (abs_avg_sub _ _ _).trans
  have h (x : X) := cash_change ⟨likelihood_nonneg q (uniform X) x,
    (unit_le_card q x).trans hc⟩ (hz x) hr
  exact (Probe.mono (uniform X) h).trans_eq (by rw [Probe.add,Probe.scale,avg_const])

theorem cash_mix {U : Type} [Fintype U] (ν : Probe.Law U) (K : U → Probe.Law X) (Z : U → X → ℝ)
    {C r : ℝ} (hc : (Fintype.card X:ℝ) ≤ C) (hz : ∀ u x, Z u x ∈ Set.Icc (0:ℝ) C) (hr : 0 < r) :
    |flatCost (mix ν K) - avg (uniform X) (fun x => cash (avg ν fun u => Z u x))| ≤
      price C r * avg ν (fun u => avg (uniform X)
        (fun x => |likelihood (K u) (uniform X) x - Z u x|)) + r := by
  apply (cash_error _ _ hc (fun x => avg_closed ν (fun u => hz u x)) hr).trans
  rw [Probe.swap ν (uniform X)]
  apply add_le_add _ le_rfl
  apply mul_le_mul_of_nonneg_left _ (price_nonneg C r)
  apply Probe.mono; intro x
  rw [likelihood_mix]
  exact abs_avg_sub _ _ _

variable {U : Type} [Fintype U]

/-- The latent request is integrated *inside* x log x. The errors can be
averaged over the same requests, with no entropy paid on their labels. -/
theorem pinned_cash_mix (μ : Probe.Law I) (x : I → Query W) (T : ℕ) (q : Probe.Law W)
    (ν : Probe.Law U) (K : Probe.Law W → U → Probe.Law X) (Z : Probe.Law W → U → X → ℝ)
    {C r L : ℝ} (hc : (Fintype.card X:ℝ) ≤ C) (hz : ∀ t u j, Z t u j ∈ Set.Icc (0:ℝ) C)
    (hr : 0 < r) (hl : 0 ≤ L) (err : U → ℝ)
    (he : ∀ u, L * scan μ x (fun t => avg (uniform X)
      (fun j => |likelihood (K t u) (uniform X) j - Z t u j|)) T q ≤ err u) :
    L * scan μ x (fun t => |flatCost (mix ν (K t)) -
      avg (uniform X) (fun j => cash (avg ν fun u => Z t u j))|) T q ≤
        price C r * avg ν err + L*T*r := by
  have h := scan_mono μ x _ _ T q (fun t => cash_mix ν (K t) (Z t) hc (hz t) hr)
  rw [scan_add,scan_const,scan_scale,scan_avg] at h
  apply (mul_le_mul_of_nonneg_left h hl).trans
  rw [mul_add,mul_left_comm,mul_assoc L (T:ℝ) r,← Probe.scale ν L]
  exact add_le_add (mul_le_mul_of_nonneg_left (Probe.mono _ he) (price_nonneg C r)) le_rfl

variable {A : Type} [Fintype A] [Nonempty A] [Nonempty I] {k : ℕ}

/-- Actual entropy estimate for a randomly requested mixed word. The
reference is the ordered with-replacement law on labelled positions. -/
theorem pinned_attachments (x : I × A → Query W) (p : A → ℝ) (hp : ∀ a, p a ∈ Set.Ioc (0:ℝ) 1)
    (ν : Probe.Law U) (a : U → Fin k → A) (legal : U → (Fin k → I) → Prop)
    (hlegal : ∀ u j, Function.Injective j → legal u j)
    (K : U → W → Probe.Law (Fin k → I))
    (hK : ∀ u w, Reweights (uniform _) (K u w) (offer x (a u) (legal u) w).bit)
    (T : ℕ) (q : Probe.Law W) (ε : ℝ) (hε : 0 ≤ ε)
    {C r : ℝ} (hc : (Fintype.card I:ℝ)^k ≤ C) (hc' : ∀ u, normalizer p (a u) ≤ C) (hr : 0 < r) :
    4*ε^3 * scan (uniform (I × A)) x (fun t =>
      |flatCost (mix ν (fun u => mix t (K u))) -
       avg (uniform (Fin k → I)) (fun j => cash (avg ν fun u => surrogate x p (a u) t j))|) T q ≤
    price C r * avg ν (fun u =>
      normalizer p (a u) * (4*ε^3*T * (avg q (shortfall x p (a u)) + 2*((k:ℝ)^2 / Fintype.card I)) +
        (Fintype.card A:ℝ)^k * k * (1 + 3*T*ε^4))) + 4*ε^3*T*r := by
  have hcard : (Fintype.card (Fin k → I):ℝ) ≤ C := by simpa using hc
  have hz (t : Probe.Law W) (u : U) (j : Fin k → I) :
      surrogate x p (a u) t j ∈ Set.Icc (0:ℝ) C := by
    have ha := normalizer_pos (a u) p hp
    have ht (S : Finset (Fin k)) :
        (∏ i ∈ S, prob t (x (j i,a u i))) ∈ Set.Icc (0:ℝ) 1 := by
      induction S using Finset.induction_on with
      | empty => simp
      | @insert i S h ih =>
        rw [prod_insert h]
        exact ⟨mul_nonneg (Pins.mem _ _).1 ih.1,
          (mul_le_of_le_one_right (Pins.mem _ _).1 ih.2).trans (Pins.mem _ _).2⟩
    exact ⟨mul_nonneg ha.le (ht univ).1,
      (mul_le_of_le_one_right ha.le (ht univ).2).trans (hc' u)⟩
  exact pinned_cash_mix (uniform (I × A)) x T q ν
    (fun t u => mix t (K u)) (fun t u => surrogate x p (a u) t)
    hcard hz hr (by positivity) _
    (fun u => pinned_offer x (a u) (legal u) p hp (K u) (hK u) (hlegal u) T q ε hε)

end Response.SATGraph
