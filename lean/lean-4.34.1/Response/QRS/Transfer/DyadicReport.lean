module

public import Response.QRS.Transfer.BinomialProxy
public import Mathlib.Algebra.Polynomial.Eval.Degree
@[expose] public section

/-!
# Finite binary reports with relative error for every continuation

Represent each joint mass as a positive multiple of a prior-scaled point
on one of two segments. Dyadic cells on the free coordinate are fixed
before the terminal response. Equal cell moments give the same binomial
proxy. The total unobserved mass is small relative to the *common*
retention, even when that retention is arbitrarily low.
-/
open scoped NNReal Classical
open Finset Polynomial
noncomputable section
namespace Response.QRS.PaidPath.Dyadic

variable {J m k : ℕ} {B : Type} [Fintype B]

def cut (j : ℕ) : ℝ≥0 := (1/2 : ℝ≥0)^j

abbrev Cell (J : ℕ) := Bool × Fin (J + 1)

structure Point (J : ℕ) where
  cell : Cell J
  t : ℝ≥0
  upper : t ≤ cut cell.2.val
  low : cut cell.2.val ≤ 2 * t + cut J

structure Cloud (J : ℕ) where
  record : Type
  [finite : Fintype record]
  val : record → Point J
  wt : record → ℝ≥0

attribute [instance] Cloud.finite

/-- The base axis is chosen by the larger of the two likelihood ratios. -/
def axis (q : Mass Bool) (b : Bool) : Mass Bool := q b • unit b

def Point.vec (z : Point J) (q : Mass Bool) : Mass Bool :=
  axis q z.cell.1 + z.t • axis q (!z.cell.1)

def Cloud.atPrior (p : Cloud J) (q : Mass Bool) : Msg Bool where
  record := p.record
  joint i := p.wt i • (p.val i).vec q

def Cloud.sumAt (p : Cloud J) (f : Point J → ℝ) : ℝ :=
  ∑ i, (p.wt i : ℝ) * f (p.val i)

def Match (m : ℕ) (p q : Cloud J) : Prop :=
  ∀ g : Cell J → ℝ[X], (∀ i, (g i).natDegree ≤ m + 1) →
    p.sumAt (fun z => (g z.cell).eval (z.t : ℝ)) =
    q.sumAt (fun z => (g z.cell).eval (z.t : ℝ))

variable {p p' : Cloud J} {q : Mass Bool}

theorem Match.weight (h : Match m p p') :
    (∑ i, p.wt i) = ∑ j, p'.wt j := by
  have he := h (fun _ => 1) (by simp)
  apply NNReal.eq
  simpa [Cloud.sumAt] using he

theorem Match.prior (h : Match m p p') (q : Mass Bool) :
    (p.atPrior q).prior = (p'.atPrior q).prior := by
  funext b
  let g (i : Cell J) : ℝ[X] := C (axis q i.1 b : ℝ) + X * C (axis q (!i.1) b : ℝ)
  have hd (i : Cell J) : (g i).natDegree ≤ m + 1 :=
    (natDegree_add_le _ _).trans (max_le (by simp)
      (((natDegree_mul_C_le _ _).trans natDegree_X.le).trans (by omega)))
  have he (r : Cloud J) :
      r.sumAt (fun z => (g z.cell).eval (z.t : ℝ)) =
        ((r.atPrior q).prior b : ℝ) := by
    simp only [Cloud.sumAt, Msg.prior, Cloud.atPrior, Finset.sum_apply, Pi.smul_apply,
      Point.vec, Pi.add_apply, smul_eq_mul, g, eval_add, eval_C, eval_mul, eval_X,
      NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_add]
    rfl
  exact NNReal.eq ((he p).symm.trans ((h g hd).trans (he p')))

def ceiling (q : Mass Bool) (L : Mass Bool →ₗ[ℝ≥0] Mass B) (i : Cell J) : ℝ :=
  (massTotal (L (axis q i.1)) : ℝ) +
    (cut i.2.val : ℝ) * (massTotal (L (axis q (!i.1))) : ℝ)

def approx (m k : ℕ) (q : Mass Bool) (L : Mass Bool →ₗ[ℝ≥0] Mass B)
    (u : Fin (k+1) → B) (z : Point J) : ℝ :=
  Binomial.proxy m k (ceiling q L z.cell) (L (z.vec q)) u

theorem Match.approx_eq (h : Match m p p') (q : Mass Bool)
    (L : Mass Bool →ₗ[ℝ≥0] Mass B) (u : Fin (k+1) → B) :
    p.sumAt (approx m k q L u) = p'.sumAt (approx m k q L u) := by
  choose g hd he using fun i : Cell J =>
    Binomial.proxy_poly m k (ceiling q L i) (L (axis q i.1)) (L (axis q (!i.1))) u
  have hh := h g hd
  unfold approx Point.vec
  simp only [he] at hh
  simp only [map_add, map_smul]
  exact hh

private theorem add_fee (x y : Mass B) :
    massTotal (x+y) = massTotal x + massTotal y := by
  simp only [massTotal, Pi.add_apply, sum_add_distrib]

private theorem scale_fee (c : ℝ≥0) (x : Mass B) :
    massTotal (c • x) = c * massTotal x := by
  simp only [massTotal, Pi.smul_apply, smul_eq_mul, mul_sum]

private theorem scale_paid (r : ℕ) (c : ℝ≥0) (x : Mass B) (u : Fin r → B) :
    paid r (c • x) u = c * paid r x u := by
  by_cases hc : c = 0
  · simp [paid, hc, massTotal]
  unfold paid normalizeMass
  simp only [scale_fee, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc, mul_assoc]

theorem Point.cost_bounds (z : Point J) (q : Mass Bool)
    (L : Mass Bool →ₗ[ℝ≥0] Mass B) :
    (massTotal (L (z.vec q)) : ℝ) ≤ ceiling q L z.cell ∧
    ceiling q L z.cell ≤
      2 * (massTotal (L (z.vec q)) : ℝ) + (cut J : ℝ) * (massTotal (L q) : ℝ) := by
  have eq : axis q z.cell.1 + axis q (!z.cell.1) = q := by
    funext b
    cases z.cell.1 <;> cases b <;> simp [axis, unit]
  have hn : (massTotal (L q) : ℝ) = (massTotal (L (axis q z.cell.1)) : ℝ) +
      (massTotal (L (axis q (!z.cell.1))) : ℝ) := by
    rw [← NNReal.coe_add, ← add_fee, ← map_add, eq]
  have hlo : (cut z.cell.2.val : ℝ) ≤ 2 * (z.t : ℝ) + (cut J : ℝ) := by exact_mod_cast z.low
  simp only [ceiling, Point.vec, map_add, map_smul, add_fee, scale_fee,
    NNReal.coe_add, NNReal.coe_mul]
  constructor
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (show (z.t:ℝ) ≤ (cut z.cell.2.val : ℝ) by exact_mod_cast z.upper)
      (massTotal _).coe_nonneg)
  · rw [hn]
    have hh := mul_le_mul_of_nonneg_right hlo
      (massTotal (L (axis q (!z.cell.1)))).coe_nonneg
    have h₀ := (massTotal (L (axis q z.cell.1))).coe_nonneg
    linarith only [hh, h₀, mul_nonneg (cut J).coe_nonneg h₀]

def budget (J m k : ℕ) : ℝ := 2 * (cut J : ℝ) + Binomial.tail m k

private theorem fee_sum (p : Cloud J) (q : Mass Bool)
    (L : Mass Bool →ₗ[ℝ≥0] Mass B) :
    (∑ i, (p.wt i : ℝ) * (massTotal (L ((p.val i).vec q)) : ℝ)) =
      (massTotal (L (p.atPrior q).prior) : ℝ) := by
  change _ = (massTotal (L (∑ i, p.wt i • (p.val i).vec q)) : ℝ)
  rw [map_sum]
  simp only [map_smul, massTotal, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
    mul_sum, NNReal.coe_sum, NNReal.coe_mul]
  exact sum_comm

theorem Cloud.error (m k : ℕ) (hq : (p.atPrior q).prior = q)
    (hw : (∑ i, p.wt i) ≤ 2) (L : Mass Bool →ₗ[ℝ≥0] Mass B) :
    (∑ u, |readout (k+1) L (p.atPrior q).joint u - p.sumAt (approx m k q L u)|) ≤
      budget J m k * (massTotal (L q) : ℝ) := by
  let err (i : p.record) (u : Fin (k+1) → B) :=
    (p.wt i : ℝ) * ((paid (k+1) (L ((p.val i).vec q)) u : ℝ) - approx m k q L u (p.val i))
  have e (u : Fin (k+1) → B) :
      readout (k+1) L (p.atPrior q).joint u - p.sumAt (approx m k q L u) = ∑ i, err i u := by
    change (∑ i, (paid (k+1) (L (p.wt i • (p.val i).vec q)) u : ℝ)) - _ = _
    simp only [Cloud.sumAt, map_smul, scale_paid, NNReal.coe_mul, ← sum_sub_distrib,
      err, mul_sub]
  have row (i : p.record) : (∑ u, |err i u|) ≤
      (p.wt i : ℝ) * ((cut J : ℝ) * (massTotal (L q) : ℝ) +
        Binomial.tail m k * (massTotal (L ((p.val i).vec q)) : ℝ)) := by
    have he := (p.val i).cost_bounds q L
    simp only [err, abs_mul, abs_of_nonneg (p.wt i).coe_nonneg, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (Binomial.proxy_error _ _ _ _ _ he.1
      (mul_nonneg (cut J).coe_nonneg (massTotal _).coe_nonneg) he.2) (p.wt i).coe_nonneg
  simp only [e]
  refine le_trans (sum_le_sum (fun u _ => abs_sum_le_sum_abs (fun i => err i u) _)) ?_
  rw [sum_comm]
  refine le_trans (sum_le_sum (fun i _ => row i)) ?_
  simp only [mul_add, sum_add_distrib]
  rw [← sum_mul]
  have e' : ∀ i, (p.wt i : ℝ) *
      (Binomial.tail m k * (massTotal (L ((p.val i).vec q)) : ℝ)) =
      Binomial.tail m k * ((p.wt i : ℝ) * (massTotal (L ((p.val i).vec q)) : ℝ)) :=
    fun _ => mul_left_comm _ _ _
  simp only [e']
  rw [← mul_sum, fee_sum, hq, budget, add_mul, mul_assoc 2]
  have hw' : (∑ i, (p.wt i : ℝ)) ≤ 2 := by exact_mod_cast hw
  exact add_le_add (mul_le_mul_of_nonneg_right hw' (by positivity)) le_rfl

/-- Matching finitely many one-dimensional polynomial moments per cell
gives a local certificate uniform in the terminal alphabet and response. -/
theorem Match.close (h : Match m p p') (k : ℕ) (hq : (p.atPrior q).prior = q)
    (hw : (∑ i, p.wt i) ≤ 2) :
    Close (k+1) (budget J m k) (p.atPrior q).joint (p'.atPrior q).joint := by
  refine ⟨h.prior q, ?_⟩
  intro B _ L
  have hw' : (∑ i, p'.wt i) ≤ 2 := h.weight ▸ hw
  have hq' := (h.prior q).symm.trans hq
  have he := Cloud.error m k hq hw L
  have hf := Cloud.error m k hq' hw' L
  simp only [h.approx_eq q L] at he
  refine le_trans (sum_le_sum (fun u _ =>
    abs_sub_le _ (p'.sumAt (approx m k q L u)) _)) ?_
  rw [sum_add_distrib]
  have hh (u : Fin (k+1) → B) := abs_sub_comm (p'.sumAt (approx m k q L u))
    (readout (k+1) L (p'.atPrior q).joint u)
  simp only [hh]
  change _ ≤ 2 * budget J m k * (massTotal (L (p.atPrior q).prior) : ℝ)
  rw [hq, mul_assoc, two_mul]
  exact add_le_add he hf

private theorem bin_cover (J : ℕ) {t : ℝ≥0} (ht : t ≤ 1) :
    ∃ j : Fin (J+1), t ≤ cut j.val ∧ (cut j.val ≤ 2*t ∨ j.val = J) := by
  induction J with
  | zero => exact ⟨0, by simpa [cut] using ht, Or.inr rfl⟩
  | succ J ih =>
    obtain ⟨j, hj, he⟩ := ih
    by_cases h : cut j.val ≤ 2*t
    · exact ⟨j.castSucc, hj, Or.inl h⟩
    have hh := he.resolve_left h
    rw [hh] at h
    refine ⟨Fin.last (J+1), ?_, Or.inr rfl⟩
    change t ≤ cut (J+1)
    rw [cut, pow_succ, ← mul_div_assoc, mul_one, le_div_iff₀ (by norm_num), mul_comm]
    exact (not_le.mp h).le

private def price (q v : Mass Bool) (b : Bool) := v b / q b

private theorem reconstruction (q v : Mass Bool) (h : v ≤ q) (b : Bool) :
    price q v b * q b = v b := by
  by_cases e : q b = 0
  · have hz : v b = 0 := le_antisymm ((h b).trans_eq e) zero_le
    simp [e, hz]
  · exact div_mul_cancel₀ _ e

private theorem encode_atom (J : ℕ) (q v : Mass Bool) (h : v ≤ q) :
    ∃ (z : Point J) (w : ℝ≥0),
      w • z.vec q = v ∧ w ≤ price q v true + price q v false := by
  obtain ⟨b,hb⟩ : ∃ b : Bool, price q v (!b) ≤ price q v b := by
    rcases le_total (price q v false) (price q v true) with h'|h'
    · exact ⟨true, h'⟩
    · exact ⟨false, h'⟩
  let w := price q v b
  let t := price q v (!b) / w
  have ht : t ≤ 1 := div_le_one_of_le₀ hb zero_le
  have hw : w*t = price q v (!b) := by
    by_cases hz : w = 0
    · have hz' : price q v (!b) = 0 := le_antisymm (hb.trans_eq hz) zero_le
      rw [hz, zero_mul, hz']
    · exact mul_div_cancel₀ _ hz
  obtain ⟨j, hj, ha⟩ := bin_cover J ht
  have hl : cut j.val ≤ 2*t + cut J := by
    rcases ha with e|e
    · exact e.trans le_self_add
    · rw [e]
      exact le_add_self
  refine ⟨⟨(b,j),t,hj,hl⟩, w, ?_, ?_⟩
  · change w • (axis q b + t • axis q (!b)) = v
    rw [smul_add, smul_smul, hw]
    unfold w axis
    rw [smul_smul, smul_smul, reconstruction q v h, reconstruction q v h]
    funext a
    cases a <;> cases b <;> simp [unit]
  · unfold w
    cases b
    · exact le_add_self
    · exact le_self_add

/-- Convert a raw binary message to two prior-scaled charts. Inactive prior
coordinates and zero records are included; neither needs a lower bound. -/
theorem encode (J : ℕ) (x : Msg Bool) :
    ∃ p : Cloud J, p.atPrior x.prior = x ∧ (∑ i, p.wt i) ≤ 2 := by
  have hh (i : x.record) : x.joint i ≤ x.prior := by
    intro b
    rw [Msg.prior, Finset.sum_apply]
    exact single_le_sum (s := univ) (f := fun i => x.joint i b)
      (fun _ _ => zero_le) (mem_univ _)
  choose z w he hw using fun i => encode_atom J x.prior (x.joint i) (hh i)
  refine ⟨⟨x.record,z,w⟩, ?_, ?_⟩
  · change Msg.mk x.record (fun i => w i • (z i).vec x.prior) = x
    rw [funext he]
  · have hb (b : Bool) : (∑ i, price x.prior (x.joint i) b) ≤ 1 := by
      simp only [price, div_eq_mul_inv, ← sum_mul]
      apply div_le_one_of_le₀ _ zero_le
      exact (Finset.sum_apply b univ x.joint).symm.le
    change ∑ i, w i ≤ 2
    refine (sum_le_sum fun i _ => hw i).trans ?_
    rw [sum_add_distrib, ← one_add_one_eq_two]
    exact add_le_add (hb _) (hb _)

end Response.QRS.PaidPath.Dyadic
