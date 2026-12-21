module

public import Response.QRS.Foundation
public import Mathlib.Basic.NNReal.Basic
@[expose] public section

/-!
# A local compression is paid for once

A finite experiment is a list of joint masses, one vector for each record.
For each possible continuation, measure the discrepancy of two *paid*
completion laws relative to the mass that continuation actually keeps.
This condition survives a finite family of linear transitions with their
side records retained. A slot of a merge-respecting response is such a
transition; the other inputs may be any fixed earlier experiments.

The changing slot must occur once in this step. Duplicating its hidden
record into another slot need not give a linear transition. The theorem
propagates a local approximation; it does not construct the compression.
-/

open scoped NNReal Classical
open Finset
noncomputable section
namespace Response.QRS.PaidPath

variable {A B C X Y Z I : Type} {r : ℕ} {ε δ : ℝ}

/-- A single report is selected once. Its weight pays for all the copies;
at zero mass this is zero, with no condition on the zero posterior. -/
def paid [Fintype B] (r : ℕ) (v : Mass B) (u : Fin r → B) : ℝ≥0 :=
  massTotal v * ∏ i, normalizeMass v (u i)

theorem paid_total [Fintype B] (r : ℕ) (v : Mass B) :
    (∑ u, paid r v u) = massTotal v := by
  by_cases h : massTotal v = 0
  · simp [paid, h]
  have hsum : ∑ b, normalizeMass v b = 1 := by
    simp only [normalizeMass, div_eq_mul_inv, ← sum_mul]
    exact mul_inv_cancel₀ h
  unfold paid
  rw [← mul_sum, ← Fintype.prod_sum (fun (_ : Fin r) b => normalizeMass v b)]
  simp [hsum]

/-- The side index and the old report are both kept at this step. -/
def branch (K : I → Mass A →ₗ[ℝ≥0] Mass B) (x : X → Mass A) :
    I × X → Mass B := fun t => K t.1 (x t.2)

variable [Fintype X] [Fintype Y] [Fintype Z] [Fintype I]
  {x : X → Mass A} {y : Y → Mass A} {z : Z → Mass A}

theorem branch_sum (K : I → Mass A →ₗ[ℝ≥0] Mass B) (x : X → Mass A) :
    ∑ t, branch K x t = ∑ i, K i (∑ a, x a) := by
  simp only [Fintype.sum_prod_type, branch, map_sum]

/-- The unnormalized law of the tuple of completions. -/
def readout [Fintype B] (r : ℕ) (L : Mass A →ₗ[ℝ≥0] Mass B)
    (x : X → Mass A) (u : Fin r → B) : ℝ :=
  ∑ a, (paid r (L (x a)) u : ℝ)

theorem readout_total [Fintype B] (r : ℕ) (L : Mass A →ₗ[ℝ≥0] Mass B)
    (x : X → Mass A) :
    ∑ u, readout r L x u = (massTotal (L (∑ a, x a)) : ℝ) := by
  unfold readout
  rw [sum_comm]
  simp only [← NNReal.coe_sum, paid_total, map_sum, massTotal, Finset.sum_apply]
  rw [sum_comm]

/-- Price the error at each continuation's actual yield. Including the
prior in the invariant keeps the denominator common through every step. -/
structure Close (r : ℕ) (ε : ℝ) (x : X → Mass A) (y : Y → Mass A) : Prop where
  prior : ∑ a, x a = ∑ b, y b
  bound : ∀ {B : Type} [Fintype B] (L : Mass A →ₗ[ℝ≥0] Mass B),
    ∑ u, |readout r L x u - readout r L y u| ≤ 2 * ε * (massTotal (L (∑ a, x a)) : ℝ)

theorem Close.trans (h : Close r ε x y) (g : Close r δ y z) :
    Close r (ε + δ) x z := by
  refine ⟨h.prior.trans g.prior, ?_⟩
  intro B _ L
  have hh := h.bound L
  have gg := g.bound L
  rw [← h.prior] at gg
  refine le_trans (sum_le_sum (fun u _ => abs_sub_le _ (readout r L y u) _)) ?_
  rw [sum_add_distrib, mul_add, add_mul]
  exact add_le_add hh gg

theorem Close.through (h : Close r ε x y) (K : I → Mass A →ₗ[ℝ≥0] Mass B) :
    Close r ε (branch K x) (branch K y) := by
  refine ⟨by rw [branch_sum, branch_sum, h.prior], ?_⟩
  intro C _ L
  have ht (u : Fin r → C) :
      |readout r L (branch K x) u - readout r L (branch K y) u| ≤
      ∑ i, |readout r (L.comp (K i)) x u - readout r (L.comp (K i)) y u| := by
    simp only [readout, Fintype.sum_prod_type, branch, LinearMap.comp_apply,
      ← sum_sub_distrib]
    exact abs_sum_le_sum_abs _ _
  refine le_trans (sum_le_sum fun u _ => ht u) ?_
  rw [sum_comm]
  refine le_trans (sum_le_sum fun i _ => h.bound (L.comp (K i))) (le_of_eq ?_)
  rw [branch_sum, map_sum, ← mul_sum]
  simp only [massTotal, Finset.sum_apply, LinearMap.comp_apply, ← NNReal.coe_sum]
  rw [sum_comm]

/-- Any merge-respecting gate, with auxiliary records fixed separately for
each side index. Side likelihoods are already part of the auxiliary masses. -/
theorem through_gate {J : Type} [DecidableEq J] {D : J → Type} (j : J)
    {T : (∀ k, Mass (D k)) → Mass B} (ht : MergeLaw T)
    (side : I → ∀ k, Mass (D k)) {p : X → Mass (D j)} {q : Y → Mass (D j)}
    (h : Close r ε p q) :
    Close r ε (fun a : I × X => T (Function.update (side a.1) j (p a.2)))
      (fun b : I × Y => T (Function.update (side b.1) j (q b.2))) :=
  h.through (fun i => (multilinearOf T ht).toLinearMap (side i) j)

theorem Close.refl (r : ℕ) (x : X → Mass A) : Close r 0 x x := by
  refine ⟨rfl, ?_⟩
  intro B _ L
  simp

theorem readout_nonneg [Fintype B] (r : ℕ) (L : Mass A →ₗ[ℝ≥0] Mass B)
    (x : X → Mass A) (u : Fin r → B) : 0 ≤ readout r L x u :=
  sum_nonneg fun a _ => (paid r (L (x a)) u).coe_nonneg

/-- The actual experiment after selection, normalizing *all* joint masses
with the one total fee. -/
def selected [Fintype A] (p : X → Mass A) : X → Mass A :=
  fun i => (massTotal (∑ a, p a))⁻¹ • p i

theorem selected_total [Fintype A] (p : X → Mass A) (hp : 0 < massTotal (∑ a, p a)) :
    massTotal (∑ i, selected p i) = 1 := by
  simp only [selected, ← Finset.smul_sum, massTotal, Pi.smul_apply, smul_eq_mul, ← mul_sum]
  exact inv_mul_cancel₀ hp.ne'

theorem Close.scale (h : Close r ε x y) (c : ℝ≥0) :
    Close r ε (fun a => c • x a) (fun b => c • y b) := by
  refine ⟨by rw [← Finset.smul_sum, ← Finset.smul_sum, h.prior], ?_⟩
  intro B _ L
  have hh := h.bound (c • L)
  rw [← Finset.smul_sum, map_smul]
  simpa only [readout, map_smul, LinearMap.smul_apply] using hh

theorem Close.select [Fintype A] (h : Close r ε x y) :
    Close r ε (selected x) (selected y) := by
  unfold selected
  rw [← h.prior]
  exact h.scale _

/-- The same bound after a local normalization and arbitrary further
continuations; no reciprocal fee has appeared in the bound. -/
theorem Close.step [Fintype B] (h : Close r ε x y)
    (K : I → Mass A →ₗ[ℝ≥0] Mass B) :
    Close r ε (selected (branch K x)) (selected (branch K y)) :=
  (h.through K).select

/-- At the root, divide the tuple-law l1 distance by two. -/
theorem Close.terminal [Fintype A] (h : Close r ε x y)
    (hx : massTotal (∑ a, x a) = 1) :
    (∑ u, |(∑ a, (paid r (x a) u : ℝ)) - ∑ b, (paid r (y b) u : ℝ)|) / 2 ≤ ε := by
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm ε]
  simpa only [readout, LinearMap.id_apply, hx, NNReal.coe_one, mul_one]
    using h.bound (LinearMap.id : Mass A →ₗ[ℝ≥0] Mass A)

/-- Relabelling the observations costs nothing. -/
theorem Close.relabel (h : Close r ε x y) (i : I ≃ X) (j : Z ≃ Y) :
    Close r ε (fun a => x (i a)) (fun b => y (j b)) := by
  refine ⟨by rw [i.sum_comp, j.sum_comp, h.prior], ?_⟩
  intro B _ L
  have changeLabels {U V : Type} [Fintype U] [Fintype V] (e : U ≃ V)
      (p : V → Mass A) (u : Fin r → B) :
      readout r L (fun a => p (e a)) u = readout r L p u :=
    e.sum_comp (fun b => (paid r (L (p b)) u : ℝ))
  rw [i.sum_comp]
  simp only [changeLabels]
  exact h.bound L

section TwoInputs

variable [Fintype A] [Fintype B]

/-- Any two-input table on independent joint masses. -/
def combine (K : A → B → Mass C) (p : Mass A) (q : Mass B) : Mass C :=
  fun c => ∑ i, ∑ j, p i * q j * K i j c

private def leftSlot (K : A → B → Mass C) (q : Mass B) :
    Mass A →ₗ[ℝ≥0] Mass C where
  toFun p := combine K p q
  map_add' _ _ := by
    funext c
    simp only [combine, Pi.add_apply, add_mul, sum_add_distrib]
  map_smul' _ _ := by
    funext c
    simp only [combine, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum, mul_assoc]

private def rightSlot (K : A → B → Mass C) (p : Mass A) :
    Mass B →ₗ[ℝ≥0] Mass C where
  toFun q := combine K p q
  map_add' _ _ := by
    funext c
    simp only [combine, Pi.add_apply, mul_add, add_mul, sum_add_distrib]
  map_smul' _ _ := by
    funext c
    simp only [combine, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum, mul_assoc]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- Any error certificates for two independent inputs give their *sum*
as certificate at the selected parent. This includes all later responses.
Iterate up a binary tree, using `Close.trans` to add any fresh compression. -/
theorem Close.fuse [Fintype C] {p : I → Mass B} {q : Z → Mass B}
    (h : Close r ε x y) (g : Close r δ p q) (K : A → B → Mass C) :
    Close r (ε + δ)
      (selected fun a : X × I => combine K (x a.1) (p a.2))
      (selected fun b : Y × Z => combine K (y b.1) (q b.2)) := by
  have hh := (h.through (fun i => leftSlot K (p i))).relabel
    (Equiv.prodComm X I) (Equiv.prodComm Y I)
  have gg := g.through (fun b => rightSlot K (y b))
  exact (hh.trans gg).select

end TwoInputs

end Response.QRS.PaidPath
