module

public import Response.QRS.MomentFinite
@[expose] public section

/-!
# The order of a completion report determines selection

The updater sees only the input completion law through order k. We ask
for the selected, normalized k-copy output; the updater is not required
to return the retained mass. Weights may be arbitrary positive functions.

Proof of necessity: test two alternating laws on an equally spaced segment.
A product of k centered output coordinates vanishes at the k interior
points. Adding one common interior point with half weight lets us remove
the unknown normalizers. Only the endpoints remain. Compare with selection
by k successes, which is sufficient by multilinearity.
-/

open scoped Classical
open Finset Polynomial
open Response.ER.Probe (Law avg)
noncomputable section
namespace Response.QRS.MomentWT

variable {ι κ A : Type} [Fintype ι] [Fintype κ] [Fintype A] {k : ℕ}
  {K : MomentWT ι κ} {w : Posterior ι → ℝ}

/-- Selected law of an ordered tuple, allowing an arbitrary selection
weight on a single source record. -/
def selectedWord (K : MomentWT ι κ) (w : Posterior ι → ℝ)
    (μ : Law A) (p : A → Posterior ι) (u : Fin k → κ) : ℝ :=
  avg μ (fun a => w (p a) * ∏ i, K.out (p a).val (u i) / K.mass (p a).val) /
    avg μ (fun a => w (p a))

/-- Tests range over arbitrary finite laws, even with different lists of
possible posteriors. Only degree k words are required at the output. -/
def PreservesOrder (K : MomentWT ι κ) (w : Posterior ι → ℝ) (k : ℕ) : Prop :=
  ∀ (A B : Type) [Fintype A] [Fintype B] (μ : Law A) (ν : Law B)
    (p : A → Posterior ι) (q : B → Posterior ι), FiniteMomentMatch k μ ν p q →
    ∀ u : Fin k → κ, K.selectedWord w μ p u = K.selectedWord w ν q u

theorem preserves_successes (K : MomentWT ι κ) (k : ℕ)
    (hs : ∀ p : Posterior ι, 0 < K.mass p.val) (c : ℝ) :
    K.PreservesOrder (fun p => c * K.mass p.val ^ k) k := by
  intro X Y _ _ μ ν p q h u
  have cancel (a : Posterior ι) :
      c * K.mass a.val ^ k * (∏ i, K.out a.val (u i) / K.mass a.val) =
        c * ∏ i, K.out a.val (u i) := by
    rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin, mul_assoc,
      mul_div_cancel₀ _ (pow_ne_zero _ (hs a).ne')]
  have hfee := finiteMatch_forms (le_refl k) h (fun _ => K.column)
  simp only [prod_const, card_univ, Fintype.card_fin] at hfee
  have hout := finiteMatch_forms (le_refl k) h (fun i => K.coef (u i))
  simp only [selectedWord, cancel, Response.ER.Probe.scale]
  simp only [mass, out, hfee, hout]

private def test (K : MomentWT ι κ) (v : Fin k → κ → ℝ) (p : Posterior ι) : ℝ :=
  ∏ i, form (v i) (fun j => K.out p.val j / K.mass p.val)

private theorem expand_test (K : MomentWT ι κ) (w : Posterior ι → ℝ)
    (μ : Law A) (p : A → Posterior ι) (v : Fin k → κ → ℝ) :
    avg μ (fun a => w (p a) * K.test v (p a)) / avg μ (fun a => w (p a)) =
    ∑ u : Fin k → κ, (∏ i, v i (u i)) * K.selectedWord w μ p u := by
  simp only [test, form, Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib]
  simp only [selectedWord,
    avg, Finset.mul_sum, ← mul_div_assoc, Finset.sum_div]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro a _
  ring

private theorem avg_positive (μ : Law A) (v : A → ℝ) (h : ∀ a, 0 < v a) :
    0 < avg μ v := by
  have he : ∃ a, 0 < μ.w a := by
    by_contra hg
    push Not at hg
    have hz : ∑ a, μ.w a ≤ 0 := sum_nonpos fun a _ => hg a
    rw [μ.total] at hz
    exact one_pos.not_ge hz
  obtain ⟨a, ha⟩ := he
  exact sum_pos' (fun b _ => mul_nonneg (μ.nonneg b) (h b).le)
    ⟨a, mem_univ _, mul_pos ha (h a)⟩

private theorem half_eval (μ : Law A) (p : A → Posterior ι)
    (t : Posterior ι) (f : Posterior ι → ℝ) :
    avg (halfAnchor μ) (fun a => f (a.elim t p)) =
      (f t + avg μ (fun a => f (p a))) / 2 := by
  have h : (fun a : Option A => f (a.elim t p)) =
      (fun a => a.elim (f t) (fun j => f (p j))) := by
    funext a
    cases a <;> rfl
  rw [h, halfAnchor_avg]

private theorem raw_test (H : K.PreservesOrder w k) (hw : ∀ p, 0 < w p)
    {μ ν : Law A} {p : A → Posterior ι} (h : FiniteMomentMatch k μ ν p p)
    (v : Fin k → κ → ℝ) (t : Posterior ι) (ht : K.test v t = 0) :
    avg μ (fun a => w (p a) * K.test v (p a)) =
      avg ν (fun a => w (p a) * K.test v (p a)) := by
  have tests {X : Type} [Fintype X] {α β : Law X} {l : X → Posterior ι}
      (hl : FiniteMomentMatch k α β l l) :
      avg α (fun a => w (l a) * K.test v (l a)) / avg α (fun a => w (l a)) =
      avg β (fun a => w (l a) * K.test v (l a)) / avg β (fun a => w (l a)) := by
    rw [expand_test, expand_test]
    simp only [H X X α β l l hl]
  let l := fun a : Option A => a.elim t p
  have mix : FiniteMomentMatch k (halfAnchor μ) (halfAnchor ν) l l := by
    intro r hr u
    rw [half_eval μ p t (fun x => ∏ i, x.val (u i)),
      half_eval ν p t (fun x => ∏ i, x.val (u i)), h r hr u]
  have ht' := tests mix
  rw [half_eval μ p t (fun x => w x * K.test v x), half_eval μ p t w,
      half_eval ν p t (fun x => w x * K.test v x), half_eval ν p t w,
      ht, mul_zero, zero_add] at ht'
  have hμ := avg_positive μ (fun a => w (p a)) (fun a => hw (p a))
  have hν := avg_positive ν (fun a => w (p a)) (fun a => hw (p a))
  have e := (div_eq_div_iff hμ.ne' hν.ne').mp (tests h)
  have f := (div_eq_div_iff (half_pos (add_pos (hw t) hμ)).ne'
    (half_pos (add_pos (hw t) hν)).ne').mp ht'
  apply mul_left_cancel₀ (hw t).ne'
  linarith only [e, f]

private def ratio (k : ℕ) (j : Fin (k + 2)) : ℝ := j.val / ((k : ℝ) + 1)

private theorem ratio_mem (k : ℕ) (j : Fin (k + 2)) :
    ratio k j ∈ Set.Icc (0 : ℝ) 1 := by
  have hi : j.val ≤ k + 1 := Nat.le_of_lt_succ j.isLt
  exact ⟨by unfold ratio; positivity,
    (div_le_one (by positivity : 0 < (k : ℝ) + 1)).mpr (by exact_mod_cast hi)⟩

private def node (p q : Posterior ι) (k : ℕ) (j : Fin (k + 2)) : Posterior ι :=
  ⟨fun i => (1 - ratio k j) * p.val i + ratio k j * q.val i, by
    intro i
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr (ratio_mem k j).2) (p.property.1 i))
      (mul_nonneg (ratio_mem k j).1 (q.property.1 i)), by
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, p.property.2, q.property.2]
    ring⟩

private theorem node_first (p q : Posterior ι) (k : ℕ) :
    node p q k 0 = p := by
  ext i
  simp [node, ratio]

private theorem node_last (p q : Posterior ι) (k : ℕ) :
    node p q k (Fin.last (k + 1)) = q := by
  ext i
  simp [node, ratio, div_self (by positivity : (k : ℝ) + 1 ≠ 0)]

private theorem node_match (p q : Posterior ι) (k : ℕ) :
    FiniteMomentMatch k (stencilPlus (k + 1)) (stencilMinus (k + 1) (by omega))
      (node p q k) (node p q k) := by
  intro r hr u
  let g (i : Fin r) : ℝ[X] := C (p.val (u i)) +
    C ((q.val (u i) - p.val (u i)) / ((k : ℝ) + 1)) * X
  have gd (i : Fin r) : (g i).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le (by simp)
      ((natDegree_C_mul_le _ X).trans (by simp)))
  have hf : (∏ i, g i).natDegree < k + 1 := by
    have h := (natDegree_prod_le univ g).trans (sum_le_sum (fun i _ => gd i))
    exact h.trans_lt (by simpa using Nat.lt_succ_of_le hr)
  have he (j : Fin (k + 2)) (i : Fin r) :
      (node p q k j).val (u i) = (g i).eval (j.val : ℝ) := by
    simp only [node, ratio, g, eval_add, eval_C, eval_mul, eval_X]
    ring
  simp only [he, ← eval_prod]
  exact stencil_avg_poly (by omega) _ hf

private def coord (K : MomentWT ι κ) (p : Posterior ι) (o : κ) :=
  K.out p.val o / K.mass p.val

private theorem coord_injective (hs : ∀ a : Posterior ι, 0 < K.mass a.val)
    {p q : Posterior ι} {o : κ} (hne : K.coord p o ≠ K.coord q o) (k : ℕ) :
    Function.Injective (fun j => K.coord (node p q k j) o) := by
  have hd : K.out p.val o * K.mass q.val - K.out q.val o * K.mass p.val ≠ 0 :=
    sub_ne_zero.mpr (fun e => hne ((div_eq_div_iff (hs p).ne' (hs q).ne').mpr e))
  have affine (v : ι → ℝ) (j : Fin (k + 2)) :
      form v (node p q k j).val =
        (1 - ratio k j) * form v p.val + ratio k j * form v q.val := by
    change form v ((fun i => (1 - ratio k j) * p.val i) +
      (fun i => ratio k j * q.val i)) = _
    rw [form_add, form_scale, form_scale]
  intro i j he
  have hh := (div_eq_div_iff (hs (node p q k i)).ne' (hs (node p q k j)).ne').mp he
  unfold out mass at hh hd
  simp only [affine] at hh
  have h0 : (ratio k i - ratio k j) *
      (form (K.coef o) p.val * form K.column q.val -
        form (K.coef o) q.val * form K.column p.val) = 0 := by
    linarith only [hh]
  have h1 := sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hd)
  apply Fin.ext
  unfold ratio at h1
  exact_mod_cast (div_left_inj₀ (by positivity : (k : ℝ) + 1 ≠ 0)).mp h1

private def center (o : κ) (z : ℝ) : κ → ℝ := fun j => (if j = o then 1 else 0) - z

private theorem center_eval (p : Posterior ι) (hs : 0 < K.mass p.val) (o : κ) (z : ℝ) :
    form (center o z) (fun j => K.out p.val j / K.mass p.val) =
      K.coord p o - z := by
  simp only [form, center, sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib,
    ← mul_sum, ← sum_div]
  rw [← mass_sum, div_self hs.ne', mul_one]
  simp [coord]

private theorem pair_ratio (H : K.PreservesOrder w k) (hk : 0 < k)
    (hs : ∀ a : Posterior ι, 0 < K.mass a.val) (hw : ∀ a, 0 < w a)
    {p q : Posterior ι} {o : κ} (hne : K.coord p o ≠ K.coord q o) :
    w p / K.mass p.val ^ k = w q / K.mass q.val ^ k := by
  let l := node p q k
  let m (i : Fin k) : Fin (k + 2) := i.castSucc.succ
  let v (i : Fin k) := center o (K.coord (l (m i)) o)
  let z := Fin.last (k + 1)
  have test_mid (i : Fin k) : K.test v (l (m i)) = 0 := by
    unfold test
    apply prod_eq_zero (mem_univ i)
    rw [show v i = center o _ from rfl, center_eval _ (hs _), sub_self]
  have test_end : K.test v (l z) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro i _
    rw [show v i = center o _ from rfl, center_eval _ (hs _)]
    have hz : z ≠ m i := by
      intro he
      have hv := congrArg Fin.val he
      simp [z, m] at hv
      omega
    exact sub_ne_zero.mpr (fun e => hz (coord_injective hs hne k e))
  let c := w p / K.mass p.val ^ k
  have hc : 0 < c := div_pos (hw p) (pow_pos (hs p) _)
  let u := fun a : Posterior ι => c * K.mass a.val ^ k
  have hu : ∀ a, 0 < u a := fun a => mul_pos hc (pow_pos (hs a) _)
  let i : Fin k := ⟨0, hk⟩
  have E := raw_test H hw (node_match p q k) v _ (test_mid i)
  have G := raw_test (K.preserves_successes k hs c) hu (node_match p q k) v _ (test_mid i)
  let f := fun j => (w (l j) - u (l j)) * K.test v (l j)
  have ht : avg (stencilPlus (k + 1)) f = avg (stencilMinus (k + 1) (by omega)) f := by
    have e {α : Type} [Fintype α] (P : Law α) (a b : α → ℝ) :
        avg P (fun j => a j - b j) = avg P a - avg P b := by
      simp only [avg, mul_sub, sum_sub_distrib]
    unfold f
    simp only [sub_mul, e]
    exact congrArg₂ (· - ·) E G
  have vanish (a : Fin (k + 2)) (ha : a ≠ z) : f a = 0 := by
    by_cases h0 : a = 0
    · rw [h0]
      have eq : l 0 = p := node_first p q k
      unfold f u
      rw [eq, show c * K.mass p.val ^ k = w p from div_mul_cancel₀ _ (pow_pos (hs p) _).ne',
        sub_self, zero_mul]
    · let b : Fin k := ⟨a.val - 1, by
        have h₁ : a.val ≠ k + 1 := fun e => ha (Fin.ext e)
        have h₂ : a.val ≠ 0 := fun e => h0 (Fin.ext e)
        omega⟩
      have eb : a = m b := by
        have h₂ : a.val ≠ 0 := fun e => h0 (Fin.ext e)
        apply Fin.ext
        simp only [m, b, Fin.val_succ, Fin.val_castSucc]
        omega
      unfold f
      rw [eb, test_mid, mul_zero]
  have last_only (P : Law (Fin (k + 2))) : avg P f = P.w z * f z :=
    sum_eq_single z (fun j _ hj => by rw [vanish j hj, mul_zero])
      (fun h => (h (mem_univ _)).elim)
  rw [last_only, last_only] at ht
  have endval : f z = 0 := by
    have hz : stencil (k + 1) z.val = 1 := stencil_last _
    simp only [stencilPlus, stencilMinus, hz, max_eq_left zero_le_one,
      max_eq_right (neg_nonpos.mpr zero_le_one), zero_div, zero_mul] at ht
    exact (mul_eq_zero.mp ht).resolve_left (one_div_ne_zero (stencilNorm_pos _).ne')
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp endval).resolve_right test_end)
  have hq : l z = q := node_last p q k
  rw [hq] at eq
  exact (eq_div_iff (pow_pos (hs q) k).ne').mpr eq.symm

/-- For a nonconstant selected posterior, preservation of k-copy laws
forces selection proportional to k successes on the same record. This
version tests all finite laws on the closed probability simplex. -/
theorem preservesOrder_iff (hk : 0 < k)
    (hs : ∀ p : Posterior ι, 0 < K.mass p.val) (hw : ∀ p, 0 < w p)
    (hne : ∃ (p q : Posterior ι) (o : κ),
      K.out p.val o / K.mass p.val ≠ K.out q.val o / K.mass q.val) :
    K.PreservesOrder w k ↔ ∃ c : ℝ, 0 < c ∧ ∀ p, w p = c * K.mass p.val ^ k := by
  constructor
  · intro H
    obtain ⟨p, q, o, ho⟩ := hne
    change K.coord p o ≠ K.coord q o at ho
    refine ⟨_, div_pos (hw p) (pow_pos (hs p) k), ?_⟩
    intro a
    apply (div_eq_iff (pow_pos (hs a) k).ne').mp
    by_cases ha : K.coord a o = K.coord p o
    · have hq : K.coord a o ≠ K.coord q o := ha ▸ ho
      exact (pair_ratio H hk hs hw hq).trans (pair_ratio H hk hs hw ho).symm
    · exact pair_ratio H hk hs hw ha
  · rintro ⟨c, _, hc⟩
    rw [funext hc]
    exact K.preserves_successes k hs c

end Response.QRS.MomentWT
