module

public import Response.SATGraph.Tagged
public import Response.SATGraph.Occupancy
public import Response.SATGraph.Normalization
@[expose] public section

/-!
# Drawing from a pool under hidden colours

A request word can use one or both sides. The index set I numbers the
holes on each side; only reusing the same hole on the same side is
forbidden. This is why legal tuples need only include the injections.
We do not require fixed empirical proportions or independence between
different requests under the hidden law.
-/

open scoped Classical
open Finset Response.ER Response.ER.Probe Response.ER.Pins
noncomputable section
namespace Response.SATGraph

variable {I A W : Type} [Fintype I] [Fintype A] [Fintype W] {k : ℕ}

theorem avg_sum (p : Probe.Law I) (f : I → A → ℝ) :
    avg p (fun i => ∑ a, f i a) = ∑ a, avg p (fun i => f i a) := by
  simp only [avg,mul_sum]
  rw [sum_comm]

variable [Nonempty I]

private theorem prod01 {R : Type} {S : Finset R} {f : R → ℝ}
    (h₀ : ∀ r ∈ S, 0 ≤ f r) (h₁ : ∀ r ∈ S, f r ≤ 1) :
    ∏ r ∈ S, f r ≤ 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi]
    have ht := ih (fun r hr => h₀ r (mem_insert_of_mem hr))
      (fun r hr => h₁ r (mem_insert_of_mem hr))
    exact (mul_le_of_le_one_right (h₀ i (mem_insert_self ..)) ht).trans (h₁ i (mem_insert_self ..))


private theorem pair_collision (r s : Fin k) :
    avg (uniform (Fin k → I)) (fun j => if r ≠ s ∧ j r = j s then 1 else 0) ≤
      (Fintype.card I:ℝ)⁻¹ := by
  by_cases h : r = s
  · subst s; simp
  rw [uniform_iid,refresh _ r,Probe.swap]
  have he (a : Fin k → I) :
      avg (uniform I) (fun x => if r ≠ s ∧ Function.update a r x r =
        Function.update a r x s then 1 else 0) = (Fintype.card I:ℝ)⁻¹ := by
    simp [h,Function.update_of_ne (Ne.symm h),avg,uniform]
  simp only [he,avg_const,le_refl]

theorem collision (I : Type) [Fintype I] [Nonempty I] (k : ℕ) :
    avg (uniform (Fin k → I)) (fun j => if Function.Injective j then 0 else 1) ≤
      (k:ℝ)^2 / Fintype.card I := by
  let v (j : Fin k → I) (r s : Fin k) : ℝ := if r ≠ s ∧ j r = j s then 1 else 0
  have nn (j : Fin k → I) (r s : Fin k) : 0 ≤ v j r s := by
    unfold v; split <;> norm_num
  have h (j : Fin k → I) :
      (if Function.Injective j then (0:ℝ) else 1) ≤ ∑ r, ∑ s, v j r s := by
    split
    · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => nn _ _ _
    rename_i hj
    unfold Function.Injective at hj
    push Not at hj
    obtain ⟨r,s,he,hn⟩ := hj
    calc
      (1:ℝ) = v j r s := by simp [v,hn,he]
      _ ≤ ∑ l, v j r l := single_le_sum (fun l _ => nn j r l) (mem_univ s)
      _ ≤ ∑ i, ∑ l, v j i l := single_le_sum
        (fun i _ => sum_nonneg fun l _ => nn j i l) (mem_univ r)
  apply (Probe.mono _ h).trans
  rw [avg_sum]
  apply (sum_le_sum (g := fun _ => ∑ _ : Fin k, (Fintype.card I:ℝ)⁻¹) _).trans
  · simp [sq,div_eq_mul_inv,mul_assoc]
  · intro r _
    rw [avg_sum]
    exact sum_le_sum fun s _ => pair_collision r s

theorem prod_variation {u v : Fin k → ℝ}
    (hu : ∀ i, u i ∈ Set.Icc (0:ℝ) 1) (hv : ∀ i, v i ∈ Set.Icc (0:ℝ) 1) :
    |∏ i, u i - ∏ i, v i| ≤ ∑ i, |u i-v i| := by
  suffices h : ∀ S : Finset (Fin k), |∏ i ∈ S, u i - ∏ i ∈ S, v i| ≤ ∑ i ∈ S, |u i-v i| from h univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi,prod_insert hi,sum_insert hi]
    apply (abs_sub_le _ (v i * ∏ j ∈ S, u j) _).trans
    rw [← sub_mul,← mul_sub,abs_mul,abs_mul,abs_of_nonneg (prod_nonneg (fun j _ => (hu j).1)),
      abs_of_nonneg (hv i).1]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _)
      (prod01 (fun j _ => (hu j).1) (fun j _ => (hu j).2)))
      ((mul_le_of_le_one_left (abs_nonneg _) (hv i).2).trans ih)

def incoming (x : I × A → Query W) (a : Fin k → A) (w : W) (j : Fin k → I) :=
  ∏ r, (x (j r,a r)).bit w

def available (x : I × A → Query W) (a : A) (w : W) :=
  avg (uniform I) fun i => (x (i,a)).bit w

def offer (x : I × A → Query W) (a : Fin k → A)
    (legal : (Fin k → I) → Prop) (w : W) : Query (Fin k → I) where
  bit j := if legal j then incoming x a w j else 0
  nn j := by
    split
    · exact prod_nonneg fun r _ => (x (j r,a r)).nn w
    · exact le_rfl
  le j := by
    split
    · exact prod01 (fun r _ => (x (j r,a r)).nn w) (fun r _ => (x (j r,a r)).le w)
    · exact zero_le_one

variable (x : I × A → Query W) (a : Fin k → A) (legal : (Fin k → I) → Prop)

omit [Fintype A] [Fintype W] in
theorem incoming_mean (w : W) :
    avg (uniform (Fin k → I)) (incoming x a w) = ∏ r, available x (a r) w := by
  rw [uniform_iid]
  exact avg_prod_iid (uniform I) (fun r i => (x (i,a r)).bit w)

omit [Fintype A] [Fintype W] in
theorem offer_loss (hlegal : ∀ j, Function.Injective j → legal j) (w : W) :
    avg (uniform (Fin k → I)) (fun j => |(offer x a legal w).bit j - incoming x a w j|) ≤
      (k:ℝ)^2 / Fintype.card I := by
  apply le_trans _ (collision I k)
  apply Probe.mono
  intro j
  by_cases h : legal j
  · simp only [offer,h,ite_true,sub_self,abs_zero]
    split <;> norm_num
  have hi : ¬ Function.Injective j := fun hj => h (hlegal j hj)
  have hn : 0 ≤ incoming x a w j := prod_nonneg fun r _ => (x (j r,a r)).nn w
  simp only [offer,h,hi,ite_false,zero_sub,abs_neg,abs_of_nonneg hn]
  exact prod01 (fun r _ => (x (j r,a r)).nn w) (fun r _ => (x (j r,a r)).le w)

/-- A deterministic stock discrepancy; no concentration assumption here. -/
def shortfall (x : I × A → Query W) (p : A → ℝ) (a : Fin k → A) (w : W) :=
  ∑ r, |available x (a r) w - p (a r)|

def normalizer (p : A → ℝ) (a : Fin k → A) := (∏ r, p (a r))⁻¹

def surrogate (x : I × A → Query W) (p : A → ℝ) (a : Fin k → A)
    (q : Probe.Law W) (j : Fin k → I) :=
  normalizer p a * ∏ r, prob q (x (j r,a r))

variable (p : A → ℝ) (hp : ∀ i, p i ∈ Set.Ioc (0:ℝ) 1)
    (K : W → Probe.Law (Fin k → I))
    (hK : ∀ w, Reweights (uniform (Fin k → I)) (K w) (offer x a legal w).bit)
    (hlegal : ∀ j, Function.Injective j → legal j)

omit [Fintype A] in
include hp in
theorem normalizer_pos : 0 < normalizer p a :=
  inv_pos.mpr (prod_pos fun r _ => (hp (a r)).1)

omit [Fintype A] [Fintype W] in
include hp hK hlegal in
theorem offer_error (w : W) :
    avg (uniform _) (fun j => |likelihood (K w) (uniform _) j - normalizer p a * incoming x a w j|) ≤
      normalizer p a * (shortfall x p a w + 2*((k:ℝ)^2 / Fintype.card I)) := by
  have hB := normalizer_pos a p hp
  have hn : normalizer p a * (∏ r, p (a r)) = 1 :=
    inv_mul_cancel₀ (prod_pos fun i _ => (hp (a i)).1).ne'
  have he (r : Fin k) : available x (a r) w ∈ Set.Icc (0:ℝ) 1 :=
    ⟨Probe.nonneg _ fun i => (x (i,a r)).nn w,
     (Probe.mono _ (g := fun _ => 1) fun i => (x (i,a r)).le w).trans_eq (avg_const _ _)⟩
  have hb : |1 - normalizer p a * avg (uniform _) (incoming x a w)| ≤
      normalizer p a * shortfall x p a w := by
    rw [incoming_mean,← hn,← mul_sub,abs_mul,abs_of_pos hB,abs_sub_comm]
    exact mul_le_mul_of_nonneg_left
      (prod_variation he (fun r => ⟨(hp (a r)).1.le,(hp (a r)).2⟩)) hB.le
  apply ((hK w).approx (incoming x a w) hB.le).trans
  apply (add_le_add hb (mul_le_mul_of_nonneg_left (offer_loss x a legal hlegal w)
    (mul_nonneg (by norm_num) hB.le))).trans
  exact le_of_eq (by ring)

omit [Fintype A] in
include hp hK hlegal in
theorem posterior_error (q : Probe.Law W) :
    avg (uniform _) (fun j => |likelihood (mix q K) (uniform _) j - surrogate x p a q j|) ≤
      normalizer p a * (avg q (shortfall x p a) + 2*((k:ℝ)^2 / Fintype.card I) + wordGap x a q) := by
  have hB := normalizer_pos a p hp
  apply (mix_L1 (uniform _) q K (fun w j => normalizer p a * incoming x a w j) _).trans
  have h₁ := Probe.mono q (offer_error x a legal p hp K hK hlegal)
  rw [Probe.scale,Probe.add,avg_const] at h₁
  rw [mul_add (normalizer p a) (_+_) (wordGap x a q)]
  apply add_le_add h₁
  simp only [surrogate,Probe.scale,← mul_sub,abs_mul,abs_of_pos hB,wordGap,incoming,le_refl]

variable [Nonempty A]

include hp hK hlegal in
/-- Posterior L¹ price of replacing a compatible *without*-replacement
sample by a product. T is the number of prefix lengths. Dividing both
sides by 4 ε³ T and setting ε = T^(-1/4) gives the usual pin scale. -/
theorem pinned_offer (T : ℕ) (q : Probe.Law W) (ε : ℝ) (hε : 0 ≤ ε) :
    4*ε^3 * scan (uniform (I × A)) x
      (fun t => avg (uniform _) (fun j =>
        |likelihood (mix t K) (uniform _) j - surrogate x p a t j|)) T q ≤
      normalizer p a * (4*ε^3*T * (avg q (shortfall x p a) + 2*((k:ℝ)^2 / Fintype.card I)) +
        (Fintype.card A:ℝ)^k * k * (1 + 3*T*ε^4)) := by
  let μ := uniform (I × A)
  have h := scan_mono μ x _ _ T q (posterior_error x a legal p hp K hK hlegal)
  rw [scan_scale,scan_add,scan_add,scan_restore,scan_const] at h
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 4*ε^3)).trans
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (normalizer_pos a p hp).le
  rw [mul_add]
  apply add_le_add _ (tagged_pins x a T q ε hε)
  exact le_of_eq (by ring)

end Response.SATGraph
