module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic
@[expose] public section

/-!
# Rare occurrence queries: charge only the witness's blocks

This is the finite product-law part of the single-book lower argument. Each
index is a first-level candidate occurrence block, including all of its
hypothetical descendants, not a physical clock in the genuine shared array.
A fixed handoff determines the block laws. Positivity of every ideal root is
the intersection of the separate block-failure events.

A witness is allowed to depend on arbitrary information within its selected
blocks. The geometry proving that a particular repeat has a covering witness
on no more than two such blocks is not implicit in independence.
-/

namespace JSP960.RareQueryConditioning

open scoped BigOperators

noncomputable section

universe u v t

variable {I : Type u} [Fintype I] [DecidableEq I]
variable {Ω : I → Type v} [∀ i, Fintype (Ω i)]

/-- Mass of an event in the product of (possibly unnormalized) block weights. -/
def eventMass (w : ∀ i, Ω i → ℝ) (E : (∀ i, Ω i) → Prop) : ℝ := by
  classical
  exact ∑ x : ∀ i, Ω i, if E x then ∏ i, w i (x i) else 0

/-- Keep only the allowed outcomes within each block. -/
def kept (w : ∀ i, Ω i → ℝ) (K : ∀ i, Ω i → Prop) (i : I) (x : Ω i) : ℝ := by
  classical
  exact if K i x then w i x else 0

/-- The probability of the failure/retention event of a single candidate. -/
def retention (w : ∀ i, Ω i → ℝ) (K : ∀ i, Ω i → Prop) (i : I) : ℝ :=
  ∑ x, kept w K i x

/-- Conditional mass given failure of every first-level candidate. -/
def givenAll (w : ∀ i, Ω i → ℝ) (K : ∀ i, Ω i → Prop)
    (E : (∀ i, Ω i) → Prop) : ℝ :=
  eventMass w (fun x => E x ∧ ∀ i, K i (x i)) /
    eventMass w (fun x => ∀ i, K i (x i))

theorem eventMass_keep (w : ∀ i, Ω i → ℝ) (K : ∀ i, Ω i → Prop)
    (E : (∀ i, Ω i) → Prop) :
    eventMass w (fun x => E x ∧ ∀ i, K i (x i)) = eventMass (kept w K) E := by
  classical
  unfold eventMass
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : ∀ i, K i (x i)
  · have hp : (∏ i, kept w K i (x i)) = ∏ i, w i (x i) :=
      Finset.prod_congr rfl (fun i _ => by simp [kept, h i])
    simp [h, hp]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    have hz : (∏ j, kept w K j (x j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [kept, hi])
    by_cases he : E x <;> simp [h, he, hz]

theorem eventMass_total (w : ∀ i, Ω i → ℝ) :
    eventMass w (fun _ => True) = ∏ i, ∑ x, w i x := by
  classical
  simp only [eventMass, ite_true]
  exact (Fintype.prod_sum w).symm

/-- When all block retention probabilities are positive, the product law
conditioned on all blocks passing is still a product. -/
theorem givenAll_eq_product (w : ∀ i, Ω i → ℝ) (K : ∀ i, Ω i → Prop)
    (E : (∀ i, Ω i) → Prop) :
    givenAll w K E =
      eventMass (fun i x => kept w K i x / retention w K i) E := by
  classical
  have hall : eventMass w (fun x => ∀ i, K i (x i)) =
      eventMass (kept w K) (fun _ => True) := by
    simpa only [true_and] using eventMass_keep w K (fun _ => True)
  unfold givenAll
  rw [eventMass_keep w K E, hall, eventMass_total]
  unfold eventMass
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  by_cases he : E x
  · simp [he, Finset.prod_div_distrib, retention]
  · simp [he]

/-- An intersection with the event already conditioned on changes no mass. -/
theorem givenAll_and_all (w : ∀ i, Ω i → ℝ) (K : ∀ i, Ω i → Prop)
    (E : (∀ i, Ω i) → Prop) :
    givenAll w K (fun x => E x ∧ ∀ i, K i (x i)) = givenAll w K E := by
  unfold givenAll
  congr 1
  apply congrArg (eventMass w)
  funext x
  apply propext
  tauto

/-- The restriction of a complete occurrence sample to the selected blocks. -/
def selected (s : Finset I) (x : ∀ i, Ω i) : ∀ i : {i // i ∈ s}, Ω i :=
  fun i => x i

/-- A selected-block event ignores all outside blocks; summing their product
law introduces just the product of their total masses. -/
theorem eventMass_selected (s : Finset I) (w : ∀ i, Ω i → ℝ)
    (B : (∀ i : {i // i ∈ s}, Ω i) → Prop)
    (hw : ∀ i, ∑ x, w i x = 1) :
    eventMass w (fun x => B (selected s x)) =
      eventMass (fun i : {i // i ∈ s} => w i) B := by
  classical
  let Y := ∀ i : {i // i ∈ s}, Ω i
  let Z := ∀ i : {i // i ∉ s}, Ω i
  let split : (∀ i, Ω i) ≃ Y × Z := Equiv.piEquivPiSubtypeProd (· ∈ s) Ω
  let f : Y → ℝ := fun y => if B y then ∏ i : {i // i ∈ s}, w i (y i) else 0
  let g : Z → ℝ := fun z => ∏ i : {i // i ∉ s}, w i (z i)
  have hsplit :
      eventMass w (fun x => B (selected s x)) = ∑ yz : Y × Z, f yz.1 * g yz.2 := by
    unfold eventMass
    refine Fintype.sum_equiv split _ _ ?_
    intro x
    change (if B (selected s x) then ∏ i, w i (x i) else 0) =
      (if B (selected s x) then ∏ i : {i // i ∈ s}, w i (x i) else 0) *
        ∏ i : {i // i ∉ s}, w i (x i)
    by_cases hb : B (selected s x)
    · simp only [hb, ite_true]
      have hleft : (∏ i : {i // i ∈ s}, w i (x i)) = ∏ i ∈ s, w i (x i) :=
        (Finset.prod_subtype s (fun _ => Iff.rfl) (fun i => w i (x i))).symm
      have hright : (∏ i : {i // i ∉ s}, w i (x i)) = ∏ i ∈ sᶜ, w i (x i) :=
        (Finset.prod_subtype sᶜ (by simp) (fun i => w i (x i))).symm
      rw [hleft, hright, Finset.prod_mul_prod_compl]
    · simp [hb]
  have hz : (∑ z, g z) = 1 := by
    unfold g
    rw [← Fintype.prod_sum]
    simp [hw]
  rw [hsplit, Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, hz, mul_one]
  rfl

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)] in
private theorem kept_nonneg (w : ∀ i, Ω i → ℝ) (K : ∀ i, Ω i → Prop)
    (hn : ∀ i x, 0 ≤ w i x) (i : I) (x : Ω i) :
    0 ≤ kept w K i x := by
  classical
  unfold kept
  split <;> simp [hn]

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)] in
private theorem kept_le (w : ∀ i, Ω i → ℝ) (K : ∀ i, Ω i → Prop)
    (hn : ∀ i x, 0 ≤ w i x) (i : I) (x : Ω i) :
    kept w K i x ≤ w i x := by
  classical
  unfold kept
  split <;> simp [hn]

theorem eventMass_mono_weight (w₁ w₂ : ∀ i, Ω i → ℝ)
    (h₁ : ∀ i x, 0 ≤ w₁ i x) (h₁₂ : ∀ i x, w₁ i x ≤ w₂ i x)
    (E : (∀ i, Ω i) → Prop) : eventMass w₁ E ≤ eventMass w₂ E := by
  classical
  unfold eventMass
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : E x
  · simp only [hx, ite_true]
    exact Finset.prod_le_prod₀ (fun i _ => h₁ i (x i)) (fun i _ => h₁₂ i (x i))
  · simp [hx]

/-- Conditioning on positivity of *all* roots can cost only the retention
probabilities of the candidate blocks actually used by the witness. -/
theorem givenAll_selected_le
    (w : ∀ i, Ω i → ℝ) (K : ∀ i, Ω i → Prop)
    (hn : ∀ i x, 0 ≤ w i x) (hw : ∀ i, ∑ x, w i x = 1)
    (hp : ∀ i, 0 < retention w K i)
    (s : Finset I) (B : (∀ i : {i // i ∈ s}, Ω i) → Prop) :
    givenAll w K (fun x => B (selected s x)) ≤
      eventMass w (fun x => B (selected s x)) / (∏ i ∈ s, retention w K i) := by
  classical
  have ht (i : I) : (∑ x, kept w K i x / retention w K i) = 1 := by
    rw [← Finset.sum_div, ← retention, div_self (hp i).ne']
  rw [givenAll_eq_product, eventMass_selected s _ B ht, eventMass_selected s w B hw]
  have he :
      eventMass (fun (i : {i // i ∈ s}) x => kept w K i x / retention w K i) B =
        eventMass (fun i : {i // i ∈ s} => kept w K i) B /
          (∏ i ∈ s, retention w K i) := by
    unfold eventMass
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : B x
    · simp only [hx, ite_true, Finset.prod_div_distrib]
      congr 1
      exact (Finset.prod_subtype s (fun _ => Iff.rfl) (retention w K)).symm
    · simp [hx]
  rw [he]
  exact div_le_div_of_nonneg_right
    (eventMass_mono_weight (I := {i // i ∈ s}) _ _ (fun i x => kept_nonneg w K hn i x)
      (fun i x => kept_le w K hn i x) B)
    (Finset.prod_nonneg (fun i _ => (hp i).le))

/-- If each selected retention probability is at least `b > 0`, a witness
using at most two distinct blocks costs at most `1/b²`. Blocks used twice
should appear only once in the selected set. -/
theorem givenAll_two_blocks_le
    (w : ∀ i, Ω i → ℝ) (K : ∀ i, Ω i → Prop)
    (hn : ∀ i x, 0 ≤ w i x) (hw : ∀ i, ∑ x, w i x = 1)
    (hp : ∀ i, 0 < retention w K i)
    (s : Finset I) (B : (∀ i : {i // i ∈ s}, Ω i) → Prop)
    (hs : s.card ≤ 2) (b : ℝ) (hb : 0 < b) (hb₁ : b ≤ 1)
    (hkeep : ∀ i ∈ s, b ≤ retention w K i) :
    givenAll w K (fun x => B (selected s x)) ≤
      eventMass w (fun x => B (selected s x)) / b ^ 2 := by
  apply (givenAll_selected_le w K hn hw hp s B).trans
  have hprod : b ^ s.card ≤ ∏ i ∈ s, retention w K i := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => hb.le) hkeep
  have hpow : b ^ 2 ≤ b ^ s.card := by
    have hbb : b ^ 2 ≤ b := by
      rw [pow_two]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hb₁ hb.le
    have hcases : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · rw [h0, pow_zero]
      exact hbb.trans hb₁
    · rwa [h1, pow_one]
    · rw [h2]
  have hm : 0 ≤ eventMass w (fun x => B (selected s x)) := by
    classical
    unfold eventMass
    apply Finset.sum_nonneg
    intro x _
    split
    · exact Finset.prod_nonneg (fun i _ => hn i (x i))
    · exact le_rfl
  exact div_le_div_of_nonneg_left hm (by positivity) (hpow.trans hprod)

/-- Positive mass of all roots is the full product, but it does not appear
in the conditioning loss for a local witness. -/
theorem all_keep_mass (w : ∀ i, Ω i → ℝ) (K : ∀ i, Ω i → Prop) :
    eventMass w (fun x => ∀ i, K i (x i)) = ∏ i, retention w K i := by
  rw [show eventMass w (fun x => ∀ i, K i (x i)) =
      eventMass (kept w K) (fun _ => True) by
        simpa only [true_and] using eventMass_keep w K (fun _ => True),
    eventMass_total]
  rfl

/-- A fixed deterministic set of blocks and an arbitrary event on their
full occurrence outcomes. A bad read must have a witness of this form
before the two-block estimate can be applied. -/
structure LocalWitness where
  support : Finset I
  test : (∀ i : {i // i ∈ support}, Ω i) → Prop

def LocalWitness.hit (W : LocalWitness (Ω := Ω)) (x : ∀ i, Ω i) : Prop :=
  W.test (selected W.support x)

private theorem eventMass_cover {T : Type t} (ts : Finset T)
    (w : ∀ i, Ω i → ℝ) (hn : ∀ i x, 0 ≤ w i x)
    (E : (∀ i, Ω i) → Prop) (V : T → (∀ i, Ω i) → Prop)
    (hcover : ∀ x, E x → ∃ j ∈ ts, V j x) :
    eventMass w E ≤ ∑ j ∈ ts, eventMass w (V j) := by
  classical
  unfold eventMass
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro x _
  have hxmass : 0 ≤ ∏ i, w i (x i) :=
    Finset.prod_nonneg (fun i _ => hn i (x i))
  have h₀ (j : T) : 0 ≤ (if V j x then ∏ i, w i (x i) else 0) := by
    split <;> simp [hxmass]
  by_cases he : E x
  · obtain ⟨j, hj, hV⟩ := hcover x he
    simpa only [he, hV, ite_true] using Finset.single_le_sum (fun j _ => h₀ j) hj
  · simp only [he, ite_false]
    exact Finset.sum_nonneg (fun j _ => h₀ j)

/-- Conditional union bound for an enumerated family of repeat witnesses.
Different witnesses do not need to be independent. Coverage is needed
only on the all-positive event, not outside the conditioning. -/
theorem givenAll_bad_le_two_block_sum {T : Type t} (ts : Finset T)
    (w : ∀ i, Ω i → ℝ) (K : ∀ i, Ω i → Prop)
    (hn : ∀ i x, 0 ≤ w i x) (hw : ∀ i, ∑ x, w i x = 1)
    (hp : ∀ i, 0 < retention w K i)
    (W : T → LocalWitness (Ω := Ω)) (bad : (∀ i, Ω i) → Prop)
    (hs : ∀ j ∈ ts, (W j).support.card ≤ 2)
    (b : ℝ) (hb : 0 < b) (hb₁ : b ≤ 1)
    (hkeep : ∀ j ∈ ts, ∀ i ∈ (W j).support, b ≤ retention w K i)
    (hcover : ∀ x, (∀ i, K i (x i)) → bad x → ∃ j ∈ ts, (W j).hit x) :
    givenAll w K bad ≤ ∑ j ∈ ts, eventMass w (W j).hit / b ^ 2 := by
  let tilt := fun i x => kept w K i x / retention w K i
  have htilt (i : I) (x : Ω i) : 0 ≤ tilt i x :=
    div_nonneg (kept_nonneg w K hn i x) (hp i).le
  rw [← givenAll_and_all w K bad, givenAll_eq_product]
  calc
    eventMass tilt (fun x => bad x ∧ ∀ i, K i (x i)) ≤
        ∑ j ∈ ts, eventMass tilt (W j).hit :=
      eventMass_cover ts tilt htilt _ (fun j => (W j).hit)
        (fun x hx => hcover x hx.2 hx.1)
    _ ≤ ∑ j ∈ ts, eventMass w (W j).hit / b ^ 2 := by
      apply Finset.sum_le_sum
      intro j hj
      rw [← givenAll_eq_product w K (W j).hit]
      exact givenAll_two_blocks_le w K hn hw hp (W j).support (W j).test
        (hs j hj) b hb hb₁ (hkeep j hj)

/-- If true and ideal success agree before the bad repeat (direction needed
here: all ideal roots pass and no repeat implies true success), the local
witness estimate gives a **relative lower bound** on true success. The
coupling supplying this implication is an input, not a conclusion. -/
theorem relative_success_lower_of_two_block_witnesses {T : Type t} (ts : Finset T)
    (w : ∀ i, Ω i → ℝ) (K : ∀ i, Ω i → Prop)
    (hn : ∀ i x, 0 ≤ w i x) (hw : ∀ i, ∑ x, w i x = 1)
    (hp : ∀ i, 0 < retention w K i)
    (W : T → LocalWitness (Ω := Ω)) (bad success : (∀ i, Ω i) → Prop)
    (hs : ∀ j ∈ ts, (W j).support.card ≤ 2)
    (b : ℝ) (hb : 0 < b) (hb₁ : b ≤ 1)
    (hkeep : ∀ j ∈ ts, ∀ i ∈ (W j).support, b ≤ retention w K i)
    (hcover : ∀ x, (∀ i, K i (x i)) → bad x → ∃ j ∈ ts, (W j).hit x)
    (htrue : ∀ x, (∀ i, K i (x i)) → ¬bad x → success x) :
    (∏ i, retention w K i) *
        (1 - ∑ j ∈ ts, eventMass w (W j).hit / b ^ 2) ≤ eventMass w success := by
  classical
  let A := fun x : ∀ i, Ω i => ∀ i, K i (x i)
  let num := eventMass w (fun x => bad x ∧ A x)
  let den := eventMass w A
  let budget := ∑ j ∈ ts, eventMass w (W j).hit / b ^ 2
  have hden : 0 < den := by
    change 0 < eventMass w (fun x => ∀ i, K i (x i))
    rw [all_keep_mass]
    exact Finset.prod_pos (fun i _ => hp i)
  have hbudget : num ≤ budget * den := by
    apply (div_le_iff₀ hden).mp
    exact givenAll_bad_le_two_block_sum ts w K hn hw hp W bad hs b hb hb₁ hkeep hcover
  have hcoverMass : den ≤ eventMass w success + num := by
    unfold den num eventMass
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x _
    have hn' : 0 ≤ ∏ i, w i (x i) :=
      Finset.prod_nonneg (fun i _ => hn i (x i))
    by_cases ha : A x
    · by_cases hb' : bad x
      · by_cases hsuccess : success x <;> simp [ha, hb', hsuccess, hn']
      · simp [ha, hb', htrue x ha hb']
    · by_cases hsuccess : success x <;> simp [ha, hsuccess, hn']
  rw [← all_keep_mass]
  change den * (1 - budget) ≤ eventMass w success
  rw [mul_sub, mul_one, mul_comm den budget]
  linarith

end

end JSP960.RareQueryConditioning
