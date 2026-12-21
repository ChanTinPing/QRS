module

public import Response.SATGraph.Volume
public import Response.SATGraph.ActualStep
@[expose] public section

/-!
# Endpoints and increments of the graph entropy account

Work unnormalised, summing over the same prefix lengths throughout the
telescope. There is no continuity argument for the extensive entropies
here. We charge a terminal budget for the entire transcript and keep
the type entropy on both sides. The recovery of the ordered-list term
uses the *joint* law with that transcript.
-/

open scoped Classical
open Real Finset Response.ER Response.ER.Probe
noncomputable section
namespace Response.SATGraph

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

theorem forget_tag (q : Probe.Law X) (f : X → Y) (g : X → Z)
    (h : ∀ x x', 0 < q.w x → 0 < q.w x' → f x = f x' → g x = g x' → x = x') :
    Profile.entropy q ≤ Profile.entropy (push q f) + log (Fintype.card Z) := by
  let K := fun x => atom (f x)
  let L := fun x (_ : Y) => atom (g x)
  have he : mix q (wire K L) = push q (fun x => (f x,g x)) := by
    apply law_ext
    intro F
    simp only [wire,K,L,avg_mix,avg_joint,avg_atom,avg_push]
  have hu : Profile.entropy (mix q (wire K L)) = Profile.entropy q := by
    rw [he]
    apply entropy_push_eq
    intro x x' hx hx' e
    exact h x x' hx hx' (Prod.mk.inj e).1 (Prod.mk.inj e).2
  rw [wire_law,chain] at hu
  rw [← hu]
  refine add_le_add (le_refl _) ?_
  let R (y : Y) := mix (posterior q K y) (fun x => L x y)
  have hh (y : Y) : Profile.entropy (R y) ≤ log (Fintype.card Z) := by
    let : Nonempty Z := ⟨g (Classical.choice (show Nonempty X from by
      by_contra! e
      have z := q.total
      simp at z))⟩
    exact sub_nonneg.mp (flatCost_nonneg _)
  exact (Probe.mono (mix q K) hh).trans_eq (avg_const _ _)

def debt (N k h : ℕ) (types : ℝ) (obs : ℕ → ℝ) :=
  (N:ℝ) * (logVolume k h + types) - ∑ t ∈ range N, obs t

theorem terminal {I : Type} [Fintype I] [DecidableEq I]
    {N k h : ℕ} (hk : Fintype.card I = k+h)
    (q : Probe.Law X) (K : X → Probe.Law (OpenGraph I h))
    {A B : ℕ → Type} [∀ t, Fintype (A t)] [∀ t, Fintype (B t)]
    (Q : ∀ t, Probe.Law (A t))
    (read : ∀ t, A t → X × OpenGraph I h) (tag : ∀ t, A t → B t)
    (same : ∀ t, push (Q t) (read t) = joint q K)
    (hin : ∀ t x y, 0 < (Q t).w x → 0 < (Q t).w y →
       read t x = read t y → tag t x = tag t y → x = y) :
    (N:ℝ) * avg q (fun x => flatCost (K x)) ≤
      debt N k h (Profile.entropy q) (fun t => Profile.entropy (Q t)) +
        ∑ t ∈ range N, log (Fintype.card (B t)) := by
  have he (t : ℕ) := forget_tag (Q t) (read t) (tag t) (hin t)
  simp only [same,chain] at he
  have hh := sum_le_sum (s := range N) (fun i _ => he i)
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at hh
  simp only [flatCost,graph_entropy _ hk,avg_sub,avg_const,debt]
  linarith

theorem opening {N k h : ℕ} (q : Probe.Law X)
    {A : ℕ → Type} [∀ t, Fintype (A t)] (Q : ∀ t, Probe.Law (A t)) :
    debt N k h (Profile.entropy q) (fun t => Profile.entropy (Q t)) ≤
      N * (logVolume k h + log (Fintype.card X)) := by
  let : Nonempty X := by
    by_contra! e
    have hz := q.total
    simp at hz
  have pos (t : ℕ) : 0 ≤ Profile.entropy (Q t) := by
    rw [entropy_own]
    exact Probe.nonneg _ (fun x => neg_nonneg.mpr
      (log_nonpos ((Q t).nonneg _) (max_one _ _)))
  exact (sub_le_self _ (sum_nonneg (fun t _ => pos t))).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (sub_nonneg.mp (flatCost_nonneg q)))
       (Nat.cast_nonneg _))

/-- The mass of the public new type, including its entropy, cancels
exactly. The losses a and b' are aggregate over pins, not per pin. -/
theorem debt_step (N m b h : ℕ) (old next : ℝ) (U V R B : ℕ → ℝ)
    {a b' cost t : ℝ} (ht : 0 ≤ t)
    (pair : t * (∑ i ∈ range N, (R i - B i)) ≤ cost)
    (repair : (N:ℝ) * (next - old + logMarks (m+b) b) +
      (∑ i ∈ range N, U i) ≤ (∑ i ∈ range N, R i) + a)
    (add : (∑ i ∈ range N, B i) ≤ (∑ i ∈ range N, V i) + b') :
    t * (debt N (m+b+b) h next V - debt N (m+b) h old U) ≤
      cost + t * ((N:ℝ) * boundary m b h + a + b') := by
  rw [sum_sub_distrib] at pair
  have hv := mul_le_mul_of_nonneg_left (volume_gap m b h) (Nat.cast_nonneg (α:=ℝ) N)
  unfold debt
  linarith only [pair,mul_le_mul_of_nonneg_left hv ht,mul_le_mul_of_nonneg_left repair ht,
    mul_le_mul_of_nonneg_left add ht]

/-- An independent public type can be sampled even on the repair side
and then forgotten. Its entropy and that of the named list add exactly. -/
theorem mark_price {W I J : Type} [Fintype W] [Fintype I] [Fintype J]
    {q : Probe.Law W} {base : W → X} {ord : W → J ↪ Y}
    (hs : Listed q base ord) (e : I ↪ J) (p : Probe.Law Z) :
    Profile.entropy (joint p (fun _ => push q (Listed.ticket base ord e))) =
      Profile.entropy p + Profile.entropy (push q base) +
        logMarks (Fintype.card J) (Fintype.card I) := by
  rw [chain,avg_const,hs.entropy,Fintype.card_embedding_eq,logMarks,add_assoc]

/-- Each debt increment may use a different instrument for reading the
two graphs. The target laws alone have to agree from one step to the next. -/
theorem telescope (N b h n : ℕ) (k m : ℕ → ℕ) (types : ℕ → ℝ)
    (O R B : ℕ → ℕ → ℝ) (a a' cost : ℕ → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (h₁ : ∀ i < n, k i = m i+b) (h₂ : ∀ i < n, k (i+1) = m i+b+b)
    (pair : ∀ i < n, t * (∑ j ∈ range N, (R i j - B i j)) ≤ cost i)
    (repair : ∀ i < n, (N:ℝ) * (types (i+1) - types i + logMarks (k i) b) +
      (∑ j ∈ range N, O i j) ≤ (∑ j ∈ range N, R i j) + a i)
    (add : ∀ i < n, (∑ j ∈ range N, B i j) ≤ (∑ j ∈ range N, O (i+1) j) + a' i) :
    t * (debt N (k n) h (types n) (O n) - debt N (k 0) h (types 0) (O 0)) ≤
      ∑ i ∈ range n, (cost i + t * ((N:ℝ)*boundary (m i) b h + a i + a' i)) := by
  let f := fun i => debt N (k i) h (types i) (O i)
  change t * (f n - f 0) ≤ _
  rw [← sum_range_sub f n,mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hl := mem_range.mp hi
  have hr := repair i hl
  rw [h₁ i hl] at hr
  unfold f
  rw [h₁ i hl,h₂ i hl]
  exact debt_step N (m i) b h _ _ _ _ _ _ ht (pair i hl) hr (add i hl)

end Response.SATGraph
