module

public import IndependentWeights
@[expose] public section

/-!
# Complete rectangles on disjoint sets of sites

The sets may interlace. An edge is always stored at its increasing
orientation, including when its larger endpoint is in the first set.
-/

namespace QuantitativeChain
open MeasureTheory Real FiniteField GaussianFloor SpinChain
noncomputable section

variable {L : ℕ} {A B : Finset (Fin L)}

def block (A : Finset (Fin L)) (z : Spin L × Spin L) :=
  (A.card : ℝ)⁻¹ * ∑ i ∈ A, site z i

def crossEdge (A B : Finset (Fin L)) (i j : Fin L) :=
  i < j ∧ ((i ∈ A ∧ j ∈ B) ∨ (j ∈ A ∧ i ∈ B))

instance edgeDec (A B : Finset (Fin L)) (i j : Fin L) : Decidable (crossEdge A B i j) := by
  unfold crossEdge
  infer_instance

private theorem selected (A : Finset (Fin L)) (f : Fin L → ℝ) :
    (∑ i, if i ∈ A then f i else 0) = ∑ i ∈ A, f i := by
  rw [← Finset.sum_filter]
  simp

theorem cross_sum (hd : Disjoint A B) (f : Fin L → Fin L → ℝ)
    (hs : ∀ i j, f i j = f j i) :
    (∑ i, ∑ j, if crossEdge A B i j then f i j else 0) =
      ∑ i ∈ A, ∑ j ∈ B, f i j := by
  let F (i j : Fin L) := if i ∈ A then (if j ∈ B then f i j else 0) else 0
  let G (i j : Fin L) := if i < j then F i j else 0
  let H (i j : Fin L) := if j < i then F i j else 0
  have h₁ (i j : Fin L) : (if crossEdge A B i j then f i j else 0) = G i j + H j i := by
    by_cases hl : i < j
    · by_cases hi : i ∈ A
      · have hn : i ∉ B := Finset.disjoint_left.mp hd hi
        simp [G,H,F,crossEdge,hl,hi,hn]
      · simp only [G,H,F,crossEdge,hl,hi]
        by_cases hj : j ∈ A <;> simp [hj,hs j i]
    · simp [G,H,crossEdge,hl]
  have h₂ (i j : Fin L) : G i j + H i j = F i j := by
    rcases lt_trichotomy i j with h | h | h
    · simp [G,H,h,not_lt.mpr h.le]
    · subst j
      by_cases hi : i ∈ A
      · simp [G,H,F,hi,Finset.disjoint_left.mp hd hi]
      · simp [G,H,F,hi]
    · simp [G,H,h,not_lt.mpr h.le]
  simp_rw [h₁,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => H j i), ← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_add_distrib, h₂]
  rw [← selected A]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ A
  · simpa only [F,ite_eq_left hi] using selected B (f i)
  · simp [F,hi]

def tensor (A B : Finset (Fin L)) (x : Spin L) (e : Edge L) :=
  if crossEdge A B e.1 e.2 then
    bond x e / √((A.card : ℝ) * B.card) else 0

theorem tensor_q (hd : Disjoint A B) (x y : Spin L) :
    q (tensor A B) x y = block A (x,y) * block B (x,y) := by
  let c := √((A.card : ℝ)*B.card)
  let f (i j : Fin L) := site (x,y) i * site (x,y) j / c^2
  have hs (i j : Fin L) : f i j = f j i := by unfold f; rw [mul_comm]
  calc
    _ = ∑ i, ∑ j, if crossEdge A B i j then f i j else 0 := by
      rw [q,Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      dsimp only [tensor,bond,f,site,c]
      split <;> ring
    _ = _ := by
      rw [cross_sum hd f hs]
      unfold f c block
      simp_rw [← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [sq_sqrt (by positivity)]
      ring

theorem tensor_unit (hd : Disjoint A B) (ha : A.Nonempty) (hb : B.Nonempty)
    (x : Spin L) : ∑ e, tensor A B x e ^ 2 = 1 := by
  have hh (S : Finset (Fin L)) (hS : S.Nonempty) : block S (x,x) = 1 := by
    have hs (i : ℕ) : site (x,x) i = 1 := by
      change sign x i * sign x i = 1
      rw [← sq, ← sq_abs, abs_sign, one_pow]
    have hp : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hS
    simp [block,hs,hp.ne']
  simp only [sq]
  change q (tensor A B) x x = 1
  rw [tensor_q hd, hh A ha, hh B hb, one_mul]

def inside (A B : Finset (Fin L)) (k N : ℕ) :=
  ∀ i ∈ A ∪ B, k ≤ i.val ∧ i.val < k+N

variable {β σ : ℝ} {k N : ℕ}

private theorem fits (periodic : Bool) (hb : 0 < β) (hσ : 0 ≤ σ)
    (hi : inside A B k N) (e : Edge L) :
    (if crossEdge A B e.1 e.2 then β * (N:ℝ)^(-σ) else 0)^2 ≤
      amplitude periodic β σ e ^ 2 := by
  by_cases h : crossEdge A B e.1 e.2
  · have h₁ : e.1 ∈ A ∪ B := Finset.mem_union.mpr
      (h.2.elim (fun h' => Or.inl h'.1) (fun h' => Or.inr h'.2))
    have h₂ : e.2 ∈ A ∪ B := Finset.mem_union.mpr
      (h.2.elim (fun h' => Or.inr h'.2) (fun h' => Or.inl h'.1))
    have hd := SpinChain.dist_le periodic e (hi _ h₁).1 (hi _ h₂).2 h.1
    have hx : (0:ℝ) < SpinChain.dist periodic e := by exact_mod_cast hd.1
    have hy : (SpinChain.dist periodic e : ℝ) ≤ N := by
      exact_mod_cast (hd.2.trans (by omega : k+N-k ≤ N))
    rw [ite_eq_left h, amplitude, ite_eq_left h.1]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hx hy (neg_nonpos.mpr hσ)) hb.le) 2
  · simp [h,sq_nonneg]

theorem cross (periodic : Bool) (hb : 0 < β) (hσ : 0 ≤ σ)
    (ha : A.Nonempty) (hb' : B.Nonempty) (hd : Disjoint A B) (hi : inside A B k N)
    (p : Spin L → ℝ) (hp : ∀ x, 0 ≤ p x) (hn : ∑ x, p x ≠ 0) :
    expect periodic β σ p (fun z => max (-(block A z * block B z)) 0) ≤
      Scales.D (β * (N:ℝ)^(-σ) * √((A.card : ℝ) * B.card)) := by
  have he : (fun z => max (-(block A z * block B z)) 0) = negQ (tensor A B) := by
    funext z
    rw [negQ,tensor_q hd]
  have hA : 0 < (A.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr ha
  have hB : 0 < (B.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hb'
  obtain ⟨i,hi'⟩ := ha
  have hj := hi i (Finset.mem_union.mpr (Or.inl hi'))
  have hN : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  rw [he]
  refine extract LocalField.positive hp hn (fits periodic hb hσ hi) ?_
    (fun x => (tensor_unit hd ⟨i,hi'⟩ hb' x).le) (by positivity)
  intro x e
  have hs : 0 < √((A.card:ℝ)*B.card) := by positivity
  unfold tensor
  split
  · field_simp
  · ring

theorem cross_independent (periodic : Bool) (hb : 0 < β) (hσ : 0 ≤ σ)
    (ha : A.Nonempty) (hb' : B.Nonempty) (hd : Disjoint A B) (hi : inside A B k N)
    {S : Type*} [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]
    (p : S → Spin L → ℝ) (hp : ∀ x, Measurable (fun ω => p ω x))
    (hn : ∀ᵐ ω ∂μ, (∀ x, 0 ≤ p ω x) ∧ ∑ x, p ω x ≠ 0) :
    (∫ ω, expect periodic β σ (p ω) (fun z => max (-(block A z * block B z)) 0) ∂μ) ≤
      Scales.D (β * (N:ℝ)^(-σ) * √((A.card : ℝ) * B.card)) := by
  let : MeasurableSpace (Spin L) := ⊤
  let : MeasurableSingletonClass (Spin L) := ⟨fun _ => trivial⟩
  let f := fun z => max (-(block A z * block B z)) 0
  let D := Scales.D (β * (N:ℝ)^(-σ) * √((A.card : ℝ) * B.card))
  have hu := hn.mono fun ω hω => cross periodic hb hσ ha hb' hd hi (p ω) hω.1 hω.2
  have hj : Integrable (fun ω => expect periodic β σ (p ω) f) μ := by
    refine Integrable.of_bound (expect_measurable periodic β σ hp f).aestronglyMeasurable D ?_
    filter_upwards [hn,hu] with ω hω hle
    have hh : 0 ≤ expect periodic β σ (p ω) f := by
      obtain ⟨ν,_,htest⟩ := replica_law hω.1 hω.2 bond (amplitude periodic β σ)
      unfold expect
      rw [← htest]
      exact integral_nonneg fun _ => le_max_right _ _
    rw [Real.norm_eq_abs, abs_of_nonneg hh]
    exact hle
  exact (integral_mono_ae hj (integrable_const D) hu).trans_eq (by simp [D])

end
end QuantitativeChain
