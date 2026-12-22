module

public import TrueFourCycleForwardNamedPayment
@[expose] public section

/-! Dropping a bounded set of actual tainted assays never drops their
clock ordering. Their cost is one factor 1+2D per omitted test; the
full m! dated chamber is retained. No repair-ancestor label or clock
is introduced in this bound. -/
namespace JSP960.TrueFourCycle
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Eager
open JSP960.BookSingleSurvival.OffPathTiming JSP960.BookSingleSurvival.WitnessMass
open JSP960.BookSingleSurvival.OffPathEnvelope
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section

theorem paid_weight_omitted_cost (D : ℝ) (hD : 0≤D)
    {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    1≤ENNReal.ofReal (1+2*D)*weightENN D t := by
  unfold weightENN weight
  rw [←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  have ht0 : 0≤t := ht.1
  have hden : 0<1+2*D*t := by positivity
  rw [←div_eq_mul_inv]
  apply (le_div_iff₀ hden).mpr
  have h := mul_le_mul_of_nonneg_left ht.2 (show 0≤2*D by positivity)
  nlinarith

theorem forward_partial_product_omitted_budget
    {m : ℕ} (D : ℝ) (hD : 0≤D) (β : ℝ≥0∞) (hβ : 1≤β)
    (skip : Finset (Fin m)) (time : Fin m→ℝ) (ht : ∀ i,time i∈Icc (0:ℝ) 1)
    (mass : Fin m→ℝ≥0∞)
    (hKept : ∀ i,i∉skip → mass i≤β*weightENN D (time i))
    (hOmit : ∀ i∈skip,mass i≤1) :
    (∏ i,mass i) ≤ (β^m*(ENNReal.ofReal (1+2*D))^skip.card) *
      ∏ i,weightENN D (time i) := by
  classical
  let K := ENNReal.ofReal (1+2*D)
  let q (i : Fin m) := if i∈skip then K else 1
  have hSafe (i : Fin m) : mass i≤(β*q i)*weightENN D (time i) := by
    by_cases hi : i∈skip
    · have h := paid_weight_omitted_cost D hD (ht i)
      have h1 : K*weightENN D (time i)≤β*(K*weightENN D (time i)) := by
        simpa only [one_mul] using mul_le_mul_left hβ (K*weightENN D (time i))
      simpa only [q,ite_eq_left hi,mul_assoc] using (hOmit i hi).trans (h.trans h1)
    · simpa [q,hi] using hKept i hi
  apply (Finset.prod_le_prod (fun i _ => hSafe i)).trans_eq
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin]
  congr 2
  unfold q
  rw [←Finset.prod_filter]
  rw [show (Finset.univ : Finset (Fin m)).filter (fun i => i∈skip)=skip by ext i; simp]
  exact Finset.prod_const _

theorem forward_partial_named_clock_payment
    {I : Type*} [Fintype I] {m : ℕ}
    {A : Fin m→Type*} [∀ i,Fintype (A i)] [DecidableEq (Σ i,A i)]
    (key : (Σ _ : Fin 1,Fin m) ↪ I)
    (skip : Finset (Fin m))
    (children : (i : Fin m)→A i→List (A i))
    (roots : (i : Fin m)→List (A i)) (depth : Fin m→ℕ)
    (kind : (Σ i,A i)→freeIndices key)
    (cert : Set (I→ℝ))
    (hNec : ∀ x∈cert,
      let y := physicalReplay (fun _ : Fin 1 => m) key x
      StrictMono (y.1 0) ∧ (∀ i,y.1 0 i∈Icc (0:ℝ) 1) ∧
      certifiedFiber
        (fun j (z : CoreTimeArray (fun _ : Fin 1 => m) × (freeIndices key→ℝ)) =>
          (Eager.scanner (children j) (depth j) (z.1 0 j) (roots j)).run
            (fun a => z.2 (kind ⟨j,a⟩))) kind y)
    (D : ℝ) (hD : 0<D) (β : ℝ≥0∞) (hβ : 1≤β)
    (hPriv : ∀ i,i∉skip → ∀ t∈Icc (0:ℝ) 1,
      PriorityClockLaw.clockMeasure clockMeasure {x : A i→ℝ |
        ((Eager.scanner (children i) (depth i) t (roots i)).run x).2=true}≤β*weightENN D t) :
    PriorityClockLaw.clockMeasure clockMeasure cert≤
      (β^m*(ENNReal.ofReal (1+2*D))^skip.card) *
        (ENNReal.ofReal (timeBudget D))^m*((m.factorial : ℝ≥0∞)⁻¹) := by
  let : NullSingletonClass clockMeasure := by unfold clockMeasure; infer_instance
  have hm := physical_fixed_certificate_upper_on (fun _ : Fin 1 => m) key clockMeasure
    children roots depth (fun i u => u 0 i)
    (fun i => (measurable_pi_apply i).comp (measurable_pi_apply (0 : Fin 1)))
    kind (Icc (0:ℝ) 1) measurableSet_Icc cert
    (by
      intro x hx y
      obtain ⟨hS,hU,hC⟩ := hNec x hx
      exact ⟨fun j => (Subsingleton.elim (0 : Fin 1) j) ▸ hS,
        fun j i => (Subsingleton.elim (0 : Fin 1) j) ▸ hU i,hC⟩)
    (β^m*(ENNReal.ofReal (1+2*D))^skip.card) (weightENN D) (weightENN_measurable D)
    (by rw [weighted_clock_mass hD,←weightLaw_univ hD]; exact (weightLaw_univ_pos hD).ne')
    (by rw [weighted_clock_mass hD]; exact ENNReal.ofReal_lt_top)
    (by
      intro u _ ht
      simp only [Fin.prod_univ_one]
      apply forward_partial_product_omitted_budget D hD.le β hβ skip (u 0) (ht 0)
      · intro i hi
        exact hPriv i hi _ (ht 0 i)
      · intro i _
        unfold PriorityClockLaw.clockMeasure
        exact prob_le_one)
  simpa only [Fin.prod_univ_one,weighted_clock_mass hD,mul_assoc] using hm

end
end JSP960.TrueFourCycle
