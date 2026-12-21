module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Perm
@[expose] public section

namespace JSP960.PriorityClockLaw
open MeasureTheory Set
open scoped BigOperators ENNReal

variable {I : Type*} [Fintype I]
variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

/-- Independent clocks with common law `μ`. -/
noncomputable def clockMeasure : Measure (I → ℝ) := Measure.pi fun _ => μ

theorem exchangeable (e : Equiv.Perm I) :
    MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : I => ℝ) e)
      (clockMeasure μ) (clockMeasure μ) :=
  measurePreserving_piCongrLeft (fun _ : I => μ) e

theorem tie_null [NullSingletonClass μ] {i j : I} (hij : i ≠ j) :
    clockMeasure μ {x : I → ℝ | x i = x j} = 0 := by
  classical
  let A := {k : I // k = i}
  let B := {k : I // ¬ k = i}
  let : Fintype A := Subtype.fintype (· = i)
  let : Fintype B := Subtype.fintype (· ≠ i)
  let ii : A := ⟨i, rfl⟩
  let jj : B := ⟨j, Ne.symm hij⟩
  let S : Set ((A → ℝ) × (B → ℝ)) := {z | z.1 ii = z.2 jj}
  have hs : MeasurableSet S := measurableSet_eq_fun
    ((measurable_pi_apply ii).comp measurable_fst)
    ((measurable_pi_apply jj).comp measurable_snd)
  have hm := measurePreserving_piEquivPiSubtypeProd (fun _ : I => μ) (· = i)
  have hzero :
      ((Measure.pi (fun _ : A => μ)).prod (Measure.pi (fun _ : B => μ))) S = 0 := by
    apply Measure.measure_prod_null_of_ae_null hs
    apply Filter.Eventually.of_forall
    intro a
    change Measure.pi (fun _ : B => μ) (Prod.mk a ⁻¹' S) = 0
    have hset : Prod.mk a ⁻¹' S = (fun b : B → ℝ => b jj) ⁻¹' ({a ii} : Set ℝ) := by
      ext b
      exact eq_comm
    rw [hset]
    apply Measure.pi_eval_preimage_null
    exact measure_singleton (a ii)
  exact (hm.measure_preimage hs.nullMeasurableSet).trans hzero

theorem ae_injective [NullSingletonClass μ] :
    ∀ᵐ x : I → ℝ ∂clockMeasure μ, Function.Injective x := by
  change ∀ᵐ x : I → ℝ ∂clockMeasure μ, ∀ i j : I, x i = x j → i = j
  classical
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro j
  by_cases hij : i = j
  · exact Filter.Eventually.of_forall fun _ _ => hij
  · have h : ∀ᵐ x : I → ℝ ∂clockMeasure μ, x i ≠ x j := by
      rw [ae_iff]
      simpa using tie_null μ hij
    exact h.mono fun _ hx hxy => (hx hxy).elim

/-- One strict ranking chamber. Every ordering lists all labels once. -/
def chamber {n : ℕ} (e : Fin n ≃ I) : Set (I → ℝ) :=
  {x | StrictMono (x ∘ e)}

omit [Fintype I] in
theorem measurable_chamber {n : ℕ} (e : Fin n ≃ I) : MeasurableSet (chamber e) := by
  classical
  simp only [chamber, StrictMono, Function.comp_apply, Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    (MeasurableSet.iInter fun _ : i < j =>
      measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _))

theorem chamber_equal {n : ℕ} (e f : Fin n ≃ I) :
    clockMeasure μ (chamber e) = clockMeasure μ (chamber f) := by
  let p := f.symm.trans e
  have h := (exchangeable μ p).measure_preimage (measurable_chamber e).nullMeasurableSet
  have hpre : (MeasurableEquiv.piCongrLeft (fun _ : I => ℝ) p) ⁻¹' chamber e = chamber f := by
    ext x
    simp [chamber, p, Function.comp_def, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  rw [hpre] at h
  exact h.symm


omit [Fintype I] in
theorem injective_of_chamber {n : ℕ} {e : Fin n ≃ I} {x : I → ℝ}
    (hx : x ∈ chamber e) : Function.Injective x := by
  intro i j h
  apply e.symm.injective
  have hw : StrictMono (x ∘ e) := hx
  apply hw.injective
  simpa using h

theorem exists_chamber {x : I → ℝ} (hx : Function.Injective x) :
    ∃ e : Fin (Fintype.card I) ≃ I, x ∈ chamber e := by
  let : LinearOrder I := LinearOrder.lift' x hx
  let e := Fintype.orderIsoFinOfCardEq I rfl
  exact ⟨e.toEquiv, e.strictMono⟩

omit [Fintype I] in
theorem chamber_unique {n : ℕ} {e f : Fin n ≃ I} {x : I → ℝ}
    (he : x ∈ chamber e) (hf : x ∈ chamber f) : e = f := by
  have hE : StrictMono (x ∘ e) := he
  have hF : StrictMono (x ∘ f) := hf
  let g : Equiv.Perm (Fin n) := e.trans f.symm
  have hg : StrictMono g := by
    intro i j hij
    apply hF.lt_iff_lt.mp
    simpa [g] using hE hij
  ext i
  have hu : g i ≤ i := hg.dual.le_apply (x := OrderDual.toDual i)
  have hi : g i = i := le_antisymm hu (hg.le_apply (x := i))
  have hj := congrArg f hi
  simpa [g] using hj

/-- The mutually exclusive ranking chambers cover all tie-free arrays. -/
theorem chamber_partition {n : ℕ} (e : Fin n ≃ I) :
    (⋃ f : Fin n ≃ I, chamber f) = {x | Function.Injective x} := by
  classical
  ext x
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨f,hf⟩
    exact injective_of_chamber hf
  · intro hx
    have hc : n = Fintype.card I := by simpa using Fintype.card_congr e
    subst n
    exact exists_chamber hx

/-- Any particular ranking of the independent atomless clocks has mass
    exactly the reciprocal factorial of the number of clocks. -/
theorem uniform_rank [NullSingletonClass μ] {n : ℕ} (e : Fin n ≃ I) :
    clockMeasure μ (chamber e) = (n.factorial : ℝ≥0∞)⁻¹ := by
  classical
  have hcover : clockMeasure μ (⋃ f : Fin n ≃ I, chamber f) = 1 := by
    rw [chamber_partition e]
    have h : {x : I → ℝ | Function.Injective x} =ᵐ[clockMeasure μ] Set.univ :=
      (ae_injective μ).mono fun _ hx => iff_true_intro hx
    rw [measure_congr h, clockMeasure, measure_univ]
  have hd : Pairwise (fun (e f : Fin n ≃ I) => Disjoint (chamber e) (chamber f)) := by
    intro f g hfg
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hfg (chamber_unique hx hy)
  rw [measure_iUnion hd (fun f => measurable_chamber f), tsum_fintype] at hcover
  simp_rw [chamber_equal μ _ e] at hcover
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_equiv e, Fintype.card_fin,
      nsmul_eq_mul] at hcover
  have hn : (n.factorial : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.factorial_ne_zero n)
  have hnt : (n.factorial : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  calc
    clockMeasure μ (chamber e) =
        (n.factorial : ℝ≥0∞)⁻¹ * ((n.factorial : ℝ≥0∞) * clockMeasure μ (chamber e)) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hn hnt, one_mul]
    _ = _ := by rw [hcover, mul_one]


/-- The event of any specified collection of allowable orderings. -/
def rankingEvent {n : ℕ} (S : Finset (Fin n ≃ I)) : Set (I → ℝ) :=
  ⋃ e : S, chamber e.val

/-- Uniformity holds for arbitrary discrete events, in particular the
    inverse image of an accepted-history event under a deterministic scan. -/
theorem measure_rankingEvent [NullSingletonClass μ] {n : ℕ} (S : Finset (Fin n ≃ I)) :
    clockMeasure μ (rankingEvent S) = (S.card : ℝ≥0∞) * (n.factorial : ℝ≥0∞)⁻¹ := by
  classical
  have hd : Pairwise (fun (e f : S) => Disjoint (chamber e.val) (chamber f.val)) := by
    intro e f hef
    refine Set.disjoint_left.mpr fun _ hx hy => hef ?_
    exact Subtype.ext (chamber_unique hx hy)
  rw [rankingEvent, measure_iUnion hd (fun e => measurable_chamber e.val), tsum_fintype]
  simp only [uniform_rank, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]

end JSP960.PriorityClockLaw
