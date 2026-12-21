module

public import BookJointSurvivalClosedMass
public import BookJointSurvivalAnneal
@[expose] public section

/-! Anneal finite prefix randomness against original continuous iid
suffix clocks. The prefix support price is paid once for each fixed
numeric certificate, with no division by a survival event. -/

namespace JSP960.BookJointSurvival
open JSP960.CodegreeMomentAssembly MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable def mixedClockMass {H : Type*} {X : H → Type*} [∀ h, MeasurableSpace (X h)]
    (prefixes : OutcomeLaw H) (clock : (h : H) → Measure (X h)) (A : (h : H) → Set (X h)) : ℝ :=
  ∑ h ∈ prefixes.outcomes, prefixes.weight h * (clock h (A h)).toReal

theorem mixed_clock_cover {H : Type*} {X : H → Type*} [∀ h, MeasurableSpace (X h)]
    {J : Type*} [Fintype J]
    (prefixes : OutcomeLaw H) (clock : (h : H) → Measure (X h))
    (hFinite : ∀ h, IsFiniteMeasure (clock h))
    (A : (h : H) → Set (X h)) (covered : J → (h : H) → Set (X h))
    (ok : J → H → Bool) (upper : J → ℝ)
    (hCover : ∀ h ∈ prefixes.outcomes, ∀ x ∈ A h, ∃ c, x ∈ covered c h)
    (hSupport : ∀ c h, ∀ x ∈ covered c h, ok c h = true)
    (hBound : ∀ c h, h ∈ prefixes.outcomes → ok c h = true → (clock h (covered c h)).toReal ≤ upper c) :
    mixedClockMass prefixes clock A ≤ ∑ c, prob prefixes (ok c) * upper c := by
  classical
  unfold mixedClockMass prob
  have hOne (h : H) (hh : h ∈ prefixes.outcomes) :
      (clock h (A h)).toReal ≤ ∑ c, bit (ok c h)*upper c := by
    have hMass := (measure_mono (show A h ⊆ ⋃ c, covered c h from by
      intro x hx
      rcases hCover h hh x hx with ⟨c,hc⟩
      exact mem_iUnion.mpr ⟨c,hc⟩)).trans (measure_iUnion_fintype_le (clock h) (fun c => covered c h))
    let : IsFiniteMeasure (clock h) := hFinite h
    have hFin : (∑ c, clock h (covered c h)) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr (fun c _ => measure_ne_top _ _)
    have hToReal := ENNReal.toReal_mono hFin hMass
    rw [ENNReal.toReal_sum (fun c _ => measure_ne_top _ _)] at hToReal
    apply hToReal.trans
    refine Finset.sum_le_sum fun c _ => ?_
    cases hc : ok c h
    · have hEmpty : covered c h = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx
        simpa [hc] using hSupport c h x hx
      simp [hEmpty,bit]
    · simpa [bit,hc] using hBound c h hh hc
  calc
    _ ≤ ∑ h ∈ prefixes.outcomes, prefixes.weight h * (∑ c, bit (ok c h)*upper c) :=
      Finset.sum_le_sum (fun h hh => mul_le_mul_of_nonneg_left (hOne h hh) (prefixes.weight_nonneg h hh))
    _ = _ := by
      simp only [Finset.mul_sum,Finset.sum_mul,mul_assoc]
      exact Finset.sum_comm

/-- Conditional per-code cost times an unconditional stopped-spread
bound for its prescribed support. Supports need not be the same
between distinct codes. -/
theorem mixed_clock_cover_uniform {H : Type*} {X : H → Type*} [∀ h, MeasurableSpace (X h)]
    {J : Type*} [Fintype J]
    (prefixes : OutcomeLaw H) (clock : (h : H) → Measure (X h))
    (hFinite : ∀ h, IsFiniteMeasure (clock h))
    (A : (h : H) → Set (X h)) (covered : J → (h : H) → Set (X h))
    (ok : J → H → Bool) {U V : ℝ} (hU : 0 ≤ U)
    (hCover : ∀ h ∈ prefixes.outcomes, ∀ x ∈ A h, ∃ c, x ∈ covered c h)
    (hSupport : ∀ c h, ∀ x ∈ covered c h, ok c h = true)
    (hBound : ∀ c h, h ∈ prefixes.outcomes → ok c h = true → (clock h (covered c h)).toReal ≤ U)
    (hSpread : ∀ c, prob prefixes (ok c) ≤ V) :
    mixedClockMass prefixes clock A ≤ (Fintype.card J : ℝ)*V*U := by
  have hh := mixed_clock_cover prefixes clock hFinite A covered ok (fun _ => U)
    hCover hSupport hBound
  calc
    _ ≤ _ := hh
    _ ≤ ∑ _ : J, V*U := Finset.sum_le_sum (fun c _ => mul_le_mul_of_nonneg_right (hSpread c) hU)
    _ = _ := by simp [mul_assoc]

theorem numeric_entropy_polynomial_le (n r b j c : ℕ) :
    Fintype.card (NumericShapeCode n r b j c) ≤
      (27^3*n)^b * (27^c * (2*(r+b+j+1))^(2*c+2))^j := by
  rw [numeric_shape_code_card,pow_add]
  have hR1 : r+j+1 ≤ 2*(r+b+j+1) := by omega
  have hR2 : 2*r+b ≤ 2*(r+b+j+1) := by omega
  have hR3 : r+2*b+j+1 ≤ 2*(r+b+j+1) := by omega
  let T := 2*(r+b+j+1)
  calc
    _ ≤ 27^(3*b) * 27^(c*j) * n^b * T^(c*j) * T^(2*j) * T^(c*j) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hR1 _))
        (Nat.pow_le_pow_left hR2 _)) (Nat.pow_le_pow_left hR3 _)
    _ = 27^(3*b) * 27^(c*j) * n^b * (T^(c*j)*T^(2*j)*T^(c*j)) := by ring
    _ = _ := by
      have hPow : T^(c*j)*T^(2*j)*T^(c*j) = (T^(2*c+2))^j := by
        rw [← pow_add,← pow_add,← pow_mul]
        congr 1
        ring
      change _ = (27^3*n)^b * (27^c * T^(2*c+2))^j
      rw [hPow,mul_pow (27^3) n b,mul_pow (27^c) (T^(2*c+2)) j,← pow_mul 27 3 b,← pow_mul 27 c j]
      ring

end JSP960.BookJointSurvival
