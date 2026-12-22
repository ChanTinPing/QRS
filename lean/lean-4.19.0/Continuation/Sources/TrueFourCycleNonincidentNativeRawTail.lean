module

public import TrueFourCycleNonincidentNativeRankTail
public import TrueFourCycleNativeTerminalRawFailure
public import TrueFourCycleNativeTerminalRate
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.RealRankBridge
open JSP960.BookPrivateCavity JSP960.BookJointSurvival MeasureTheory Set Filter
open scoped ENNReal Classical
open JSP960.BookJointSurvival.Timeline
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem ae_fill_off_one_injective_unit {I : Type*} [Fintype I] (off : I) :
    ∀ᵐ x : ClockWithout off→ℝ ∂PriorityClockLaw.clockMeasure clockMeasure,
      Function.Injective (fillOffClock off 1 x) ∧
      ∀ a,fillOffClock off 1 x a∈Icc (0:ℝ) 1 := by
  classical
  let : NullSingletonClass clockMeasure := by unfold clockMeasure; infer_instance
  filter_upwards [PriorityClockLaw.ae_injective (I:=ClockWithout off) clockMeasure,
    iid_clocks_below_one (I:=ClockWithout off),iid_clock_coordinates_unit (I:=ClockWithout off)]
    with x hI hLt hUnit
  constructor
  · intro a b he
    by_cases ha : a=off
    · subst a
      by_cases hb : b=off
      · exact hb.symm
      · have hx := hLt ⟨b,hb⟩
        simp [fillOffClock,hb] at he
        linarith
    · by_cases hb : b=off
      · subst b
        have hx := hLt ⟨a,ha⟩
        simp [fillOffClock,ha] at he
        linarith
      · have hh : x ⟨a,ha⟩=x ⟨b,hb⟩ := by simpa [fillOffClock,ha,hb] using he
        exact congrArg Subtype.val (hI hh)
  · intro a
    by_cases ha : a=off
    · simp [fillOffClock,ha]
    · simpa [fillOffClock,ha] using Ioc_subset_Icc_self (hUnit ⟨a,ha⟩)

theorem native_off_clock_gate_failure_rank_cost {os : List Offer}
    (pivot : OfferType os) (k row : ℕ) (hk : 0<k) (hr : 0<row)
    (hRows : ∀ e,(incidence os.toFinset e).card≤row) :
    ((PriorityClockLaw.clockMeasure clockMeasure)
      {x : ClockWithout (pivot,false)→ℝ |
        ¬nativeTerminalClockGate k (fillOffClock (pivot,false) 1 x)}).toReal ≤
      (Fintype.card (OfferType os×Bool):ℝ)*
        ((2*(os.toFinset.card:ℝ))*(6*(row:ℝ))^k/(k.factorial:ℝ)) := by
  classical
  let off := (pivot,false)
  let Bad : Set (OfferType os×Bool→ℝ) :=
    {x | ∃ pick : Offer→Fin 2,rawOfferWalkWithin os.toFinset
        (rawReplicaPriority os (nativeFin2Tape x) pick) k}
  have hI : ∀ᵐ x : ClockWithout off→ℝ ∂PriorityClockLaw.clockMeasure clockMeasure,
      Function.Injective (fillOffClock off 1 x) ∧
      ∀ a,fillOffClock off 1 x a∈Icc (0:ℝ) 1 := by
    convert ae_fill_off_one_injective_unit off using 1
    congr 3
    exact Subsingleton.elim _ _
  have hA : {x : ClockWithout off→ℝ | ¬nativeTerminalClockGate k (fillOffClock off 1 x)}
      ≤ᵐ[PriorityClockLaw.clockMeasure clockMeasure] (fillOffClock off 1) ⁻¹' Bad := by
    filter_upwards [hI] with x hx
    intro h
    simpa only [not_not] using! not_forall.mp (fun all=>h ⟨hx.1,hx.2,all⟩)
  have hRank : ∀ (l : ℕ) (q : Fin l≃(OfferType os×Bool)) x y,
      x∈PriorityClockLaw.chamber q → y∈PriorityClockLaw.chamber q →
      (∀ a,x a≤1) → (∀ a,y a≤1) → x∈Bad → y∈Bad := by
    intro l q x y hx hy _ _ hBad
    let q' := q.trans (nativeBoolToFin2 (os:=os))
    have hx' : nativeFin2Tape x∈PriorityClockLaw.chamber q' := by
      simpa [nativeFin2Tape_eq_rank_coordinate,PriorityClockLaw.chamber,q',Function.comp_def] using hx
    have hy' : nativeFin2Tape y∈PriorityClockLaw.chamber q' := by
      simpa [nativeFin2Tape_eq_rank_coordinate,PriorityClockLaw.chamber,q',Function.comp_def] using hy
    obtain ⟨pick,hPick⟩ := hBad
    exact ⟨pick,(raw_replica_walk_same_chamber q' _ _ hx' hy' pick).mp hPick⟩
  have hBound : PriorityClockLaw.clockMeasure clockMeasure ((fillOffClock off 1) ⁻¹' Bad) ≤
      (Fintype.card (OfferType os×Bool):ℝ≥0∞)*PriorityClockLaw.clockMeasure clockMeasure Bad := by
    convert literal_off_one_rare_mass off Bad hRank using 1
    congr 2
    exact Subsingleton.elim _ _
  have hP := (measure_mono_ae hA).trans hBound
  have hμ : PriorityClockLaw.clockMeasure clockMeasure Bad≠⊤ := by
    unfold PriorityClockLaw.clockMeasure
    exact measure_ne_top _ _
  have ht : (Fintype.card (OfferType os×Bool):ℝ≥0∞)*PriorityClockLaw.clockMeasure clockMeasure Bad≠⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hμ
  have hT := ENNReal.toReal_mono ht hP
  rw [ENNReal.toReal_mul,ENNReal.toReal_natCast] at hT
  refine hT.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hIncl : Bad⊆{r | ¬nativeTerminalClockGate k r} := by
    rintro r ⟨pick,hp⟩ hr'
    exact hr'.2.2 pick hp
  exact (ENNReal.toReal_mono (by unfold PriorityClockLaw.clockMeasure; exact measure_ne_top _ _) (measure_mono hIncl)).trans
    (native_terminal_clock_gate_failure os k row hk hr hRows)

theorem eventually_native_masked_raw_gate_off_cost :
    ∀ᶠ n : ℕ in atTop, ∀ (os : List Offer) (pivot : OfferType os),
      os.toFinset.card≤n^3 →
      (∀ e,(incidence os.toFinset e).card≤sharedUpperRows n) →
      ((PriorityClockLaw.clockMeasure clockMeasure)
        {x : ClockWithout (pivot,false)→ℝ |
          ¬nativeTerminalClockGate (nativeTerminalDepth n) (fillOffClock (pivot,false) 1 x)}).toReal≤
        4*(n:ℝ)^(-20:ℝ) := by
  filter_upwards [eventually_native_terminal_raw_after_candidates 23,native_terminal_integer_bounds,
    eventually_ge_atTop (1:ℕ)] with n hRaw hInt hn
  intro os pivot hCard hRows
  obtain ⟨_,_,hk,hr,_,_⟩ := hInt
  have hN : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hC : (os.toFinset.card:ℝ)≤(n:ℝ)^3 := by exact_mod_cast hCard
  have hTypes : (Fintype.card (OfferType os×Bool):ℝ)≤2*(n:ℝ)^3 := by
    rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_coe,Nat.cast_mul]
    norm_num
    linarith
  let Z : ℝ := (6*(sharedUpperRows n:ℝ))^(nativeTerminalDepth n)/
    ((nativeTerminalDepth n).factorial:ℝ)
  have hZ : 0≤Z := by dsimp [Z]; positivity
  calc
    _ ≤ (Fintype.card (OfferType os×Bool):ℝ)*((2*(os.toFinset.card:ℝ))*Z) := by
      simpa [Z,mul_div_assoc] using native_off_clock_gate_failure_rank_cost pivot _ _ hk hr hRows
    _ ≤ (2*(n:ℝ)^3)*(2*((n:ℝ)^3*Z)) := by rw [mul_assoc 2 (os.toFinset.card:ℝ) Z]; gcongr
    _ ≤ (2*(n:ℝ)^3)*(2*(n:ℝ)^(-23:ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left hRaw (by norm_num)
    _ = _ := by
      rw [←Real.rpow_natCast (n:ℝ) 3,show ((3:ℕ):ℝ) = 3 by norm_num]
      calc
        _ = 4*((n:ℝ)^(3:ℝ)*(n:ℝ)^(-23:ℝ)) := by ring
        _ = _ := by rw [←Real.rpow_add hN]; norm_num

end
end JSP960.TrueFourCycle
