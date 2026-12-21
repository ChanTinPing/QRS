module

public import TrueFourCycleForwardEnumeration
public import BookSingleSurvivalOffPathTiming
public import Mathlib.MeasureTheory.Measure.Real
@[expose] public section

/-! Sum the true clean paired certificates without a factorial loss
from the ordering word. All addresses are in a fixed host catalogue.
This is only the zero-extra contribution; it does not condition the
future law on the clean event. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open JSP960.BookSingleSurvival.OffPathTiming JSP960.BookSingleSurvival.WitnessMass
open MeasureTheory Set
open scoped BigOperators
noncomputable section

theorem clean_forward_summed_mass
    {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν]
    (offers : Finset Offer) (pivot : Offer)
    (B cap : ℕ) (hRows : ∀ e,(incidence offers e).card≤B)
    (cert : List (ForwardArm×Offer)→Set X)
    (s : ℝ) (hs : 0≤s)
    (hCert : ∀ n≤cap,∀ w∈forwardWordChoices offers n (pivot,pivot),
      (ν (cert w)).toReal≤s^n/(n.factorial:ℝ)) :
    (∑ n∈Finset.range (cap+1),∑ w∈forwardWordChoices offers n (pivot,pivot),
      (ν (cert w)).toReal)≤Real.exp (9*(B:ℝ)*s) := by
  classical
  let W := fun n => forwardWordChoices offers n (pivot,pivot)
  have hWord (n : ℕ) (hn : n∈Finset.range (cap+1)) :
      ∑ w∈W n,(ν (cert w)).toReal≤(9*(B:ℝ)*s)^n/(n.factorial:ℝ) := by
    have hn' : n≤cap := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
    calc
      _ ≤ ∑ _∈W n,s^n/(n.factorial:ℝ) := Finset.sum_le_sum (fun w hw => hCert n hn' w hw)
      _ = ((W n).card:ℝ)*(s^n/(n.factorial:ℝ)) := by simp
      _ ≤ (9*(B:ℝ))^n*(s^n/(n.factorial:ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast forwardWordChoices_card offers B hRows n (pivot,pivot)
      _ = _ := by rw [mul_pow]; ring
  exact (Finset.sum_le_sum hWord).trans (Real.sum_le_exp_of_nonneg (by positivity) _)


theorem clean_forward_union_mass
    {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν]
    (offers : Finset Offer) (pivot : Offer)
    (B cap : ℕ) (hRows : ∀ e,(incidence offers e).card≤B)
    (E : Set X) (cert : List (ForwardArm×Offer)→Set X)
    (hCover : ∀ x∈E,∃ n≤cap,∃ w∈forwardWordChoices offers n (pivot,pivot),x∈cert w)
    (s : ℝ) (hs : 0≤s)
    (hCert : ∀ n≤cap,∀ w∈forwardWordChoices offers n (pivot,pivot),
      (ν (cert w)).toReal≤s^n/(n.factorial:ℝ)) :
    (ν E).toReal≤Real.exp (9*(B:ℝ)*s) := by
  classical
  let W := fun n => forwardWordChoices offers n (pivot,pivot)
  let E₀ := ⋃ n∈Finset.range (cap+1), ⋃ w∈W n,cert w
  have hSub : E⊆E₀ := by
    intro x hx
    obtain ⟨n,hn,w,hw,hx⟩ := hCover x hx
    exact mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hn),
      mem_iUnion.mpr ⟨w,mem_iUnion.mpr ⟨hw,hx⟩⟩⟩⟩
  have hM : (ν E₀).toReal≤
      ∑ n∈Finset.range (cap+1),∑ w∈W n,(ν (cert w)).toReal := by
    apply (measureReal_biUnion_finset_le _ _).trans
    apply Finset.sum_le_sum
    intro n _
    exact measureReal_biUnion_finset_le _ _
  exact ((ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono hSub)).trans hM).trans
    (clean_forward_summed_mass ν offers pivot B cap hRows cert s hs hCert)

theorem clean_forward_charged_second_moment
    {X E : Type*} [MeasurableSpace X] [Fintype E] [DecidableEq E]
    (ν : Measure X) [IsFiniteMeasure ν]
    (offers : Finset Offer) (pivot : Offer)
    (B cap H : ℕ) (hRows : ∀ e,(incidence offers e).card≤B)
    (cert : List (ForwardArm×Offer)→Set X)
    (charged : List (ForwardArm×Offer)→Finset (E×E))
    (pairEvent : (E×E)→Set X)
    (hCards : ∀ w,(charged w).card≤H)
    (hCover : ∀ p x,x∈pairEvent p → ∃ n≤cap,
      ∃ w∈forwardWordChoices offers n (pivot,pivot),p∈charged w ∧ x∈cert w)
    (s : ℝ) (hs : 0≤s)
    (hCert : ∀ n≤cap,∀ w∈forwardWordChoices offers n (pivot,pivot),
      (ν (cert w)).toReal≤s^n/(n.factorial:ℝ)) :
    (∑ p,(ν (pairEvent p)).toReal)≤(H:ℝ)*Real.exp (9*(B:ℝ)*s) := by
  classical
  let W := fun n => forwardWordChoices offers n (pivot,pivot)
  let U := Finset.range (cap+1)
  let part (p : E×E) w := if p∈charged w then cert w else ∅
  have hP (p : E×E) : (ν (pairEvent p)).toReal≤∑ n∈U,∑ w∈W n,(ν (part p w)).toReal := by
    have hIncl : pairEvent p⊆⋃ n∈U, ⋃ w∈W n,part p w := by
      intro x hx
      obtain ⟨n,hn,w,hw,hp,hx⟩ := hCover p x hx
      refine mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hn),
        mem_iUnion.mpr ⟨w,mem_iUnion.mpr ⟨hw,?_⟩⟩⟩⟩
      simpa only [part,if_pos hp] using hx
    apply (ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono hIncl)).trans
    apply (measureReal_biUnion_finset_le _ _).trans
    apply Finset.sum_le_sum
    intro n _
    exact measureReal_biUnion_finset_le _ _
  have hS (w : List (ForwardArm×Offer)) :
      ∑ p,(ν (part p w)).toReal ≤ (H:ℝ)*(ν (cert w)).toReal := by
    simp only [part,apply_ite,measure_empty,ENNReal.toReal_zero,←Finset.sum_filter]
    rw [show (Finset.univ : Finset (E×E)).filter (fun p => p∈charged w)=charged w by
      ext p; simp]
    simp only [Finset.sum_const,_root_.nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hCards w) ENNReal.toReal_nonneg
  calc
    _ ≤ ∑ p,∑ n∈U,∑ w∈W n,(ν (part p w)).toReal := Finset.sum_le_sum (fun p _ => hP p)
    _ = ∑ n∈U,∑ w∈W n,∑ p,(ν (part p w)).toReal := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro n _
      rw [Finset.sum_comm]
    _ ≤ ∑ n∈U,∑ w∈W n,(H:ℝ)*(ν (cert w)).toReal :=
      Finset.sum_le_sum (fun n _ => Finset.sum_le_sum (fun w _ => hS w))
    _ = (H:ℝ)*(∑ n∈U,∑ w∈W n,(ν (cert w)).toReal) := by
      simp only [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (clean_forward_summed_mass ν offers pivot B cap hRows
      cert s hs hCert) (by positivity)

theorem clean_forward_paid_window_polynomial
    (B : ℕ) {D β C K : ℝ} (hD : 0 < D)
    (hβ : 0≤β) (hC : 0≤C) (hB : (B:ℝ)≤C*D) (hK : β≤K) :
    Real.exp (9*(B:ℝ)*(β*timeBudget D))≤(1+2*D)^(9*C*K/2) := by
  unfold timeBudget
  rw [Real.rpow_def_of_pos (by positivity : 0<1+2*D)]
  apply Real.exp_le_exp.mpr
  have hLog : 0≤Real.log (1+2*D) := Real.log_nonneg (by linarith)
  have hKK : 0≤K := hβ.trans hK
  have hA : (B:ℝ)*β≤(C*D)*K :=
    mul_le_mul hB hK hβ (by positivity)
  have hCalc := mul_le_mul_of_nonneg_right hA
    (show 0≤9*Real.log (1+2*D)/(2*D) by positivity)
  calc
    _ = ((B:ℝ)*β)*(9*Real.log (1+2*D)/(2*D)) := by ring
    _ ≤ (C*D*K)*(9*Real.log (1+2*D)/(2*D)) := hCalc
    _ = _ := by field_simp; ring

end
end JSP960.TrueFourCycle
