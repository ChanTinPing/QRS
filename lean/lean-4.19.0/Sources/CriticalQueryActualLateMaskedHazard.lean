module

public import CriticalQueryActualLateDelayedReportTV
@[expose] public section

/-! Only the deterministic retained endpoint positions of this row are
assigned rate. The global ordinal alphabet makes no contribution from
discarded slots, including slots at other times. -/
namespace JSP960.CriticalQuery.Predictable
open Finset FixedSample Poissonization
noncomputable section
variable {A X : Type*} [Fintype A] [DecidableEq A] [Fintype X]

def maskedOrdinalRates (S : Finset A) (w : ↥S→ℝ) (a : A) : ℝ :=
  if h : a∈S then w ⟨a,h⟩ else 0

theorem sum_masked_ordinal_rates (S : Finset A) (w : ↥S→ℝ) :
    (∑ a,maskedOrdinalRates S w a)=∑ i,w i := by
  classical
  have hf : (univ : Finset A).filter (fun a=>a∈S)=S := by ext a; simp
  calc
    _=∑ a∈S,maskedOrdinalRates S w a := by
      calc
        _=∑ a∈(univ : Finset A).filter (fun a=>a∈S),maskedOrdinalRates S w a := by
          symm
          apply Finset.sum_filter_of_ne
          intro a _ ha
          by_contra hn
          exact ha (by simp [maskedOrdinalRates,hn])
        _=_ := congrArg (fun t : Finset A=>∑ a∈t,maskedOrdinalRates S w a) hf
    _=∑ i : ↥S,maskedOrdinalRates S w i.val := Finset.sum_subtype S (fun _=>Iff.rfl) _
    _=_ := by
      apply sum_congr rfl
      intro i _
      simp [maskedOrdinalRates,i.property]

omit [Fintype A] in
theorem masked_ordinal_rate_nonneg (S : Finset A) (w : ↥S→ℝ)
    (hw : ∀ i,0≤w i) (a : A) : 0≤maskedOrdinalRates S w a := by
  by_cases ha : a∈S
  · simpa [maskedOrdinalRates,ha] using hw ⟨a,ha⟩
  · simp [maskedOrdinalRates,ha]

omit [Fintype A] in
theorem hazard_mean_masked_ordinal_rate (P : FiniteLaw X) (S : Finset A) (w : X→↥S→ℝ) :
    hazardMean P (fun x=>maskedOrdinalRates S (w x))=maskedOrdinalRates S (hazardMean P w) := by
  funext a
  by_cases ha : a∈S
  · simp [maskedOrdinalRates,ha,hazardMean]
  · simp [maskedOrdinalRates,ha,hazardMean,pathMean]

theorem hazard_l1_masked_ordinal_rate (S : Finset A) (u v : ↥S→ℝ) :
    hazardL1 (maskedOrdinalRates S u) (maskedOrdinalRates S v)=hazardL1 u v := by
  unfold hazardL1
  rw [←sum_masked_ordinal_rates S (fun i=>|u i-v i|)]
  apply sum_congr rfl
  intro a _
  by_cases ha : a∈S <;> simp [maskedOrdinalRates,ha]

#print axioms hazard_l1_masked_ordinal_rate
end
end JSP960.CriticalQuery.Predictable

