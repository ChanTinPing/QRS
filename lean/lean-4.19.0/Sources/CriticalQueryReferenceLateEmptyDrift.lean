module

public import CriticalQueryAdaptiveChernoff
public import CriticalQueryReferenceFIFOStoppedTV
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset Predictable
noncomputable section

/-- The completed-row FIFO recursion counts a forced root only on an
empty queue. If the entire late window is nonempty, the excursion
started at a row no later than its left endpoint. -/
theorem reference_late_empty_excursion (Q B : ℕ→ℕ) (K : ℕ)
    (h0 : Q 0=0)
    (hstep : ∀ i<2*K,(Q (i+1):ℝ)=(Q i:ℝ)+(B i:ℝ)-1+(if Q i=0 then 1 else 0))
    (hLate : ∀ i,K ≤ i → i ≤ 2*K → Q i≠0) :
    ∃ j<K,(∑ i∈Ico j (2*K), ((B i:ℝ)-1))≥0 := by
  classical
  let S := (range (K+1)).filter (fun i => Q i=0)
  have hS : S.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),h0⟩⟩
  let j := S.max' hS
  have hj : j∈S := max'_mem _ _
  have hjp : j≤K := by have := mem_range.mp (mem_filter.mp hj).1; omega
  have hj0 := (mem_filter.mp hj).2
  have hjK : j<K := by
    by_contra! h
    exact hLate j h (hjp.trans (by omega)) hj0
  have hN (i : ℕ) (hi : i∈Ico j (2*K)) (hj' : i≠j) : Q i≠0 := by
    intro hz
    obtain ⟨hji,hiU⟩ := mem_Ico.mp hi
    by_cases hiK : K ≤ i
    · exact hLate i hiK hiU.le hz
    · have hm : i∈S := mem_filter.mpr ⟨mem_range.mpr (by omega),hz⟩
      have hb : i≤j := le_max' S i hm
      omega
  have hSum : ∑ i∈Ico j (2*K),(if Q i=0 then (1:ℝ) else 0)=1 := by
    rw [sum_eq_single j]
    · simp [hj0]
    · intro b hb hne; simp [hN b hb hne]
    · intro h; exact (h (mem_Ico.mpr ⟨le_rfl,by omega⟩)).elim
  have hΔ (i : ℕ) (hi : i∈Ico j (2*K)) :
      (Q (i+1):ℝ)-(Q i:ℝ)=((B i:ℝ)-1)+(if Q i=0 then 1 else 0) := by
    rw [hstep i (mem_Ico.mp hi).2]
    ring
  have hTel := sum_Ico_sub (fun i : ℕ => (Q i:ℝ)) (show j≤2*K by omega)
  dsimp only at hTel
  rw [sum_congr rfl hΔ,sum_add_distrib,hSum,hj0,Nat.cast_zero,sub_zero] at hTel
  have hpos : 1≤(Q (2*K):ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (hLate (2*K) (by omega) le_rfl)
  exact ⟨j,hjK,by linarith⟩

/-- At criticality the depletion drift in the last K rows is quadratic
in K. Consequently a late non-hit forces a large centered fluctuation
over a *deterministic-index* interval, chosen only after all interval
events have been bounded. -/
theorem reference_late_empty_forces_centered_deviation
    (Q B : ℕ→ℕ) (μ : ℕ→ℝ) (K : ℕ) (q δ : ℝ) (hq : 0≤q) (hδ : 0≤δ)
    (h0 : Q 0=0)
    (hstep : ∀ i<2*K,(Q (i+1):ℝ)=(Q i:ℝ)+(B i:ℝ)-1+(if Q i=0 then 1 else 0))
    (hμ : ∀ i<2*K, μ i≤1+δ-q*(i:ℝ))
    (hLate : ∀ i,K ≤ i → i ≤ 2*K → Q i≠0) :
    ∃ j<K,q*(K:ℝ)^2-2*(K:ℝ)*δ ≤ ∑ i∈Ico j (2*K), ((B i:ℝ)-μ i) := by
  obtain ⟨j,hj,hB⟩ := reference_late_empty_excursion Q B K h0 hstep hLate
  refine ⟨j,hj,?_⟩
  have hPre : ∑ i∈Ico j K,(μ i-1)≤((K-j:ℕ):ℝ)*δ := by
    rw [←Nat.card_Ico,←nsmul_eq_mul,←sum_const]
    apply sum_le_sum
    intro i hi
    have hx := hμ i (by have := (mem_Ico.mp hi).2; omega)
    linarith [mul_nonneg hq (Nat.cast_nonneg (α:=ℝ) i)]
  have hPost : ∑ i∈Ico K (2*K),(μ i-1)≤(K:ℝ)*(δ-q*K) := by
    have hCard : (Ico K (2*K)).card=K := by rw [Nat.card_Ico]; omega
    calc
      _ ≤ ∑ i∈Ico K (2*K),(δ-q*(K:ℝ)) := by
        apply sum_le_sum
        intro i hi
        have hx := hμ i (mem_Ico.mp hi).2
        have hki : (K:ℝ) ≤ i := by exact_mod_cast (mem_Ico.mp hi).1
        linarith [mul_le_mul_of_nonneg_left hki hq]
      _ = _ := by rw [sum_const,nsmul_eq_mul,hCard]
  have hDrift := add_le_add hPre hPost
  rw [sum_Ico_consecutive _ hj.le (by omega)] at hDrift
  have hK : ((K-j:ℕ):ℝ)≤K := by exact_mod_cast Nat.sub_le K j
  have hn := mul_le_mul_of_nonneg_right hK hδ
  have he : ∑ i∈Ico j (2*K),((B i:ℝ)-μ i) =
      (∑ i∈Ico j (2*K),((B i:ℝ)-1)) - ∑ i∈Ico j (2*K),(μ i-1) := by
    rw [←sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [he]
  nlinarith

end
end JSP960.CriticalQuery.Reference
