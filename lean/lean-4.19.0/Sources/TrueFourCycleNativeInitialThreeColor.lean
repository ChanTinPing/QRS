module

public import TrueFourCycleNativeFixedPrivateChartRows
@[expose] public section

/-! The two active named legs and the one chosen private suffix
supply one three-color ranked schedule. A shared physical pivot
is not among the paid clocks. Across colors there is deliberately
no order or independence assumption. -/
namespace JSP960.TrueFourCycle
noncomputable section
variable {J K : Type*}

def initialPaidChartColor (leg : J→Bool) : J⊕K→Bool⊕Unit :=
  Sum.elim (fun j=>.inl (leg j)) (fun _=>.inr ())

def initialPaidChartRank (M : ℕ) (nDepth : J→ℕ) (pDepth : K→ℕ) : J⊕K→ℕ :=
  Sum.elim (fun j=>M-nDepth j) (fun j=>M-pDepth j)

theorem initial_chart_rank_from_three_actual_routes
    (leg : J→Bool) (M : ℕ) (nDepth : J→ℕ) (pDepth : K→ℕ)
    (nTime : J→ℝ) (pTime : K→ℝ)
    (hN : ∀ j,nDepth j≤M) (hP : ∀ j,pDepth j≤M)
    (hNO : ∀ i j,leg i=leg j → nTime i<nTime j → nDepth j<nDepth i)
    (hPO : ∀ i j,pTime i<pTime j → pDepth j<pDepth i) :
    ∀ i j,initialPaidChartColor leg i=initialPaidChartColor leg j →
      Sum.elim nTime pTime i<Sum.elim nTime pTime j →
        initialPaidChartRank M nDepth pDepth i < initialPaidChartRank M nDepth pDepth j := by
  intro i j hc ht
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      have hL : leg i=leg j := Sum.inl.inj hc
      have hD : nDepth j<nDepth i := hNO i j hL ht
      have hil := hN i
      change M-nDepth i<M-nDepth j
      omega
    | inr j => cases hc
  | inr i =>
    cases j with
    | inl j => cases hc
    | inr j =>
      have hD : pDepth j<pDepth i := hPO i j ht
      have hil := hP i
      change M-pDepth i<M-pDepth j
      omega

end
end JSP960.TrueFourCycle

