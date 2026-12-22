module

-- Unverified source: derive the weighted history input from the two gate laws.
public import TrueFourCycleRawProxyWeightedGateFold
public import TrueFourCycleRawProxyGrowthBudget
@[expose] public section

/-! The effective neutral kernel contributes both to the reference
denominator and to the true-minus-reference history difference.
There is no assumed supplied true upper relative survival. -/
namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory intervalIntegral
open scoped BigOperators Interval
noncomputable section

theorem raw_proxy_gate_difference_identity {L M r z P K H I e : ℝ}
    (hL : L-r=P+e+L*(H+K))
    (hM : M-z=P+M*(I+K)) :
    (1-(I+K))*(L-r-(M-z))=e+(I+K)*(r-z)+L*(H-I) := by
  linarith only [hL,hM]

theorem raw_proxy_ordered_sibling_product_difference
    {a b c d : ℝ} (ha : a∈Icc (0:ℝ) 1) (hd : d∈Icc (0:ℝ) 2) :
    |a*b-c*d|≤2*|a-c|+|b-d| := by
  rw [show a*b-c*d=a*(b-d)+(a-c)*d by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg ha.1,abs_of_nonneg hd.1]
  have h₀ := mul_le_mul_of_nonneg_right ha.2 (abs_nonneg (b-d))
  have h₁ := mul_le_mul_of_nonneg_left hd.2 (abs_nonneg (a-c))
  nlinarith only [h₀,h₁]

theorem raw_proxy_local_gate_history {I T : Type*}
    (f : T→Fin 3→I) (l r : T→Equiv.Perm (Fin 3))
    (R Z : ℝ→I→ℝ) (L M : ℝ→T→Fin 3→ℝ) (J e E : T→Fin 3→ℝ)
    {u b : ℝ} (hu : 0≤u)
    (hLc : ∀ j i,Continuous (fun s=>L s j i))
    (hMc : ∀ j i,Continuous (fun s=>M s j i))
    (hRc : ∀ a,Continuous (fun s=>R s a))
    (hZc : ∀ a,Continuous (fun s=>Z s a))
    (hL : ∀ s∈Icc (0:ℝ) u,∀ j i,L s j i∈Icc (0:ℝ) 1)
    (hM : ∀ s∈Icc (0:ℝ) u,∀ j i,M s j i∈Icc (0:ℝ) 2)
    (hJ₀ : ∀ j i,J j i≤1/2) (hJ₁ : ∀ j i,|J j i|≤5*b)
    (he : ∀ j i,|e j i|≤E j i)
    (hGate : ∀ j i, (1-J j i)*(L u j i-R u (f j i)-(M u j i-Z u (f j i))) =
      e j i+J j i*(R u (f j i)-Z u (f j i))+
      L u j i*(∫ s in (0:ℝ)..u,
        L s j (r j i)*L s j (l j i)-M s j (r j i)*M s j (l j i))) :
    let δ := fun s a=>R s a-Z s a
    let G := fun s j i=>L s j i-R s (f j i)-(M s j i-Z s (f j i))
    ∀ j i, |G u j i|≤2*E j i+10*b*|δ u (f j i)|+
      2*(∫ s in (0:ℝ)..u,
        (|δ s (f j (l j i))|+|G s j (l j i)|)+2*(|δ s (f j (r j i))|+|G s j (r j i)|)) := by
  intro δ G j i
  let A (s : ℝ) := L s j (r j i)*L s j (l j i)-M s j (r j i)*M s j (l j i)
  let B (s : ℝ) := (|δ s (f j (l j i))|+|G s j (l j i)|)+
    2*(|δ s (f j (r j i))|+|G s j (r j i)|)
  have hA : Continuous A := by unfold A; fun_prop
  have hB : Continuous B := by unfold B δ G; fun_prop
  have hD (s : ℝ) (k : Fin 3) : L s j k-M s j k=δ s (f j k)+G s j k := by
    unfold δ G
    ring
  have hP (s : ℝ) (hs : s∈Icc (0:ℝ) u) : |A s|≤B s := by
    have H := raw_proxy_ordered_sibling_product_difference (hL s hs j (r j i)) (hM s hs j (l j i))
      (b:=L s j (l j i)) (c:=M s j (r j i))
    change |A s|≤B s
    exact H.trans (by
      rw [hD s (r j i),hD s (l j i)]
      unfold B
      have h₀ := abs_add_le (δ s (f j (l j i))) (G s j (l j i))
      have h₁ := abs_add_le (δ s (f j (r j i))) (G s j (r j i))
      linarith only [h₀,h₁])
  have hint : |∫ s in (0:ℝ)..u,A s|≤∫ s in (0:ℝ)..u,B s :=
    (intervalIntegral.abs_integral_le_integral_abs hu).trans
      (intervalIntegral.integral_mono_on hu (hA.abs.intervalIntegrable 0 u) (hB.intervalIntegrable 0 u) hP)
  have hL1 : |L u j i|≤1 := by
    rw [abs_of_nonneg (hL u ⟨hu,le_rfl⟩ j i).1]
    exact (hL u ⟨hu,le_rfl⟩ j i).2
  have h := raw_proxy_gate_slot_abs (hJ₀ j i) (hJ₁ j i) hL1 (he j i) hint (hGate j i)
  simpa only [B,show (2:ℝ)*(5*b)=10*b by ring,mul_assoc] using h

#print axioms raw_proxy_local_gate_history
end
end JSP960.TrueFourCycle
