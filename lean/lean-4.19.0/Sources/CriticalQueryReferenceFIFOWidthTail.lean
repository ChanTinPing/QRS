module

public import CriticalQueryReferencePhysicalVisibleKernel
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset Predictable
noncomputable section

theorem reference_high_queue_excursion (Q B : ℕ→ℕ) (μ : ℕ→ℝ) (N i W : ℕ)
    (hi : i≤N) (hW : 0<W) (hQi : W≤Q i) (δ : ℝ) (hδ : 0≤δ)
    (h0 : Q 0=0)
    (hstep : ∀ k<N,(Q (k+1):ℝ)=(Q k:ℝ)+(B k:ℝ)-1+(if Q k=0 then 1 else 0))
    (hMean : ∀ k<N,μ k≤1+δ) :
    ∃ j < i,(W:ℝ)-1-(N:ℝ)*δ ≤ ∑ k∈Ico j i,((B k:ℝ)-μ k) := by
  classical
  let S := (range (i+1)).filter (fun k => Q k=0)
  have hNon : S.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),h0⟩⟩
  let j := S.max' hNon
  have hj := mem_filter.mp (max'_mem S hNon)
  have hj₀ : Q j=0 := hj.2
  have hji : j < i := by
    have hJ : j < i+1 := mem_range.mp hj.1
    by_contra! hh
    have he : j=i := by omega
    rw [he] at hj₀
    omega
  have hN (k : ℕ) (hk : k∈Ico j i) (hne : k≠j) : Q k≠0 := by
    intro hz
    have ⟨hkj,hki⟩ := mem_Ico.mp hk
    have hkS : k∈S := mem_filter.mpr ⟨mem_range.mpr (by omega),hz⟩
    have hMax : k≤j := le_max' S k hkS
    omega
  have hR : ∑ k∈Ico j i,(if Q k=0 then (1:ℝ) else 0)=1 := by
    rw [sum_eq_single j]
    · simp [hj₀]
    · intro k hk hne; simp [hN k hk hne]
    · intro hn; exact (hn (mem_Ico.mpr ⟨le_rfl,hji⟩)).elim
  have hTel := sum_Ico_sub (fun k : ℕ => (Q k:ℝ)) hji.le
  dsimp only at hTel
  have hI (k : ℕ) (hk : k∈Ico j i) : (Q (k+1):ℝ)-(Q k:ℝ)=
      ((B k:ℝ)-1)+(if Q k=0 then 1 else 0) := by
    rw [hstep k ((mem_Ico.mp hk).2.trans_le hi)]
    ring
  rw [sum_congr rfl hI,sum_add_distrib,hR,hj₀,Nat.cast_zero,sub_zero] at hTel
  have hDr : (∑ k∈Ico j i,(μ k-1))≤(N:ℝ)*δ := by
    calc
      _ ≤ ∑ _∈Ico j i,δ := sum_le_sum (fun k hk => sub_le_iff_le_add.mpr
        (by simpa [add_comm] using hMean k ((mem_Ico.mp hk).2.trans_le hi)))
      _ = ((i-j:ℕ):ℝ)*δ := by rw [sum_const,nsmul_eq_mul,Nat.card_Ico]
      _ ≤ _ := by
        have hh : ((i-j:ℕ):ℝ)≤(N:ℝ) := by exact_mod_cast (Nat.sub_le i j).trans hi
        exact mul_le_mul_of_nonneg_right hh hδ
  refine ⟨j,hji,?_⟩
  have hBc : (W:ℝ)≤Q i := by exact_mod_cast hQi
  have hEq : (∑ k∈Ico j i,((B k:ℝ)-μ k)) =
      (∑ k∈Ico j i,((B k:ℝ)-1)) - ∑ k∈Ico j i,(μ k-1) := by
    rw [←sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    ring
  rw [hEq]
  linarith

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Actual maximal reference queue before N processed vertices.
The polynomial factor pays all candidate deterministic excursions;
supplied probabilities are from the true graph's refining row tape. -/
theorem reference_fifo_actual_width_tail (R : Finset V) (N W : ℕ) (hN : N≤R.card) (hW : 0<W)
    (q δ θ : ℝ) (hp : 0<q) (hq : q<1) (hδ : 0≤δ) (hCal : q*(R.card:ℝ)≤1+δ)
    (hθ : 0≤θ) (hθ₁ : θ≤1) :
    eventProb (bitField (E:=Finset V) q hp.le hq.le)
      (fun x => ∃ i≤N,W≤referenceQueueCount R x i) ≤
      ((N+1:ℕ):ℝ)^2*Real.exp ((N:ℝ)*θ^2*q*(R.card:ℝ)-θ*((W:ℝ)-1-(N:ℝ)*δ)) := by
  classical
  let p := bitField (E:=Finset V) q hp.le hq.le
  let s := (W:ℝ)-1-(N:ℝ)*δ
  let C := (N:ℝ)*θ^2*q*(R.card:ℝ)
  let T := ((range (N+1)) ×ˢ (range (N+1))).filter (fun ij => ij.1 ≤ ij.2)
  let Ev (ij : ℕ×ℕ) (x : Finset V→Bool) :=
    s≤∑ k∈Ico ij.1 ij.2,referencePhysicalCentered R q k x
  have hθ' : |θ|≤1 := by rwa [abs_of_nonneg hθ]
  have hG (ij : ℕ×ℕ) (hij : ij∈T) : eventProb p (Ev ij)≤Real.exp (C-θ*s) := by
    have hi : ij.1 ≤ ij.2 := (mem_filter.mp hij).2
    have hj : ij.2≤N := Nat.lt_succ_iff.mp (mem_range.mp ((mem_product.mp (mem_filter.mp hij).1).2))
    have H := reference_refining_interval_mgf p (referenceReadyTape R) (referencePhysicalCentered R q)
      ij.1 ij.2 hi θ (θ^2*q*(R.card:ℝ)) (referenceReadyTape_refines R) (referencePhysicalCentered_observed R q)
      (fun k hk => reference_fifo_physical_row_mgf R k (hk.trans_le (hj.trans hN)) q hp hq θ hθ')
    have hCt : (((ij.2-ij.1):ℕ):ℝ)≤N := by exact_mod_cast (Nat.sub_le _ _).trans hj
    have hC : θ^2*q*(R.card:ℝ)*(((ij.2-ij.1):ℕ):ℝ)≤C := by
      have ht := mul_le_mul_of_nonneg_left hCt (show 0≤θ^2*q*(R.card:ℝ) by positivity)
      dsimp [C]; nlinarith
    have Hc := H.trans (Real.exp_le_exp.mpr hC)
    simpa only [eventProb,eventMass,sum_filter] using eventMass_chernoff p
      (fun x=>∑ k∈Ico ij.1 ij.2,referencePhysicalCentered R q k x) θ s C hθ Hc
  have hEvent (x : Finset V→Bool) (h : ∃ i≤N,W≤referenceQueueCount R x i) :
      ∃ ij∈T,Ev ij x := by
    obtain ⟨i,hi,hQueue⟩ := h
    have hMu (k : ℕ) (hk : k<N) : referencePhysicalBirthMean R x q k≤1+δ := by
      have H := referencePhysicalBirthMean_upper R x q hp.le k (hk.trans_le hN)
      exact H.trans ((sub_le_self _ (mul_nonneg hp.le (Nat.cast_nonneg k))).trans hCal)
    obtain ⟨j,hji,hS⟩ := reference_high_queue_excursion (referenceQueueCount R x) (referencePhysicalBirths R x)
      (referencePhysicalBirthMean R x q) N i W hi hW hQueue δ hδ rfl
      (fun k hk => referenceQueueCount_step R x k (hk.trans_le hN)) hMu
    have hjN : j≤N := hji.le.trans hi
    have hT : (j,i)∈T := mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,hji.le⟩
    have hE : (∑ k∈Ico j i,referencePhysicalCentered R q k x) =
        ∑ k∈Ico j i,((referencePhysicalBirths R x k:ℝ)-referencePhysicalBirthMean R x q k) := by
      apply sum_congr rfl
      intro k hk
      simp [referencePhysicalCentered,(mem_Ico.mp hk).2.trans_le (hi.trans hN)]
    refine ⟨(j,i),hT,?_⟩
    change s ≤ ∑ k∈Ico j i,referencePhysicalCentered R q k x
    rw [hE]
    exact hS
  calc
    _ ≤ eventProb p (fun x => ∃ ij∈T,Ev ij x) := eventProb_mono _ _ _ hEvent
    _ ≤ ∑ ij∈T,eventProb p (Ev ij) := eventProb_union_le _ _ _
    _ ≤ ∑ _∈T,Real.exp (C-θ*s) := sum_le_sum (fun ij hij => hG ij hij)
    _ = (T.card:ℝ)*Real.exp (C-θ*s) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      have H := card_le_card (filter_subset (fun ij : ℕ×ℕ => ij.1 ≤ ij.2) ((range (N+1)) ×ˢ (range (N+1))))
      rw [card_product,card_range,←pow_two] at H
      exact_mod_cast H

end
end JSP960.CriticalQuery.Reference
