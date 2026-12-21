module

public import SATEnergyNamedPhysicalPorts
public import SATEnergyUnbiasedOnwardBudget
@[expose] public section

/-! Counting budget for one physical query, before any labels are
coarsened. An entering socket is always counted with its actual root
word and the remaining physical addresses, not a freshly redrawn star. -/
noncomputable section
open scoped Classical ENNReal BigOperators
open MeasureTheory Set Finset
namespace Response.SATModel.EnergyBridge

variable {Ω : Type} [MeasurableSpace Ω]

theorem lintegral_namedPhysicalPorts (μ : Measure Ω) {L : Ω→ℕ} (hL : Measurable L)
    {F : Ω×ℕ→ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p,F p ∂namedPhysicalPorts μ L) = ∫⁻ w,∑ i : Fin (L w),F (w,i.val) ∂μ := by
  let S (n : ℕ) := {x : Ω | n<L x}
  have hS (n : ℕ) : MeasurableSet (S n) := by
    change MeasurableSet (L ⁻¹' {k : ℕ | n < k})
    exact hL (Set.to_countable {k : ℕ | n < k}).measurableSet
  let F' (n : ℕ) := fun w : Ω=> (S n).indicator (fun x=>F (x,n)) w
  have hF' (n : ℕ) : Measurable (F' n) :=
    (hF.comp (measurable_id.prodMk measurable_const)).indicator (hS n)
  have h (n : ℕ) :
      (∫⁻ p,F p ∂Measure.map (fun x : Ω=>(x,n)) (μ.restrict (S n))) = ∫⁻ x,F' n x ∂μ := by
    have hM : Measurable (fun x : Ω=>(x,n)) := measurable_id.prodMk measurable_const
    rw [lintegral_map hF hM]
    change _ = ∫⁻ x,(S n).indicator (fun w=>F (w,n)) x ∂μ
    rw [lintegral_indicator (hS n)]
  unfold namedPhysicalPorts
  rw [lintegral_sum_measure]
  change (∑' n : ℕ,∫⁻ p,F p ∂Measure.map (fun x : Ω => (x,n)) (μ.restrict (S n))) = _
  simp_rw [h]
  rw [← lintegral_tsum (fun n => (hF' n).aemeasurable)]
  apply lintegral_congr
  intro w
  rw [tsum_eq_sum (s:=Finset.range (L w))]
  · let g : ℕ→ℝ≥0∞ := fun n=>F (w,n)
    change _ = ∑ i : Fin (L w),g i.val
    rw [Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl (fun n hn=>?_ )
    exact Set.indicator_of_mem (show w∈S n from Finset.mem_range.mp hn) _
  · intro n hn
    exact Set.indicator_of_notMem (show w∉S n from fun hc=>hn (Finset.mem_range.mpr hc)) _

def addressedErrors (L : Ω→ℕ) (f : Ω×ℕ→ℝ≥0∞) (w : Ω) : ℝ≥0∞ :=
  ∑ j : Fin (L w),f (w,j.val)

def addressedOnward (L : Ω→ℕ) (f : Ω×ℕ→ℝ≥0∞) (p : Ω×ℕ) : ℝ≥0∞ :=
  ∑ i ∈ (univ : Finset (Fin (L p.1))).filter (fun i=>i.val≠p.2),f (p.1,i.val)

theorem addressedOnward_measurable {L : Ω→ℕ} (hL : Measurable L)
    {f : Ω×ℕ→ℝ≥0∞} (hf : Measurable f) : Measurable (addressedOnward L f) := by
  let F : (Ω×ℕ)×(ℕ×ℕ)→ℝ≥0∞ := fun w =>
    ∑ i ∈ (univ : Finset (Fin w.2.1)).filter (fun i=>i.val≠w.2.2),f (w.1.1,i.val)
  have hF : Measurable F := by
    apply measurable_from_prod_countable_left
    intro a
    change Measurable (fun w : Ω×ℕ=> ∑ i ∈ (univ : Finset (Fin a.1)).filter (fun i=>i.val≠a.2),
      f (w.1,i.val))
    exact Finset.measurable_sum _ (fun i _=>hf.comp (measurable_fst.prodMk measurable_const))
  have hG : Measurable (fun p : Ω×ℕ=>(p,(L p.1,p.2))) :=
    measurable_id.prodMk ((hL.comp measurable_fst).prodMk measurable_snd)
  exact hF.comp hG

omit [MeasurableSpace Ω] in
theorem addressedOnward_count (L : Ω→ℕ) (f : Ω×ℕ→ℝ≥0∞) (w : Ω) :
    (∑ j : Fin (L w),addressedOnward L f (w,j.val)) =
      ((L w-1:ℕ):ℝ≥0∞)*addressedErrors L f w := by
  let v : CountedReport ℝ≥0∞ := ⟨L w,fun i=>f (w,i.val)⟩
  have he (i j : Fin (L w)) : i.val≠j.val ↔ i≠j := Fin.val_inj.ne
  change (∑ j : Fin (L w),∑ i ∈ (univ : Finset (Fin (L w))).filter
    (fun i=> i.val≠j.val),f (w,i.val))=_
  have hE (j : Fin (L w)) :
      (univ : Finset (Fin (L w))).filter (fun i=>i.val≠j.val)=univ.erase j := by
    ext i
    rw [mem_filter,mem_erase]
    exact ⟨fun h=>⟨(he i j).1 h.2,mem_univ _⟩,fun h=>⟨mem_univ _,(he i j).2 h.1⟩⟩
  simp_rw [hE]
  exact onwardErrors_eq id v

theorem addressedOnward_paid (μ : Measure Ω) {L : Ω→ℕ} (hL : Measurable L) (K : ℕ)
    {f : Ω×ℕ→ℝ≥0∞} (hf : Measurable f) (h1 : ∀ x,f x≤1) :
    (∫⁻ p,addressedOnward L f p ∂namedPhysicalPorts μ L) ≤
      (K:ℝ≥0∞)*(∫⁻ p,f p ∂namedPhysicalPorts μ L)+
        ∫⁻ w in {w | K<L w},(L w:ℝ≥0∞)^2 ∂μ := by
  let S := {w : Ω | K<L w}
  have hS : MeasurableSet S := by
    change MeasurableSet (L ⁻¹' {k : ℕ | K < k})
    exact hL (Set.to_countable {k : ℕ | K < k}).measurableSet
  have hMe : Measurable (addressedErrors L f) := by
    let F : Ω×ℕ→ℝ≥0∞ := fun p=>∑ i : Fin p.2,f (p.1,i.val)
    have hF : Measurable F := by
      apply measurable_from_prod_countable_left
      intro n
      change Measurable (fun w : Ω=>∑ i : Fin n,f (w,i.val))
      exact Finset.measurable_sum _ (fun (i : Fin n) _=>hf.comp (measurable_id.prodMk measurable_const))
    exact hF.comp (measurable_id.prodMk hL)
  rw [lintegral_namedPhysicalPorts μ hL (addressedOnward_measurable hL hf),
    lintegral_namedPhysicalPorts μ hL hf]
  simp_rw [addressedOnward_count]
  change _ ≤ (K:ℝ≥0∞)*(∫⁻ w,addressedErrors L f w ∂μ)+ ∫⁻ w in S,(L w:ℝ≥0∞)^2 ∂μ
  rw [← lintegral_const_mul _ hMe,← lintegral_indicator hS]
  let F := fun w : Ω => (K:ℝ≥0∞)*addressedErrors L f w
  have hF : Measurable F := measurable_const.mul hMe
  change _ ≤ (∫⁻ w,F w ∂μ)+(∫⁻ w,S.indicator (fun w => (L w:ℝ≥0∞)^2) w ∂μ)
  rw [← lintegral_add_left hF]
  apply lintegral_mono
  intro w
  by_cases hw : L w ≤ K
  · exact (mul_le_mul' (by exact_mod_cast (Nat.sub_le (L w) 1).trans hw) le_rfl).trans (le_add_right le_rfl)
  · have hb : addressedErrors L f w ≤ (L w:ℝ≥0∞) := by
      unfold addressedErrors
      exact (Finset.sum_le_sum (g:=fun _=>(1:ℝ≥0∞)) (fun i _=>h1 (w,i.val))).trans_eq (by simp [nsmul_eq_mul])
    have hq : ((L w-1:ℕ):ℝ≥0∞)*addressedErrors L f w ≤ (L w:ℝ≥0∞)^2 := by
      rw [pow_two]
      exact mul_le_mul' (by exact_mod_cast Nat.sub_le (L w) 1) hb
    refine hq.trans ?_
    change (L w:ℝ≥0∞)^2≤F w+S.indicator (fun w=>(L w:ℝ≥0∞)^2) w
    rw [Set.indicator_of_mem (show w∈S from lt_of_not_ge hw)]
    exact le_add_left le_rfl

#print axioms lintegral_namedPhysicalPorts
#print axioms addressedOnward_paid
end Response.SATModel.EnergyBridge
