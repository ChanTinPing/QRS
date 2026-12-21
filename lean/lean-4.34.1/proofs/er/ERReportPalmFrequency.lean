module

public import ERReportPalmVariance
public import Response.ERLower.HeadMoments
@[expose] public section

/-! Reassemble the same-symbol concentration into an L1 bound for the
conditional frequency of an observed public tag/position. It applies
inside a fixed real buffered word, without independence between tag
frequencies and the report law. -/
open scoped Classical BigOperators
open Finset Real Response.ER Response.ER.Probe Response.SATGraph Response.SATGraph.Pairing
noncomputable section
namespace Response.ERLower.ReportFixed

variable {A S : Type} [Fintype A] [Fintype S] {rev : A → A} {word : S → A} {k : A → ℕ}
  (hr : Function.Involutive rev) [Nonempty (Pool rev word k)]

def bucketGroup (word : S → A) (G : Finset S) (s : A) : Finset (Col word s) :=
  univ.filter (fun i => i.val ∈ G)

omit [Nonempty (Pool rev word k)] in
theorem publicGroup_count (G : Finset S) (P : Pool rev word k) :
    (∑ s, groupCount s (bucketGroup word G s) P) = ∑ i ∈ G, hit P i := by
  let E : (Σ s : A, ↥(bucketGroup word G s)) ≃ ↥G :=
    { toFun := fun x => ⟨x.2.val.val,(mem_filter.mp x.2.property).2⟩
      invFun := fun i => ⟨word i.val,⟨⟨i.val,rfl⟩,mem_filter.mpr ⟨mem_univ _,i.property⟩⟩⟩
      left_inv := by rintro ⟨s,⟨⟨i,hi⟩,hm⟩⟩; subst s; rfl
      right_inv := fun _ => rfl }
  have h := Fintype.sum_equiv E (fun x => hit P x.2.val.val) (fun i => hit P i.val)
    (fun _ => rfl)
  rw [Fintype.sum_sigma, Finset.sum_coe_sort G] at h
  calc
    _ = (∑ s, ∑ i : ↥(bucketGroup word G s), hit P i.val.val) := by
      apply Finset.sum_congr rfl
      intro s _
      exact (Finset.sum_coe_sort (bucketGroup word G s) (fun i => hit P i.val)).symm
    _ = _ := h

theorem publicGroup_card (G : Finset S) :
    (∑ s, (bucketGroup word G s).card) = G.card := by
  let E : (Σ s : A, ↥(bucketGroup word G s)) ≃ ↥G :=
    { toFun := fun x => ⟨x.2.val.val,(mem_filter.mp x.2.property).2⟩
      invFun := fun i => ⟨word i.val,⟨⟨i.val,rfl⟩,mem_filter.mpr ⟨mem_univ _,i.property⟩⟩⟩
      left_inv := by rintro ⟨s,⟨⟨i,hi⟩,hm⟩⟩; subst s; rfl
      right_inv := fun _ => rfl }
  simpa only [Fintype.card_sigma, Fintype.card_coe] using Fintype.card_congr E

include hr in
theorem publicGroup_frequency (G : Finset S) {H δ : ℝ}
    (hH : 0 < H) (hs : ∀ s, Nonempty (Col word s) → |(k s : ℝ)/Fintype.card (Col word s) -
      H/Fintype.card S| ≤ (H/Fintype.card S) * δ) :
    avg (uniform (Pool rev word k)) (fun P =>
      |((∑ i ∈ G, hit P i)/H) - (G.card : ℝ)/Fintype.card S|) ≤
      (∑ s, Real.sqrt (k s : ℝ))/H + (G.card : ℝ)/Fintype.card S * δ := by
  let q := uniform (Pool rev word k)
  let θ := H / Fintype.card S
  let b (s : A) := ((bucketGroup word G s).card : ℝ)
  let μ (s : A) := (k s : ℝ)/Fintype.card (Col word s)
  have hb : (∑ s, b s) = G.card := by unfold b; exact_mod_cast publicGroup_card (word:=word) G
  have hp (P : Pool rev word k) : ((∑ i ∈ G, hit P i)/H) - (G.card : ℝ)/Fintype.card S =
      (∑ s, (groupCount s (bucketGroup word G s) P - b s * θ))/H := by
    rw [sum_sub_distrib,← sum_mul,hb,publicGroup_count G P,sub_div]
    unfold θ
    congr 1
    field_simp
  simp_rw [hp, abs_div, abs_of_pos hH]
  have ee (F : Pool rev word k → ℝ) : avg q (fun P => F P / H) = avg q F / H := by
    simp [div_eq_mul_inv,Probe.scale_right]
  rw [ee]
  refine (div_le_div_of_nonneg_right (Probe.mono q fun P => Finset.abs_sum_le_sum_abs _ _) hH.le).trans ?_
  rw [Response.SATGraph.avg_sum]
  have Each (s : A) : avg q (fun P => |groupCount s (bucketGroup word G s) P - b s*θ|) ≤
      Real.sqrt (k s : ℝ) + b s*(θ*δ) := by
    refine (Probe.mono q fun P => abs_sub_le _ (b s*μ s) _).trans ?_
    rw [Probe.add, avg_const,← mul_sub,abs_mul,abs_of_nonneg (show 0≤b s by unfold b; positivity)]
    apply add_le_add (groupCount_L1 hr s _)
    by_cases hs' : Nonempty (Col word s)
    · exact mul_le_mul_of_nonneg_left (hs s hs') (by unfold b; positivity)
    · have hz : b s = 0 := by
        unfold b
        rw [show bucketGroup word G s = ∅ by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          exact fun j _ => hs' ⟨j⟩]
        simp
      simp [hz]
  refine (div_le_div_of_nonneg_right (sum_le_sum (fun s _ => Each s)) hH.le).trans_eq ?_
  rw [sum_add_distrib,← sum_mul,hb,add_div]
  unfold θ
  congr 1
  field_simp

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.publicGroup_frequency
