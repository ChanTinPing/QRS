module

public import BookJointSurvivalGeometry
@[expose] public section

/-! Deterministic perturbation of the private incidence equation after
disabling all triangles with two or more prescribed resources. -/

namespace JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped BigOperators

def incidence (offers : Finset Offer) (e : Edge) : Finset Offer :=
  offers.filter fun t => e ∈ faceEdges t

def enabledList (seed : Finset Edge) (offers : Finset Offer) : Finset Offer :=
  offers.filter fun t => enabled seed t = true

def disabledList (seed : Finset Edge) (offers : Finset Offer) : Finset Offer :=
  offers.filter fun t => enabled seed t = false

/- This is the unnormalised linear incidence operator, excluding the
focus resource from each length-three row contribution. -/
noncomputable def rawRow (offers : Finset Offer) (v : Edge → ℝ) (e : Edge) : ℝ :=
  ∑ t ∈ incidence offers e, ∑ f ∈ faceEdges t \ {e}, v f

noncomputable def linearRow (offers : Finset Offer) (h : ℝ) (v : Edge → ℝ) (e : Edge) : ℝ :=
  rawRow offers v e / h

theorem disabled_incidence_le (seed : Finset Edge) (offers : Finset Offer) (e : Edge) :
    (incidence (disabledList seed offers) e).card ≤ seed.card ^ 2 := by
  exact (Finset.card_filter_le _ _).trans (disable_card_le_square seed offers)

theorem normalized_initial_incidence_loss (seed : Finset Edge) (offers : Finset Offer)
    (h : ℝ) (hh : 0 < h) (e : Edge) :
    ((incidence offers e).card : ℝ)/h - ((incidence (enabledList seed offers) e).card : ℝ)/h
      ≤ (seed.card : ℝ)^2/h := by
  classical
  have hPart : incidence (enabledList seed offers) e ∪ incidence (disabledList seed offers) e =
      incidence offers e := by
    ext t
    cases hbt : enabled seed t <;> simp [incidence,enabledList,disabledList,hbt, and_comm]
  have hDis : Disjoint (incidence (enabledList seed offers) e)
      (incidence (disabledList seed offers) e) := by
    apply Finset.disjoint_left.mpr
    intro t ht hu
    have h₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
    have h₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
    simp [h₁] at h₂
  have hCount : (incidence offers e).card = (incidence (enabledList seed offers) e).card +
      (incidence (disabledList seed offers) e).card := by
    rw [← hPart,Finset.card_union_of_disjoint hDis]
  rw [hCount,Nat.cast_add,add_div,add_sub_cancel_left]
  exact div_le_div_of_nonneg_right (by exact_mod_cast disabled_incidence_le seed offers e) hh.le

theorem rawRow_split (seed : Finset Edge) (offers : Finset Offer) (e : Edge) (v : Edge → ℝ) :
    rawRow offers v e =
      rawRow (enabledList seed offers) v e + rawRow (disabledList seed offers) v e := by
  have hE : incidence (enabledList seed offers) e =
      (incidence offers e).filter (fun t => enabled seed t = true) := by
    ext t
    simp [incidence,enabledList,and_comm,and_left_comm,and_assoc]
  have hD : incidence (disabledList seed offers) e =
      (incidence offers e).filter (fun t => ¬ enabled seed t = true) := by
    ext t
    cases ht : enabled seed t <;> simp [incidence,disabledList,ht]
  unfold rawRow
  rw [hE,hD,Finset.sum_filter_add_sum_filter_not]

/-- The infinity-operator row defect is at most twice the excluded
incidence count, divided by the shared scale h. -/
theorem normalized_linear_row_loss (seed : Finset Edge) (offers : Finset Offer)
    (h : ℝ) (hh : 0 < h) (v : Edge → ℝ) (e : Edge) {M : ℝ}
    (hM : 0 ≤ M) (hv : ∀ e, |v e| ≤ M) :
    |linearRow (enabledList seed offers) h v e - linearRow offers h v e| ≤
      2 * (seed.card : ℝ)^2 * M/h := by
  have hFace (t : Offer) (ht : t ∈ incidence (disabledList seed offers) e) :
      |∑ f ∈ faceEdges t \ {e}, v f| ≤ 2*M := by
    have he := (Finset.mem_filter.mp ht).2
    have hCard : (faceEdges t \ {e}).card = 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr he),faceEdges_card]
      simp
    calc
      _ ≤ ∑ f ∈ faceEdges t \ {e}, |v f| := Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ _f ∈ faceEdges t \ {e}, M := Finset.sum_le_sum fun f _ => hv f
      _ = _ := by rw [Finset.sum_const,hCard,nsmul_eq_mul]; norm_num
  have hRows : |rawRow (disabledList seed offers) v e| ≤
      2*(seed.card : ℝ)^2*M := by
    unfold rawRow
    calc
      _ ≤ ∑ t ∈ incidence (disabledList seed offers) e,
          |∑ f ∈ faceEdges t \ {e}, v f| := Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ _t ∈ incidence (disabledList seed offers) e, 2*M := Finset.sum_le_sum hFace
      _ = (incidence (disabledList seed offers) e).card * (2*M) := by simp
      _ ≤ _ := by
        calc
          _ ≤ (seed.card : ℝ)^2*(2*M) := mul_le_mul_of_nonneg_right
            (by exact_mod_cast disabled_incidence_le seed offers e) (by positivity)
          _ = _ := by ring
  unfold linearRow
  rw [← sub_div,rawRow_split seed offers e v,sub_add_cancel_left,abs_div,abs_neg,abs_of_pos hh]
  exact div_le_div_of_nonneg_right hRows hh.le

end JSP960.BookJointSurvival

