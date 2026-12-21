module

public import BookPrivateCavityEager
public import BookPrivateCavityTruncation
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Replay
open MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable local instance : DecidableEq Offer := Classical.decEq _

variable {Root : Type*} [Fintype Root] {g : Graph} {os : List Offer} {L : ℕ}

theorem canonical_private_root_calibrated
    (hw : ∀ a ∈ os.toFinset, Eligible g a) (tag : Root) (e : CutEdge g) (n : ℕ)
    (hn : n = 0 ∨ n - 1 ≤ L)
    {D r δ B P : ℝ} (hD : 0 < D) (hr0 : 0 < r) (hr : r ≤ 1/4)
    (hδ : 0 ≤ δ) (hB : 0 ≤ B) (hP : 0 ≤ P)
    (hE : ∀ s ∈ Icc 0 (normalizedFinalTime D),
      ‖NormedSpace.exp ((-s) • ((physicalCatalog g os.toFinset hw).toPrivateIncidence
        (cutCatalog_incidence _ _ _)).transition D)‖ ≤ P)
    (hCount : ∀ e, (((physicalCatalog g os.toFinset hw).offers e).card : ℝ)/D ≤ B)
    (hForce : ∀ e, |1 - (((physicalCatalog g os.toFinset hw).offers e).card : ℝ)/D| ≤ δ)
    (hmin : ∀ e, 2 ≤ ((physicalCatalog g os.toFinset hw).offers e).card)
    (hSmall : P * normalizedFinalTime D *
        (δ + B * (3 * (8 * normalizedFinalTime D / D) + 400 * r^2)) +
        8 * normalizedFinalTime D / D < r) :
    let C := physicalCatalog g os.toFinset hw
    let c : Call Root g os L := rootCall tag {e}
    |((Measure.pi (fun _ : Address Root g os L => clockMeasure))
       {get | ((callScan c n 1).run get).2 = true}).toReal - benchmark D 1| ≤
      2 * r * benchmark D 1 + ((C.offers e).card : ℝ) *
        ((2 * (B * D))^n / (Nat.factorial (n+1) : ℝ)) := by
  classical
  let C := physicalCatalog g os.toFinset hw
  let c : Call Root g os L := rootCall tag {e}
  have hbd (e : CutEdge g) : ((C.offers e).card : ℝ) ≤ B * D :=
    (div_le_iff₀ hD).mp (hCount e)
  have hBD : 0 ≤ B * D := mul_nonneg hB hD.le
  obtain ⟨M,hM,hV,_,_⟩ := exists_continuous_pairedOnUnit C hBD hbd
  have hchild := cutCatalog_child_nonempty (os.toFinset.attach)
    (physicalFace g os.toFinset hw) (physicalFace_card g os.toFinset hw) hmin
  have hs := normalizedFinalTime_pos hD
  have hh := true_cavity_logtime_stable C (cutCatalog_incidence _ _ _) hchild M hM hV
    hD hr0 hr hδ hB hP hE hCount hForce hSmall (normalizedFinalTime D) ⟨hs.le, le_rfl⟩
  have he := terminal_cavity_calibration C M hM hV hchild e hD (ε := r) (by linarith)
    ((le_add_of_nonneg_right (norm_nonneg _)).trans (hh.trans hSmall.le))
  have hbench := benchmark_pos hD.le (by norm_num : (0:ℝ) ≤ 1)
  have he' : |C.survive (extendMap M) e 1 - benchmark D 1| ≤ 2 * r * benchmark D 1 := by
    rw [show C.survive (extendMap M) e 1 - benchmark D 1 =
      (C.survive (extendMap M) e 1 / benchmark D 1 - 1) * benchmark D 1 by
        field_simp [hbench.ne']]
    rw [abs_mul, abs_of_pos hbench]
    exact mul_le_mul_of_nonneg_right he hbench.le
  have ht : (1:ℝ) ∈ Icc 0 1 := by norm_num
  have hmass := physical_eager_probability hw n c
    (by simp [c, supportedFocus, rootCall])
    (by simpa [c, rootCall, History.empty] using hn) 1 ht
  rw [physicalTapePass, show c.focus = {e} by rfl, Finset.prod_singleton,
    show c.parent = none by rfl] at hmass
  change |((Measure.pi (fun _ : Address Root g os L => clockMeasure))
       {get | ((callScan c n 1).run get).2 = true}).toReal - benchmark D 1| ≤ _
  rw [hmass]
  have hFinite := private_tape_truncation_error C M hM hV hBD hbd n e ht
  simp only [one_pow, mul_one] at hFinite
  rw [abs_sub_comm] at hFinite
  calc
    _ ≤ _ := abs_sub_le _ (C.survive (extendMap M) e 1) _
    _ ≤ _ := by linarith

end JSP960.BookPrivateCavity

