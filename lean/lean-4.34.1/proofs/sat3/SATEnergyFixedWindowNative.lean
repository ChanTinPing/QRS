module

public import SATEnergyFixedWindowPlay
@[expose] public section
/-! All decoded test banks, uniformly in their size, depend only on the
zero-level projection. The arbitrary filler letter is never consumed on
a completed queue. Thus pointwise convergence of the countably many
ordered, signed depth-zero transcript atoms suffices. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 155000
open scoped Classical ENNReal Topology
open MeasureTheory Filter Response.ER Response.SATGraph Response.SATGraph.Slate
namespace Response.SATModel.EnergyBridge.WindowTrace
open CensusReturn Schedule RepairClockInput FixedBank
attribute [local instance 2500] FixedBank.bankFin
attribute [local instance] listSpace listSingle

theorem pad_independent (d r : ℕ) (p q : X d) :
    complete (native d p) r none = complete (native d q) r none := by
  apply all_windows r (fun t => complete (native d p) r t = complete (native d q) r t)
  · rw [complete_empty,complete_empty]
  intro t ht ih
  have he : native d p t = native d q t := by
    cases t with
    | none => rfl
    | some zs =>
      cases zs with
      | nil => contradiction
      | cons z t => obtain ⟨b,v,j⟩ := z; rfl
  rw [complete_cons _ _ _ ht,complete_cons _ _ _ ht,he]
  simp_rw [ih]

def projected (r d : ℕ) : Measure (PlainWindow 0) :=
  (complete (native d (defaultSignedEdge d)) r none).map
    (List.map (projectWordPort (projectSignedReport (Nat.zero_le d))))

instance projected_prob (r d : ℕ) : IsProbabilityMeasure (projected r d) := by
  unfold projected
  exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).2
    (complete_probability _ _ (native_read_prob _ _))

theorem bank_projected (d : ℕ) (p : X d) (δ : UnitInterval) (caps : List ℕ) (L : ℕ)
    (i : Bank caps L) (r : ℕ) :
    (complete (native d p) r none).real (observe r (FixedBank.test δ caps L (visibleHit d) i)) =
      (projected r d).real (observe r (FixedBank.test δ caps L (visibleHit 0) i)) := by
  let f := projectSignedReport (Nat.zero_le d)
  have hs : ∀ x, (f x).1 = x.1 := fun _ => rfl
  have hh : ∀ x, visibleHit 0 (f x).2 = visibleHit d x.2 := fun _ => rfl
  have he (a : List (LogEntry (X d))) (N : Address → ℕ) :
      Valid L (a.map (Post.entry f)) N ↔ Valid L a N := by
    simp only [Valid,List.map_map]
    rfl
  have hp (a : List (LogEntry (X d))) :
      profiles caps L (visibleHit 0) (a.map (Post.entry f)) = profiles caps L (visibleHit d) a := by
    simp only [profiles,he,decoded_packet f hs,decoded_mark f (visibleHit d) (visibleHit 0) hs hh]
  have ht : Post.pull f (FixedBank.test δ caps L (visibleHit 0) i) = FixedBank.test δ caps L (visibleHit d) i := by
    funext a l
    unfold Post.pull FixedBank.test
    rw [hp]
  unfold projected
  rw [Post.observe_prob,ht,pad_independent d r p (defaultSignedEdge d)]

theorem uniform_of_pointwise {Ω : Type} [Countable Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) (P : ℕ → Measure Ω) [IsProbabilityMeasure μ] [∀ n, IsProbabilityMeasure (P n)]
    (ha : ∀ x, Tendsto (fun n => (P n).real {x}) atTop (𝓝 (μ.real {x})))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ E : Set Ω, |(P n).real E - μ.real E| < ε := by
  obtain ⟨F,_,hF⟩ := CensusReturn.exists_positive_window_witness μ (half_pos he)
  have hp : ∀ᶠ n : ℕ in atTop, ∀ H ∈ F.powerset,
      μ.real (↑H : Set Ω) - ε/2 < (P n).real (↑H : Set Ω) := by
    refine (eventually_all_finset F.powerset).mpr ?_
    intro H _
    have ht : Tendsto (fun n => (P n).real (↑H : Set Ω)) atTop (𝓝 (μ.real (↑H : Set Ω))) := by
      rw [← sum_measureReal_singleton H (μ := μ)]
      simp_rw [← sum_measureReal_singleton H]
      exact tendsto_finsetSum _ (fun i _ => ha i)
    exact ht.eventually (lt_mem_nhds (by linarith))
  filter_upwards [hp] with n hn
  have hd (E : Set Ω) : μ.real E - (P n).real E < ε := by
    let H := F.filter (fun x => x ∈ E)
    have hsub : (↑H : Set Ω) ⊆ E := fun _ h => (Finset.mem_filter.mp h).2
    have hs : E ⊆ (↑H : Set Ω) ∪ (↑F : Set Ω)ᶜ := by
      intro x hx
      by_cases h : x ∈ F
      · exact Or.inl (Finset.mem_filter.mpr ⟨h,hx⟩)
      · exact Or.inr h
    have h₁ := (measureReal_mono (μ := μ) hs).trans (measureReal_union_le _ _)
    have h₂ := (hn H (Finset.mem_powerset.mpr (Finset.filter_subset _ _))).trans_le
      (measureReal_mono hsub)
    linarith
  intro E
  have h := hd Eᶜ
  rw [measureReal_compl (Set.to_countable E).measurableSet,
    measureReal_compl (Set.to_countable E).measurableSet] at h
  have h₁ : μ.real Set.univ = 1 := by simp [Measure.real]
  have h₂ : (P n).real Set.univ = 1 := by simp [Measure.real]
  rw [abs_lt]
  exact ⟨by linarith [hd E],by linarith⟩

def ActualWindows : Prop :=
  ∀ caps : List ℕ, ∃ μ : Measure (PlainWindow 0), IsProbabilityMeasure μ ∧
   (∀ x, Tendsto (fun d => (projected (2*caps.sum+2) d).real {x}) atTop (𝓝 (μ.real {x}))) ∧
    ∀ (δ : UnitInterval) (_ : 0 < δ.val) (L : ℕ),
      Probe.avg (FixedBank.law δ caps L) (fun i => μ.real
        (observe (2*caps.sum+2) (FixedBank.test δ caps L (visibleHit 0) i))) ≤
        (actualRootClockLaw δ).real (cappedRootFailure caps)

theorem comparison_of_windows (h : ActualWindows) : NativeComparison := by
  intro δ hδ caps η hη
  obtain ⟨μ,hμ,ha,hb⟩ := h caps
  filter_upwards [uniform_of_pointwise μ (projected (2*caps.sum+2)) ha hη] with d hd
  intro p L
  simp_rw [bank_projected]
  exact (bank_bound _ _ hd (FixedBank.law δ caps L) (fun i => observe (2*caps.sum+2) (FixedBank.test δ caps L (visibleHit 0) i))).trans (add_le_add_left (hb δ hδ L) _)

#print axioms projected_prob
#print axioms comparison_of_windows
end Response.SATModel.EnergyBridge.WindowTrace
end
