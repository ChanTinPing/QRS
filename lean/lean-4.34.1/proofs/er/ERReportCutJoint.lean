module

public import ERReportOrbit
public import Response.ERLower.PosteriorStability
@[expose] public section
/-! The actual count-shift estimate controls the full emitted joint law,
not only a test chosen before looking at its posterior. The emission may
retain the hidden stem, public matching and literal pins simultaneously. -/
open scoped Classical BigOperators
open Finset Real Response.ER Response.ER.Probe Response.SATGraph Response.SATGraph.Pairing
open Response.Observation
noncomputable section
namespace Response.ERLower.ReportFixed

theorem l1_of_bounded_tests {X : Type} [Fintype X] (P Q : Probe.Law X) {e : ℝ}
    (h : ∀ F : X → ℝ, (∀ x, |F x| ≤ 1) → |avg P F - avg Q F| ≤ e) :
    posteriorL1 P Q ≤ e := by
  let sign (x : X) : ℝ := if Q.w x ≤ P.w x then 1 else -1
  have hh := h sign (fun x => by unfold sign; split <;> norm_num)
  have eq : avg P sign - avg Q sign = posteriorL1 P Q := by
    unfold avg posteriorL1
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    rw [← sub_mul]
    unfold sign
    split
    next h₁ => rw [mul_one,abs_of_nonneg (sub_nonneg.mpr h₁)]
    next h₁ => rw [mul_neg_one,abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h₁))]
  have h0 : 0 ≤ posteriorL1 P Q := by unfold posteriorL1; positivity
  rw [eq,abs_of_nonneg h0] at hh
  exact hh

variable {A S J I X C : Type} [Fintype A] [Fintype C] [Fintype S] [Fintype J] [Fintype I] [Fintype X]
  {rev : A → A} {w : S → A} {u : J → A} {v : I → A}
  (hv : Function.Involutive rev) (stk : Counts C → A → ℕ)
  (emit : (c : Counts C) → After rev w u (stk c) → Probe.Law X) (fallback : Counts C → Probe.Law X)

/-- Conditional real parent, using the actual nominated holes and outward
event at fixed words/counts before any shortening. -/
def cutLaw (c : Counts C) : Probe.Law X :=
  if h : Nonempty (Pool rev w (fun a => demand rev u a + stk c a)) then
    haveI := h
    haveI := nonemptyPinnedExternal (w := w) (u := u) (v := v) hv (stk c)
    SATGraph.mix (uniform (PinnedExternal rev w u v (stk c)))
      (fun P => emit c (removePinnedExternal (stk c) P))
  else fallback c

/-- Corrected smaller pool, followed by the actual compatible attachment. -/
def reattachedLaw (c : Counts C) : Probe.Law X :=
  if h : Nonempty (Pool rev w (fun a => demand rev u a + stk c a)) then
    haveI := h
    SATGraph.mix (uniform (Pool rev w (fun a => demand rev u a + stk c a))) (fun Q =>
      SATGraph.mix (uniform (Attachment Q.val u))
        (fun a => emit c (poolEquiv hv w u (stk c) ⟨Q,a⟩)))
  else fallback c

omit [Fintype C] in
theorem cut_reattached_avg (c : Counts C) (F : X → ℝ) :
    avg (cutLaw (v := v) hv stk emit fallback c) F =
      avg (reattachedLaw hv stk emit fallback c) F := by
  unfold cutLaw reattachedLaw
  split <;> rename_i h
  · simp only [SATGraph.avg_mix]
    have := h
    exact actual_packet_deletion (v := v) hv (stk c) (fun P => avg (emit c P) F)
  · rfl

/-- Exact support-aware hidden/public offset comparison for the real
conditional cut. Positive probability of the initial named-hole query
and the exceptional outward failure are separate charges. -/
theorem cut_joint_shorter_iid (p : Probe.Law C) (n : ℕ) (offset : List C) {p₀ : ℝ}
    (hp : 0 < p₀) (hp₀ : ∀ a, p₀ ≤ p.w a) :
    posteriorL1
      (SATGraph.mix (iid p (Fin (n + offset.length))) (fun r =>
        cutLaw (v := v) hv stk emit fallback (vector (List.ofFn r) - vector offset)))
      (SATGraph.mix (iid p (Fin n)) (fun r =>
        reattachedLaw hv stk emit fallback (vector (List.ofFn r)))) ≤
      (offset.length : ℝ) / Real.sqrt (((n : ℝ) + 1) * p₀) := by
  apply l1_of_bounded_tests
  intro F hF
  have normAvg (Q : Probe.Law X) : |avg Q F| ≤ 1 :=
    (abs_avg _ _).trans ((Probe.mono _ hF).trans_eq (avg_const _ _))
  simp only [SATGraph.avg_mix,← cut_reattached_avg (v := v) hv stk emit fallback]
  have e := iid_delete_offset p n offset (fun c => avg (cutLaw (v := v) hv stk emit fallback c) F)
    hp hp₀ (fun c => normAvg _)
  simpa only [mul_one_div] using e

variable (orbitStock : Counts (RequestOrbit rev) → A → ℕ)
  (orbitEmit : (c : Counts (RequestOrbit rev)) → After rev w u (orbitStock c) → Probe.Law X)
  (orbitFallback : Counts (RequestOrbit rev) → Probe.Law X)

/-- This is the physical oriented request source, with exact projection
to its reversal orbits. Physical letters A and the orbit alphabet are
deliberately different types. -/
theorem actual_cut_joint_orbit (p : Probe.Law A) (n : ℕ) (offset : List (RequestOrbit rev)) {p₀ : ℝ}
    (hp : 0 < p₀) (hp₀ : ∀ a, p₀ ≤ p.w a) :
    posteriorL1
      (SATGraph.mix (iid p (Fin (n + offset.length))) (fun r =>
        cutLaw (v := v) hv orbitStock orbitEmit orbitFallback
          (vector (List.ofFn (orbitOf rev ∘ r)) - vector offset)))
      (SATGraph.mix (iid p (Fin n)) (fun r =>
        reattachedLaw hv orbitStock orbitEmit orbitFallback (vector (List.ofFn (orbitOf rev ∘ r))))) ≤
      (offset.length : ℝ) / Real.sqrt (((n : ℝ) + 1) * p₀) := by
  apply l1_of_bounded_tests
  intro F hF
  have normAvg (Q : Probe.Law X) : |avg Q F| ≤ 1 :=
    (abs_avg _ _).trans ((Probe.mono _ hF).trans_eq (avg_const _ _))
  simp only [SATGraph.avg_mix,← cut_reattached_avg (v := v) hv orbitStock orbitEmit orbitFallback]
  have e := actual_orbit_offset p rev n offset
    (fun c => avg (cutLaw (v := v) hv orbitStock orbitEmit orbitFallback c) F)
    hp hp₀ (fun _ => normAvg _)
  simpa only [mul_one_div] using e

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.cut_joint_shorter_iid

#print axioms Response.ERLower.ReportFixed.actual_cut_joint_orbit
