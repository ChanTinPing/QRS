module

public import ERReportHole
public import Response.ERLower.FixedOffset
@[expose] public section

/-! Compose the exact physical-packet deletion with the one-use iid
orbit-histogram shift. The stock-to-matching kernel can use any bounded
test and is allowed a bounded fallback on incompatible histograms. -/
open scoped Classical BigOperators
open Finset Response.ER Response.ER.Probe Response.SATGraph Response.SATGraph.Pairing
open Response.Observation
noncomputable section
namespace Response.ERLower.ReportFixed

variable {A S J I : Type} [Fintype A] [Fintype S] [Fintype J] [Fintype I]
  {rev : A → A} {w : S → A} {u : J → A} {v : I → A}
  (hv : Function.Involutive rev) (stk : Counts A → A → ℕ)
  (f : (c : Counts A) → After rev w u (stk c) → ℝ) (fallback : Counts A → ℝ)

/-- The exact bounded test on the physical final pool with specified
holes and all other star ports leaving to distinct old ports. -/
def cutRead (c : Counts A) : ℝ :=
  if h : Nonempty (Pool rev w (fun a => demand rev u a + stk c a)) then
    haveI := h
    haveI := nonemptyPinnedExternal (w := w) (u := u) (v := v) hv (stk c)
    avg (uniform (PinnedExternal rev w u v (stk c))) (fun P => f c (removePinnedExternal (stk c) P))
  else fallback c

/-- Same test after drawing the shorter old pool and then a uniformly
compatible fresh injection. -/
def generatedRead (c : Counts A) : ℝ :=
  if h : Nonempty (Pool rev w (fun a => demand rev u a + stk c a)) then
    haveI := h
    let P := uniform (Pool rev w (fun a => demand rev u a + stk c a))
    avg P (fun Q => avg (uniform (Attachment Q.val u))
      (fun a => f c (poolEquiv hv w u (stk c) ⟨Q,a⟩)))
  else fallback c

theorem cutRead_exact (c : Counts A) :
    cutRead (v := v) hv stk f fallback c = generatedRead hv stk f fallback c := by
  unfold cutRead generatedRead
  split <;> rename_i h
  · have := h
    exact actual_packet_deletion (v := v) hv (stk c) (f c)
  · rfl

omit [Fintype A] in
theorem cutRead_bound (B : ℝ) (hf : ∀ c P, |f c P| ≤ B) (hb : ∀ c, |fallback c| ≤ B)
    (c : Counts A) : |cutRead (v := v) hv stk f fallback c| ≤ B := by
  unfold cutRead
  split
  · exact (abs_avg _ _).trans ((Probe.mono _ (fun P => hf c _)).trans_eq (avg_const _ B))
  · exact hb c

/-- When the actual deleted word supplies a fixed orbit list, remaining
requests can be drawn from the shorter iid histogram at the source's
`1/√m` rate. No new independence is claimed *after* selecting outward
attachments; the exact cut is already inside the bounded test. -/
theorem cut_then_shorter_iid (p : Probe.Law A) (n : ℕ) (offset : List A) {p₀ B : ℝ}
    (hp : 0 < p₀) (hp₀ : ∀ a, p₀ ≤ p.w a) (hf : ∀ c P, |f c P| ≤ B)
    (hb : ∀ c, |fallback c| ≤ B) :
    |avg (iid p (Fin (n + offset.length))) (fun r =>
      cutRead (v := v) hv stk f fallback (vector (List.ofFn r) - vector offset)) -
      avg (iid p (Fin n)) (fun r => generatedRead hv stk f fallback (vector (List.ofFn r)))| ≤
      (offset.length : ℝ) * (B / Real.sqrt (((n : ℝ) + 1) * p₀)) := by
  have h := iid_delete_offset p n offset (cutRead (v := v) hv stk f fallback)
    hp hp₀ (cutRead_bound (v := v) hv stk f fallback B hf hb)
  have he : (fun r : Fin n → A => generatedRead hv stk f fallback (vector (List.ofFn r))) =
      fun r => cutRead (v := v) hv stk f fallback (vector (List.ofFn r)) :=
    funext (fun r => (cutRead_exact (v := v) hv stk f fallback _).symm)
  rw [he]
  exact h

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.cutRead_exact
#print axioms Response.ERLower.ReportFixed.cut_then_shorter_iid
