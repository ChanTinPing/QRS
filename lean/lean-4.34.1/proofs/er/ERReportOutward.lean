module

public import ERReportCut
@[expose] public section

/-! Pay the probability of a failure to go outward under the already
pinned pool, never via an unconditional event divided by a rare hole. -/
open scoped Classical BigOperators
open Finset Response.ER Response.ER.Probe Response.ER.Pins Response.SATGraph Response.SATGraph.Pairing
noncomputable section
namespace Response.ERLower.ReportFixed

variable {X : Type} [Fintype X] [Nonempty X]

private theorem conditional_event_bias (P : X → Prop) [Nonempty {x // P x}] (f : X → ℝ)
    {δ B : ℝ} (hd : bad (uniform X) P ≤ δ) (hd' : δ < 1) (hf : ∀ x, |f x| ≤ B) :
    |avg (uniform {x // P x}) (fun x => f x.val) - avg (uniform X) f| ≤
      2 * B * δ / (1-δ) := by
  have hb : 0 ≤ B := (Probe.nonneg (uniform X) (fun x => abs_nonneg (f x))).trans
    ((Probe.mono (uniform X) hf).trans_eq (avg_const (uniform X) B))
  have h : 0 < prob (uniform X) (keep P) := by
    unfold bad at hd
    linarith only [hd,hd']
  let q := uniform X
  have e : avg (uniform {x // P x}) (fun x => f x.val) =
      avg q (fun x => (keep P).bit x * f x) / prob q (keep P) :=
    (after_event (keep P) P (fun _ => rfl) f).symm.trans
      ((eq_div_iff h.ne').mpr (by rw [mul_comm]; exact bayes q (keep P) f))
  have hn : avg q (fun x => |(keep P).bit x - 1|) = bad q P := by
    rw [bad_avg]
    apply congrArg (avg q)
    funext x
    by_cases hx : P x <;> simp [keep,hx]
  rw [e]
  have hU := normalizedTilt_bound q (keep P).bit f 1 B h hf
  rw [hn] at hU
  apply hU.trans
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by positivity)) h.le).trans ?_
  exact div_le_div_of_nonneg_left (mul_nonneg (by positivity)
    (by have hnn : 0 ≤ bad (uniform X) P := sub_nonneg.mpr (Pins.mem _ _).2
        exact hnn.trans hd)) (sub_pos.mpr hd') (by unfold bad at hd; linarith only [hd])

variable {A S J I : Type} [Fintype A] [Fintype S] [Fintype J] [Fintype I]
  {rev : A → A} {w : S → A} {u : J → A} {v : I → A}
  (hv : Function.Involutive rev) (k : A → ℕ)
  [Nonempty (Pool rev w (fun a => demand rev u a+k a))]

def freshSlots (S J : Type) [Fintype J] : Finset (S ⊕ J) :=
  univ.map ⟨Sum.inr, Sum.inr_injective⟩

omit [Fintype A] [Fintype S] [Fintype I] in
theorem external_iff_outward (P : Pairing rev (Sum.elim w u)) :
    P.External ↔ outward (freshSlots S J) P := by
  constructor
  · intro h i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨x,hx⟩ := h j
    exact ⟨Sum.inl x, by simp [freshSlots], hx⟩
  · intro h j
    obtain ⟨x,hx,ha⟩ := h (Sum.inr j) (by simp [freshSlots])
    cases x with
    | inl s => exact ⟨s,ha⟩
    | inr i => exact False.elim (hx (by simp [freshSlots]))

/-- The error of replacing a pinned physical matching by the actual
outward-conditioned old matching/injection, for a bounded test. -/
theorem outward_pick_error (F : PinnedPool rev (Sum.elim w u) v k → ℝ)
    {r B : ℝ} (hB : ∀ P, |F P| ≤ B) (hr : Fintype.card J * r < 1)
    (hs : ∀ j : J, (k (u j) : ℝ) + Fintype.card J ≤
      Fintype.card {z : S ⊕ J // Sum.elim w u z = u j} * r) :
    letI : Nonempty (PinnedExternal rev w u v k) := nonemptyPinnedExternal hv k
    letI : Nonempty (PinnedPool rev (Sum.elim w u) v k) := ⟨(Classical.choice inferInstance :
      PinnedExternal rev w u v k).val⟩
    |avg (uniform (PinnedExternal rev w u v k)) (fun P => F P.val) -
      avg (uniform (PinnedPool rev (Sum.elim w u) v k)) F| ≤
      2 * B * (Fintype.card J * r) / (1 - Fintype.card J * r) := by
  let nExternal : Nonempty (PinnedExternal rev w u v k) := nonemptyPinnedExternal hv k
  have nPool : Nonempty (PinnedPool rev (Sum.elim w u) v k) := ⟨(Classical.choice nExternal).val⟩
  have hpool : Nonempty (Pool rev (Sum.elim w u) k) :=
    ⟨deletePinned k (Classical.choice nPool)⟩
  have hset (i : S ⊕ J) (hi : i ∈ freshSlots S J) :
      (k (Sum.elim w u i) : ℝ) + (freshSlots S J).card ≤
        Fintype.card {z : S ⊕ J // Sum.elim w u z = Sum.elim w u i} * r := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
    rw [show (freshSlots S J).card = Fintype.card J by simp [freshSlots]]
    convert hs j using 2 <;> congr
  have hb := outward_after_pins (v := v) (w := Sum.elim w u) hv (freshSlots S J) hset
  have hbad : bad (uniform (PinnedPool rev (Sum.elim w u) v k))
      (fun P => P.val.val.cut.External) ≤ (Fintype.card J : ℝ) * r := by
    rw [bad_avg]
    have hCard : (freshSlots S J).card = Fintype.card J := by simp [freshSlots]
    rw [hCard] at hb
    refine (le_of_eq ?_).trans hb
    apply congrArg (avg (uniform (PinnedPool rev (Sum.elim w u) v k)))
    funext P
    by_cases h : P.val.val.cut.External
    · have hh := (external_iff_outward _).mp h
      simp [h,hh]
    · have hh : ¬outward (freshSlots S J) P.val.val.cut := fun hp => h ((external_iff_outward _).mpr hp)
      simp [h,hh]
  exact conditional_event_bias _ F hbad hr hB

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.outward_pick_error
