module

public import TrueFourCycleSingleGateJoint
@[expose] public section

/-! Restoring finitely many selected triangles while requiring survival
of physical rim edges.  Only the newly enabled types are tested: the
ordinary disabled-world scan may include other target-touching types. -/
namespace JSP960.TrueFourCycle
open TerminalInvariants RemovalProcess RemovalTerminalLaw MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P
local instance : BEq Edge := instBEqOfDecidableEq

def offPrefix (off : Offer → Bool) (g : Graph) (L : List Offer) : Graph :=
  (scan g (L.filter fun T => !off T)).1

def gatesSafe (off : Offer → Bool) : Graph → List Offer → Prop
  | _, [] => True
  | g, T :: ts =>
    if off T = true then ¬Eligible g T ∧ gatesSafe off g ts
    else if Eligible g T then gatesSafe off (removeOffer g T) ts
    else gatesSafe off g ts

theorem offPrefix_cons (off : Offer → Bool) (g : Graph) (T : Offer) (L : List Offer) :
    offPrefix off g (T :: L) = offPrefix off
      (if !off T && decide (Eligible g T) then removeOffer g T else g) L := by
  cases h : off T <;> by_cases he : Eligible g T <;>
    simp [offPrefix,h,he,scan]

theorem gatesSafe_iff_each (off : Offer → Bool) (g : Graph) (L : List Offer) :
    gatesSafe off g L ↔ ∀ past T rest,
      L = past ++ T :: rest → off T = true → ¬Eligible (offPrefix off g past) T := by
  induction L generalizing g with
  | nil =>
    simp only [gatesSafe,true_iff]
    intro past T rest h
    cases past <;> simp at h
  | cons U L ih =>
    let g' := if !off U && decide (Eligible g U) then removeOffer g U else g
    have hSplit : gatesSafe off g (U :: L) ↔
        (off U = true → ¬Eligible g U) ∧ gatesSafe off g' L := by
      cases h : off U <;> by_cases he : Eligible g U <;> simp [gatesSafe,h,he,g']
    rw [hSplit,ih]
    constructor
    · intro h past T rest he ht
      cases past with
      | nil =>
        simp only [List.nil_append,List.cons.injEq] at he
        exact he.1 ▸ h.1 (he.1 ▸ ht)
      | cons p ps =>
        simp only [List.cons_append,List.cons.injEq] at he
        rcases he with ⟨hUP,he⟩
        subst p
        rw [offPrefix_cons]
        exact h.2 ps T rest he ht
    · intro h
      constructor
      · exact h [] U L rfl
      · intro past T rest he ht
        have hh := h (U :: past) T rest (by simp [he]) ht
        rw [offPrefix_cons] at hh
        exact hh

/-- Coupling identity on the positive event, with arbitrary many
restored types. This does not suppress all other target-touching
candidates: those candidates can remain in the ordinary scan. -/
theorem rim_survival_restore_iff (off : Offer → Bool) (target : List Edge)
    (g : Graph) (hg : g.Nodup) (L : List Offer)
    (hTouch : ∀ T ∈ L, off T = true → ∃ e ∈ target, e ∈ T.edges) :
    (∀ e ∈ target, e ∈ (scan g L).1) ↔
      (∀ e ∈ target, e ∈ offPrefix off g L) ∧ gatesSafe off g L := by
  induction L generalizing g with
  | nil => simp [scan,offPrefix,gatesSafe]
  | cons T L ih =>
    have ht := fun U hu => hTouch U (List.mem_cons_of_mem T hu)
    cases hOff : off T
    · by_cases hE : Eligible g T
      · simpa [scan,offPrefix,gatesSafe,hOff,hE] using
          ih (removeOffer g T) (remove_nodup hg T) ht
      · simpa [scan,offPrefix,gatesSafe,hOff,hE] using ih g hg ht
    · by_cases hE : Eligible g T
      · obtain ⟨e,he,hdel⟩ := hTouch T (List.mem_cons_self) hOff
        have hImpossible : ¬ (∀ e ∈ target, e ∈ (scan (removeOffer g T) L).1) := by
          intro h
          exact not_mem_remove_of_touched hg hdel (mem_of_mem_scan L _ (h e he))
        simp only [scan,if_pos hE,gatesSafe,if_pos hOff,not_true_eq_false,false_and,and_false,
          iff_false,hImpossible]
        simp [hE]
      · simpa [scan,offPrefix,gatesSafe,hOff,hE] using ih g hg ht

theorem rim_survival_restore_iff_prefix (off : Offer → Bool) (target : List Edge)
    (g : Graph) (hg : g.Nodup) (L : List Offer)
    (hTouch : ∀ T ∈ L, off T = true → ∃ e ∈ target, e ∈ T.edges) :
    (∀ e ∈ target, e ∈ (scan g L).1) ↔
      (∀ e ∈ target, e ∈ offPrefix off g L) ∧
        ∀ past T rest, L = past ++ T :: rest → off T = true →
          ¬Eligible (offPrefix off g past) T := by
  rw [rim_survival_restore_iff off target g hg L hTouch,gatesSafe_iff_each]

/-- If the two rim edges of a restored triangle survive the ordinary
scan at its horizon, they certainly survive at every literal prefix.
Thus the guard for this gate reads the one common chord and no other
resource. This is the pathwise source of the shared-lifetime square. -/
theorem chord_is_only_gate_guard (off : Offer → Bool) (target : List Edge)
    (g : Graph) (past rest : List Offer) (T : Offer) (chord : Edge)
    (hRim : ∀ e ∈ target, e ∈ offPrefix off g (past ++ rest))
    (hChord : chord ∈ T.edges)
    (hR : ∀ e ∈ T.edges, e ≠ chord → e ∈ target) :
    Eligible (offPrefix off g past) T ↔ chord ∈ offPrefix off g past := by
  have hInit (e : Edge) (he : e ∈ target) : e ∈ offPrefix off g past := by
    have h := hRim e he
    unfold offPrefix at h ⊢
    rw [List.filter_append,scan_append_graph] at h
    apply mem_of_mem_scan _ _ h
  constructor
  · intro h
    exact eligible_iff_edges.mp h chord hChord
  · intro h
    apply eligible_iff_edges.mpr
    intro e he
    by_cases hd : e = chord
    · simpa only [hd] using h
    · exact hInit e (hR e he hd)

end
end JSP960.TrueFourCycle
