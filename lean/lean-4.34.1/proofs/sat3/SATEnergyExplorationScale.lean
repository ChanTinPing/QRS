module

public import SATEnergyAdaptiveLocal
@[expose] public section

/-!
# A finite typed-forest exploration scale

Expose at most n physical pairs. The pin set has at most 2n sockets.
If the original source and target colours each have at least C sockets
and C>H+2n, where H bounds the source-class hole stock, an unmatched
witness exists automatically for any fresh source. At that history the
bounded query discrepancy is at most H/(C−2n)+(2n+D*|seen|)/C.
Combining this with the separate size-biased word-law estimate gives
the bounded exploration input; no assertion of convergence of latent
warning laws is made here.
-/
noncomputable section
open scoped Classical BigOperators
namespace Response.SATModel.EnergyBridge
open Finset Response.ER Response.ER.Pins Response.SATGraph

variable {S A V : Type} {rev : A → A} {col : S → A}

theorem mateTrace_length (P : Pairing rev col) (next : List (S × S) → S) (n : ℕ) :
    (mateTrace P next n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [mateTrace,List.length_append,ih,List.length_singleton]

theorem tracePins_card (P : Pairing rev col) (next : List (S × S) → S) (n : ℕ) :
    (tracePins P next n).card ≤ 2*n := by
  let T := (mateTrace P next n).toFinset
  have h : T.card ≤ n := (List.toFinset_card_le _).trans_eq (mateTrace_length P next n)
  unfold tracePins
  refine (Finset.card_union_le _ _).trans ?_
  exact (Nat.add_le_add ((Finset.card_image_le (s := T)).trans h)
    ((Finset.card_image_le (s := T)).trans h)).trans_eq (by omega)

variable [Fintype S]
abbrev AllColour (col : S → A) (a : A) := {x : S // col x = a}

theorem class_less_pins (pins : Finset S) (a : A) :
    Fintype.card (AllColour col a) ≤ Fintype.card (UnseenColour col pins a) + pins.card := by
  rw [Fintype.card_subtype,Fintype.card_subtype]
  refine (Finset.card_le_card (t := (Finset.univ.filter fun x => col x = a ∧ x ∉ pins) ∪ pins) ?_).trans
    (Finset.card_union_le _ _)
  intro s hs
  have hc := (mem_filter.mp hs).2
  by_cases h : s ∈ pins
  · exact mem_union_right _ h
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hc,h⟩)

theorem blockedOpposite_le (pins : Finset S) (x : S) :
    (blockedOpposite rev col x pins).card ≤ pins.card :=
  Finset.card_le_card_of_injOn (fun z : FullOpposite rev col x => z.val)
    (fun _ hz => (mem_filter.mp hz).2) (fun _ _ _ _ hz => Subtype.ext hz)

variable [Fintype A] {stock : A → ℕ}

omit [Fintype A] in
/-- This stock condition follows just from the two real fibre sizes
and the number of exposed physical pairs. -/
theorem stock_small_from_trace_floor (P : Pairing.Pool rev col stock)
    (next : List (S × S) → S) (n C H : ℕ)
    (hH : stock (col (traceSource P next n)) ≤ H)
    (hC : C ≤ Fintype.card (AllColour col (col (traceSource P next n))))
    (hgap : H+2*n < C) :
    stock (col (traceSource P next n)) <
      Fintype.card (UnseenColour col (tracePins P.val next n) (col (traceSource P next n))) := by
  have ha := class_less_pins (col := col) (tracePins P.val next n) (col (traceSource P next n))
  have hb := tracePins_card P.val next n
  omega

set_option maxHeartbeats 900000 in
theorem actual_adaptive_class_floor (P : Pairing.Pool rev col stock)
    (next : List (S × S) → S) (n C H : ℕ)
    (fresh : traceSource P next n ∉ tracePins P.val next n)
    (opposite : rev (col (traceSource P next n)) ≠ col (traceSource P next n))
    (hH : stock (col (traceSource P next n)) ≤ H)
    (hC : C ≤ Fintype.card (AllColour col (col (traceSource P next n))))
    (hC' : C ≤ Fintype.card (FullOpposite rev col (traceSource P next n)))
    (hgap : H+2*n < C)
    (owner : S → V) (seen : Finset V) (d : ℕ)
    (hdeg : ∀ v ∈ seen, (Finset.univ.filter (fun s => owner s = v)).card ≤ d)
    (good : S → ℝ) (miss hole : ℝ)
    (hg0 : ∀ s, 0 ≤ good s) (hg1 : ∀ s, good s ≤ 1)
    (hm0 : 0 ≤ miss) (hm1 : miss ≤ 1) (hh0 : 0 ≤ hole) (hh1 : hole ≤ 1) :
    letI : Nonempty (Pairing.Pool rev col stock) := ⟨P⟩
    let x := traceSource P next n
    letI : Nonempty (FullOpposite rev col x) :=
      Fintype.card_pos_iff.mp ((Nat.zero_lt_of_lt hgap).trans_le hC')
    |Probe.avg (Pins.after (Probe.uniform (Pairing.Pool rev col stock))
         (keep (fun Q => mateTrace Q.val next n = mateTrace P.val next n)))
        (fun Q => if Q.val.Hole x then hole else
          if owner (Q.val.mate x) ∈ seen then miss else good (Q.val.mate x)) -
      Probe.avg (Probe.uniform (FullOpposite rev col x)) (fun y => good y.val)| ≤
      (H:ℝ) / ((C:ℝ)-2*n) + (2*(n:ℝ)+seen.card*d) / (C:ℝ) := by
  dsimp only
  let x := traceSource P next n
  let old := tracePins P.val next n
  have hsmall := stock_small_from_trace_floor P next n C H hH hC hgap
  have hpins := tracePins_card P.val next n
  have hsource := class_less_pins (col := col) old (col x)
  have hlow : C ≤ Fintype.card (UnseenColour col old (col x))+2*n := by
    exact hC.trans (hsource.trans (Nat.add_le_add_left hpins _))
  have hc0 : (0:ℝ) < C := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hgap)
  have hch : 2*n < C := lt_of_le_of_lt (Nat.le_add_left _ _) hgap
  have hc1 : (0:ℝ) < (C:ℝ)-2*n := by exact sub_pos.mpr (by exact_mod_cast hch)
  have hd : ((C:ℝ)-2*n) ≤ Fintype.card (UnseenColour col old (col x)) := by
    apply sub_le_iff_le_add.mpr
    exact_mod_cast hlow
  have hh := actual_adaptive_owner_read_gap P next n fresh opposite hsmall owner seen d hdeg good miss hole
     hg0 hg1 hm0 hm1 hh0 hh1
  refine hh.trans ?_
  change (stock (col x) : ℝ) / Fintype.card (UnseenColour col old (col x)) +
      ((blockedOpposite rev col x old).card : ℝ) / Fintype.card (FullOpposite rev col x) +
      ((seen.card*d : ℕ) : ℝ) / Fintype.card (FullOpposite rev col x) ≤ _
  rw [add_assoc,← add_div]
  apply add_le_add
  · exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr hH) (Nat.cast_nonneg _)).trans
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hc1 hd)
  · have hblocked := (blockedOpposite_le (rev := rev) (col := col) old x).trans hpins
    have hnum : ((blockedOpposite rev col x old).card:ℝ) + (↑(seen.card*d:ℕ):ℝ)
        ≤ 2*(n:ℝ)+seen.card*d := by exact_mod_cast Nat.add_le_add_right hblocked _
    exact (div_le_div_of_nonneg_right hnum (Nat.cast_nonneg _)).trans
      (div_le_div_of_nonneg_left (by positivity) hc0 (Nat.cast_le.mpr hC'))

#print axioms mateTrace_length
#print axioms tracePins_card
#print axioms class_less_pins
#print axioms stock_small_from_trace_floor
#print axioms actual_adaptive_class_floor
end Response.SATModel.EnergyBridge
