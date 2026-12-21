module

public import Response.ERLower.PairingRatio
@[expose] public section

/-! The matching contribution to CAVITY (1), for a genuine observed
physical partial matching. No positivity condition on letter frequencies. -/
open Real Finset Fintype
open scoped Classical BigOperators
noncomputable section
namespace Response.ERLower.PairingOrbit
open Response.SATGraph
variable {S A : Type*} [Fintype S] [Fintype A] {w : S → A} {rev : A → A}

def lead (P : Pairing rev w) : ℝ :=
    (∑ s,xlog (allCount w s))-(∑ s,xlog (P.stock s))-
      (∑ s,xlog (matchedCount P s))/2 - totalPairs P

theorem log_typed_exact (hr : Function.Involutive rev) (P : Pairing rev w) :
    log (card (Pairing.Pool rev w P.stock)) =
      lead P + (∑ s,errFact (allCount w s)) -
        (∑ s,errFact (P.stock s)) - (∑ s,errFact (P.roots s)) := by
  have hh := paired_xlog hr P
  have hN : (card S:ℝ) = (totalHoles P:ℝ)+2*(totalPairs P:ℝ) := by
    exact_mod_cast total_slots P
  have hN' : (∑ s,(allCount w s:ℝ))=(card S:ℝ) := by
    exact_mod_cast total_labels w
  have hH : (∑ s,(P.stock s:ℝ))=(totalHoles P:ℝ) := by
    simp [totalHoles,Nat.cast_sum]
  have hM : (∑ s,(P.roots s:ℝ))=(totalPairs P:ℝ) := by
    simp [totalPairs,Nat.cast_sum]
  rw [log_typed hr P]
  unfold lead errFact at *
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib] at *
  linarith

omit [Fintype A] in
theorem stock_le_card (P : Pairing rev w) (s : A) : P.stock s ≤ card S :=
  Fintype.card_le_of_injective (fun x : P.Supply s => x.val) Subtype.val_injective

theorem roots_le_card (P : Pairing rev w) (s : A) : P.roots s ≤ card S :=
  Fintype.card_le_of_injective (fun x : P.Root s => x.val) Subtype.val_injective

theorem typed_lower (hr : Function.Involutive rev) (P : Pairing rev w) :
    lead P - 2*(card A:ℝ)*(1+log ((card S:ℝ)+1)) ≤ log (card (Pairing.Pool rev w P.stock)) := by
  rw [log_typed_exact hr P]
  let E : ℝ := 1+log ((card S:ℝ)+1)
  have hn : 0 ≤ ∑ s,errFact (allCount w s) :=
    Finset.sum_nonneg (fun s _ => errFact_nonneg _)
  have hh : (∑ s,errFact (P.stock s)) ≤ (card A:ℝ)*E := by
    calc
      _ ≤ ∑ _ : A,E := Finset.sum_le_sum (fun s _ => (errFact_bounded (stock_le_card P s)).2)
      _ = _ := by simp
  have hm : (∑ s,errFact (P.roots s)) ≤ (card A:ℝ)*E := by
    calc
      _ ≤ ∑ _ : A,E := Finset.sum_le_sum (fun s _ => (errFact_bounded (roots_le_card P s)).2)
      _ = _ := by simp
  change lead P - 2*(card A:ℝ)*E ≤ _
  linarith

theorem forget_lead (P : Pairing rev w) :
    lead (forget P) =
      xlog (card S) - xlog (totalHoles P) - xlog (2*totalPairs P)/2 - totalPairs P := by
  have h1 := total_labels (fun _ : S => ())
  have h2 := total_matched ((fun _ => rfl) : Function.Involutive (id : Unit → Unit)) (forget P)
  have h3 := forget_holes P
  have h4 := forget_pairs P
  unfold totalHoles at h3
  simp only [Fintype.sum_unique] at h1 h2 h3
  unfold lead
  simp only [Fintype.sum_unique,h1,h2,h3,h4,totalHoles]

omit [Fintype A] in
theorem untyped_upper (P : Pairing rev w) :
    log (card (Pairing.Pool (id : Unit → Unit) (fun _ : S => ()) (forget P).stock)) ≤
      lead (forget P) + (1+log ((card S:ℝ)+1)) := by
  rw [log_typed_exact (fun _ => rfl) (forget P)]
  simp only [Fintype.sum_unique]
  have h := total_labels (fun _ : S => ())
  simp only [Fintype.sum_unique] at h
  rw [h]
  linarith [(errFact_bounded (n:=card S) (N:=card S) le_rfl).2,
    errFact_nonneg ((forget P).stock default),errFact_nonneg ((forget P).roots default)]

theorem lead_difference (hr : Function.Involutive rev) (P : Pairing rev w) :
    lead (forget P)-lead P = countEntropy (allCount w)-countEntropy P.stock-
      countEntropy (matchedCount P)/2 := by
  unfold countEntropy
  rw [total_labels,total_matched hr P,← totalHoles,forget_lead]
  unfold lead
  ring

/-- Log likelihood price of demanding compatibility at a fixed word
and fixed hole stock. Compared with the uniform untyped matching on
the *same* physical sockets and *same* number of holes. The entropy term
equals one half the number of sockets times their Shannon entropy. -/
theorem matching_log_price (hr : Function.Involutive rev) (P : Pairing rev w) :
    log (card (Pairing.Pool (id : Unit → Unit) (fun _ : S => ()) (forget P).stock)) -
      log (card (Pairing.Pool rev w P.stock)) ≤
      countEntropy (allCount w)/2 +
        ((totalHoles P:ℝ)/2+2*(card A:ℝ)+1)*(1+log ((card S:ℝ)+1)) := by
  have hT := typed_lower hr P
  have hU := untyped_upper P
  have hD := lead_difference hr P
  have hE := entropy_remove_bound (allCount w) (matchedCount P) (matched_le hr P)
  have hs := total_slots P
  rw [total_labels,total_matched hr P,
    show card S - 2*totalPairs P=totalHoles P by omega] at hE
  have hH := countEntropy_nonneg P.stock
  linarith

end Response.ERLower.PairingOrbit
#print axioms Response.ERLower.PairingOrbit.matching_log_price
