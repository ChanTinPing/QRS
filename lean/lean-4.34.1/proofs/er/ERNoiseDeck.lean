module

public import ERFreshRead
public import Response.ERLower.CanonicalDeck
public import Response.SATGraph.Smoothed
@[expose] public section

/-! The auxiliary deck uses oriented request counts for smoothing,
then folds them onto reversal classes. At feasible inventories it is
exactly the actual law of the uniform typed order. -/
noncomputable section
namespace Response.ERLower.Noise
open Equiv Finset Response.ER Response.ER.Profile Response.ER.Probe Response.SATGraph Pairing
open Response.Observation
open scoped Classical

variable {A S I : Type} [Fintype A] [Fintype S] [Fintype I] {rev : A → A}
    (hr : Function.Involutive rev) (w : S → A)

theorem fits (r : I → A) (d : BlankOrder rev w r) (a : ReversalClass rev) :
    singleCounts (canonical rev hr ∘ r) a ≤ singleCap (rev:=rev) w Subtype.val a := by
  let R := canonical rev hr ∘ r
  let u := (canonicalLens rev r hr).apply (blank rev w) d
  let T := {i : I // R i = a}
  have eq (i : T) (b : Bool) : w (u.old (i.val,b)) = endLabel (rev:=rev) Subtype.val a b := by
    rw [u.label]
    change rev (if b then (R i.val).val else rev (R i.val).val) = _
    rw [i.property]
    cases b
    · exact hr _
    · rfl
  have one (b : Bool) : Fintype.card T ≤ supply w (endLabel (rev:=rev) Subtype.val a b) := by
    let f : T → {x // w x = endLabel (rev:=rev) Subtype.val a b} :=
      fun x => ⟨u.old (x.val,b),eq x b⟩
    exact Fintype.card_le_of_injective f fun _ _ he => Subtype.ext
      (congrArg Prod.fst (u.inj (congrArg Subtype.val he)))
  have count : singleCounts (canonical rev hr ∘ r) a = Fintype.card T :=
    by unfold singleCounts; congr 1; exact Subsingleton.elim _ _
  rw [count]
  unfold singleCap
  split
  next fix =>
    have same (b : Bool) : endLabel (rev:=rev) Subtype.val a b = a.val := by
      cases b
      · rfl
      · exact fix.symm
    let f : T × Bool → {x // w x = a.val} :=
      fun x => ⟨u.old (x.1.val,x.2),(eq x.1 x.2).trans (same x.2)⟩
    have inj : Function.Injective f := by
      intro x y he
      have h := u.inj (congrArg Subtype.val he)
      exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (@Prod.snd I Bool) h)
    have le := Fintype.card_le_of_injective f inj
    rw [Fintype.card_prod,Fintype.card_bool] at le
    exact (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr le
  exact le_min (one false) (one true)

def fold (v : Counts A) (a : ReversalClass rev) :=
  ∑ b, if canonical rev hr b = a then v b else 0

def read (f : Graph S → ℝ) (v : Counts A) :=
  deckValue (singleDeck w Subtype.val (canonical_separated rev hr))
    (fold hr v) (singleDeck_compatible w Subtype.val hr (canonical_separated rev hr))
    (fun P => f P.adj)

theorem fold_hist (r : I → A) :
    fold hr (singleCounts r) = singleCounts (canonical rev hr ∘ r) := by
  funext a
  simp only [fold,singleCounts,Fintype.card_subtype,card_filter,ite_sum_zero]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single (r i)]
  · simp
  · intro j _ ne
    simp [Ne.symm ne]
  simp

theorem exact_read (r : I → A) (ok : Nonempty (BlankOrder rev w r)) (f : Graph S → ℝ) :
    orderRead hr w r f = read hr w f (singleCounts r) := by
  rw [orderRead,dite_eq_left ok,read,fold_hist]
  exact canonical_deck_law rev r w hr (fits hr w r (Classical.choice ok)) (fun P => f P.adj)

theorem fold_raise (v : Counts A) (a : A) :
    fold hr (v + Observation.unit a) = fold hr v + Observation.unit (canonical rev hr a) := by
  funext b
  simp only [fold,Pi.add_apply,ite_add_zero,sum_add_distrib,Observation.unit]
  congr 1
  rw [sum_eq_single a]
  · simp
  · intro j _ ne
    simp [Ne.symm ne]
  simp

theorem read_raise {f : Graph S → ℝ} {c : ℝ} (hc : 0 ≤ c) (short : ShortGraph c f)
    (v : Counts A) (a b : A) :
    read hr w f (v + Observation.unit a) ≤ read hr w f (v + Observation.unit b) + 4*c := by
  rw [read,read,fold_raise,fold_raise]
  let D := singleDeck w Subtype.val (canonical_separated rev hr)
  let W := uniform (Shuffle w)
  unfold deckValue
  rw [← avg_const W (4*c),← Probe.add]
  apply Probe.mono
  intro e
  exact (short _ _).trans (add_le_add le_rfl
    ((D.shuffled e).change_cost (fold hr v) (canonical rev hr a) (canonical rev hr b) hc))

theorem read_delta {f : Graph S → ℝ} {c : ℝ} (hc : 0 ≤ c) (short : ShortGraph c f)
    (o b : A) (v : Counts A) : |delta (read hr w f) o b v| ≤ 4*c := by
  rw [delta,abs_le]
  constructor <;> linarith only [read_raise hr w hc short v o b,read_raise hr w hc short v b o]

#print axioms exact_read
#print axioms read_delta
end Response.ERLower.Noise
