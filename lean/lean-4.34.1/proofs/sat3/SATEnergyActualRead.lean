module

public import SATEnergyHoleCost
public import SATEnergyAdaptiveReveal
@[expose] public section

/-!
# One physical typed read compared to its full-colour kernel

On the original uniformly conditioned matching, a not-yet-revealed source
may be a hole. Conditional on not being a hole, its actual target is
uniform over unseen opposite-colour sockets. Together these two exact
statements give a single response bound before any replacement model is
introduced: actual hole stock plus actual depleted partners.
-/
noncomputable section
open scoped Classical BigOperators
namespace Response.SATModel.EnergyBridge
open Finset Response.ER Response.ER.Pins Response.SATGraph Equiv

theorem avg_after_gap {X : Type} [Fintype X] (p : Probe.Law X) (K : Pins.Query X) (f : X → ℝ)
    (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) :
    |Probe.avg p f - Probe.avg (Pins.after p K) f| ≤ 1-Pins.prob p K := by
  let a := Probe.avg (Pins.after p K) f
  let b := Probe.avg (Pins.after p (Pins.flip K)) f
  have he := Pins.restore p K f
  unfold Pins.observe at he
  rw [Pins.opposite] at he
  have he' : Probe.avg p f - a = (1-Pins.prob p K)*(b-a) := by
    change Pins.prob p K * a + (1-Pins.prob p K) * b = Probe.avg p f at he
    rw [← he]
    ring
  have ha0 : 0 ≤ a := Probe.nonneg _ h0
  have hb0 : 0 ≤ b := Probe.nonneg _ h0
  have ha1 : a ≤ 1 := (Probe.mono _ h1).trans_eq (Probe.avg_const _ _)
  have hb1 : b ≤ 1 := (Probe.mono _ h1).trans_eq (Probe.avg_const _ _)
  have h : |b-a| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  change |Probe.avg p f-a| ≤ _
  rw [he',abs_mul,abs_of_nonneg (sub_nonneg.mpr (Pins.mem p K).2)]
  exact mul_le_of_le_one_right (sub_nonneg.mpr (Pins.mem p K).2) h

variable {S A : Type} [Fintype S] [Fintype A]
variable {rev : A → A} {col : S → A} {stock : A → ℕ}
variable {pins : Finset S} {record : S → S}

abbrev FullOpposite (rev : A → A) (col : S → A) (x : S) :=
  {y : S // col y = rev (col x)}

def blockedOpposite (rev : A → A) (col : S → A) (x : S) (pins : Finset S) :
    Finset (FullOpposite rev col x) :=
  Finset.univ.filter fun y => y.val ∈ pins

def unseenOppositeEquiv (x : S) :
    Remaining (blockedOpposite rev col x pins) ≃ UnseenPartner rev col pins x where
  toFun y := ⟨y.val.val,y.val.property,fun h => y.property (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)⟩
  invFun y := ⟨⟨y.val,y.property.1⟩,fun h => y.property.2 (Finset.mem_filter.mp h).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem uniform_same_fintype {T : Type} [Nonempty T] (F G : Fintype T) (f : T → ℝ) :
    @Probe.avg T F (@Probe.uniform T F ‹Nonempty T›) f =
      @Probe.avg T G (@Probe.uniform T G ‹Nonempty T›) f := by
  have he : F = G := Subsingleton.elim _ _
  subst G
  rfl

set_option maxHeartbeats 500000 in
theorem actual_pinned_read_gap (x : S) (hx : x ∉ pins) (hdiff : rev (col x) ≠ col x)
    (hrecord : ∀ u ∈ pins, record u ∈ pins)
    [Nonempty (PinnedPool rev col stock pins record)]
    [Nonempty (MatchedAt (rev := rev) (col := col) (stock := stock) (pins := pins) (record := record) x)]
    [Nonempty (UnseenPartner rev col pins x)] [Nonempty (FullOpposite rev col x)]
    (goodRead : S → ℝ) (holeRead : PinnedPool rev col stock pins record → ℝ)
    (hg0 : ∀ s, 0 ≤ goodRead s) (hg1 : ∀ s, goodRead s ≤ 1)
    (hh0 : ∀ P, 0 ≤ holeRead P) (hh1 : ∀ P, holeRead P ≤ 1) :
    |Probe.avg (Probe.uniform (PinnedPool rev col stock pins record))
        (fun P => if P.val.val.Hole x then holeRead P else goodRead (P.val.val.mate x)) -
      Probe.avg (Probe.uniform (FullOpposite rev col x)) (fun y => goodRead y.val)| ≤
      (stock (col x) : ℝ) / Fintype.card (UnseenColour col pins (col x)) +
        ((blockedOpposite rev col x pins).card : ℝ) / Fintype.card (FullOpposite rev col x) := by
  classical
  let q := Probe.uniform (PinnedPool rev col stock pins record)
  let read := fun P : PinnedPool rev col stock pins record =>
    if P.val.val.Hole x then holeRead P else goodRead (P.val.val.mate x)
  let K := keep (fun P : PinnedPool rev col stock pins record => ¬ P.val.val.Hole x)
  let a := Probe.avg (Pins.after q K) read
  let r := Probe.avg (Probe.uniform (FullOpposite rev col x)) (fun y => goodRead y.val)
  have h0 (P) : 0 ≤ read P := by
    unfold read
    split_ifs
    · exact hh0 P
    · exact hg0 _
  have h1 (P) : read P ≤ 1 := by
    unfold read
    split_ifs
    · exact hh1 P
    · exact hg1 _
  have hafter : a = Probe.avg (Probe.uniform (UnseenPartner rev col pins x))
      (fun y => goodRead y.val) := by
    unfold a q K
    rw [uniform_actual_history_fibre]
    have he (P : MatchedAt (rev := rev) (col := col) (stock := stock) (pins := pins) (record := record) x) :
        read P.val = goodRead (physicalMate x hx hrecord P).val := by
      change (if P.val.val.val.Hole x then holeRead P.val else goodRead (P.val.val.val.mate x)) = _
      rw [ite_eq_right P.property]
      rfl
    simp only [he]
    have hPhysical := uniform_pinned_local_partner (rev := rev) (col := col) (stock := stock)
      (pins := pins) (record := record) x hx hdiff hrecord (fun y => goodRead y.val)
    refine Eq.trans ?_ hPhysical
    exact uniform_same_fintype _ _ _
  have hhole : 1-Pins.prob q K = Probe.avg q (poolHoleBill x) := by
    rw [← Pins.opposite]
    apply congrArg (Probe.avg q)
    funext P
    by_cases h : P.val.val.Hole x <;> simp [Pins.flip,K,keep,poolHoleBill,h]
  have hreal : |Probe.avg q read-a| ≤ (stock (col x) : ℝ) /
        Fintype.card (UnseenColour col pins (col x)) := by
    refine (avg_after_gap q K read h0 h1).trans ?_
    rw [hhole]
    exact uniform_pinned_hole_bound hrecord (col x) (⟨x,rfl,hx⟩ : UnseenColour col pins (col x))
  have hrem : Nonempty (Remaining (blockedOpposite rev col x pins)) :=
    ⟨(unseenOppositeEquiv x).symm (Classical.choice inferInstance)⟩
  have herem : a = Probe.avg (Probe.uniform (Remaining (blockedOpposite rev col x pins)))
      (fun y => goodRead y.val.val) := by
    rw [hafter]
    unfold Probe.avg
    rw [← Equiv.sum_comp (unseenOppositeEquiv x (rev := rev) (col := col) (pins := pins))]
    simp only [Probe.uniform, ← Fintype.card_congr
      (unseenOppositeEquiv x (rev := rev) (col := col) (pins := pins)),unseenOppositeEquiv]
    rfl
  have htail : |a-r| ≤ ((blockedOpposite rev col x pins).card : ℝ) /
      Fintype.card (FullOpposite rev col x) := by
    rw [herem]
    have hr' := uniform_removed_gap (blockedOpposite rev col x pins) (fun y => goodRead y.val)
      (fun y => hg0 y.val) (fun y => hg1 y.val)
    refine le_trans ?_ hr'
    apply le_of_eq
    exact congrArg (fun w : ℝ => |w-r|) (uniform_same_fintype _ _ _)
  change |Probe.avg q read-r| ≤ _
  exact (abs_sub_le _ a _).trans (add_le_add hreal htail)

#print axioms avg_after_gap
#print axioms actual_pinned_read_gap
end Response.SATModel.EnergyBridge
