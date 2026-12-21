module

public import ZigzagPosMomHighLayout
@[expose] public section

/-! The layout for distinct marks. The intersection of the two
top-block families is the sole extra drift of forced labels. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue

namespace CountGate
variable {x b k : ℕ} {P Q : Finset (Block x)} {T Θ : ℝ}

def markedPair (b k : ℕ) (P Q : Finset (Block x)) (T : ℝ) (a : Fin x → Bool × Bool) :
    Mark x b := (highMarkedTerm k P T a true).pair (highMarkedTerm k Q T a false)

theorem prod_prob (hb : 2 ≤ b) (a : Fin x → Bool × Bool) (i : Label x b) :
    let z := overlapLabelProb (probs b k a true) (probs b k a false) i
    0 ≤ z ∧ z ≤ zcap x b k^2 := by
  obtain ⟨s,h⟩ := probs_bounds (k:=k) hb a true i
  obtain ⟨t,d⟩ := probs_bounds (k:=k) hb a false i
  rw [sq]
  exact ⟨mul_nonneg s t,mul_le_mul h d t (zcap_nn ..)⟩

theorem pair_tag (hb : 2 ≤ b) (small : zcap x b k ≤ 1/2)
    (P Q : Finset (Block x)) (T : ℝ) (a : Fin x → Bool × Bool) :
    let m := markedPair b k P Q T a
    let s := probs b k a true
    let r := probs b k a false
    probTag m.tag = (fun i => s i+r i-s i*r i) ∧
      (∀ i, topTilt x k b ≤ m.tag i) ∧ ∀ i, probTag m.tag i ≤ 2*zcap x b k := by
  intro m s r
  obtain ⟨e,h⟩ := penalties hb small a true
  obtain ⟨f,g⟩ := penalties hb small a false
  have eq : probTag m.tag = (fun i => s i+r i-s i*r i) := by
    unfold s r
    rw [← e,← f]
    funext i
    change 1-exp (-(highLabelPenalty b (topTilt x k b) a true i+
      highLabelPenalty b (topTilt x k b) a false i)) = _
    unfold probTag
    rw [neg_add,exp_add]
    ring
  refine ⟨eq,?_,?_⟩
  · intro i
    change _ ≤ highLabelPenalty b (topTilt x k b) a true i+highLabelPenalty b (topTilt x k b) a false i
    linarith only [h i,g i,tilt_nn x k b]
  intro i
  rw [eq]
  unfold s r
  exact (sub_le_self _ (prod_prob (k:=k) hb a i).1).trans (by
    linarith only [(probs_bounds (k:=k) hb a true i).2,(probs_bounds (k:=k) hb a false i).2])

theorem pair_field (hb : 2 ≤ b) (hx : b ≤ x) (cap : |T| ≤ Θ)
    (P Q : Finset (Block x)) (a : Fin x → Bool × Bool) {e} (he : e ∈ ER.pairs x) :
    |(markedPair b k P Q T a).field e| ≤ fcap x b k Θ := by
  have f := field_bound (k:=k) hb hx a true cap he
  have g := field_bound (k:=k) hb hx a false cap he
  exact ((abs_add_le ..).trans (add_le_add f g)).trans_eq (by unfold fcap;ring)

theorem layout_pair (hb : 2 ≤ b) (hx : b ≤ x) (small : zcap x b k ≤ 1/2)
    (p : Shape P b k) (q : Shape Q b k) (cap : |T| ≤ Θ)
    {a : Fin x → Bool × Bool} (g : Good b k a true) (v : Good b k a false)
    (cross : expected x b*zcap x b k^2 ≤ driftCap x/2)
    :
    let m := markedPair b k P Q T a
    Layout true m.forced m.field m.tag (2*zcap x b k) (fcap x b k Θ) := by
  intro m
  have f := twoPlacements_forcing_bounds p.dis q.dis p.cap q.cap
  obtain ⟨e,d,w⟩ := pair_tag hb small P Q T a
  refine ⟨f.1,f.2.1,f.2.2,by simp,fun _ he => pair_field hb hx cap P Q a he,
    fun i => ⟨(tilt_nn ..).trans (d i),w i⟩,?_⟩
  let z := overlapLabelProb (probs b k a true) (probs b k a false)
  have c : fairIntensity z ≤ driftCap x/2 :=
    (fairIntensity_le z (fun i => (prod_prob (k:=k) hb a i).2) hx (sq_nonneg _)).trans cross
  have card := congrArg (Nat.cast (R:=ℝ)) (card_union_add_card_inter (topBlocks P b) (topBlocks Q b))
  rw [p.top,q.top,Nat.cast_add,Nat.cast_add] at card
  let w := fairIntensity (probTag m.tag)-(forceCount b m.forced:ℝ)
  have lower : -driftCap x ≤ w := by
    change -driftCap x ≤ fairIntensity (probTag (markedPair b k P Q T a).tag) -
      forceCount b (internal P ∪ internal Q)
    rw [e,force_pair hb p q,fairIntensity_union]
    unfold z at c
    have y := Nat.cast_nonneg (α:=ℝ) (topBlocks P b ∩ topBlocks Q b).card
    linarith only [card,(abs_le.mp g).1,(abs_le.mp v).1,c,y]
  change |w-max 0 w| ≤ driftCap x
  have nn : 0 ≤ driftCap x := by unfold driftCap;positivity
  rcases le_total 0 w with h|h
  · simpa only [max_eq_right h,sub_self,abs_zero] using nn
  rw [max_eq_left h,sub_zero,abs_of_nonpos h]
  exact neg_le.mp lower

#print axioms layout_pair
end CountGate

end Response.Zigzag.Replica.FibreRepair
