module

public import Response.SATGraph.Junction
@[expose] public section

/-!
# Comparing the two genuine graph entropies

All three public costs are now explicit: the independent mark carried on
repair, the ordered list on that side, and the bounded number of masked
pin answers on addition. The new-role index is never charged to the
observer.
-/

open scoped Classical
open Finset Response.ER Response.ER.Probe Response.ER.Pins
noncomputable section
namespace Response.SATGraph.Bipartite.Stage
open Pairing

variable {A Z X D Y L R J : Type} [Fintype A] [Fintype Z] [Fintype X] [Fintype D]
    [Fintype Y] [Fintype L] [Fintype R] {m h H b : ℕ}
    (B : Stage A Z Y L R m h H) (C : Batch A X D h)
    (layout : Fin b × Bool ≃ Fin h) (test : J → Z → Bool)
    [Fintype J] (μ : Probe.Law J) (t : ℕ)


def lost := bad (sample B.q B.p (Fin m)) B.event

def observed (k : ℕ) := Profile.entropy (target (B.headLaw μ t) B.p k
  fun w v => screen (B.left w.1) (B.right w.1) (B.stub test t w) v)

def repairFee (Rbits : ℕ) (c : ℝ) (b : ℕ) :=
  let e := Fintype.card (pairSpace L R)
  penalty (Rbits+e) c B.lost + penalty (Rbits+e+b*e) c B.lost

theorem repair_payment (hb : b ≤ h)
    {I : Type} [Fintype I] [DecidableEq I]
    (code : Y × Window.Transcript J t → I → Bool) (inj : Function.Injective code)
    {c : ℝ} (hc : 0 ≤ c) :
    Profile.entropy (push C.μ C.tag) + logMarks (m+b) b + B.observed test μ t (m+b) ≤
      Profile.entropy (B.pairLaw C layout test μ t) + B.repairFee (Fintype.card I) c b := by
  let left := fun z : Z × (Fin t → J) => B.left z.1
  let right := fun z : Z × (Fin t → J) => B.right z.1
  have hu : ∀ z, augment B.event z → usable (left z.1) (right z.1) z.2 b := by
    intro z hz a
    exact (Nat.add_le_add_left hb _).trans (B.room (z.1.1,z.2) hz a)
  have hf : ∀ z, augment B.event z →
      usable (left z.1) (right z.1) z.2 (Fintype.card (Fin b)) := by
    simpa only [Fintype.card_fin] using hu
  have he := augment_bad B.q (iid μ (Fin t)) B.p B.event
  have hp := he.trans_lt B.positive
  have h₁ := paid_repair left right (B.headLaw μ t) B.p (B.stub test t)
    (augment B.event) hu hp code inj hc
  have h₂ := keep_list left right (B.headLaw μ t) B.p (augment B.event) (B.stub test t) layout
    hf hp (B.quiet C layout test μ t) (B.quiet_mean C layout test μ t)
  change bad (sample (B.headLaw μ t) B.p (Fin m)) (augment B.event) = B.lost at he
  dsimp only at h₁
  rw [he] at h₁
  rw [public_price,add_assoc,add_comm (logMarks _ _),add_assoc]
  exact add_le_add le_rfl (h₁.trans (add_le_add h₂ le_rfl))

def additionFee (alphabet edges n : ℕ) (d c η : ℝ) (t : ℕ) :=
  let k := alphabet + edges
  (h*d*(h*(8*c)) + B.lost * (k*c) + c*t/n +
    (4*c * (Fintype.card A * ((h:ℝ)/√(n:ℝ))) + 4*(h:ℝ)^2*η)) + k*Real.exp (-c)

variable {W U V I Y' : Type} [Fintype W] [Fintype U] [Fintype V] [Fintype I] [Fintype Y']
    {n : ℕ} [NeZero n]
    (τ : Probe.Law W) (old : W → Fin n → Z × (Fin t → J)) (x : W → Fin n → X)
    (l' : W → U → A) (r' : W → V → A)
    (e : Fin n → ((L ⊕ R) ⊕ Fin h) ≃ (U ⊕ V))

theorem addition_payment
    (split : ∀ i, push τ (fun w => (old w i,x w i)) = cross (B.headLaw μ t) C.μ)
    (he : ∀ w i a, col (l' w) (r' w) (e i a) =
      Sum.elim (col (B.left (old w i).1) (B.right (old w i).1)) (C.word (x w i)) a)
    (send : Fin n → D × Y × Window.Transcript J t → I → Bool)
    (inj : ∀ i, Function.Injective (send i))
    (seen : W → Y') (code : Y' → I → Bool)
    (mask : ∀ z, Mask n t (fun i => send i (C.tag (x z i),B.stub test t (old z i))) (code (seen z)))
    (hx : push τ x = iid C.μ (Fin n))
    (hm : ∀ a, avg C.μ (fun v => (pile (fun i => (C.word v i).2) a:ℝ)) = h*B.p.w a)
    {N : ℕ} {d δ c η : ℝ}
    (band : ∀ z, B.event z → Band B.p N d (pile (B.left z.1)) ∧
      Band B.p N d (pile (B.right z.1)) ∧ Band B.p m d (pile z.2))
    (hs : ∀ a, 2*d+h ≤ ((N:ℝ)-m)*B.p.w a)
    (hd : 0 ≤ δ)
    (hu : ∀ a, ((N:ℝ)-m)*B.p.w a + 2*d + h ≤ (N*B.p.w a-d)*δ)
    (o : A) (hc : 0 ≤ c) (hη : 0 ≤ η)
    (hp : ∀ a, 0 < B.p.w a) (ht : ∀ a, 4*c / √(((m:ℝ)+1)*B.p.w a) ≤ η) :
    Profile.entropy (B.plusLaw C layout test μ t) ≤
      Profile.entropy (target τ B.p (m+h) fun w v => screen (l' w) (r' w) (seen w) v) +
      B.additionFee (Fintype.card I) (Fintype.card (pairSpace U V)) n δ c η t := by
  have hp' := (augment_bad B.q (iid μ (Fin t)) B.p B.event).trans_lt B.positive
  have h₁ := omit_role τ (B.headLaw μ t) C.μ B.p old x
    (fun z => B.left z.1) (fun z => B.right z.1)
    C.word (fun z u => (C.tag u,B.stub test t z)) (augment B.event)
    split l' r' e he send hp' (fun z hz => B.room (z.1.1,z.2) hz)
    (B.plusLaw C layout test μ t) (B.plus_mean C layout test μ t) inj
  have hbad : bad (context (uniform (Fin n)) τ B.p m) (prefixTest old (augment B.event)) =
      B.lost := (bad_context τ (B.headLaw μ t) C.μ B.p old x split _).trans
      (augment_bad B.q (iid μ (Fin t)) B.p B.event)
  have h₂ := paid_addition l' r'
    (fun w i => B.left (old w i).1) (fun w i => B.right (old w i).1)
    x C.word e he τ B.p (fun z i => send i (C.tag (x z i),B.stub test t (old z i)))
    (prefixTest old (augment B.event)) (hbad.trans_lt B.positive)
    (fun z hz => band ((old z.1 z.2.1).1,z.2.2) hz) hs hd hu o hc hη hp ht C.μ hx hm seen code mask
  dsimp only at h₂
  rw [hbad,Fintype.card_sum,Nat.add_comm (Fintype.card (pairSpace U V)),add_assoc
    (Profile.entropy _)] at h₂
  exact h₁.trans h₂

end Response.SATGraph.Bipartite.Stage
