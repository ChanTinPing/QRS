module

public import Response.SATGraph.Decode
@[expose] public section

/-!
# From indexed tests to printed incidences

A schedule fixes which side each new slot requests, but the actual
letter is hidden. The party reading the graph sees no hidden data.
We prove an entropy identity with the graph on physical sockets, not
only with the auxiliary position indices.
-/

open scoped Classical
open Real Finset Response.ER Response.ER.Probe Response.ER.Pins
noncomputable section
namespace Response.SATGraph

variable {S A W I U X Y V J : Type} {k : ℕ}

structure Printing (T : Tables A I S) (rev : A → A) (U X : Type) [Fintype U] (k : ℕ) where
  law : Probe.Law U
  word : U → Fin k → A
  row : Fin k → I ↪ S
  visible : ∀ u j, T.pick (rev (word u j)) = row j
  emit : (Fin k → S) → X
  unique : Function.Injective emit

namespace Printing
variable {T : Tables A I S} {rev : A → A} [Fintype U]
  (B : Printing T rev U X k)

def packet : Packet A U k := ⟨B.law,fun u => rev ∘ B.word u⟩

def code (i : Fin k → I) := B.emit fun j => B.row j (i j)

theorem coding : Function.Injective B.code := by
  intro i i' h
  exact funext fun j => (B.row j).injective (congrFun (B.unique h) j)

theorem visible_code (u : U) (i : Fin k → I) :
    B.code i = B.emit (T.read (rev ∘ B.word u) i) := by
  unfold code
  apply congrArg B.emit
  funext j
  exact congrArg (fun f : I ↪ S => f (i j)) (B.visible u j).symm

variable [Fintype I] [Fintype S] [Nonempty I] [Fintype X]
    (w : W → S → A) (P : ∀ z, Pairing rev (w z))
    [∀ z u, Nonempty (Pairing.Attachment (P z) (B.word u))]

def printLaw (z : W) : Probe.Law X :=
  mix B.law (fun u => push (uniform (Pairing.Attachment (P z) (B.word u))) (fun d => B.emit d.old))

theorem physical_code (z : W) (he : T.Exact (P z)) (f : X → ℝ) :
    avg (B.printLaw w P z) f = avg (T.deliver w B.packet z) (fun i => f (B.code i)) := by
  simp only [printLaw,Tables.deliver,packet,avg_mix,avg_push]
  apply congrArg (avg B.law)
  funext u
  simp only [B.visible_code u]
  exact (T.rows w z (P z) he (B.word u) (fun g => f (B.emit g))).symm

variable [Fintype W] [Fintype Y] (q : Probe.Law W)

theorem print_entropy (K : W → Probe.Law Y) (he : ∀ z, T.Exact (P z)) :
    Profile.entropy (mix q (wire K (fun z _ => B.printLaw w P z))) =
      Profile.entropy (mix q (wire K (fun z _ => T.deliver w B.packet z))) := by
  let c : Y × (Fin k → I) → Y × X := Prod.map id B.code
  have eq : mix q (wire K (fun z _ => B.printLaw w P z)) =
      push (mix q (wire K (fun z _ => T.deliver w B.packet z))) c := by
    apply law_ext
    intro f
    simp only [avg_push,avg_mix,wire,avg_joint,B.physical_code w P _ (he _),c,Prod.map_apply,id_eq]
  rw [eq]
  apply entropy_push_eq
  intro x y _ _ h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  exact Prod.ext h₁ (B.coding h₂)

variable {Z : Type} [Fintype V] [Fintype Z] [Fintype J]
    (R : Printing T rev V Z k) [∀ z u, Nonempty (Pairing.Attachment (P z) (R.word u))]

omit [Fintype Y] in
theorem physical_difference (he : ∀ z, T.Exact (P z))
    {D : ℝ} {μ : Probe.Law J} {y : J → Query W}
    (cover : ∀ b, Covers μ y (uniform I) (fun i => T.tests w (i,b)) D)
    (p : A → ℝ) (hp : ∀ b, p b ∈ Set.Ioc (0:ℝ) 1)
    (N : ℕ) {ε C r : ℝ} (hε : 0 ≤ ε)
    (hc : (Fintype.card I:ℝ)^k ≤ C)
    (hb : ∀ u, normalizer p (B.packet.request u) ≤ C)
    (hr' : ∀ u, normalizer p (R.packet.request u) ≤ C) (hr : 0 < r) :
    4*ε^3 * (∑ t ∈ range N,
      (Profile.entropy (mix q (wire (pins μ y t) (fun z _ => R.printLaw w P z))) -
       Profile.entropy (mix q (wire (pins μ y t) (fun z _ => B.printLaw w P z))))) ≤
      4*ε^3 * (scan μ y (T.score w B.packet p) N q - scan μ y (T.score w R.packet p) N q) +
        T.charge w B.packet q p N ε D C r + T.charge w R.packet q p N ε D C r := by
  simp only [B.print_entropy w P q _ he,R.print_entropy w P q _ he]
  exact T.packet_difference w B.packet R.packet cover p hp N q hε hc hb hr' hr

end Printing
end Response.SATGraph
