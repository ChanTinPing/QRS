module

public import ZigzagTransInner
public import ZigzagPosMomLedger
public import ZigzagMenuQualified
@[expose] public section

open Finset Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue
variable {n b k : ℕ} {Y : Finset (Label n b)} {E F : ER.Edges n}
  {X : Graph n} {w : Graph n → ℝ}


open Hazard Slots
variable {V S D : Block n} {P : Finset (Block n)} {H : ER.Edges n}
  {τ σ : Equiv.Perm V} {m : ℕ}

variable {c j x f L : ℕ} {Z : Finset (Label n (c+1))} {Q : Finset (Block n)}
  {W : Block n} {η : ℝ}


def ShortBound (G : Graph n) (c : ℕ) (η ε : ℝ) :=
  ∀ {K x j f g m : ℕ} {room : Block n → Prop} {D : ℝ}
    (Z : Finset (Label n (c+1))) (a d : Trial G (c+1) K room)
    (_p : Placement a.V a.P (sector Z a.V) (c+1) a.k)
    (_q : Placement d.V d.P (sector Z d.V) (c+1) d.k)
    (_sp : Supports Z a.V a.P) (_sq : Supports Z d.V d.P)
    (_hp : OnResidue a.P a.V x c j f) (_hq : OnResidue d.P d.V x c j f)
    (_ad : Replica.Profile.admissible n (c+1) x j)
    (_ha : Witness.Shape a.P c g) (_hd : Witness.Shape d.P c g)
    (_slot : Witness.SlotScale c m D)
    (_cut : (x:ℝ)/(16*c) + 2*D^5*c ≤ Witness.level x c)
    (F : a.Site → d.Site → ℝ),
    (∀ σ ∈ sites Z a.V a.P, ∀ τ ∈ sites Z d.V d.P,
      ((internal (a.blocksAt σ) ∩ internal (d.blocksAt τ)).card:ℝ) ≤ bandCap n (c+1) →
      F σ τ ≤ (2:ℝ)^((internal (a.blocksAt σ) ∩ internal (d.blocksAt τ)) \ Zigzag.holes Z).card *
        exp ((localT x f)^2 * (inside (a.V ∩ d.V)).card -
          localT x f * (internal (a.blocksAt σ) ∩ inside d.V).card -
          localT x f * (internal (d.blocksAt τ) ∩ inside a.V).card + η)) →
    (∀ σ ∈ sites Z a.V a.P, ∀ τ ∈ sites Z d.V d.P,
      F σ τ ≤ (2:ℝ)^(internal (a.blocksAt σ) ∩ internal (d.blocksAt τ)).card *
        exp ((n:ℝ)^(0.35:ℝ))) →
    (∑ σ ∈ sites Z a.V a.P, siteMass Z a.P σ *
      ∑ τ ∈ sites Z d.V d.P, siteMass Z d.P τ *
        (if a.closePairs d m D σ τ then F σ τ else 0)) ≤ 1+ε

structure ShortWindow (n b : ℕ) (η ε : ℝ) : Prop where
  half : 3*tolerance n ≤ 1/2
  result : ∀ G : Graph n, ∀ c, b = c+1 → ShortBound G c η ε

end Response.Zigzag.Replica.FibreRepair.Transition
end
