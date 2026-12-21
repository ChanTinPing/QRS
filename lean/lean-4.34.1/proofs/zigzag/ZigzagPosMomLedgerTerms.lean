module

public import ZigzagPosMomLedgerSite
public import ZigzagPosMomLedgerShort
public import ZigzagPosMomLedgerTail
@[expose] public section

/-! Pointwise estimates for retained trial sites. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue
open Hazard
variable {n c b k l f : ℕ} {V W : Block n} {P Q : Finset (Block n)}
  {Z : Finset (Label n (c+1))} {Y : Finset (Label n b)} {G : Graph n}
  {E F : ER.Edges n} {t u : EdgeField n} {η M : ℝ}

open Slots
variable {K g : ℕ} {room : Block n → Prop}

theorem stat_first (a : Trial G (c+1) K room) (h : Conditions n (c+1) η) (t : Typical G (c+1))
    (p : Sample (seen G (c+1)) a.V a.P a.k) (sh : Witness.Shape a.P c g)
    (σ : sites (seen G (c+1)) a.V a.P) : (stat a h t p sh σ).loss ≤ η :=
  tail_bound h t (p.admitted _ σ.property)

theorem shortTerm_big (a d : Trial G (c+1) K room) (h : Conditions n (c+1) η) (t : Typical G (c+1))
    (p : Sample (seen G (c+1)) a.V a.P a.k) (q : Sample (seen G (c+1)) d.V d.P d.k)
    (σ : a.Site) (τ : d.Site) (hs : σ ∈ sites (seen G (c+1)) a.V a.P)
    (ht : τ ∈ sites (seen G (c+1)) d.V d.P) :
    shortTerm a d σ τ ≤
      (2:ℝ)^(internal (a.blocksAt σ) ∩ internal (d.blocksAt τ)).card * exp ((n:ℝ)^(0.35:ℝ)) :=
  short_big h t (p.admitted σ hs) (q.admitted τ ht)

theorem shortTerm_small (a d : Trial G (c+1) K room) (h : Conditions n (c+1) η) (t : Typical G (c+1))
    (p : Sample (seen G (c+1)) a.V a.P a.k) (q : Sample (seen G (c+1)) d.V d.P d.k)
    (σ : a.Site) (τ : d.Site) (hs : σ ∈ sites (seen G (c+1)) a.V a.P)
    (ht : τ ∈ sites (seen G (c+1)) d.V d.P)
    (x f : ℕ) (size : a.V.card = x) (size' : d.V.card = x)
    (s : (internal a.P).card = f) (s' : (internal d.P).card = f)
    (common : ((internal (a.blocksAt σ) ∩ internal (d.blocksAt τ)).card:ℝ) ≤ bandCap n (c+1)) :
    shortTerm a d σ τ ≤ (2:ℝ)^((internal (a.blocksAt σ) ∩ internal (d.blocksAt τ)) \
      Zigzag.holes (seen G (c+1))).card *
      exp ((localT x f)^2 * (inside (a.V ∩ d.V)).card -
        localT x f * (internal (a.blocksAt σ) ∩ inside d.V).card -
        localT x f * (internal (d.blocksAt τ) ∩ inside a.V).card + η) := by
  have pd : (a.P : Set (Block n)).PairwiseDisjoint id :=
    fun _ hi _ hj => (mem_filter.mp a.partition).2.2.2 _ hi _ hj
  have qd : (d.P : Set (Block n)).PairwiseDisjoint id :=
    fun _ hi _ hj => (mem_filter.mp d.partition).2.2.2 _ hi _ hj
  have pc := (internal_rename_card a.P σ.symm pd).trans s
  have qc := (internal_rename_card d.P τ.symm qd).trans s'
  have bound := short_small h t (p.admitted σ hs) (q.admitted τ ht)
    (size.trans size'.symm) (pc.trans qc.symm) common
  have eq : localT a.V.card (internal (rename σ.symm a.P)).card = localT x f := by rw [size,pc]
  dsimp only at bound
  rw [eq] at bound
  exact bound

#print axioms stat_first
#print axioms shortTerm_small
#print axioms shortTerm_big

end Response.Zigzag.Replica.FibreRepair.Transition
