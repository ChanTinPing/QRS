module

public import ZigzagPosMomLedgerValid
public import ZigzagTransSites
@[expose] public section

/-! Retained sites give admissible entries on the actual observed fibre. -/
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

structure Sample (Z : Finset (Label n (c+1))) (V : Block n)
    (P : Finset (Block n)) (k : ℕ) : Prop where
  admitted : ∀ σ ∈ sites Z V P, Admitted Z V (rename σ.symm P) k

theorem sample (p : Placement V P (sector Z V) (c+1) k) (hv : 949*n ≤ 1000*V.card) :
    Sample Z V P k := by
  refine ⟨fun σ hs => ⟨Slots.legal σ.symm p.part,p.slots,hv,?_,(mem_filter.mp hs).2⟩⟩
  refine le_trans (card_le_card ?_) (sites_good hs).1
  intro e he
  obtain ⟨hi,hh⟩ := mem_inter.mp he
  refine mem_inter.mpr ⟨hi,mem_inter.mpr ⟨hh,?_⟩⟩
  obtain ⟨D,hd,he⟩ := mem_biUnion.mp hi
  have sub := mem_powerset.mp (mem_filter.mp
    (mem_powerset.mp (mem_filter.mp (Slots.legal σ.symm p.part)).1 hd)).1
  exact Cover.mono_inside sub he

def stat (a : Trial G (c+1) K room) (h : Conditions n (c+1) η) (t : Typical G (c+1))
    (p : Sample (seen G (c+1)) a.V a.P a.k) (sh : Witness.Shape a.P c g)
    (σ : sites (seen G (c+1)) a.V a.P) : Entry G (c+1) K g where
  T := a.T
  U := a.U
  P := a.blocksAt σ.val
  k := a.k
  small := a.small
  big := a.large
  part := Slots.legal σ.val.symm a.partition
  budget := a.budget
  shape := sh.moved σ.val.symm
  w := drift (slotField a.V (internal (a.blocksAt σ.val)).card)
  nonneg X := (drift_pos _ X).le
  mono := drift_mono (slotField_nn _ _)
  norm_pos := ((p.admitted _ σ.property).valid h).positive t.ok
  cutoff := exp (clipLog (seen G (c+1)) a.V (a.blocksAt σ.val))
  pos := exp_pos _

theorem stat_blocks (a : Trial G (c+1) K room) (h : Conditions n (c+1) η) (t : Typical G (c+1))
    (p : Sample (seen G (c+1)) a.V a.P a.k) (sh : Witness.Shape a.P c g)
    (σ : sites (seen G (c+1)) a.V a.P) : (stat a h t p sh σ).P = a.blocksAt σ.val := rfl

def shortTerm (a d : Trial G (c+1) K room) (σ : a.Site) (τ : d.Site) :=
  let Y := seen G (c+1)
  let E := internal (a.blocksAt σ)
  let F := internal (d.blocksAt τ)
  (fibre Y).card * ratio Y E F (drift (slotField a.V E.card)) (drift (slotField d.V F.card))

def longTerm (a d : Trial G (c+1) K room) (σ : a.Site) (τ : d.Site) :=
  let Y := seen G (c+1)
  let E := internal (a.blocksAt σ)
  let F := internal (d.blocksAt τ)
  (fibre Y).card * largeCost Y E F (drift (slotField d.V F.card))
    (exp (clipLog Y d.V (d.blocksAt τ)))

theorem stat_short (a d : Trial G (c+1) K room) (h : Conditions n (c+1) η) (t : Typical G (c+1))
    (p : Sample (seen G (c+1)) a.V a.P a.k) (q : Sample (seen G (c+1)) d.V d.P d.k)
    (sh : Witness.Shape a.P c g) (sh' : Witness.Shape d.P c g)
    (σ : sites (seen G (c+1)) a.V a.P) (τ : sites (seen G (c+1)) d.V d.P) :
    (fibre (seen G (c+1))).card * (stat a h t p sh σ).short (stat d h t q sh' τ) =
      shortTerm a d σ.val τ.val := rfl

theorem stat_long (a d : Trial G (c+1) K room) (h : Conditions n (c+1) η) (t : Typical G (c+1))
    (p : Sample (seen G (c+1)) a.V a.P a.k) (q : Sample (seen G (c+1)) d.V d.P d.k)
    (sh : Witness.Shape a.P c g) (sh' : Witness.Shape d.P c g)
    (σ : sites (seen G (c+1)) a.V a.P) (τ : sites (seen G (c+1)) d.V d.P) :
    (fibre (seen G (c+1))).card * (stat a h t p sh σ).long (stat d h t q sh' τ) =
      longTerm a d σ.val τ.val := rfl

#print axioms sample
#print axioms stat

end Response.Zigzag.Replica.FibreRepair.Transition
