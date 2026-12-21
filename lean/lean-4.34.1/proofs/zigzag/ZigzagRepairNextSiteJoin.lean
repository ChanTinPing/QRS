module

public import ZigzagRepairNextSiteTerms
public import ZigzagTransShortInterface
@[expose] public section

/-! All trial families share the same graph screen. The remaining
sparse estimate is pairwise and uniform over the two residual templates. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

namespace Transition
open Witness
variable {V U : Block n} {P Q : Finset (Block n)} {G : Graph n}
  {g m c K : ℕ} {room : Block n → Prop} {upper : Bool} {D : ℝ}

variable {I : Type} [Fintype I] {δ R ε : ℝ} {x t f : ℕ}

open Filter
open scoped Topology
variable {η : ℝ} {u a : ℕ → ℕ}

def TrialShort (G : Graph n) (c : ℕ) (ε : ℝ) :=
  ∀ {K x j f g m : ℕ} {room : Block n → Prop} {D : ℝ}
    (a d : Trial G (c+1) K room),
    let Z := seen G (c+1)
    Placement a.V a.P (sector Z a.V) (c+1) a.k →
    Placement d.V d.P (sector Z d.V) (c+1) d.k →
    Supports Z a.V a.P → Supports Z d.V d.P → Sample Z a.V a.P a.k → Sample Z d.V d.P d.k →
    OnResidue a.P a.V x c j f → OnResidue d.P d.V x c j f →
    Replica.Profile.admissible n (c+1) x j →
    Shape a.P c g → Shape d.P c g → SlotScale c m D →
    (x:ℝ)/(16*c) + 2*D^5*c ≤ level x c →
    (∑ σ ∈ sites Z a.V a.P, siteMass Z a.P σ *
      ∑ τ ∈ sites Z d.V d.P, siteMass Z d.P τ *
        (if a.closePairs d m D σ τ then shortTerm a d σ τ else 0)) ≤ 1+ε

set_option maxHeartbeats 1300000 in
theorem qualified_of_short (h : Conditions n (c+1) η) (tg : SiteTypical G (c+1))
    (ht : 3*tolerance n ≤ 1/2) (he : η ≤ ε) (test : TrialShort G c ε) : Qualified G (c+1) ε := by
  intro I inst room K g m x j f D R δ A α nn mass geom slot wide p pr eq cut hp ad dist pay
  let Z := seen G (c+1)
  have width (i : I) : 949*n ≤ 1000*(A i).V.card := by
    rw [(hp i).size]
    have e := ad.1.1
    omega
  have env (i : I) := tg.prepare (A i) (p i) (width i)
  have hs (i : I) := (env i).2.1
  have sample' (i : I) : Sample Z (A i).V (A i).P (A i).k :=
    sample (env i).1 (width i)
  let u i := stat (A i) h tg.typical (sample' i) (p i)
  refine trial_budget A α nn mass geom ht hs u (fun i j => shortTerm (A i) (A j))
    (fun i j => longTerm (A i) (A j)) ?_ ?_ ?_ ?_ ?_ ?_
  · intro i j σ τ
    exact trial_split (A i) (A j) slot σ.property τ.property
      (stat_blocks (A i) h tg.typical (sample' i) (p i) σ)
      (stat_blocks (A j) h tg.typical (sample' j) (p j) τ)
  · exact fun i σ => (stat_first (A i) h tg.typical (sample' i) (p i) σ).trans he
  · exact fun i j => stat_short (A i) (A j) h tg.typical (sample' i) (sample' j) (p i) (p j)
  · exact fun i j => stat_long (A i) (A j) h tg.typical (sample' i) (sample' j) (p i) (p j)
  · exact fun i j => test (A i) (A j) (env i).1 (env j).1 (hs i) (hs j) (sample' i) (sample' j)
      (hp i) (hp j) ad (p i) (p j) slot cut
  exact long_average Z A α nn mass ht (fun i => (env i).2.2) hs slot wide p pr eq hp dist pay
    (fun i j => longTerm (A i) (A j))
    (fun i j σ _ τ hτ _ => longTerm_le (A i) (A j) h tg.typical (sample' j) σ τ hτ)

#print axioms qualified_of_short
end Transition

end Response.Zigzag.Replica.FibreRepair
