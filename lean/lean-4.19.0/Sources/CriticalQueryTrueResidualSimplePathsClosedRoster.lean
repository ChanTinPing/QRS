module

public import CriticalQueryTrueResidualSimplePathsSeedMass
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive.ManySpines
open Finset MeasureTheory Set TerminalInvariants RemovalProcess BookJointSurvival RemovalTerminalLaw
open BookPrivateCavity BookPrivateCavity.SameM BookSingleSurvival
open Catalog Visits SeedAndAncestors ScaffoldClosure PriorCompetition PathLayout LongBin
open PreparedWitness PreparedCalibration ConcreteBlocks ContinuousConditioning WitnessMass OffPathEnvelope
open scoped Classical List ENNReal
noncomputable section
universe u
variable {Root : Type u} {os : List Offer} {L n : ℕ} {g : Graph}
local instance : DecidableEq Offer := Classical.decEq _

def p3LayerCall (focus : (Fin n×Fin n)→Root→Finset (HostEdge g)) (r : Root)
    (q : Fin n×Fin n) : Call Root g os L := rootCall r (focus q r)

def p3LayerChart (focus : (Fin n×Fin n)→Root→Finset (HostEdge g)) (r s : Root)
    (z x : Fin n) (σ D : ℝ) (s₀ a b c : ℕ) (k : P3SeedWord n os) : Prop :=
  let d:=a+b+c-s₀
  let p:=degreeForkClip d k.2
  if a+b+c<s₀ then
    P3ShortWordChart g (a+b+c) σ D z x k.1.1.val k.1.2.val ((degreeForkConcat k.2).map Subtype.val)
  else
    P3LateWordChart g s₀ σ z ({z.val,x.val,k.1.1.val,k.1.2.val}∪
      p3WordVertices ((degreeForkConcat p).map Subtype.val))
      (p3TwoClippedFoci (p3LayerCall (L:=L) focus r k.1) (p3LayerCall focus s k.1) p)
      (((degreeForkConcat k.2).drop d).map Subtype.val)

def p3LayerFeasible (focus : (Fin n×Fin n)→Root→Finset (HostEdge g))
    (fuel : ℕ) (t : ℝ) (r s : Root) (k : P3SeedWord n os) : Prop :=
  ∃ X : Layout Root os L,X.r=r ∧ X.s=s ∧ p3LayoutWords X=k.2 ∧
    ∃ get : Address Root g os L→ℝ,
      pathConditions get fuel (rootCall X.r (focus k.1 X.r)) t (X.stem++X.left) ∧
      pathConditions get fuel (rootCall X.s (focus k.1 X.s)) t (X.stem++X.right)

def p3ClosedLayer (focus : (Fin n×Fin n)→Root→Finset (HostEdge g))
    (fuel : ℕ) (t : ℝ) (S : Finset (Fin n×Fin n))
    (r s : Root) (z x : Fin n) (σ D : ℝ) (s₀ a b c : ℕ) :
    Finset (P3SeedWord n os) :=
  (S.biUnion (fun q=>(p3ForkPrefixes (p3LayerCall (L:=L) focus r q) (p3LayerCall focus s q) a b c).image
    (Prod.mk q))).filter (fun k=>p3LayerFeasible (L:=L) focus fuel t r s k ∧
      p3LayerChart (L:=L) focus r s z x σ D s₀ a b c k)

theorem p3_closed_layer_iff
    (focus : (Fin n×Fin n)→Root→Finset (HostEdge g))
    (fuel : ℕ) (t : ℝ) (S : Finset (Fin n×Fin n)) (r s : Root) (z x : Fin n) (σ D : ℝ)
    (s₀ a b c : ℕ) (k : P3SeedWord n os) :
    k∈p3ClosedLayer (L:=L) focus fuel t S r s z x σ D s₀ a b c ↔
      k.1∈S ∧
      (k.2.1∈routes (p3LayerCall (L:=L) focus r k.1) a ∧
        k.2.2.1∈routes (follow (p3LayerCall (L:=L) focus r k.1) k.2.1) b ∧
        k.2.2.2∈routes (follow (p3LayerCall (L:=L) focus s k.1) k.2.1) c) ∧
      p3LayerFeasible (L:=L) focus fuel t r s k ∧
      p3LayerChart (L:=L) focus r s z x σ D s₀ a b c k := by
  classical
  unfold p3ClosedLayer
  rw [mem_filter]
  constructor
  · rintro ⟨h,hh⟩
    obtain ⟨q,hq,h'⟩:=mem_biUnion.mp h
    obtain ⟨p,hp,rfl⟩:=mem_image.mp h'
    exact ⟨hq,(p3_mem_fork_prefixes ..).mp hp,hh⟩
  · rintro ⟨hq,ha,hf⟩
    exact ⟨mem_biUnion.mpr ⟨k.1,hq,mem_image.mpr ⟨k.2,(p3_mem_fork_prefixes ..).mpr ha,Prod.eta _⟩⟩,hf⟩


theorem p3_actual_layout_mem_closed_layer
    (focus : (Fin n×Fin n)→Root→Finset (HostEdge g)) (fuel : ℕ) (t : ℝ)
    (S : Finset (Fin n×Fin n)) (q : Fin n×Fin n) (hq : q∈S)
    (z x : Fin n) (σ D : ℝ) (s₀ : ℕ) (X : Layout Root os L)
    (get : Address Root g os L→ℝ)
    (hL : pathConditions get fuel (rootCall X.r (focus q X.r)) t (X.stem++X.left))
    (hR : pathConditions get fuel (rootCall X.s (focus q X.s)) t (X.stem++X.right))
    (hC : p3LayerChart (L:=L) focus X.r X.s z x σ D s₀ X.stem.length X.left.length X.right.length
        (q,p3LayoutWords X)) :
    (q,p3LayoutWords X)∈p3ClosedLayer (L:=L) focus fuel t S X.r X.s z x σ D s₀
        X.stem.length X.left.length X.right.length := by
  have hl := (degree_append_route_iff (p3LayerCall (L:=L) focus X.r q) X.stem X.left).mp
    (by simpa only [List.length_append] using! actual_route _ _ _ _ _ hL)
  have hr := (degree_append_route_iff (p3LayerCall (L:=L) focus X.s q) X.stem X.right).mp
    (by simpa only [List.length_append] using! actual_route _ _ _ _ _ hR)
  exact (p3_closed_layer_iff ..).mpr ⟨hq,⟨hl.1,hl.2,hr.2⟩,⟨X,rfl,rfl,rfl,get,hL,hR⟩,hC⟩

end
end JSP960.TerminalDegreeAdaptive.ManySpines

