module

public import SATEnergyStarContract
@[expose] public section

/-! XXVI (8): the compatible star experiments. -/
noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Set Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport.Cavity
open ER Reveal
variable {d : ℕ} {K : Arms d} {ν κ : SAT.ChannelLaw}

open WindowTrace.FixedBank.Palm
variable {m n : ℕ}

set_option maxHeartbeats 780000 in
theorem clause_witness (A : VPost K ν) (B : CPost K κ) (x : cWorld) (hx : cGood A x) :
    let Z := fun r k=> cFlag k (insideC x r)
    (∀ r u,rowC r=rowC u → Z r=Z u) ∧
    (∀ r, (actualClauseSignedWord d (insideC x r)).2=cutFlag d ∘ Z r) ∧
    (∀ r u,tags false (cutFlag d ∘ Z r)=tags false (cutFlag d ∘ Z u)) ∧
    (∀ r k,(cTrial A x hx).r k (rowC r k) = K.read false (cutFlag d (Z r k))) ∧
    (∀ r k,bitCost ((cTrial A x hx).x k) ((cTrial A x hx).r k) ((cTrial A x hx).q k)
      (rowC r k) = flagBit A B false (Z r k)) := by
  dsimp only
  refine ⟨?_,fun _=>rfl,fun _ _=>rfl,?_,?_⟩
  · intro r u h
    have h₀ : rootWarning r.1 = rootWarning u.1 := congrFun h 0
    have h₁ : rootWarning r.2.1 = rootWarning u.2.1 := congrFun h 1
    have h₂ : rootWarning r.2.2 = rootWarning u.2.2 := congrFun h 2
    funext k
    fin_cases k <;> simp [cFlag,insideC,flag,literalEdgeBits,literalClauseFront,
      literalFront,Prod.map,h₀,h₁,h₂]
  · intro r k
    fin_cases k <;> rfl
  · intro r k
    fin_cases k <;> rfl

#print axioms clause_witness
end Response.SATModel.ReverseReport.Cavity
