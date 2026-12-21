module

public import SATEnergyStarContract
@[expose] public section
noncomputable section
open scoped Classical Topology ENNReal ProbabilityTheory
open Finset MeasureTheory ProbabilityTheory Response.SATGraph Filter Real
namespace Response.SATModel.ReverseReport.Cavity
open EnergyBridge Reveal ER WindowTrace.FixedBank.Palm
set_option maxHeartbeats 650000

variable {m n d : ℕ} {K : Arms d} {ν κ : SAT.ChannelLaw}


def rowFlags (x : rawPair m n) (r : MarkedPath) (k : Fin (n+m)) :=
  vFlag (vi x k).1 (vi x k).2.val (pairStar x,r)

theorem rowFlags_bare (x : rawPair m n) (r : MarkedPath) (k : Fin (n+m)) :
    (rowFlags x r k).2.1.2 = vLine x k := by
  refine Fin.addCases (m:=n) (n:=m) (fun j => ?_) (fun j => ?_) k
  · unfold rowFlags
    rw [vi_left]
    simp only [vLine,Fin.addCases_left]
    exact raw_j x.2 j
  · unfold rowFlags
    rw [vi_right]
    simp only [vLine,Fin.addCases_right]
    exact raw_j x.1 j

theorem rowFlags_hit (x : rawPair m n) (r : MarkedPath) (k : Fin (n+m)) :
    pulseRow x r k = (rowFlags x r k).2.2.2 := pulse_label _ _ (vi x k)

theorem rowFlags_congr (x : rawPair m n) (r u : MarkedPath) (h : pulseRow x r = pulseRow x u) :
    rowFlags x r = rowFlags x u := by
  have pulse (j : placeV x) :
      namedRootClauseHit j.1 j.2.val r = namedRootClauseHit j.1 j.2.val u := by
    have hf := congrFun h ((vi x).symm j)
    simp only [pulseRow,Function.comp_apply,Equiv.apply_symm_apply] at hf
    exact (pulse_label _ r j).symm.trans (hf.trans (pulse_label _ u j))
  have hp (s : Bool) (j : ℕ) (hj : j < (originalSignArm (pairStar x) s).1) :
      namedRootClauseHit s j r = namedRootClauseHit s j u := by
    cases s
    · exact pulse ⟨false,⟨j,hj⟩⟩
    · exact pulse ⟨true,⟨j,hj⟩⟩
  have safe (s : Bool) (o : Option ℕ) :
      previousArmSafe s o (pairStar x,r) ↔ previousArmSafe s o (pairStar x,u) := by
    constructor
    · intro h' j hj he
      rw [←hp s j hj]
      exact h' j hj he
    · intro h' j hj he
      rw [hp s j hj]
      exact h' j hj he
  funext k
  unfold rowFlags vFlag variablePortBits
  simp only [safe,pulse (vi x k)]

theorem rowFlags_word (d : ℕ) (x : rawPair m n) (r : MarkedPath) :
    (actualVariableSignedWord d (pairStar x,r)).2 = cutFlag d ∘ rowFlags x r := by
  funext k
  change (actualVariableSignedWord d (pairStar x,r)).2 k = cutFlag d (rowFlags x r k)
  unfold rowFlags
  refine Fin.addCases (m:=n) (n:=m) (fun j => ?_) (fun j => ?_) k
  · rw [vi_left]
    exact pairNeg x r j
  · rw [vi_right]
    exact pairPos x r j

theorem rowFlags_fee (A : VPost K ν) (B : CPost K κ) (x : rawPair m n) (hx : vGood B x)
    (r : MarkedPath) (k : Fin (n+m)) :
    bitCost ((vTrial B x hx).x k) ((vTrial B x hx).r k) ((vTrial B x hx).q k) (pulseRow x r k) =
      flagBit A B true (rowFlags x r k) := by
  change bitCost (Cprior (vLine x k)) (K.c (vLine x k)) (B.post (vLine x k)) _ = _
  rw [←rowFlags_bare x r k,rowFlags_hit]
  rfl

theorem rowFlags_reply (B : CPost K κ) (x : rawPair m n) (hx : vGood B x)
    (r : MarkedPath) (k : Fin (n+m)) :
    (vTrial B x hx).r k (pulseRow x r k) = K.read true (cutFlag d (rowFlags x r k)) := by
  change K.c (vLine x k) _ = _
  rw [←rowFlags_bare x r k,rowFlags_hit]
  rfl

theorem rowFlags_sum (x : rawPair m n) (r : MarkedPath) (f : Flag → ℝ) :
    (∑ k,f (rowFlags x r k)) = (∑ j : Fin n,f (vFlag false j.val (pairStar x,r))) +
      (∑ j : Fin m,f (vFlag true j.val (pairStar x,r))) := by
  rw [Fin.sum_univ_add]
  congr 1
  · refine sum_congr rfl fun j _ => ?_
    unfold rowFlags
    rw [vi_left]
  · refine sum_congr rfl fun j _ => ?_
    unfold rowFlags
    rw [vi_right]

#print axioms rowFlags_word
#print axioms rowFlags_sum
#print axioms rowFlags_congr
#print axioms rowFlags_fee
#print axioms rowFlags_reply
end Response.SATModel.ReverseReport.Cavity
