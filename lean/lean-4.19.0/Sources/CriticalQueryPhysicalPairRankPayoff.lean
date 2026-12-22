module

public import CriticalQueryPhysicalPairBackwardValue
public import CriticalQueryOrderedRankPhysicalHits
@[expose] public section

/-! An entire physical birth batch can contain a selected ancestry rank
and still be tested against the ordinary walk. Conditioning is only on
the earlier rows and on this row's integer count, not its other draws. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem physical_ordered_literal_rank_is_uniform (U : Finset V) (m : ℕ) (h : m≤U.card)
    (i : Fin m) (hU : U.Nonempty) :
    mapLaw (trueUniformOrderedDraw m U h) (fun w=>pathEquiv (Option V) m w i) =
      mapLaw (uniformRootLaw U hU) some := by
  classical
  apply eqLaw_of_mass
  funext a
  rw [uniformRootLaw_some_support]
  change (∑ w, if pathEquiv (Option V) m w i=a then
    (trueUniformOrderedDraw m U h).mass w else 0)=_
  cases a with
  | none =>
    apply sum_eq_zero
    intro w _
    by_cases hw : orderedDrawAdmissible U m w
    · obtain ⟨y,hy,he⟩:= ((ordered_admissible_coordinatewise U m w).mp hw).1 i
      rw [he]
      rfl
    · rw [ordered_draw_atom,ite_eq_right hw]
      split <;> rfl
  | some z =>
    have he : (fun w=>pathEquiv (Option V) m w i=some z)=
        orderedRankHits m i {z} := by
      funext w
      apply propext
      simp [orderedRankHits]
    have hProb : (∑ w, if pathEquiv (Option V) m w i=some z then
        (trueUniformOrderedDraw m U h).mass w else 0)=
        probability (trueUniformOrderedDraw m U h) (fun w=>pathEquiv (Option V) m w i=some z) := by
      unfold probability
      apply sum_congr rfl
      intro w _
      by_cases hh : pathEquiv (Option V) m w i=some z <;> simp [hh]
    rw [hProb,he,physical_ordered_rank_hits_exact]
    change (((U∩{z}).card:ℝ)/U.card)=if z∈U then 1/(U.card:ℝ) else 0
    by_cases hz : z∈U
    · have hE : U∩{z}={z} := by ext a; simp [eq_comm]; intro hh; simpa [hh] using hz
      simp [hz]
    · have hE : U∩{z}=∅ := by ext a; simp only [mem_inter,mem_singleton,notMem_empty,iff_false]; rintro ⟨hA,rfl⟩; exact hz hA
      simp [hE,hz]

theorem physical_ordered_literal_rank_payoff (U : Finset V) (m : ℕ) (h : m≤U.card)
    (i : Fin m) (hU : U.Nonempty) (d : V) (f : V→ℝ) :
    pathMean (trueUniformOrderedDraw m U h)
      (fun w=>f ((pathEquiv (Option V) m w i).getD d))=pathMean (uniformRootLaw U hU) f := by
  calc
    _=pathMean (mapLaw (trueUniformOrderedDraw m U h) (fun w=>pathEquiv (Option V) m w i))
        (fun a : Option V=>f (a.getD d)) :=
      (pathMean_mapLaw _ _ (fun a : Option V=>f (a.getD d))).symm
    _=_ := by rw [physical_ordered_literal_rank_is_uniform U m h i hU,pathMean_mapLaw]; rfl

theorem physical_ordered_protected_one_rank_pair_payoff
    (G : SimpleGraph V) [DecidableRel G.Adj] (hNear : ∀ x,(neighbors G x).Nonempty)
    (f : V→V→ℝ) (B : ℝ) (hB : 0≤B) (hF : ∀ x y,|f x y|≤B)
    (C : PairArms V) (side : Bool)
    (hS : 0<(if side then C.rightSteps else C.leftSteps))
    (U : Finset V) (m : ℕ) (h : m≤U.card) (i : Fin m) (d : V)
    (D loss : ℝ) (hD : 0<D)
    (hSub : U⊆neighbors G (if side then C.right else C.left))
    (hRoom : D≤((neighbors G (if side then C.right else C.left)).card:ℝ))
    (hLoss : ((neighbors G (if side then C.right else C.left)).card:ℝ)-(U.card:ℝ)≤loss) :
    let P := ordinaryNeighborLaw G hNear
    |pathMean (trueUniformOrderedDraw m U h)
        (fun w=>pairBackwardValue P f
          (C.reveal (some side) ((pathEquiv (Option V) m w i).getD d)))-
       pairBackwardValue P f C|≤2*B*(loss/D) := by
  have hU : U.Nonempty := card_pos.mp ((Nat.zero_le i.val).trans_lt (i.isLt.trans_le h))
  dsimp only
  rw [physical_ordered_literal_rank_payoff U m h i hU d
    (fun x=>pairBackwardValue (ordinaryNeighborLaw G hNear) f (C.reveal (some side) x))]
  have H := pairBackwardValue_physical_reveal G hNear f B hB hF C side hS
    U ∅ (by simpa only [sdiff_empty] using hU) D loss 0 hD hSub hRoom hLoss (by simp)
  simpa only [add_zero,sdiff_empty] using H

#print axioms physical_ordered_protected_one_rank_pair_payoff
end
end JSP960.CriticalQuery.FixedSample
