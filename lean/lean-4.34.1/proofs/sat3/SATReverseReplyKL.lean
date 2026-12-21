module

public import SATReverseReplyMask
public import SATReversePosteriorTensorKL
@[expose] public section

noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open Set MeasureTheory ProbabilityTheory InformationTheory Filter
open Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

variable {d : ℕ} {v : List RouteDigit} {a b : SignedLiteralEdgeReport d}
namespace FullReader
variable {Γ : SignedReports d} (E : FullReader Γ)

theorem readChildren_kl (s : Bool) (p : SignalPort d)
    (M N : OtherSlots p.2→ProbabilityMeasure (Output d)) :
    klDiv (E.readChildren s p M) (E.readChildren s p N) ≤
      ∑ k,klDiv (M k : Measure (Output d)) (N k : Measure (Output d)) := by
  exact (klDiv_map_le _ _ (E.meas _ _ _ _)).trans
    (tensor_kl (fun k=>(M k : Measure (Output d))) (fun k=>(N k : Measure (Output d))))

theorem compareReply_kl (h : CountableFixed d Γ) (s : Bool) (r : ℕ)
    (p : LiteralPath d a b) (hb : Live b) :
    let W := nativeLiteralWordSides d
    let F := physicalPathCharge d s (ancestorCuts d) a
    let v := (literalAddr d).path p.reverse
    let side := afterRoute s p
    klDiv (h.reply side b : Measure (Output d)) (E.compareReply h r v side b : Measure (Output d)) ≤
      nativeRoutedPotential W F r side p := by
  induction r generalizing b with
  | zero =>
    intro W F v side
    rw [compareReply,klDiv_self]
    exact bot_le
  | succ r ih =>
    intro W F v side
    let K := E.trueRead h side
    let L := E.nextRead (E.compareReply h r) v side
    rw [E.fixed_reply h side hb, compareReply,nativeRoutedPotential]
    refine le_trans (mix_kl (actualDraw side b) (routedWordLaw d v side b) K L) ?_
    have he : klDiv (actualDraw side b) (routedWordLaw d v side b)=F b p := by
      unfold F physicalPathCharge
      simp only [physicalWordComparison,ite_true,ancestorCuts]
      rfl
    rw [he]
    refine add_le_add le_rfl ?_
    let U := fun c (t : WordTurn (SignedLiteralEdgeReport d) b c)=>
      nativeRoutedPotential W F r (!side) (p.snoc t)
    refine le_trans ?_ (le_of_eq (actualWordOnwardTurn_read W side U))
    refine lintegral_mono_ae ?_
    filter_upwards [markContinuation_retains_entry (W.law side) b,
      ae_positive_atomic_mass (actualDraw side b)] with w hw hp
    rw [sendFromWord,dite_eq_left hw,tsum_fintype]
    refine le_trans (E.readChildren_kl side w (realInputs h side w)
        (fun k=>E.compareReply h r (tagOf side w k::v) (!side) (w.1.2 k.val))) ?_
    refine Finset.sum_le_sum fun k _=>?_
    let t := actualTurnAtPort side (⟨w,hw⟩ : MarkedAt b) k
    have hs : afterRoute s (p.snoc t)=(!side) := by
      rw [afterRoute,WordPath.sideRoute_snoc,List.foldl_append]; rfl
    have hv : (literalAddr d).path (p.snoc t).reverse=tagOf side w k::v := by
      rw [WordPath.reverse_snoc]; rfl
    have hh := ih (p.snoc t) (live_all side hb w hp k.val)
    dsimp only at hh
    rw [hs,hv] at hh
    exact hh

#print axioms compareReply_kl
end FullReader
end Response.SATModel.ReverseReport
