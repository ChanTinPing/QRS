module

public import SATReverseFixedReadout
@[expose] public section

/-! The reference law agrees for starting labels differing in the old
reverse truncation, with the original two Boolean warnings still fixed. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open Set MeasureTheory ProbabilityTheory InformationTheory Filter
open Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

variable {d : ℕ} {v : List RouteDigit} {a b : SignedLiteralEdgeReport d}
namespace FullReader
variable {Γ : SignedReports d} (E : FullReader Γ)

theorem nextRead_blind {s : Bool} {x y : SignalPort d}
    (h : WordAgrees d s v x y) (H : Survey d)
    (ih : ∀ t e f, Agrees d (!s) (t::v) e f → H (t::v) (!s) e=H (t::v) (!s) f) :
    E.nextRead H v s x=E.nextRead H v s y := by
  cases h with
  | @atEntry m x y i hs ha =>
    have hz : (fun l=>(x l).1)=(fun l=>(y l).1) := funext hs
    have hp : publicSigns s ⟨m,x⟩=publicSigns s ⟨m,y⟩ :=
      funext (fun k=>congrArg (fun b=>if s then false else b) (hs k))
    have ht (k : OtherSlots i) : tagOf s ⟨⟨m,x⟩,i⟩ k=tagOf s ⟨⟨m,y⟩,i⟩ k :=
      congrArg (fun u=>backTag s u i k.val) hz
    have hu : (fun k : OtherSlots i=>H (tagOf s ⟨⟨m,x⟩,i⟩ k::v) (!s) (x k.val))=
         (fun k : OtherSlots i=>H (tagOf s ⟨⟨m,y⟩,i⟩ k::v) (!s) (y k.val)) := by
      funext k
      rw [← ht k]
      exact ih _ _ _ (ha k.val k.property)
    let M₁ : OtherSlots i → ProbabilityMeasure (Output d) :=
      fun k => H (tagOf s ⟨⟨m,x⟩,i⟩ k::v) (!s) (x k.val)
    let M₂ : OtherSlots i → ProbabilityMeasure (Output d) :=
      fun k => H (tagOf s ⟨⟨m,y⟩,i⟩ k::v) (!s) (y k.val)
    have hM : M₁ = M₂ := hu
    let product (M : OtherSlots i → ProbabilityMeasure (Output d)) :
        Measure (OtherSlots i → Output d) :=
      Measure.pi (fun k => (M k : Measure (Output d)))
    have hProduct : product M₁ = product M₂ := congrArg product hM
    change (product M₁).map (E.F s m (publicSigns s ⟨m,x⟩) i) =
      (product M₂).map (E.F s m (publicSigns s ⟨m,y⟩) i)
    rw [hp, hProduct]

theorem compareReply_same (h : CountableFixed d Γ) (r : ℕ) {s : Bool}
    (hr : 2*d+1≤v.length+r) (ha : Agrees d s v a b) :
    E.compareReply h r v s a=E.compareReply h r v s b := by
  induction r generalizing v s a b with
  | zero => rw [ha.exhausted (by omega)]
  | succ r ih =>
    apply Subtype.ext
    ext1 T hT
    rw [compareReply,compareReply]
    let K := fromCountable (E.nextRead (E.compareReply h r) v s)
    change (K ∘ₘ routedWordLaw d v s a) T = (K ∘ₘ routedWordLaw d v s b) T
    rw [Measure.bind_apply hT K.aemeasurable,Measure.bind_apply hT K.aemeasurable]
    refine routed_integral_same ha _ _ ?_
    intro x y hx
    exact congrArg (fun M : Measure (Output d)=>M T)
      (E.nextRead_blind hx _ (fun t e f he=>ih (by rw [List.length_cons]; omega) he))

#print axioms compareReply_same
end FullReader
end Response.SATModel.ReverseReport
