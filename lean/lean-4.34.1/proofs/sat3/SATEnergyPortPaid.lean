module

public import SATEnergyPortSocket
@[expose] public section

noncomputable section
open scoped Classical NNReal BoundedContinuousFunction
open Finset MeasureTheory Response.ER Response.ER.Probe Response.SATGraph
namespace Response.SATModel.EnergyBridge.WindowTrace.Frame
open CensusReturn ReverseReport ReverseReport.PortHead
set_option maxHeartbeats 440000
variable {Y J : Type} [Fintype Y] [Countable J] (s : Frame Y)
    (u : s.colours → Option J) (v : ReportLaw s.colours)
    (hb : ReportLaw.Bary (newSample s).garden.p v)
    (hx : (newSample s).garden.Fixed v)
    (f : UnitTest s.colours) (g : CompactPosterior J →ᵇ ℝ)
    (hf : ∀ q : SimplexRow s.colours, 3 + f.val q.val = g (cutRow u q))

def wordCount (b : Bool) (w : CountedReport (Bool × Y)) :=
  if b then s.clCount w else s.vrCount w

include hb hx hf in
theorem paid (b : Bool) (code : J → Bool × Y)
    (U : Finset PortHead.Name) (W : PortHead.Name → Type) [∀ z, Fintype (W z)]
    (tags : ∀ z, W z → Fin z.1.1 → J)
    (hv : ∀ z a k, (if b then false else (code (tags z a k)).1) = z.1.2 k)
    (hinj : ∀ z, Function.Injective (tags z))
    (hd : ∀ z ∈ U, ∀ a k (y : s.colours), u y = some (tags z a k) ↔ y.val = code (tags z a k))
    (hs : ∀ z ∈ U, ∀ a, 0 < s.wordCount b ⟨z.1.1,fun k => code (tags z a k)⟩) (N : ℕ) :
    (∑ z ∈ U,charge (fun a => fun k : OtherSlots z.2 => tags z a k.val) (fun a => tags z a z.2)
      (fun a => (s.wordCount b ⟨z.1.1,fun k => code (tags z a k)⟩ : ℝ) * (N:ℝ)⁻¹ /
        ∏ k : OtherSlots z.2, fibreWeight u (newSample s).garden.p.w (some (tags z a k.val)))
      g (fun _ => cutLaw u (v b))) ≤
    3 * ((s.u:ℝ)/N) * ∫ q,g q ∂(cutLaw u (v (!b)) : Measure _) := by
  cases b
  · have hr (x : s.V) (k : Fin (s.deg x)) : (s.variableWord x k).val.1 = (signType s.deg s.r x).2 k :=
      congrArg Prod.fst (s.variableWord_val x k)
    refine le_trans ?_ (s.pay_variable u v hb hx f g hf N).le
    exact family_charge (signType s.deg s.r) s.variableWord (newSample s).garden.p (v false) f
      (newSample s).garden.hp (hb false) u g hf Subtype.val code Prod.fst hr Subtype.val_injective
      U W tags hv hinj hd hs N
  · refine le_trans ?_ (s.pay_clause u v hb hx f g hf N).le
    exact family_charge s.clType s.clauseWord (newSample s).garden.p (v true) f
      (newSample s).garden.hp (hb true) u g hf Subtype.val code (fun _ => false) (fun _ _ => rfl)
      Subtype.val_injective U W tags hv hinj hd hs N

#print axioms paid
end Response.SATModel.EnergyBridge.WindowTrace.Frame
