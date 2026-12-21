module

public import SATReverseEdgeSocket
@[expose] public section

/-! XXVI (8): physical socket experiment. -/
noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Set Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport.Cavity
open ER Reveal
variable {d : ℕ} {K : Arms d} {ν κ : SAT.ChannelLaw}


local instance : IsProbabilityMeasure Vground := by unfold Vground;infer_instance
local instance : IsProbabilityMeasure Cground := by unfold Cground;infer_instance

def edgeLetter (d : ℕ) (x : Point) (i : Bool × Bool) : L d :=
  (x.2,(fun k=>(actualShapeReport k.val x.1.1,actualShapeReport k.val x.1.2.1,actualShapeReport k.val x.1.2.2)),i)

structure edgeGood (A : VPost K ν) (B : CPost K κ) (x : Point) : Prop where
  left : Cell (Vprior (vp x)) (K.v (vp x)) (A.post (vp x))
  right : Cell (Cprior (cp x)) (K.c (cp x)) (B.post (cp x))
  pos : 0 < 1 - edgeX x.1 * edgeY x.1
  table : ∀ i,socketMass x.1 i = socketBitLaw (edgeX x.1) (edgeY x.1) i.1 i.2

theorem ae_good (A : VPost K ν) (B : CPost K κ) :
    ∀ᵐ x ∂clauseBareLaw.prod (probeMeasure fairBitLaw), edgeGood A B x := by
  have hx : ∀ᵐ p ∂clauseBareLaw,0 < 1-edgeX p*edgeY p := by
    filter_upwards [rawClauseKernel_normalizer] with p hp
    simpa only [edgeX,edgeY,mul_assoc] using hp.2
  have hc := split_socket.quasiMeasurePreserving.ae
    ((Measure.quasiMeasurePreserving_fst.ae A.cell).and (Measure.quasiMeasurePreserving_snd.ae B.cell))
  filter_upwards [hc,Measure.quasiMeasurePreserving_fst.ae hx,
    Measure.quasiMeasurePreserving_fst.ae (ae_all_iff.mpr socket_mass)] with x h h1 h2
  exact ⟨h.1,h.2,h1,h2⟩

def edgeTrial (A : VPost K ν) (B : CPost K κ) (x : Point) (hx : edgeGood A B x) :
    Trial 2 (Q d) where
  x := ![Cprior (cp x),Vprior (vp x)]
  r := ![K.c (cp x),K.v (vp x)]
  q := ![B.post (cp x),A.post (vp x)]
  cell := fun k=>by fin_cases k;exact hx.right;exact hx.left

theorem edge_matches (A : VPost K ν) (B : CPost K κ) (x : Point) (hx : edgeGood A B x) :
    Matches (edgeTrial A B x hx) K.read edgeSide (fun i => dup d (edgeLetter d x i))
      edgeBits edgeMask (socketMass x.1) := by
  refine ⟨fun _=>measureReal_nonneg,?_,?_,?_⟩
  · simp_rw [Fintype.sum_prod_type,hx.table]
    exact socketBitLaw_total hx.pos.ne'
  · intro i
    rw [hx.table]
    exact edge_table (edgeTrial A B x hx).x i
  · intro i _ k
    fin_cases k <;> rfl

def flagBit (A : VPost K ν) (B : CPost K κ) (s : Bool) (z : Flag) :=
  if s then bitCost (Cprior z.2.1.2) (K.c z.2.1.2) (B.post z.2.1.2) z.2.2.2
    else bitCost (Vprior (z.2.1.1,z.1)) (K.v (z.2.1.1,z.1)) (A.post (z.2.1.1,z.1)) z.2.2.1

#print axioms ae_good
#print axioms edge_matches
end Response.SATModel.ReverseReport.Cavity
