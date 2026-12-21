module

public import SATEnergyPortRate
@[expose] public section

noncomputable section
open scoped Classical ENNReal Topology
open Filter Finset MeasureTheory Response.ER Response.SATGraph
namespace Response.SATModel.EnergyBridge.WindowTrace
open ReverseReport ReverseReport.PortHead CensusReturn
set_option maxHeartbeats 240000
variable {d : ℕ} {e : LiteralEdgeReport d ↪ ℕ}
    {F : Filter (Witness e)} (s : Bool) (z : PortHead.Name)

def Fits (x : Size e) (w : Live d s z) : Prop :=
  0 < x.seen s ⟨z.1.1,w.val⟩ ∧ ∀ k, e (w.val k).2 < x.m

theorem fits_one (hk : Tendsto Witness.key F threeCutoff) (w : Live d s z) :
    ∀ᶠ x in F, Fits s z x.toSize w := by
  have ht : wordRate d s z.1 w.val < ∞ :=
    (_root_.le_tsum (α := ENNReal) (f:=wordRate d s z.1) w.val).trans_lt (BayesProof.rate_lt_top d s z.1 z.2)
  have he := (seen_lim hk s z w).eventually (lt_mem_nhds (ENNReal.toReal_pos w.property ht.ne))
  have hc : ∀ᶠ x in F, ∀ k, e (w.val k).2 < x.toSize.m := by
    apply eventually_all.mpr
    intro k
    exact hk.eventually (cutoff_event (P:=fun m _ => e (w.val k).2 < m)
      ((eventually_gt_atTop _).mono (fun _ h => Eventually.of_forall fun _ => h)))
  filter_upwards [he,hc] with x hx hw
  refine ⟨Nat.pos_of_ne_zero (fun h => ?_),hw⟩
  simp only [h,Nat.cast_zero,zero_mul,lt_self_iff_false] at hx

theorem fits_family (hk : Tendsto Witness.key F threeCutoff)
    (U : Finset PortHead.Name) (T : ∀ z : PortHead.Name, Finset (Live d s z)) :
    ∀ᶠ x in F, ∀ z ∈ U, ∀ a : ↥(T z), Fits s z x.toSize a.val := by
  have he : ∀ᶠ x in F, ∀ z : ↥U, ∀ a : ↥(T z.val), Fits s z.val x.toSize a.val :=
    eventually_all.mpr fun z => eventually_all.mpr fun a => fits_one s z.val hk a.val
  exact he.mono fun _ h z hz => h ⟨z,hz⟩

#print axioms fits_family
end Response.SATModel.EnergyBridge.WindowTrace
