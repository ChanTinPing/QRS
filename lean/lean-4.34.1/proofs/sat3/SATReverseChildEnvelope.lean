module

public import SATReverseWitnessProfiles
public import SATReverseVariationAccounting
@[expose] public section

/-! Substitute the very same blind experiment at every child. The
one-step residual is paid against the true socket law, not against
the law after forcing the input bit. -/
noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory InformationTheory Response.SATModel.EnergyBridge Filter Set
namespace Response.SATModel.ReverseReport

variable {d : ℕ} {Γ : SignedReports d}

def localTV (P Q : ProbabilityMeasure (Output d)) :=
  ENNReal.ofReal (jointEventTV (P : Measure (Output d)) (Q : Measure (Output d)))

theorem localTV_max (P Q : ProbabilityMeasure (Output d)) : localTV P Q ≤ 1 :=
  (ENNReal.ofReal_le_ofReal (jointEventTV_le_one ..)).trans_eq ENNReal.ofReal_one

theorem localTV_triangle (P Q R : ProbabilityMeasure (Output d)) :
    localTV P R ≤ localTV P Q + localTV Q R :=
  (ENNReal.ofReal_le_ofReal (tv_triangle _ (Q : Measure (Output d)) _)).trans_eq
    (ENNReal.ofReal_add (jointEventTV_nonneg ..) (jointEventTV_nonneg ..))

def FullReader.childRead (E : FullReader Γ) (K : HalfReader d) (s : Bool) (p : SignalPort d) :=
  E.readChildren s p fun k=>K (!s) (p.1.2 k.val)

instance FullReader.childRead_probability (E : FullReader Γ) (K : HalfReader d) (s : Bool) (p : SignalPort d) :
    IsProbabilityMeasure (E.childRead K s p) := FullReader.readChildren_prob .. 

def childPay (f : SignedLiteralEdgeReport d → ℝ≥0∞) (p : SignalPort d) :=
  min 1 (∑ i : Fin p.1.1,f (p.1.2 i))

theorem FullReader.childRead_bound (E : FullReader Γ) (K : HalfReader d)
    (h : CountableFixed d Γ) (s : Bool) (p : SignalPort d) :
    ENNReal.ofReal (jointEventTV (E.trueRead h s p) (E.childRead K s p)) ≤
      childPay (fun a=>localTV (h.reply (!s) a) (K (!s) a)) p := by
  refine le_min ((ENNReal.ofReal_le_ofReal (jointEventTV_le_one ..)).trans_eq ENNReal.ofReal_one) ?_
  let P := fun k : OtherSlots p.2 => (h.reply (!s) (p.1.2 k.val) : Measure (Output d))
  let Q := fun k : OtherSlots p.2 => (K (!s) (p.1.2 k.val) : Measure (Output d))
  have ht := (tv_map (Measure.pi P) (Measure.pi Q)
    (E.meas s p.1.1 (publicSigns s p.1) p.2)).trans (tensor_tv P Q)
  refine (ENNReal.ofReal_le_ofReal ht).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _=>jointEventTV_nonneg ..)]
  let g := fun i : Fin p.1.1=>localTV (h.reply (!s) (p.1.2 i)) (K (!s) (p.1.2 i))
  exact le_trans (le_add_of_nonneg_right (by exact bot_le)) (Fintype.sum_subtype_add_sum_subtype (fun i=>i ≠ p.2) g).le

#print axioms FullReader.childRead_bound
end Response.SATModel.ReverseReport
