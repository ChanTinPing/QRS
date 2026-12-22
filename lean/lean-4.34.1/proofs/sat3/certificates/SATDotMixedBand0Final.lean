module

public import SATDotMixedBand0S0000
public import SATDotMixedBand0S0016
public import SATDotMixedBand0S0032
public import SATDotMixedBand0S0048
public import SATDotMixedBand0S0064
public import SATDotMixedBand0S0080
public import SATDotMixedBand0S0096
public import SATDotMixedBand0S0112
public import SATDotMixedBand0S0128
public import SATDotMixedBand0S0144
public import SATDotMixedBand0S0160
public import SATDotMixedBand0S0176
public import SATDotMixedBand0S0192
public import SATDotMixedBand0S0208
public import SATDotMixedBand0S0224
public import SATDotMixedBand0S0240
public import SATDotMixedBand0S0256
public import SATDotMixedBand0S0272
public import SATDotMixedBand0S0288
public import SATDotMixedBand0S0304
public import SATDotMixedBand0S0320
public import SATDotMixedBand0S0336
public import SATDotMixedBand0S0352
public import SATDotMixedBand0S0368
public import SATDotMixedBand0S0384
@[expose] public section
namespace Response.SATSign.DotMoment.NumericAxis.SATDotMixedBand0
open MeasureTheory
open Response.SAT
open Response.ER (UnitInterval)
set_option maxHeartbeats 0
set_option maxRecDepth 50000
def rows : List XTrack := (S0000.rows ++ (S0016.rows ++ (S0032.rows ++ (S0048.rows ++ (S0064.rows ++ (S0080.rows ++ (S0096.rows ++ (S0112.rows ++ (S0128.rows ++ (S0144.rows ++ (S0160.rows ++ (S0176.rows ++ (S0192.rows ++ (S0208.rows ++ (S0224.rows ++ (S0240.rows ++ (S0256.rows ++ (S0272.rows ++ (S0288.rows ++ (S0304.rows ++ (S0320.rows ++ (S0336.rows ++ (S0352.rows ++ (S0368.rows ++ S0384.rows))))))))))))))))))))))))
theorem cover : intervalChain xEnds z.C 0 rows=true := (intervalChain_append S0000.cover (intervalChain_append S0016.cover (intervalChain_append S0032.cover (intervalChain_append S0048.cover (intervalChain_append S0064.cover (intervalChain_append S0080.cover (intervalChain_append S0096.cover (intervalChain_append S0112.cover (intervalChain_append S0128.cover (intervalChain_append S0144.cover (intervalChain_append S0160.cover (intervalChain_append S0176.cover (intervalChain_append S0192.cover (intervalChain_append S0208.cover (intervalChain_append S0224.cover (intervalChain_append S0240.cover (intervalChain_append S0256.cover (intervalChain_append S0272.cover (intervalChain_append S0288.cover (intervalChain_append S0304.cover (intervalChain_append S0320.cover (intervalChain_append S0336.cover (intervalChain_append S0352.cover (intervalChain_append S0368.cover S0384.cover))))))))))))))))))))))))
theorem scalar : rows.all (rowTest z atoms coefficients ps)=true := by
  simp only [rows,List.all_append,S0000.scalar,S0016.scalar,S0032.scalar,S0048.scalar,S0064.scalar,S0080.scalar,S0096.scalar,S0112.scalar,S0128.scalar,S0144.scalar,S0160.scalar,S0176.scalar,S0192.scalar,S0208.scalar,S0224.scalar,S0240.scalar,S0256.scalar,S0272.scalar,S0288.scalar,S0304.scalar,S0320.scalar,S0336.scalar,S0352.scalar,S0368.scalar,S0384.scalar,Bool.and_true]
theorem inbounds : rows.all (fun r=>r.panels.all (fun j=>decide (j<post.size)))=true := by
  simp only [rows,List.all_append,S0000.inbounds,S0016.inbounds,S0032.inbounds,S0048.inbounds,S0064.inbounds,S0080.inbounds,S0096.inbounds,S0112.inbounds,S0128.inbounds,S0144.inbounds,S0160.inbounds,S0176.inbounds,S0192.inbounds,S0208.inbounds,S0224.inbounds,S0240.inbounds,S0256.inbounds,S0272.inbounds,S0288.inbounds,S0304.inbounds,S0320.inbounds,S0336.inbounds,S0352.inbounds,S0368.inbounds,S0384.inbounds,Bool.and_true]
theorem physical :
    ∃ ℓ : UnitInterval → ℝ, Measurable ℓ ∧ (∀ x, |ℓ x|≤100) ∧
      ∀ u : Input,
        u.2.val^z.pPower*u.1.val^z.xPower+slopeB z.a*u.2.val^2-2*slopeB z.b*physicalCross atoms u ≤
          physicalPoly coefficients u.1+(u.2.val-u.1.val)*ℓ u.1+errorE z.eps := by
  refine whole_checked_chart z atoms coefficients rows ps params.1 params.2.1 params.2.2
    (fun f hf=>of_decide_eq_true ((List.all_eq_true.mp atoms_ok) f hf)) cover (List.cons_ne_nil _ _) ?_
  intro r hr
  have h := (List.all_eq_true.mp scalar) r hr
  have hIdx := (List.all_eq_true.mp inbounds) r hr
  exact rowTest_read h fun i hi=>post_entry (of_decide_eq_true ((List.all_eq_true.mp hIdx) i hi))
#print axioms physical
end Response.SATSign.DotMoment.NumericAxis.SATDotMixedBand0
