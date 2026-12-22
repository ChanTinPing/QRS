module

public import SATDotPureRecovered05S0000
public import SATDotPureRecovered05S0008
public import SATDotPureRecovered05S0016
public import SATDotPureRecovered05S0024
public import SATDotPureRecovered05S0032
public import SATDotPureRecovered05S0040
public import SATDotPureRecovered05S0048
public import SATDotPureRecovered05S0056
public import SATDotPureRecovered05S0064
public import SATDotPureRecovered05S0072
public import SATDotPureRecovered05S0080
public import SATDotPureRecovered05S0088
public import SATDotPureRecovered05S0096
public import SATDotPureRecovered05S0104
public import SATDotPureRecovered05S0112
public import SATDotPureRecovered05S0120
public import SATDotPureRecovered05S0128
public import SATDotPureRecovered05S0136
public import SATDotPureRecovered05S0144
public import SATDotPureRecovered05S0152
public import SATDotPureRecovered05S0160
public import SATDotPureRecovered05S0168
public import SATDotPureRecovered05S0176
public import SATDotPureRecovered05S0184
public import SATDotPureRecovered05S0192
public import SATDotPureRecovered05S0200
public import SATDotPureRecovered05S0208
public import SATDotPureRecovered05S0216
public import SATDotPureRecovered05S0224
public import SATDotPureRecovered05S0232
public import SATDotPureRecovered05S0240
public import SATDotPureRecovered05S0248
public import SATDotPureRecovered05S0256
public import SATDotPureRecovered05S0264
public import SATDotPureRecovered05S0272
public import SATDotPureRecovered05S0280
public import SATDotPureRecovered05S0288
public import SATDotPureRecovered05S0296
public import SATDotPureRecovered05S0304
public import SATDotPureRecovered05S0312
public import SATDotPureRecovered05S0320
public import SATDotPureRecovered05S0328
public import SATDotPureRecovered05S0336
public import SATDotPureRecovered05S0344
public import SATDotPureRecovered05S0352
public import SATDotPureRecovered05S0360
public import SATDotPureRecovered05S0368
public import SATDotPureRecovered05S0376
public import SATDotPureRecovered05S0384
public import SATDotPureRecovered05S0392
public import SATDotPureRecovered05S0400
public import SATDotPureRecovered05S0408
public import SATDotPureRecovered05S0416
public import SATDotPureRecovered05S0424
public import SATDotPureRecovered05S0432
public import SATDotPureRecovered05S0440
public import SATDotPureRecovered05S0448
public import SATDotPureRecovered05S0456
@[expose] public section
namespace Response.SATSign.DotMoment.NumericAxis.SATDotPureRecovered05
open MeasureTheory
open Response.SAT
open Response.ER (UnitInterval)
set_option maxHeartbeats 0
set_option maxRecDepth 50000
def rows : List XTrack := (S0000.rows ++ (S0008.rows ++ (S0016.rows ++ (S0024.rows ++ (S0032.rows ++ (S0040.rows ++ (S0048.rows ++ (S0056.rows ++ (S0064.rows ++ (S0072.rows ++ (S0080.rows ++ (S0088.rows ++ (S0096.rows ++ (S0104.rows ++ (S0112.rows ++ (S0120.rows ++ (S0128.rows ++ (S0136.rows ++ (S0144.rows ++ (S0152.rows ++ (S0160.rows ++ (S0168.rows ++ (S0176.rows ++ (S0184.rows ++ (S0192.rows ++ (S0200.rows ++ (S0208.rows ++ (S0216.rows ++ (S0224.rows ++ (S0232.rows ++ (S0240.rows ++ (S0248.rows ++ (S0256.rows ++ (S0264.rows ++ (S0272.rows ++ (S0280.rows ++ (S0288.rows ++ (S0296.rows ++ (S0304.rows ++ (S0312.rows ++ (S0320.rows ++ (S0328.rows ++ (S0336.rows ++ (S0344.rows ++ (S0352.rows ++ (S0360.rows ++ (S0368.rows ++ (S0376.rows ++ (S0384.rows ++ (S0392.rows ++ (S0400.rows ++ (S0408.rows ++ (S0416.rows ++ (S0424.rows ++ (S0432.rows ++ (S0440.rows ++ (S0448.rows ++ S0456.rows)))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem cover : intervalChain xEnds z.C 0 rows=true := (intervalChain_append S0000.cover (intervalChain_append S0008.cover (intervalChain_append S0016.cover (intervalChain_append S0024.cover (intervalChain_append S0032.cover (intervalChain_append S0040.cover (intervalChain_append S0048.cover (intervalChain_append S0056.cover (intervalChain_append S0064.cover (intervalChain_append S0072.cover (intervalChain_append S0080.cover (intervalChain_append S0088.cover (intervalChain_append S0096.cover (intervalChain_append S0104.cover (intervalChain_append S0112.cover (intervalChain_append S0120.cover (intervalChain_append S0128.cover (intervalChain_append S0136.cover (intervalChain_append S0144.cover (intervalChain_append S0152.cover (intervalChain_append S0160.cover (intervalChain_append S0168.cover (intervalChain_append S0176.cover (intervalChain_append S0184.cover (intervalChain_append S0192.cover (intervalChain_append S0200.cover (intervalChain_append S0208.cover (intervalChain_append S0216.cover (intervalChain_append S0224.cover (intervalChain_append S0232.cover (intervalChain_append S0240.cover (intervalChain_append S0248.cover (intervalChain_append S0256.cover (intervalChain_append S0264.cover (intervalChain_append S0272.cover (intervalChain_append S0280.cover (intervalChain_append S0288.cover (intervalChain_append S0296.cover (intervalChain_append S0304.cover (intervalChain_append S0312.cover (intervalChain_append S0320.cover (intervalChain_append S0328.cover (intervalChain_append S0336.cover (intervalChain_append S0344.cover (intervalChain_append S0352.cover (intervalChain_append S0360.cover (intervalChain_append S0368.cover (intervalChain_append S0376.cover (intervalChain_append S0384.cover (intervalChain_append S0392.cover (intervalChain_append S0400.cover (intervalChain_append S0408.cover (intervalChain_append S0416.cover (intervalChain_append S0424.cover (intervalChain_append S0432.cover (intervalChain_append S0440.cover (intervalChain_append S0448.cover S0456.cover)))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem scalar : rows.all (rowTest z atoms coefficients ps)=true := by
  simp only [rows,List.all_append,S0000.scalar,S0008.scalar,S0016.scalar,S0024.scalar,S0032.scalar,S0040.scalar,S0048.scalar,S0056.scalar,S0064.scalar,S0072.scalar,S0080.scalar,S0088.scalar,S0096.scalar,S0104.scalar,S0112.scalar,S0120.scalar,S0128.scalar,S0136.scalar,S0144.scalar,S0152.scalar,S0160.scalar,S0168.scalar,S0176.scalar,S0184.scalar,S0192.scalar,S0200.scalar,S0208.scalar,S0216.scalar,S0224.scalar,S0232.scalar,S0240.scalar,S0248.scalar,S0256.scalar,S0264.scalar,S0272.scalar,S0280.scalar,S0288.scalar,S0296.scalar,S0304.scalar,S0312.scalar,S0320.scalar,S0328.scalar,S0336.scalar,S0344.scalar,S0352.scalar,S0360.scalar,S0368.scalar,S0376.scalar,S0384.scalar,S0392.scalar,S0400.scalar,S0408.scalar,S0416.scalar,S0424.scalar,S0432.scalar,S0440.scalar,S0448.scalar,S0456.scalar,Bool.and_true]
theorem inbounds : rows.all (fun r=>r.panels.all (fun j=>decide (j<post.size)))=true := by
  simp only [rows,List.all_append,S0000.inbounds,S0008.inbounds,S0016.inbounds,S0024.inbounds,S0032.inbounds,S0040.inbounds,S0048.inbounds,S0056.inbounds,S0064.inbounds,S0072.inbounds,S0080.inbounds,S0088.inbounds,S0096.inbounds,S0104.inbounds,S0112.inbounds,S0120.inbounds,S0128.inbounds,S0136.inbounds,S0144.inbounds,S0152.inbounds,S0160.inbounds,S0168.inbounds,S0176.inbounds,S0184.inbounds,S0192.inbounds,S0200.inbounds,S0208.inbounds,S0216.inbounds,S0224.inbounds,S0232.inbounds,S0240.inbounds,S0248.inbounds,S0256.inbounds,S0264.inbounds,S0272.inbounds,S0280.inbounds,S0288.inbounds,S0296.inbounds,S0304.inbounds,S0312.inbounds,S0320.inbounds,S0328.inbounds,S0336.inbounds,S0344.inbounds,S0352.inbounds,S0360.inbounds,S0368.inbounds,S0376.inbounds,S0384.inbounds,S0392.inbounds,S0400.inbounds,S0408.inbounds,S0416.inbounds,S0424.inbounds,S0432.inbounds,S0440.inbounds,S0448.inbounds,S0456.inbounds,Bool.and_true]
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
end Response.SATSign.DotMoment.NumericAxis.SATDotPureRecovered05
