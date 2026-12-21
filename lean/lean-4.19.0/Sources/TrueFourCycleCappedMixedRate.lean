module

public import TrueFourCycleMarkedRate
public import TrueFourCycleCappedMixedInitial
@[expose] public section

/-! At a fixed cap 40 and seed size 3, the capped certificate loses
at most a fixed power of the polynomial cavity degree. Even after
the crude n^3 sum over pivot types and n^3 seed triangles, that tail
is inverse polynomial. This calculation does not pay for an
unstopped one-extra contribution. -/
namespace JSP960.TrueFourCycle

theorem forty_extra_prefix_power
    {n ε K : ℝ} (hn : 0 < n) :
    n^6*(n^(-(1/2:ℝ)+ε))^43*(n^(2*ε))^K =
      n^(-(31/2:ℝ)+(43+2*K)*ε) := by
  rw [← Real.rpow_natCast,← Real.rpow_natCast,← Real.rpow_mul hn.le,← Real.rpow_mul hn.le,
    ← Real.rpow_add hn,← Real.rpow_add hn]
  congr 1
  push_cast
  ring

theorem forty_extra_prefix_power_small
    {n ε K : ℝ} (hn : 1 ≤ n) (hε : ε*(43+2*K) ≤ 1/2) :
    n^6*(n^(-(1/2:ℝ)+ε))^43*(n^(2*ε))^K ≤ n^(-(15:ℝ)) := by
  rw [forty_extra_prefix_power (show 0 < n by linarith)]
  apply Real.rpow_le_rpow_of_exponent_le hn
  linarith only [hε,show (43+2*K)*ε = ε*(43+2*K) by ring]

end JSP960.TrueFourCycle
