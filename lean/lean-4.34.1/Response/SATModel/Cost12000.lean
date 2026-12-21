module

public import Response.SATModel.IntegerRoot
@[expose] public section
namespace Response.SATModel.Field.Mesh

/-!
Splitting into consecutive blocks avoids a single large kernel stack.
These are charges at denominator 10^40, *not* extra spectral inputs.
-/
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000

theorem c1 : interval 500 500 = 72805193005717596395420344038 := by decide +kernel
theorem c2 : interval 1000 500 = 2576907270323603112569196289 := by decide +kernel
theorem c3 : interval 1500 500 = 328947456986723908120935076 := by decide +kernel
theorem c4 : interval 2000 500 = 72393442904789580409933303 := by decide +kernel
theorem c5 : interval 2500 500 = 21761033054567229713555784 := by decide +kernel
theorem c6 : interval 3000 500 = 8083474414382712975865736 := by decide +kernel
theorem c7 : interval 3500 500 = 3480391170375680248981723 := by decide +kernel
theorem c8 : interval 4000 500 = 1658768927204206937422902 := by decide +kernel
theorem c9 : interval 4500 500 = 848945953641853027595247 := by decide +kernel
theorem c10 : interval 5000 500 = 458089415839268901177915 := by decide +kernel
theorem c11 : interval 5500 500 = 257902097215550004959890 := by decide +kernel
theorem c12 : interval 6000 500 = 150616616614046232647463 := by decide +kernel
theorem c13 : interval 6500 500 = 90952171132495590026430 := by decide +kernel
theorem c14 : interval 7000 500 = 56688756835260870093693 := by decide +kernel
theorem c15 : interval 7500 500 = 36431171711951504993232 := by decide +kernel
theorem c16 : interval 8000 500 = 24124751709864461343725 := by decide +kernel
theorem c17 : interval 8500 500 = 16454072125272391436780 := by decide +kernel
theorem c18 : interval 9000 500 = 11554300219720694816008 := by decide +kernel
theorem c19 : interval 9500 500 = 8350292546373636657002 := by decide +kernel
theorem c20 : interval 10000 500 = 6207643743314650987676 := by decide +kernel
theorem c21 : interval 10500 500 = 4743677705880438649922 := by decide +kernel
theorem c22 : interval 11000 500 = 3722660484752734670431 := by decide +kernel
theorem c23 : interval 11500 500 = 2996428931544033572633 := by decide +kernel

theorem last_tick : ticks 12000+3 ≤ 400000000 := by decide +kernel

#print axioms c23
#print axioms last_tick
end Response.SATModel.Field.Mesh
