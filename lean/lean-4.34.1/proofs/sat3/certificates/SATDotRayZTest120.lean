module

public import SATDotRayValidate
public import SATDotRayV
public import SATDotRayN
public import RayMomPackedAll
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Response.SATSign.Middle.NorthFinite.RayMoment.Generated
namespace Row120
def g (t : ℕ) : Bool := valid (pm V) (nm W) 120 t (RayMom.z 120 t)
theorem t0 : (List.range (12-0)).all fun i => g (0+i) := by decide +kernel
theorem t12 : (List.range (24-12)).all fun i => g (12+i) := by decide +kernel
theorem t24 : (List.range (36-24)).all fun i => g (24+i) := by decide +kernel
theorem t36 : (List.range (48-36)).all fun i => g (36+i) := by decide +kernel
theorem t48 : (List.range (60-48)).all fun i => g (48+i) := by decide +kernel
theorem t60 : (List.range (72-60)).all fun i => g (60+i) := by decide +kernel
theorem t72 : (List.range (84-72)).all fun i => g (72+i) := by decide +kernel
theorem t84 : (List.range (96-84)).all fun i => g (84+i) := by decide +kernel
theorem t96 : (List.range (108-96)).all fun i => g (96+i) := by decide +kernel
theorem t108 : (List.range (120-108)).all fun i => g (108+i) := by decide +kernel
theorem t120 : (List.range (121-120)).all fun i => g (120+i) := by decide +kernel
theorem all : ∀ k, 0 ≤ k → k < 121 → g k := by
  refine joinChecks (a:=0) (b:=12) (g:=g) t0 ?_
  refine joinChecks (a:=12) (b:=24) (g:=g) t12 ?_
  refine joinChecks (a:=24) (b:=36) (g:=g) t24 ?_
  refine joinChecks (a:=36) (b:=48) (g:=g) t36 ?_
  refine joinChecks (a:=48) (b:=60) (g:=g) t48 ?_
  refine joinChecks (a:=60) (b:=72) (g:=g) t60 ?_
  refine joinChecks (a:=72) (b:=84) (g:=g) t72 ?_
  refine joinChecks (a:=84) (b:=96) (g:=g) t84 ?_
  refine joinChecks (a:=96) (b:=108) (g:=g) t96 ?_
  refine joinChecks (a:=108) (b:=120) (g:=g) t108 ?_
  refine joinChecks (a:=120) (b:=121) (g:=g) t120 ?_
  intro n hn hu
  omega
theorem held : rowTests V W RayMom.z 120 :=
  List.all_eq_true.mpr (fun t ht => all t (Nat.zero_le t) (List.mem_range.mp ht))
#print axioms held
end Row120
end Response.SATSign.Middle.NorthFinite.RayMoment.Generated
