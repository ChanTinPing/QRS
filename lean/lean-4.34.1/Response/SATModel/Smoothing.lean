module

public import Response.SATModel.Dyadic
public import Response.SATModel.Subdivision
@[expose] public section

noncomputable section
namespace Response.SATModel.Field.Mesh
open MeasureTheory Real Finset Pack
open ER (Law UnitInterval)
open SAT (Input independent fullValue W update)
open scoped RealInnerProductSpace Topology

open Refine

theorem interpolation (P : Law) (m n : ℕ) (h : 48 ≤ n) :
    hit P (m*(2*n+7)) - Refine.stencil (fun i => hit P (m*(2*i))) n ∈
      Set.Icc (0:ℝ) (epsilon n) := by
  let f (i : ℕ) (s : UnitInterval) := (1-s.val)^(m*i)
  let w (s : UnitInterval) := f (2*n+7) s - Refine.stencil (fun i => f (2*i) s) n
  have hw (s : UnitInterval) : w s ∈ Set.Icc (0:ℝ) (epsilon n) := by
    have h₀ := sub_nonneg.mpr s.property.2
    simpa only [Set.mem_Icc,w,Refine.stencil,f,pow_mul] using
      Refine.pulse (pow_nonneg h₀ m) (pow_le_one₀ h₀ (sub_le_self _ s.property.1)) h
  have hc (i : ℕ) : Continuous (f i) := by unfold f;fun_prop
  have hi : Integrable w P.toMeasure := by
    apply SAT.compact_int;unfold w Refine.stencil Refine.node;fun_prop
  have hh : (∫ s,w s ∂P.toMeasure) ∈ Set.Icc (0:ℝ) (epsilon n) := by
    refine ⟨integral_nonneg (fun s => (hw s).1),?_⟩
    have hh := integral_mono hi (integrable_const (epsilon n)) (fun s => (hw s).2)
    simpa using hh
  have hh' : (∫ s,w s ∂P.toMeasure) =
      hit P (m*(2*n+7)) - Refine.stencil (fun i => hit P (m*(2*i))) n := by
    simp (disch := apply SAT.compact_int;fun_prop) only [w,Refine.stencil,Refine.node,integral_sub,
      integral_add,integral_const_mul,integral_div]
    rfl
  rwa [←hh']

theorem difference (P R : Law) (m n : ℕ) (h : 48 ≤ n) :
    |(hit P (m*(2*n+7))-hit R (m*(2*n+7))) -
        Refine.stencil (fun i => hit P (m*(2*i))-hit R (m*(2*i))) n| ≤ epsilon n := by
  have a := interpolation P m n h
  have b := interpolation R m n h
  rw [Set.mem_Icc] at a b
  simp only [Refine.stencil,Refine.node] at a b ⊢
  rw [abs_le]
  constructor <;> linarith only [a.1,a.2,b.1,b.2]

#print axioms difference
end Response.SATModel.Field.Mesh
