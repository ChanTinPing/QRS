module

public import Response.SAT.Site
public import Response.Observation.Delta
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.SAT
open ER (Law UnitInterval wild)
open Observation

def multiplier (u d : ℝ) (p : Input) := clause u p.1.val p.2.val / d

theorem multiplier_avg (u d : ℝ) (P Q : Law) :
    (∫ p, multiplier u d p ∂independent P Q) = clause u (wild P) (wild Q) / d := by
  have hh : Integrable stay (independent P Q) :=
    (show Continuous stay by unfold stay; fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he (p : Input) : multiplier u d p = (1-u + u*stay p)/d := by
    unfold multiplier clause stay; ring
  simp only [he]
  rw [integral_div,integral_add (integrable_const _) (hh.const_mul u),integral_const_mul,
    pair_mean,integral_const,probReal_univ,one_smul]
  unfold clause
  ring

def enlarged (a b c d : ℝ) (p : Input) := W a (b*stay p)/(c*d)

theorem marked (P P' Q : Law) (hp : wild P = wild P')
    {a b : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : 0 ≤ b) (c d : ℝ) :
    (∫ p, logCost (enlarged a b c d p) ∂independent P Q) -
      (∫ p, logCost (enlarged a b c d p) ∂independent P' Q) =
    W a b / c *
      ((∫ p, logCost (multiplier (update a b) d p) ∂independent P Q) -
       (∫ p, logCost (multiplier (update a b) d p) ∂independent P' Q)) := by
  have he (p : Input) : enlarged a b c d p = W a b / c * multiplier (update a b) d p := by
    rw [enlarged,stay,at_port ha hb,multiplier,div_mul_div_comm]
  simp only [he]
  apply insert_diff
  · unfold multiplier clause; fun_prop
  rw [multiplier_avg,multiplier_avg,hp]
end Response.SAT
#print axioms Response.SAT.marked
