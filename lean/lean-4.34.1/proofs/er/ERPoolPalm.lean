module

public import ERPoolTransfer
@[expose] public section

/-! A uniformly chosen physical port sees the excess-degree law.
The number of stars per macro cancels the normalizing factor exactly. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe PortPool
open scoped Classical Topology

abbrev Star (l : ℕ) (A : Type) (k : ℕ) (j : Z l) := Fin (j.val+1) → PortPool.Letter A k

abbrev Stars (l : ℕ) (A : Type) [Fintype A] (k : ℕ) :=
  ∀ j : Z l, Probe.Law (Star l A k j)

variable {d : ℝ} {k l : ℕ} {A : Type} [Fintype A]
    (hd : 0 < d) (π : Stars l A k)

def tapes (j : Z l) := starDraw j (π j)

def palm (g : ∀ j : Z l, Star l A k j → ℝ) :=
  avg (tag hd l) (fun j => avg (π j) (fun w => g j w / ((j.val:ℝ)+1)))

theorem palm_mean (F : Z l × Tape l A k → ℝ)
    (g : ∀ j : Z l, Star l A k j → ℝ)
    (read : ∀ j w, F (j,starTape j w) = ∑ a, g j (w a)) :
    avg (joint hd (tapes π)) F = 2*(B l:ℝ) * palm hd π g := by
  have split : avg (joint hd (tapes π)) F = avg (tag hd l)
      (fun j => avg (tapes π j) (fun t => F (j,t))) := by
    rw [avg,Fintype.sum_prod_type]
    simp only [joint,disintegration,avg,mul_sum,mul_assoc]
  rw [split,palm,← Probe.scale]
  apply congrArg (avg (tag hd l))
  funext j
  rw [tapes,starDraw,Response.SATGraph.avg_push]
  simp only [read]
  rw [macro_sum]
  have np : ((j.val:ℝ)+1) ≠ 0 := by positivity
  have eq : (count j:ℝ)*((j.val:ℝ)+1) = 2*B l := by exact_mod_cast count_mul j
  rw [← eq,avg,avg]
  simp only [← mul_div_assoc,← sum_div]
  field_simp

def supply (a : A) :=
  palm hd π (fun _ w => ∑ b, if (w b).tag = a then (1:ℝ) else 0)

theorem supply_mean (a : A) :
    avg (joint hd (tapes π)) (fun p => ∑ x, if (p.2 x).tag = a then (1:ℝ) else 0) =
      2*(B l:ℝ) * supply hd π a := by
  unfold supply
  apply palm_mean
  intro j w
  rw [← (positions j).symm.sum_comp,Fintype.sum_prod_type]
  simp only [starTape,Equiv.apply_symm_apply]

#print axioms supply_mean
end Response.ERLower.Macro
