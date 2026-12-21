module

public import Response.Regular.TwinFrequency
public import Response.Regular.CentreLaw
public import Response.Regular.NearDistance
@[expose] public section

open Finset Real Response.ER Response.ER.Profile
open scoped Classical
noncomputable section
namespace Response.Regular.Twin

variable {V E C : Type} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V] [Fintype E]
    {n : ℕ} {p η : ℝ} {g : FixedInput C n p}

theorem empirical_centre (P : StarProfile V E g η) {x : StarTape V C (n+1)}
    (h : x ∈ typeSet V P.t) (N : 0 < Fintype.card V) (a : Option C) :
    let k := Fintype.card C
    let m := (k:ℝ) * plantedLetter C (centreHard k (n+1) p) a
    lineMass k (centreTape x) a ∈ Set.Icc (exp (-η)*m) (exp η*m) := by
  intro k m
  let f := fun y : StarWord C (n+1) => if signal y = a then (1:ℝ) else 0
  have b := empirical_compare P h N (f:=f) (by intro y; unfold f; positivity)
  have e : Probe.avg g.law f = plantedLetter C (centreHard k (n+1) p) a :=
    (good_sum p f).symm.trans (signal_weight g.star_pos a)
  have z : (histogram (centreTape x) a:ℝ) = ∑ v, f (x v) := by
    simp only [hist_sum,centreTape,f,Nat.cast_sum]
    refine sum_congr rfl fun v _ => ?_
    split <;> simp_all only [↓reduceIte,Nat.cast_zero,Nat.cast_one]
  have u := Nat.cast_nonneg (α:=ℝ) k
  unfold lineMass m
  rw [z,mul_left_comm (exp (-η)),mul_left_comm (exp η),← e]
  exact ⟨mul_le_mul_of_nonneg_left b.1 u,mul_le_mul_of_nonneg_left b.2 u⟩

theorem hard_equal_size (P : StarProfile V E g η) {x y : StarTape V C (n+1)}
    (h : x ∈ typeSet V P.t) (j : y ∈ typeSet V P.t) :
    (hardVertices (centreTape x)).card = (hardVertices (centreTape y)).card := by
  let f := fun z : StarWord C (n+1) => if signal z ≠ none then (1:ℝ) else 0
  have t (w : StarTape V C (n+1)) (hw : w ∈ typeSet V P.t) :
      ((hardVertices (centreTape w)).card:ℝ) = Fintype.card V * Probe.avg P.l f := by
    have typ : Typical V P.l (histogram w) := by rw [(mem_filter.mp hw).2]; exact P.typ
    rw [← empirical_sum P.l w typ]
    simp only [f,← sum_filter,sum_const,nsmul_eq_mul,mul_one,hardVertices,centreTape]
    rfl
  exact_mod_cast (t x h).trans (t y j).symm

end Response.Regular.Twin
