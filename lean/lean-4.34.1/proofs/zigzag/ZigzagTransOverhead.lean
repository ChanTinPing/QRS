module

public import ZigzagTransEnvelope
@[expose] public section

/-! Uniform cost for the unexposed part of a marked placement.
The same local estimate applies after exposing all points of a
candidate label or the union of specified overlap cells. -/
open Finset Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue
variable {n b k : ℕ} {Y : Finset (Label n b)} {E F : ER.Edges n}
  {X : Graph n} {w : Graph n → ℝ}


open Hazard Slots
variable {V S D : Block n} {P : Finset (Block n)} {H : ER.Edges n}
  {τ σ : Equiv.Perm V} {m : ℕ}


def overhead (n b : ℕ) :=
  let x := (n:ℝ)/2
  let s := (n:ℝ)^(0.45:ℝ)
  let h := (n:ℝ)^(0.4:ℝ)
  let L := maxHoles n*(2*((n:ℝ)*(b:ℝ)^2))
  L*(2*n*(s + 2*h))/x^4 + s*maxDegree n*((b:ℝ)/x)

def remaining (V S : Block n) := V.card-S.card-2*holeLimit n

theorem remaining_size (w : Wide n) (p : Placement V P H b k)
    (hs : (S.card:ℝ) ≤ (n:ℝ)^(0.45:ℝ)) :
    (n:ℝ)/2 ≤ remaining V S ∧ remaining V S + 2*holeLimit n ≤ V.card-S.card ∧
      (V.card:ℝ) - remaining V S ≤ (n:ℝ)^(0.45:ℝ) + 2*((n:ℝ)^(0.4:ℝ)) := by
  have a : (holeLimit n:ℝ) ≤ (n:ℝ)^(0.4:ℝ) := by
    unfold holeLimit
    norm_num
    exact Nat.floor_le (by positivity)
  have h : (S.card:ℝ)+2*(holeLimit n:ℝ) ≤ V.card := by linarith [w.space,p.wide]
  have q : S.card+2*holeLimit n ≤ V.card := by exact_mod_cast h
  have eq : remaining V S + 2*holeLimit n = V.card-S.card := by unfold remaining; omega
  have g : (remaining V S:ℝ) = (V.card:ℝ)-S.card - 2*holeLimit n := by
    rw [remaining,Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat]
  exact ⟨by linarith [w.space,p.wide],eq.le,by linarith⟩

theorem quadratic_shift {m x y t a L : ℝ} (hy : 0 < y) (hm : y/2 ≤ m) (hx : m ≤ x)
    (hn : x ≤ y) (ht : x-m ≤ t) (ha : 0 ≤ a) (hl : a ≤ L) :
    a/m^2 ≤ a*(1/x^2) + L*(2*y*t)/(y/2)^4 := by
  have mp : 0 < m := by linarith
  have xp : 0 < x := by linarith
  have h : a/m^2 - a*(1/x^2) = a*((x+m)*(x-m))/(m^2*x^2) := by
    field_simp
    ring
  rw [← sub_le_iff_le_add',h]
  have num : a*((x+m)*(x-m)) ≤ L*(2*y*t) :=
    mul_le_mul hl (mul_le_mul (by linarith) ht (sub_nonneg.mpr hx) (by positivity))
      (mul_nonneg (by positivity) (sub_nonneg.mpr hx)) (ha.trans hl)
  have den : (y/2)^4 ≤ m^2*x^2 := by
    rw [show (4:ℕ) = 2+2 by decide,pow_add]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) hm _)
      (pow_le_pow_left₀ (by positivity) (hm.trans hx) _) (by positivity) (by positivity)
  exact (div_le_div_of_nonneg_right num (by positivity)).trans
    (div_le_div_of_nonneg_left (by have := ha.trans hl; have := (sub_nonneg.mpr hx).trans ht; positivity)
      (by positivity) den)

theorem cost_le (w : Wide n) (p : Placement V P H b k)
    (hs : (S.card:ℝ) ≤ (n:ℝ)^(0.45:ℝ)) :
    markCost P b (remaining V S) S H (maxDegree n) ≤ mean V P H + overhead n b := by
  obtain ⟨hm,_,ht⟩ := remaining_size w p hs
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr w.large
  have hu : (V.card:ℝ) ≤ n := by exact_mod_cast card_le_univ V |>.trans_eq (Fintype.card_fin _)
  have hv : (remaining V S:ℝ) ≤ V.card := Nat.cast_le.mpr (by unfold remaining; omega)
  have hi : ((internal P).card:ℝ) ≤ n*(b:ℝ)^2 := by exact_mod_cast internal_bound p.part p.slots
  have hl := mul_le_mul p.count (mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 2))
    (by positivity) (by unfold maxHoles; positivity)
  unfold markCost mean markOdds overhead
  dsimp only
  push_cast
  rw [← add_assoc,← mul_div_assoc]
  refine add_le_add (quadratic_shift hn hm hv hu ht (by positivity) hl) ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_right hs (by unfold maxDegree; positivity))
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hm) (by positivity)
    (by unfold maxDegree; positivity)
#print axioms cost_le

end Response.Zigzag.Replica.FibreRepair.Transition
end
