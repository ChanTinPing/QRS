module

public import Response.SATModel.Samples
public import Response.SATModel.Evaluate62
@[expose] public section

/-!
# Clear denominators of a probe and of a physical row

The grade a is a percentage of survival. Thus the hit probability
is (100-a)/100 and the pole denominator is 100+a. Work in units
of 1/(100*(100+a)).
-/

namespace Response.SATModel.Field.Mesh
open Poles Pack

def unit (a : ℤ) := 100*(100+a)
def pNum (a : ℤ) := (100-a)*(100+a)
def hNum (_a : ℤ) := (10000:ℤ)
def cNum (a : ℤ) := 100*a
def bNum (a : ℤ) := 50*(100+a)

def entryNumer (a : ℤ) (i : ℕ) : ℤ :=
  unit a * (16 * pNum a^(i+1) +
    84 * (hNum a^(i+1) + cNum a^(i+1) - 2 * bNum a^(i+1))) +
  16 * ((i:ℤ)+1) * (unit a * bNum a^(i+1) - cNum a^2 * hNum a^i -
     hNum a * cNum a * cNum a^i)

def unitDen (a : ℤ) (i : ℕ) : ℤ := 100*(unit a)^(i+2)

variable {a : ℕ} {p : Probe}

theorem unit_pos (a : ℕ) : (0:ℝ) < unit (a:ℤ) := by
  unfold unit
  push_cast
  positivity

theorem den_pos (a i : ℕ) : (0:ℝ) < unitDen (a:ℤ) i := by
  unfold unitDen
  push_cast
  have := unit_pos a
  positivity

theorem percent (hp : p.val.val = (a:ℝ)/100) :
    lit p = (pNum (a:ℤ):ℝ) / unit (a:ℤ) ∧
    hot (lit p) = (hNum (a:ℤ):ℝ) / unit (a:ℤ) ∧
    cold (lit p) = (cNum (a:ℤ):ℝ) / unit (a:ℤ) ∧
    (0.5:ℝ) = (bNum (a:ℤ):ℝ) / unit (a:ℤ) := by
  unfold cold hot lit
  rw [hp]
  unfold pNum hNum cNum bNum unit
  push_cast
  rw [show (2:ℝ) - (1 - (a:ℝ)/100) = (100+a)/100 from by ring]
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> ring

theorem entryExact (hp : p.val.val = (a:ℝ)/100) (i : ℕ) :
    ((i:ℝ)+1) * canopy (tick i) (atom p) =
      (entryNumer (a:ℤ) i:ℝ) / unitDen (a:ℤ) i := by
  obtain ⟨he,hf,hg,hh⟩ := percent hp
  rw [tick_atom,envelopeRow]
  unfold logRow poleRow
  rw [hf,hg,he,hh]
  unfold entryNumer unitDen
  push_cast
  have hu := unit_pos a
  simp only [div_pow,pow_add _ i 2,pow_add _ i 1,pow_one]
  field_simp
  ring

#print axioms entryExact
end Response.SATModel.Field.Mesh
