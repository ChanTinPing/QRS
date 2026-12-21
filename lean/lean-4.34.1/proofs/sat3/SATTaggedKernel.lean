module

public import SATWarningDirect
@[expose] public section

/-!
# Tagged lower polynomial for the actual pair of arms

The list below is K in tagged2.json, with a leading zero.
The first 48 rows of Mesh.small suffice at all 25 orders.
Neither the 10^36 mass denominator nor the uniform transfer price change.
-/
namespace Response.SATSign.Tagged
open Response.SATModel.Field
open Response.ER (Law)
open Response.SATSign.WarningGrid

def coeff (t : ℕ) : ℕ := [0,53175337297,27960498771,17231408770,11665945278,8406494425,6333604201,4934103305,3945309736,3221261792,2675528721,2254262538,1922490106,1656695073,1440592815,1262618098,1114375223,989651026,883768636,793153858,715037827,647249110,588065774,536108446,490261892,449616730].getD t 0

def check (t : ℕ) : Prop :=
  (coeff t + 259*10^5)*10^36 ≤ pairLo 1000000000000 t (new.take 48)

set_option maxRecDepth 16384
set_option maxHeartbeats 0

private theorem c1 : check 1 := by unfold check; decide +kernel
private theorem c2 : check 2 := by unfold check; decide +kernel
private theorem c3 : check 3 := by unfold check; decide +kernel
private theorem c4 : check 4 := by unfold check; decide +kernel
private theorem c5 : check 5 := by unfold check; decide +kernel
private theorem c6 : check 6 := by unfold check; decide +kernel
private theorem c7 : check 7 := by unfold check; decide +kernel
private theorem c8 : check 8 := by unfold check; decide +kernel
private theorem c9 : check 9 := by unfold check; decide +kernel
private theorem c10 : check 10 := by unfold check; decide +kernel
private theorem c11 : check 11 := by unfold check; decide +kernel
private theorem c12 : check 12 := by unfold check; decide +kernel
private theorem c13 : check 13 := by unfold check; decide +kernel
private theorem c14 : check 14 := by unfold check; decide +kernel
private theorem c15 : check 15 := by unfold check; decide +kernel
private theorem c16 : check 16 := by unfold check; decide +kernel
private theorem c17 : check 17 := by unfold check; decide +kernel
private theorem c18 : check 18 := by unfold check; decide +kernel
private theorem c19 : check 19 := by unfold check; decide +kernel
private theorem c20 : check 20 := by unfold check; decide +kernel
private theorem c21 : check 21 := by unfold check; decide +kernel
private theorem c22 : check 22 := by unfold check; decide +kernel
private theorem c23 : check 23 := by unfold check; decide +kernel
private theorem c24 : check 24 := by unfold check; decide +kernel
private theorem c25 : check 25 := by unfold check; decide +kernel

theorem checked (t : ℕ) (ht : 1 ≤ t) (ht' : t ≤ 25) :
    (coeff t + 259*10^5)*10^36 ≤ pairLo 1000000000000 t new := by
  have h : check t := by
    interval_cases t
    · exact c1
    · exact c2
    · exact c3
    · exact c4
    · exact c5
    · exact c6
    · exact c7
    · exact c8
    · exact c9
    · exact c10
    · exact c11
    · exact c12
    · exact c13
    · exact c14
    · exact c15
    · exact c16
    · exact c17
    · exact c18
    · exact c19
    · exact c20
    · exact c21
    · exact c22
    · exact c23
    · exact c24
    · exact c25
  exact Nat.le_trans h (Warning3.prefix_lower
    (fun a b : Atom => a.weight*b.weight*atomLo 1000000000000 t a b) new 48)

private theorem rescale {z n a b : ℝ}
    (h : (z+259*10^5)*10^36 ≤ n)
    (hp : n/(1000000000000*(1000000000000000000:ℝ)^2) ≤ b)
    (he : -(259/10000000) ≤ a - b) : z/1000000000000 ≤ a := by
  linarith only [hp, he, h]

theorem coeff_le {d : ℝ} {P : Law}
    (hd : d ∈ Rates) (hP : P ∈ Response.SATModel.Field.Box)
    {t : ℕ} (ht : 1 ≤ t) (ht' : t ≤ 25) :
    (coeff t : ℝ)/1000000000000 ≤
      highPriorCoefficient (Response.SAT.armPrior d P) (Response.SAT.armPrior d P) t := by
  have hlr : ((coeff t:ℝ)+259*10^5)*10^36 ≤ (pairLo 1000000000000 t new:ℝ) := by
    exact_mod_cast checked t ht ht'
  have hp := (pair_bounds (D:=1000000000000) (by decide) new new_pos t).1
  rw [new_mass,← highPrice_mesh] at hp
  have he := (abs_le.mp (highPriorCoefficient_uniformArm Mesh.verified_accurate hd hP ht ht')).1
  push_cast at hp
  exact rescale hlr hp he

#print axioms coeff_le
end Response.SATSign.Tagged
