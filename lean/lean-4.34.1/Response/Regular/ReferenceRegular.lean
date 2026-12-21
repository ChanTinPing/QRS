module

public import Response.Regular.NormalizedMixed
@[expose] public section

open Real
noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C] {p : ℝ} {d : ℕ}

theorem reference_regular (fine : FineBalance (Fintype.card C) d p)
    (hp : 0 < p) (hh : p ≤ 1/2) (small : Fintype.card C*p < 1)
    (sharp : SharpMargins (pairPort (C:=C) p) (Fintype.card C))
    (light : LightMixed (pairPort (C:=C) p) (Fintype.card C))
    (a : Labels C) :
    let k := Fintype.card C
    RegularInput a (letterBase p a) ((1-1/1000000)/(k:ℝ)) ((1/10^9)/(k:ℝ)) := by
  intro k
  have hk := fine.large
  have h : 0 < (Fintype.card C:ℝ) := by linarith
  have hl : p < 1 := by linarith
  have qp : 0 < q p (Fintype.card C) := by unfold q; nlinarith
  have unit : ∑ i, letterBase p a i = 1 := tensor_unit (sub_pos.mpr hl).ne' qp.ne' _
  have n (i : Labels C) : 0 ≤ pairPort p i :=
    mul_nonneg (port_pos hp hl small _).le (port_pos hp hl small _).le
  have nn (i : Labels C) : 0 ≤ letterBase p a i :=
    mul_nonneg (tensor_range hp.le hl qp.le a i).1 (n i)
  have e : normalized (letterBase p a) = letterBase p a := by
    funext i
    rw [normalized,unit,div_one]
  refine profile_regular h ?_ nn unit light
  rw [← e]
  refine mixed_profile h hp.le hl qp.le fine.floor fine.cap n nn sharp
    (by rw [unit]; norm_num) (by rw [unit]; norm_num) ?_
  intro b _
  change (1-1/10^20)*letterBase p a b ≤ letterBase p a b ∧
    letterBase p a b ≤ (1+1/10^20)*letterBase p a b
  constructor <;> linarith only [nn b]

end Response.Regular
