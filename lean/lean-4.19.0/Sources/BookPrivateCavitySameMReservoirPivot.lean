module

public import BookPrivateCavitySameMReservoirMaskGroups
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM.Reservoir
open scoped BigOperators
open Classical
variable {V : Type*} [Fintype V] [DecidableEq V] [Fintype (Sym2 V)]

def pivotLegs (x y z : V) : Finset (Sym2 V) := {Sym2.mk (x,z),Sym2.mk (y,z)}

def pivotThirds (x y : V) : Finset V :=
  (Finset.univ.erase x).erase y

omit [Fintype V] [Fintype (Sym2 V)] in
theorem pivotLegs_card {x y z : V} (hxy : x≠y) (hxz : x≠z) :
    (pivotLegs x y z).card=2 := by
  have h : Sym2.mk (x,z) ≠ Sym2.mk (y,z) := by
    intro he
    rcases Sym2.mk_eq_mk_iff.mp he with he|he
    · exact hxy (congrArg Prod.fst he)
    · exact hxz (congrArg Prod.fst he)
  simp [pivotLegs,h]

omit [Fintype V] [Fintype (Sym2 V)] in
theorem pivotLegs_disjoint {x y z w : V}
    (hwx : w≠x) (hwy : w≠y) (hzw : z≠w) :
    Disjoint (pivotLegs x y z) (pivotLegs x y w) := by
  rw [Finset.disjoint_left]
  intro e he he'
  simp only [pivotLegs,Finset.mem_insert,Finset.mem_singleton] at he he'
  rcases he with hz|hz <;> rcases he' with hw|hw <;>
    rcases Sym2.mk_eq_mk_iff.mp (hz.symm.trans hw) with hh|hh <;>
    first | exact hzw (congrArg Prod.snd hh) | exact hwx (congrArg Prod.fst hh).symm |
      exact hwy (congrArg Prod.fst hh).symm

theorem pivot_ternary_mask_upper_tail (x y : V) (hxy : x≠y)
    (q : ℝ) (hq : 0≤q) (hq₁ : q≤1) (k : ℕ) :
    (∑ b : Sym2 V→Bool, if k≤(maskGroupSuccess (pivotThirds x y) (pivotLegs x y) b).card
      then maskWeight q b else 0)≤ Real.exp (2*(Fintype.card V:ℝ)*q^2)/(2:ℝ)^k := by
  refine (mask_group_tail_exp (pivotThirds x y) (pivotLegs x y) q hq hq₁ 2 k ?_ ?_).trans ?_
  · intro z hz
    have hz' := Finset.mem_erase.mp hz
    have hz'' := Finset.mem_erase.mp hz'.2
    exact pivotLegs_card hxy hz''.1.symm
  · intro z _ w hw hzw
    have hw' := Finset.mem_erase.mp hw
    exact pivotLegs_disjoint (Finset.mem_erase.mp hw'.2).1 hw'.1 hzw
  · apply div_le_div_of_nonneg_right _ (by positivity)
    apply Real.exp_le_exp.mpr
    have h : ((pivotThirds x y).card:ℝ)≤Fintype.card V := by exact_mod_cast Finset.card_le_univ _
    gcongr

noncomputable def binaryLegSites (A : V→V→Bool) (x y : V) : Finset (Sym2 V) :=
  ((fullNeighbors A x).image (fun z => Sym2.mk (y,z))) ∪
  ((fullNeighbors A y).image (fun z => Sym2.mk (x,z)))

omit [Fintype (Sym2 V)] in
theorem binaryLegSites_card (A : V→V→Bool) (x y : V) (d : ℝ) (hD : ∀ x,degreeReal A x≤d) :
    ((binaryLegSites A x y).card:ℝ)≤2*d := by
  have h : (binaryLegSites A x y).card≤ (fullNeighbors A x).card+(fullNeighbors A y).card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
  have h' : ((binaryLegSites A x y).card:ℝ)≤degreeReal A x+degreeReal A y := by
    unfold degreeReal
    exact_mod_cast h
  linarith [hD x,hD y]

omit [Fintype V] in
theorem singleton_maskGroup_count (S : Finset (Sym2 V)) (b : Sym2 V→Bool) :
    (maskGroupSuccess S (fun x => {x}) b).card=maskCard S b := by
  unfold maskGroupSuccess maskCard
  simp

theorem pivot_binary_mask_upper_tail (A : V→V→Bool) (x y : V)
    (d q : ℝ) (hD : ∀ v,degreeReal A v≤d) (hq : 0≤q) (hq₁ : q≤1) (k : ℕ) :
    (∑ b : Sym2 V→Bool, if k≤maskCard (binaryLegSites A x y) b
      then maskWeight q b else 0)≤ Real.exp (4*d*q)/(2:ℝ)^k := by
  have hD' := binaryLegSites_card A x y d hD
  have h := mask_group_tail_exp (binaryLegSites A x y) (fun x => {x}) q hq hq₁ 1 k
    (by simp) (by simp [ne_comm])
  simp_rw [singleton_maskGroup_count,pow_one] at h
  refine h.trans (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity))
  nlinarith [mul_le_mul_of_nonneg_right hD' hq]

end JSP960.BookPrivateCavity.SameM.Reservoir

