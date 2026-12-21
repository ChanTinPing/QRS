module

public import BookPrivateCavitySameMReservoirPhysicalGeometry
public import BookPrivateCavitySameMReservoirMaskSize
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM.Reservoir
open scoped BigOperators
open Classical
variable {K : Type*} [Fintype K] [DecidableEq K]

theorem mask_union_family {J : Type*} [Fintype J] (P : J→(K→Bool)→Prop) (q : ℝ)
    (hq : 0≤q) (hq₁ : q≤1) (B : J→ℝ)
    (h : ∀ j,(∑ b : K→Bool,if P j b then maskWeight q b else 0)≤B j) :
    (∑ b : K→Bool,if ∃ j,P j b then maskWeight q b else 0)≤∑ j,B j := by
  let f (j : J) (b : K→Bool) := if P j b then maskWeight q b else 0
  have hf (j : J) (b : K→Bool) : 0≤f j b := by
    dsimp [f]
    split
    · exact maskWeight_nonneg q hq hq₁ b
    · rfl
  calc
    _ ≤ ∑ b : K→Bool,∑ j,f j b := by
      refine Finset.sum_le_sum fun b _ => ?_
      split
      · rename_i hB
        obtain ⟨j,hj⟩ := hB
        have he : f j b=maskWeight q b := if_pos hj
        rw [←he]
        exact Finset.single_le_sum (fun j _ => hf j b) (Finset.mem_univ j)
      · exact Finset.sum_nonneg fun j _ => hf j b
    _ = ∑ j,∑ b : K→Bool,f j b := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun j _ => h j

theorem mask_union_two (P Q : (K→Bool)→Prop) [DecidablePred P] [DecidablePred Q] (q : ℝ) (hq : 0≤q) (hq₁ : q≤1)
    (B C : ℝ)
    (hP : (∑ b : K→Bool, if P b then maskWeight q b else 0)≤B)
    (hQ : (∑ b : K→Bool, if Q b then maskWeight q b else 0)≤C) :
    (∑ b : K→Bool, if P b ∨ Q b then maskWeight q b else 0)≤B+C := by
  refine (le_trans (b := ∑ b : K→Bool, ((if P b then maskWeight q b else 0)+(if Q b then maskWeight q b else 0))) (Finset.sum_le_sum fun b _ => ?_) ?_)
  · have hw := maskWeight_nonneg q hq hq₁ b
    by_cases hp : P b <;> by_cases hh : Q b <;> simp [hp,hh,hw]
  · rw [Finset.sum_add_distrib]
    exact add_le_add hP hQ

variable {V : Type*} [Fintype V] [DecidableEq V] [Fintype (Sym2 V)]

noncomputable def pivotMaskBad (A : V→V→Bool) (k : ℕ) (xy : V×V) (b : Sym2 V→Bool) : Prop :=
  xy.1≠xy.2 ∧ (k≤maskCard (binaryLegSites A xy.1 xy.2) b ∨
      k≤(maskGroupSuccess (pivotThirds xy.1 xy.2) (pivotLegs xy.1 xy.2) b).card)

theorem physical_pivot_all_tails (A : V→V→Bool) (d q : ℝ) (hD : ∀ v,degreeReal A v≤d)
    (hq : 0≤q) (hq₁ : q≤1) (k : ℕ) :
    (∑ b : Sym2 V→Bool, if ∃ xy, pivotMaskBad A k xy b then maskWeight q b else 0) ≤
      (Fintype.card V:ℝ)^2*((Real.exp (4*d*q)+Real.exp (2*(Fintype.card V:ℝ)*q^2))/(2:ℝ)^k) := by
  let B := (Real.exp (4*d*q)+Real.exp (2*(Fintype.card V:ℝ)*q^2))/(2:ℝ)^k
  have h (xy : V×V) : (∑ b : Sym2 V→Bool, if pivotMaskBad A k xy b then maskWeight q b else 0)≤B := by
    by_cases hh : xy.1=xy.2
    · simp [pivotMaskBad,hh]
      unfold B
      positivity
    · simp only [pivotMaskBad,hh,not_false_eq_true,true_and,ne_eq]
      rw [show B=Real.exp (4*d*q)/(2:ℝ)^k + Real.exp (2*(Fintype.card V:ℝ)*q^2)/(2:ℝ)^k by
        unfold B; rw [add_div]]
      exact mask_union_two (fun b => k≤maskCard (binaryLegSites A xy.1 xy.2) b)
        (fun b => k≤(maskGroupSuccess (pivotThirds xy.1 xy.2) (pivotLegs xy.1 xy.2) b).card) q hq hq₁ _ _
        (pivot_binary_mask_upper_tail A xy.1 xy.2 d q hD hq hq₁ k)
        (pivot_ternary_mask_upper_tail xy.1 xy.2 hh q hq hq₁ k)
  refine (mask_union_family (pivotMaskBad A k) q hq hq₁ (fun _=>B) h).trans_eq ?_
  simp [B,Fintype.card_prod,nsmul_eq_mul,pow_two]

omit [Fintype (Sym2 V)] in
theorem physicalTriangle_card (C : Finset (Sym2 V)) (hC : C∈physicalTriangleSites) : C.card=3 := by
  obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := (physicalTriangleSites_mem C).mp hC
  have he : Sym2.mk (x,y)∉pivotLegs x y z := by
    intro hh
    simp only [pivotLegs,Finset.mem_insert,Finset.mem_singleton] at hh
    rcases hh with hh|hh <;> rcases Sym2.mk_eq_mk_iff.mp hh with he|he
    · exact hyz (congrArg Prod.snd he)
    · exact hxz (congrArg Prod.fst he)
    · exact hxy (congrArg Prod.fst he)
    · exact hxz (congrArg Prod.fst he)
  rw [pivotTriangle,Finset.card_insert_of_not_mem he,pivotLegs_card hxy hxz]

theorem physical_admissible_of_good_pivots (A : V→V→Bool) (sym : ∀x y,A x y=A y x)
    (b : Sym2 V→Bool) (k : ℕ) (hGood : ∀ xy,¬pivotMaskBad A k xy b)
    (hTri : ∀ x y z, A x y=true → A x z=true → A y z=true → False) :
    let L := physicalReservoir A sym b
    let F := fullExposedEdges A sym b
    Admissible (3*k) L (reservoirTriangles physicalTriangleSites F L) (privateEdges F) ∧
      ∀ e∈L,Compatible (reservoirTriangles physicalTriangleSites F L) (privateEdges F) {e} := by
  dsimp only
  let L := physicalReservoir A sym b
  let F := fullExposedEdges A sym b
  have hwidth := reservoir_constraint_width physicalTriangleSites F (fullMaskedEdges b)
    physicalTriangle_card (physical_host_triangle_free A sym b hTri)
  have hw (C : Finset (Sym2 V)) (hC : C∈reservoirTriangles physicalTriangleSites F L) :
      privateEdges F C⊆L ∧ 2≤(privateEdges F C).card ∧ (privateEdges F C).card≤3 := hwidth C hC
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro C hC
    obtain ⟨hsub,hlo,hup⟩ := hw C hC
    exact ⟨Finset.card_pos.mp (lt_of_lt_of_le (by norm_num : 0<2) hlo),hsub,hup⟩
  · intro e he
    refine Sym2.inductionOn e (fun x y he => ?_) he
    have hxy : x≠y := (physical_available_mk_iff A sym b x y hTri).mp he |>.1
    have hB : ¬(k≤maskCard (binaryLegSites A x y) b ∨
      k≤(maskGroupSuccess (pivotThirds x y) (pivotLegs x y) b).card) :=
      fun hh => hGood (x,y) ⟨hxy,hh⟩
    push_neg at hB
    have hh := physical_constraint_incident_bound A sym b x y
    omega
  · intro e _ C hC hSub
    have hh := Finset.card_le_card hSub
    have hw' := (hw C hC).2.1
    change (privateEdges F C).card≤({e}:Finset (Sym2 V)).card at hh
    simp at hh
    omega

end JSP960.BookPrivateCavity.SameM.Reservoir

