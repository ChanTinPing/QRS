module

-- Source-only: deterministic wedge names and its literal original two-root readout.
public import TrueFourCycleOpenWedgeCanonicalCovariance
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open Filter
open scoped BigOperators Topology
noncomputable section

def AdjacentWedgeKey (n : ℕ) :=
  {w : Fin n×(Fin n×Fin n) // w.1≠w.2.1 ∧ w.1≠w.2.2 ∧ w.2.1≠w.2.2}

local instance (n : ℕ) : Fintype (AdjacentWedgeKey n) := by
  unfold AdjacentWedgeKey
  exact Fintype.ofFinite _

def AdjacentWedgeKey.v {n : ℕ} (w : AdjacentWedgeKey n) := w.val.1
def AdjacentWedgeKey.a {n : ℕ} (w : AdjacentWedgeKey n) := w.val.2.1
def AdjacentWedgeKey.c {n : ℕ} (w : AdjacentWedgeKey n) := w.val.2.2

theorem adjacent_wedge_key_card (n : ℕ) : Fintype.card (AdjacentWedgeKey n)≤n^3 := by
  have h := Fintype.card_le_of_injective (fun w : AdjacentWedgeKey n=>w.val) Subtype.val_injective
  simpa only [Fintype.card_prod,Fintype.card_fin,pow_succ,pow_zero,one_mul,mul_assoc] using h

theorem named_wedge_face_exists (v a c : ℕ) (hvA : v≠a) (hvC : v≠c) (haC : a≠c) :
    ∃ T : Offer,faceVerts T={v,a,c} := by
  rcases lt_or_gt_of_ne hvA with hva|hav
  · rcases lt_or_gt_of_ne haC with hac|hca
    · exact ⟨⟨v,a,c,hva,hac⟩,rfl⟩
    · rcases lt_or_gt_of_ne hvC with hvc|hcv
      · refine ⟨⟨v,c,a,hvc,hca⟩,?_⟩
        ext x; simp only [mem_faceVerts,Finset.mem_insert,Finset.mem_singleton]; tauto
      · refine ⟨⟨c,v,a,hcv,hva⟩,?_⟩
        ext x; simp only [mem_faceVerts,Finset.mem_insert,Finset.mem_singleton]; tauto
  · rcases lt_or_gt_of_ne hvC with hvc|hcv
    · refine ⟨⟨a,v,c,hav,hvc⟩,?_⟩
      ext x; simp only [mem_faceVerts,Finset.mem_insert,Finset.mem_singleton]; tauto
    · rcases lt_or_gt_of_ne haC with hac|hca
      · refine ⟨⟨a,c,v,hac,hcv⟩,?_⟩
        ext x; simp only [mem_faceVerts,Finset.mem_insert,Finset.mem_singleton]; tauto
      · refine ⟨⟨c,a,v,hca,hav⟩,?_⟩
        ext x; simp only [mem_faceVerts,Finset.mem_insert,Finset.mem_singleton]; tauto

def AdjacentWedgeKey.triangle {n : ℕ} (w : AdjacentWedgeKey n) : Offer :=
  Classical.choose (named_wedge_face_exists w.v.val w.a.val w.c.val
    (fun h=>w.property.1 (Fin.ext h)) (fun h=>w.property.2.1 (Fin.ext h))
    (fun h=>w.property.2.2 (Fin.ext h)))

theorem AdjacentWedgeKey.triangle_verts {n : ℕ} (w : AdjacentWedgeKey n) :
    faceVerts w.triangle={w.v.val,w.a.val,w.c.val} :=
  Classical.choose_spec (named_wedge_face_exists w.v.val w.a.val w.c.val
    (fun h=>w.property.1 (Fin.ext h)) (fun h=>w.property.2.1 (Fin.ext h))
    (fun h=>w.property.2.2 (Fin.ext h)))

def AdjacentWedgeKey.roots {n : ℕ} (w : AdjacentWedgeKey n) :
    Fin 3→{e // e∈faceEdges w.triangle} :=
  ![⟨edge w.v.val w.a.val,edge_mem_faceEdges_iff.mpr
      ⟨by rw [w.triangle_verts]; simp,by rw [w.triangle_verts]; simp,fun h=>w.property.1 (Fin.ext h)⟩⟩,
    ⟨edge w.v.val w.c.val,edge_mem_faceEdges_iff.mpr
      ⟨by rw [w.triangle_verts]; simp,by rw [w.triangle_verts]; simp,fun h=>w.property.2.1 (Fin.ext h)⟩⟩,
    ⟨edge w.a.val w.c.val,edge_mem_faceEdges_iff.mpr
      ⟨by rw [w.triangle_verts]; simp,by rw [w.triangle_verts]; simp,fun h=>w.property.2.2 (Fin.ext h)⟩⟩]

theorem AdjacentWedgeKey.roots_injective {n : ℕ} (w : AdjacentWedgeKey n) :
    Function.Injective w.roots := by
  have hvA : w.v.val≠w.a.val := fun h=>w.property.1 (Fin.ext h)
  have hvC : w.v.val≠w.c.val := fun h=>w.property.2.1 (Fin.ext h)
  have haC : w.a.val≠w.c.val := fun h=>w.property.2.2 (Fin.ext h)
  have h01 : w.roots 0 ≠ w.roots 1 := by
    intro h
    have he : edge w.v.val w.a.val = edge w.v.val w.c.val := congrArg Subtype.val h
    exact (edge_eq_iff.mp he).elim (fun h' => haC h'.2) (fun h' => hvC h'.1)
  have h02 : w.roots 0 ≠ w.roots 2 := by
    intro h
    have he : edge w.v.val w.a.val = edge w.a.val w.c.val := congrArg Subtype.val h
    exact (edge_eq_iff.mp he).elim (fun h' => hvA h'.1) (fun h' => hvC h'.1)
  have h12 : w.roots 1 ≠ w.roots 2 := by
    intro h
    have he : edge w.v.val w.c.val = edge w.a.val w.c.val := congrArg Subtype.val h
    exact (edge_eq_iff.mp he).elim (fun h' => hvA h'.1) (fun h' => hvC h'.1)
  intro i j h
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact (h01 h).elim
    | exact (h01 h.symm).elim
    | exact (h02 h).elim
    | exact (h02 h.symm).elim
    | exact (h12 h).elim
    | exact (h12 h.symm).elim

def nativeAdjacentTrueByKey {n : ℕ} (w : AdjacentWedgeKey n)
    (h : PrefixTrace (lowerCommonSteps n)) : ℝ :=
  nativeOpenWedgeCovarianceAtPrefix n w.triangle w.v.val w.a.val w.c.val (fun _=>1) h

end
end JSP960.TrueFourCycle
