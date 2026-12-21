module

public import TerminalDegreeActualRouteCount
public import BookPrivateCavitySameMStaticPositiveRootTemplateQuotient
@[expose] public section

/-!
# Finite deterministic charts turn actual tagged words into cut-host counts

A fixed bounded shape plus its injective physical labels determines the
entire ordered word, since an Offer is determined by its three vertices.
We count orientations and graph shapes before summing the actual
rooted extension bound. No history independence is involved here.
-/
namespace JSP960.TerminalDegreeAdaptive
open Finset JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
open JSP960.BookPrivateCavity.SameM JSP960.BookJointSurvival.Timeline JSP960.RemovalTerminalLaw
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

def degreePositiveChartEmbeddings {k n : ℕ} (R : Finset (Fin k)) (ρ : Fin k→Fin n)
    (E : Finset (Fin k×Fin k)) (g : Graph) : Finset (Fin k→Fin n) :=
  liveRootedExtensions (t4RootedRoster R ρ) (t4RootedSupport E) g

theorem degree_positive_chart_card {k n : ℕ} (R : Finset (Fin k)) (ρ : Fin k→Fin n)
    (E : Finset (Fin k×Fin k)) (g : Graph) :
    ((degreePositiveChartEmbeddings R ρ E g).card:ℝ)=t4RootedTemplateCount R ρ E g := by
  classical
  rfl

theorem degree_offer_face_tape_injective :
    Function.Injective (fun (p : List Offer)=>p.map faceVerts) := by
  exact List.map_injective_iff.mpr fun _ _ h=>offer_eq_of_verts_eq h

/-- Sum the fixed-size rooted chart certificate over a finite list of
abstract shapes, using the exact roster of their test edges. -/
theorem degree_rooted_chart_count_via_codes {I : Type*} [DecidableEq I] {k n : ℕ}
    (codes : Finset I) (W : Finset (List Offer)) (g : Graph)
    (R : Finset (Fin k)) (ρ : Fin k→Fin n)
    (E : I→Finset (Fin k×Fin k)) (decode : I→(Fin k→Fin n)→List (Finset ℕ))
    (hCover : ∀ w∈W,∃ i∈codes,∃ f∈degreePositiveChartEmbeddings R ρ (E i) g,
      w.map faceVerts=decode i f) :
    (W.card:ℝ)≤∑ i∈codes,t4RootedTemplateCount R ρ (E i) g := by
  classical
  let J := codes.sigma (fun i=>degreePositiveChartEmbeddings R ρ (E i) g)
  let cover (w : W) : ∃ j∈J,w.1.map faceVerts=decode j.1 j.2 := by
    obtain ⟨i,hi,f,hf,h⟩:=hCover w.1 w.2
    exact ⟨⟨i,f⟩,mem_sigma.mpr ⟨hi,hf⟩,h⟩
  let C (w : W) : J := ⟨Classical.choose (cover w),(Classical.choose_spec (cover w)).1⟩
  have hEq (w : W) : w.1.map faceVerts=decode (C w).1.1 (C w).1.2 :=
    (Classical.choose_spec (cover w)).2
  have hInj : Function.Injective C := by
    intro u v h
    apply Subtype.ext
    apply degree_offer_face_tape_injective
    change u.1.map faceVerts=v.1.map faceVerts
    rw [hEq u,hEq v,h]
  have hCard := Fintype.card_le_of_injective C hInj
  simp only [Fintype.card_coe] at hCard
  calc
    _≤(J.card:ℝ) := by exact_mod_cast hCard
    _=_ := by
      change ((codes.sigma (fun i=>degreePositiveChartEmbeddings R ρ (E i) g)).card:ℝ)=_
      rw [card_sigma,Nat.cast_sum]
      simp_rw [degree_positive_chart_card]

theorem degree_rooted_chart_count_cut {I : Type*} [DecidableEq I] {K k n : ℕ}
    (codes : Finset I) (W : Finset (List Offer)) (g : Graph)
    (R : Finset (Fin k)) (ρ : Fin k→Fin n)
    (E : I→Finset (Fin k×Fin k)) (decode : I→(Fin k→Fin n)→List (Finset ℕ))
    (hCover : ∀ w∈W,∃ i∈codes,∃ f∈degreePositiveChartEmbeddings R ρ (E i) g,
      w.map faceVerts=decode i f)
    {σ B : ℝ} (c : I→ℝ)
    (hCut : ¬t4RootedBoundedSizeBad K σ n g) (hk : k≤K) (hp : 0≤t4CutP n)
    (hc : ∀ i∈codes,0<c i) (hE : ∀ i∈codes,∀ e∈E i,e.1<e.2)
    (hSc : ∀ i∈codes,∀ D⊆univ \ R,c i≤t4RootedLocalScale n (t4CutP n) R (E i) D)
    (hB : ∀ i∈codes,
      ((n:ℝ)^(univ \ R).card*(t4CutP n)^(E i).card)/(c i)≤B) :
    (W.card:ℝ) ≤ (codes.card:ℝ)*(n:ℝ)^σ*B := by
  calc
    _≤∑ i∈codes,t4RootedTemplateCount R ρ (E i) g :=
      degree_rooted_chart_count_via_codes codes W g R ρ E decode hCover
    _≤∑ _i∈codes,(n:ℝ)^σ*B := by
      apply sum_le_sum
      intro i hi
      exact (t4_template_count_of_quotient_bound hCut hk (hc i hi) hp R (E i) (hE i hi) ρ (hSc i hi)).le.trans
        (mul_le_mul_of_nonneg_left (hB i hi) (Real.rpow_nonneg (by positivity) _))
    _=_ := by simp [nsmul_eq_mul,mul_assoc]

#print axioms degree_rooted_chart_count_cut
end
end JSP960.TerminalDegreeAdaptive
