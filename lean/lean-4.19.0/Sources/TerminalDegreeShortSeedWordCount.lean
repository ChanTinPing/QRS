module

public import TerminalDegreeShortMarkerAttachment
public import TerminalDegreeFiniteMeasureSeries
@[expose] public section

/-!
# Seed-averaged marked word bound
Different seeds that decode to the same ordered face word are counted
separately. The injective physical decoding retains that first seed.
-/
namespace JSP960.TerminalDegreeAdaptive
open Finset JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open JSP960.BookPrivateCavity.SameM JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem degree_short_seed_word_count
    {K m n : ℕ} {σ D : ℝ} {g : Graph}
    (hCut : ¬t4RootedBoundedSizeBad K σ n g) (hk : m+3≤K)
    (hn : 0<(n:ℝ)) (hp : 0<t4CutP n) (hp1 : t4CutP n≤1)
    (hD : D=(n:ℝ)*(t4CutP n)^2) (hD1 : 1≤D)
    (u w : Fin n) (W : Finset (Fin n×List Offer))
    (hCover : ∀ word∈W, ∃ (P : DegreeRolePlan (m+3) (m+1)) (f : Fin (m+3)→Fin n),
      degreeShortLegalPlan m P ∧ f (degreeShortSeed m)=word.1 ∧
      f∈degreePositiveChartEmbeddings (degreeShortRootRoles m) (degreeShortPins u w)
        (degreeShortEdges P) g ∧ word.2.map faceVerts=degreeRoleDecode P f) :
    (W.card:ℝ) ≤ (Fintype.card (DegreeRolePlan (m+3) (m+1)):ℝ)*(n:ℝ)^σ*D^(m+1) := by
  classical
  let R := degreeShortRootRoles m
  let ρ := degreeShortPins (m:=m) u w
  let C := (univ : Finset (DegreeRolePlan (m+3) (m+1))).filter (degreeShortLegalPlan m)
  let J := C.sigma (fun P=>degreePositiveChartEmbeddings R ρ (degreeShortEdges P) g)
  let cover (word : W) : ∃ j∈J,
      j.2 (degreeShortSeed m)=word.1.1 ∧ word.1.2.map faceVerts=degreeRoleDecode j.1 j.2 := by
    obtain ⟨P,f,hP,hS,hF,hWord⟩:=hCover word.1 word.2
    exact ⟨⟨P,f⟩,mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _,hP⟩,hF⟩,hS,hWord⟩
  let k (word : W) : J := ⟨Classical.choose (cover word),(Classical.choose_spec (cover word)).1⟩
  have hI : Function.Injective k := by
    intro a b hab
    apply Subtype.ext
    apply Prod.ext
    · have ha := (Classical.choose_spec (cover a)).2.1
      have hb := (Classical.choose_spec (cover b)).2.1
      change (k a).1.2 (degreeShortSeed m)=a.1.1 at ha
      change (k b).1.2 (degreeShortSeed m)=b.1.1 at hb
      exact ha.symm.trans (hab.symm ▸ hb)
    · apply degree_offer_face_tape_injective
      have ha := (Classical.choose_spec (cover a)).2.2
      have hb := (Classical.choose_spec (cover b)).2.2
      change a.1.2.map faceVerts=degreeRoleDecode (k a).1.1 (k a).1.2 at ha
      change b.1.2.map faceVerts=degreeRoleDecode (k b).1.1 (k b).1.2 at hb
      exact ha.trans (hab.symm ▸ hb.symm)
  have hCard := Fintype.card_le_of_injective k hI
  simp only [Fintype.card_coe] at hCard
  have hBound (P) (hP : P∈C) : t4RootedTemplateCount R ρ (degreeShortEdges P) g ≤
      (n:ℝ)^σ*D^(m+1) := by
    have hQ := (mem_filter.mp hP).2
    have h' := degree_short_cut_role_count hCut hk hn hp hp1 hD hD1 P
      (fun i=>(hQ i).1) (fun i=>(hQ i).2.1)
      (fun i=>(hQ i).2.2.1) (fun i=>(hQ i).2.2.2) ρ
    exact (div_le_div_iff_of_pos_right (mul_pos hn hp)).mp h'
  calc
    _≤(J.card:ℝ) := by exact_mod_cast hCard
    _=∑ P∈C,t4RootedTemplateCount R ρ (degreeShortEdges P) g := by
      change ((C.sigma _).card:ℝ)=_
      rw [card_sigma,Nat.cast_sum]
      simp_rw [degree_positive_chart_card]
    _≤(C.card:ℝ)*((n:ℝ)^σ*D^(m+1)) := by simpa [nsmul_eq_mul] using (sum_le_sum hBound)
    _≤_ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (card_le_univ C)) (by positivity)

#print axioms degree_short_seed_word_count
end
end JSP960.TerminalDegreeAdaptive
