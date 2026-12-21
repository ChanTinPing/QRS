module

public import ZigzagTagProductLaw
public import ZigzagTaggedTriples
@[expose] public section

/-! One finite cube carries the free-edge absence bits and the independent
private tags. Its monomial probabilities are the actual tagged moments. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {n b : ℕ}

abbrev TagCoordinate (n b : ℕ) := (Fin n × Fin n) ⊕ Label n b

def taggedCube (R : ER.Edges n) : Finset (TagCoordinate n b) :=
  ((ER.pairs n \ R).image Sum.inl) ∪ ((univ : Finset (Label n b)).image Sum.inr)

def taggedCubeOdds (θ : EdgeField n) (z : Label n b → ℝ) : TagCoordinate n b → ℝ
  | Sum.inl e => exp (-θ e)
  | Sum.inr s => z s/(1-z s)

def taggedCubeSupport (R : ER.Edges n) (A : Finset (Label n b)) : Finset (TagCoordinate n b) :=
  ((A.biUnion (fun s => inside s.val) \ R).image Sum.inl) ∪ A.image Sum.inr

theorem taggedCube_probability (R : ER.Edges n) (θ : EdgeField n) (z : Label n b → ℝ)
    (nn : ∀ s, 0 ≤ z s) (strict : ∀ s, z s < 1) (A : Finset (Label n b)) :
    oddsProbability (taggedCube (b:=b) R) (taggedCubeOdds θ z) (fun S => taggedCubeSupport R A ⊆ S) =
      (∏ s ∈ A, z s)*tiltedAbsence R (A.biUnion (fun s => inside s.val)) θ := by
  let F := A.biUnion (fun s => inside s.val)
  have legal : F ⊆ ER.pairs n := fun e he => by
    obtain ⟨s,hs,he⟩ := mem_biUnion.mp he
    exact inside_subset _ he
  have sub : taggedCubeSupport R A ⊆ taggedCube (b:=b) R := by
    unfold taggedCubeSupport taggedCube
    exact union_subset_union (image_subset_image (sdiff_subset_sdiff_left R legal))
      (image_subset_image (subset_univ _))
  have oddsNN (x : TagCoordinate n b) : 0 ≤ taggedCubeOdds θ z x := by
    cases x with
    | inl e => exact (exp_pos _).le
    | inr s => exact div_nonneg (nn s) (sub_nonneg.mpr (strict s).le)
  have hd : Disjoint ((F \ R).image (Sum.inl : _ → TagCoordinate n b)) (A.image Sum.inr) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨s,hs,neq⟩ := mem_image.mp hy
    cases neq
  rw [oddsProbability_monomial _ _ _ sub oddsNN]
  change (∏ x ∈ (F \ R).image Sum.inl ∪ A.image Sum.inr, taggedCubeOdds θ z x/(1+taggedCubeOdds θ z x)) = _
  rw [prod_union hd,prod_image (fun _ _ _ _ => Sum.inl.inj),prod_image (fun _ _ _ _ => Sum.inr.inj)]
  have e_eq (e : Fin n × Fin n) : taggedCubeOdds θ z (Sum.inl e)/(1+taggedCubeOdds θ z (Sum.inl e)) =
      (1+exp (θ e))⁻¹ := by
    rw [taggedCubeOdds,exp_neg]
    have h := exp_pos (θ e)
    field_simp [h.ne']
    ring
  have s_eq (s : Label n b) : taggedCubeOdds θ z (Sum.inr s)/(1+taggedCubeOdds θ z (Sum.inr s)) = z s := by
    rw [taggedCubeOdds]
    have hp : 0 < 1-z s := sub_pos.mpr (strict s)
    have h2 : 0 < 1+z s/(1-z s) := by positivity [nn s]
    field_simp [hp.ne',h2.ne']
    ring
  simp only [e_eq,s_eq,mul_comm]
  change (∏ x ∈ A, z x) * ∏ x ∈ F \ R, (1+exp (θ x))⁻¹ = (∏ x ∈ A, z x)*tiltedAbsence R F θ
  rw [tiltedAbsence,field_normaliser_tag_ratio R F θ legal]

theorem taggedCube_single (R : ER.Edges n) (θ : EdgeField n) (z : Label n b → ℝ)
    (nn : ∀ s, 0 ≤ z s) (strict : ∀ s, z s < 1) (s : Label n b) :
    oddsProbability (taggedCube (b:=b) R) (taggedCubeOdds θ z) (fun S => taggedCubeSupport R {s} ⊆ S) =
      taggedMarginal R θ z s := by
  rw [taggedCube_probability R θ z nn strict,prod_singleton,singleton_biUnion,taggedMarginal]

theorem taggedCube_pair (R : ER.Edges n) (θ : EdgeField n) (z : Label n b → ℝ)
    (nn : ∀ s, 0 ≤ z s) (strict : ∀ s, z s < 1) {s t : Label n b} (neq : s ≠ t) :
    oddsProbability (taggedCube (b:=b) R) (taggedCubeOdds θ z) (fun S => taggedCubeSupport R {s,t} ⊆ S) =
      taggedPair R θ z s t := by
  rw [taggedCube_probability R θ z nn strict,prod_insert (by simpa using neq),prod_singleton,
    biUnion_insert,singleton_biUnion,taggedPair]

theorem taggedCube_triple (R : ER.Edges n) (θ : EdgeField n) (z : Label n b → ℝ)
    (nn : ∀ s, 0 ≤ z s) (strict : ∀ s, z s < 1) {s t u : Label n b} (st : s ≠ t) (su : s ≠ u) (tu : t ≠ u) :
    oddsProbability (taggedCube (b:=b) R) (taggedCubeOdds θ z) (fun S => taggedCubeSupport R {s,t,u} ⊆ S) =
      taggedTriple R θ z s t u := by
  rw [taggedCube_probability R θ z nn strict,prod_insert (by simp [st,su]),prod_insert (by simpa using tu),
    prod_singleton,biUnion_insert,biUnion_insert,singleton_biUnion,taggedTriple,union_assoc,mul_assoc (z s)]
  ring

end Response.Zigzag.Replica.FibreRepair
