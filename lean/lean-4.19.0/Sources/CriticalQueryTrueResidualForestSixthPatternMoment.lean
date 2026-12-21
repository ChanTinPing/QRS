module

public import CriticalQueryTrueResidualForestSixthCanonical
public import CriticalQueryTrueResidualForestSixthTail
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X : Type*}

abbrev SixWalkTuple (X : Type*) := X × X × X × X × X × X

/-- Intersection order matches the exact double-cube matrix expansion; the
role map reorders it to cyclic order. -/
def sixWalkTuples (H : Finset X) : Finset (SixWalkTuple X) :=
  H ×ˢ (H ×ˢ (H ×ˢ (H ×ˢ (H ×ˢ H))))

def sixWalkRoles : SixWalkTuple X→Fin 6→X
  | (x,y,w,z,u,v) => ![x,u,v,y,w,z]

def sixWalkWeight (A : X→X→ℝ) : SixWalkTuple X → ℝ
  | (x,y,w,z,u,v) => A x u*A u v*A v y*A y w*A w z*A z x

theorem forest_closed_six_tuple_sum (H : Finset X) (A : X→X→ℝ) :
    forestClosedSixMass H A=∑ a ∈ sixWalkTuples H,sixWalkWeight A a := by
  rw [forest_closed_six_explicit]
  unfold sixWalkTuples
  simp only [Finset.sum_product,sixWalkWeight]

def sixPatternMass (H : Finset X) (A : X→X→ℝ) (c : Fin 6→Fin 6) : ℝ := by
  classical
  exact ∑ a ∈ (sixWalkTuples H).filter (fun a=>sixCanon (sixWalkRoles a)=c),sixWalkWeight A a

theorem forest_closed_six_by_pattern (H : Finset X) (A : X→X→ℝ) :
    forestClosedSixMass H A=∑ c, sixPatternMass H A c := by
  classical
  rw [forest_closed_six_tuple_sum]
  symm
  exact sum_fiberwise_of_maps_to (s:=sixWalkTuples H) (t:=univ)
    (g:=fun a=>sixCanon (sixWalkRoles a)) (fun _ _=>mem_univ _) (sixWalkWeight A)

theorem sixCanon_identity_iff (f : Fin 6→X) :
    sixCanon f=id ↔ Function.Injective f := by
  constructor
  · intro he i j h
    have hh := (sixCanon_eq_iff f i j).2 h
    rw [he] at hh
    exact hh
  · intro hf
    funext i
    exact hf (sixCanon_value f i)

theorem sixCanon_vertex_count_lt (f : Fin 6→X) (hf : ¬Function.Injective f) :
    (sixPatternVertices (sixCanon f)).card<6 := by
  classical
  have hh : (sixPatternVertices (sixCanon f)).card≤6 := by
    unfold sixPatternVertices
    simpa only [card_univ,Fintype.card_fin] using (card_image_le (f:=sixCanon f) (s:=univ))
  apply lt_of_le_of_ne hh
  intro he
  apply hf
  have he' : (univ.image (sixCanon f)).card=(univ : Finset (Fin 6)).card := by
    simpa only [sixPatternVertices,card_univ,Fintype.card_fin] using he
  have hi := card_image_iff.mp he'
  intro i j hij
  exact hi (mem_univ i) (mem_univ j) ((sixCanon_eq_iff f i j).2 hij)

theorem sixWalkWeight_eq_product (A : X→X→ℝ) (a : SixWalkTuple X) :
    sixWalkWeight A a = ∏ i, A (sixWalkRoles a i) (sixWalkRoles a (i+1)) := by
  rcases a with ⟨x,y,w,z,u,v⟩
  simp [sixWalkWeight,sixWalkRoles,Fin.prod_univ_succ]
  ring

/-- Any noninjective genuine six-walk lands in a canonical template with
2v−e≤5. For zero-one adjacency, invalid looped patterns have weight zero. -/
theorem six_noninjective_weight_pattern_rank (G : SimpleGraph X) (a : SixWalkTuple X)
    (hw : sixWalkWeight (forestAdjMatrix G) a ≠ 0)
    (hn : ¬Function.Injective (sixWalkRoles a)) :
    2*(sixPatternVertices (sixCanon (sixWalkRoles a))).card≤
      (sixPatternEdges (sixCanon (sixWalkRoles a))).card+5 := by
  classical
  let f := sixWalkRoles a
  have hl : ∀ i,f i≠f (i+1) := by
    intro i hi
    have he : forestAdjMatrix G (f i) (f (i+1))=0 := by rw [←hi]; simp [forestAdjMatrix]
    rw [sixWalkWeight_eq_product] at hw
    exact hw (prod_eq_zero (mem_univ i) he)
  exact sixCanon_noninjective_rank f hl (sixCanon_vertex_count_lt f hn)

end
end JSP960.CriticalQuery.FixedSample
