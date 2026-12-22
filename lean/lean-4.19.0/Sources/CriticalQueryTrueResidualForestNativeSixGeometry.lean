module

public import CriticalQueryTrueResidualForestNativeC6Geometry
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.RemovalProcess JSP960.TerminalInvariants
open scoped Classical
noncomputable section

abbrev ForestSixBoundedEmbed (n : ℕ) (c : Fin 6→Fin 6) := SixPatternVertex c ↪ Fin n

def forestSixEmbedLabels {n : ℕ} {c : Fin 6→Fin 6} (f : ForestSixBoundedEmbed n c) :
    Fin 6→ℕ := fun i=>(f (sixPatternAt c i):ℕ)

def forestSixSupport {n : ℕ} {c : Fin 6→Fin 6} (f : ForestSixBoundedEmbed n c) : Finset Edge :=
  univ.image (fun i=>edge (forestSixEmbedLabels f i) (forestSixEmbedLabels f (i+1)))

def forestSixExt {n : ℕ} {c : Fin 6→Fin 6} (f : ForestSixBoundedEmbed n c) (j : Fin 6) : ℕ :=
  if h : j∈sixPatternVertices c then (f ⟨j,h⟩:ℕ) else 0

private lemma forestSixExt_injOn {n : ℕ} {c : Fin 6→Fin 6} (f : ForestSixBoundedEmbed n c) :
    Set.InjOn (forestSixExt f) (↑(sixPatternVertices c) : Set (Fin 6)) := by
  intro a ha b hb h
  change a∈sixPatternVertices c at ha
  change b∈sixPatternVertices c at hb
  unfold forestSixExt at h
  rw [dite_eq_left ha,dite_eq_left hb] at h
  exact congrArg Subtype.val (f.injective (Fin.ext h))

private lemma forestSixExt_label {n : ℕ} {c : Fin 6→Fin 6} (f : ForestSixBoundedEmbed n c) (i : Fin 6) :
    forestSixExt f (c i)=forestSixEmbedLabels f i := by
  unfold forestSixExt forestSixEmbedLabels
  have hi : c i∈sixPatternVertices c := (sixPatternAt c i).property
  rw [dite_eq_left hi]
  rfl

theorem forest_six_support_eq_image {n : ℕ} {c : Fin 6→Fin 6}
    (f : ForestSixBoundedEmbed n c) :
    forestSixSupport f=(sixPatternEdges c).image
      (fun e=>edge (forestSixExt f e.1) (forestSixExt f e.2)) := by
  unfold forestSixSupport sixPatternEdges
  rw [image_image]
  apply image_congr
  intro i _
  dsimp only [Function.comp_apply]
  by_cases h : c i≤c (i+1)
  · rw [min_eq_left h,max_eq_right h,forestSixExt_label,forestSixExt_label]
  · have h' := le_of_not_ge h
    rw [min_eq_right h',max_eq_left h',forestSixExt_label,forestSixExt_label,edge_comm]

private theorem forest_six_virtual_edges_members {c : Fin 6→Fin 6} (e : Fin 6×Fin 6)
    (he : e∈sixPatternEdges c) : e.1∈sixPatternVertices c ∧ e.2∈sixPatternVertices c ∧ e.1≤e.2 := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  have h1 : c i∈sixPatternVertices c := (sixPatternAt c i).property
  have h2 : c (i+1)∈sixPatternVertices c := (sixPatternAt c (i+1)).property
  by_cases h : c i≤c (i+1)
  · exact ⟨by simpa [min_eq_left h] using h1,by simpa [max_eq_right h] using h2,min_le_max⟩
  · have h' := le_of_not_ge h
    exact ⟨by simpa [min_eq_right h'] using h2,by simpa [max_eq_left h'] using h1,min_le_max⟩

theorem forest_six_support_card {n : ℕ} {c : Fin 6→Fin 6}
    (f : ForestSixBoundedEmbed n c) :
    (forestSixSupport f).card=(sixPatternEdges c).card := by
  rw [forest_six_support_eq_image]
  apply card_image_iff.mpr
  intro a ha b hb h
  obtain ⟨ha1,ha2,haL⟩ := forest_six_virtual_edges_members a ha
  obtain ⟨hb1,hb2,hbL⟩ := forest_six_virtual_edges_members b hb
  obtain ⟨h1,h2⟩|⟨h1,h2⟩ := edge_eq_iff.mp h
  · exact Prod.ext (forestSixExt_injOn f ha1 hb1 h1) (forestSixExt_injOn f ha2 hb2 h2)
  · have h1 := forestSixExt_injOn f ha1 hb2 h1
    have h2 := forestSixExt_injOn f ha2 hb1 h2
    have h3 : b.1=b.2 := le_antisymm hbL (h1 ▸ h2 ▸ haL)
    exact Prod.ext (h1.trans h3.symm) (h2.trans h3)

theorem forest_six_support_endpoints {n : ℕ} {c : Fin 6→Fin 6}
    (f : ForestSixBoundedEmbed n c) (e : Edge) (he : e∈forestSixSupport f) :
    e.1∈univ.image (forestSixEmbedLabels f) ∧ e.2∈univ.image (forestSixEmbedLabels f) :=
  forest_C6_support_endpoints (forestSixEmbedLabels f) e he

theorem forest_six_support_complete {n : ℕ} {c : Fin 6→Fin 6}
    (f : ForestSixBoundedEmbed n c) (hNoLoop : ∀ i,c i≠c (i+1)) :
    ∀ e∈forestSixSupport f,e∈physicalCompleteGraph n := by
  intro e he
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  apply physicalCompleteGraph_pair
  intro h
  exact hNoLoop i (congrArg Subtype.val (f.injective h))

theorem forest_single_edge_pattern_vertices_le {c : Fin 6→Fin 6}
    (hE : (sixPatternEdges c).card≤1) : (sixPatternVertices c).card≤2 := by
  let e := (min (c 0) (c (0+1)),max (c 0) (c (0+1)))
  have he : e∈sixPatternEdges c := mem_image.mpr ⟨0,mem_univ _,rfl⟩
  have heq : sixPatternEdges c={e} := by
    exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr he) (by simpa using hE)).symm
  have hSub : sixPatternVertices c⊆({e.1,e.2}:Finset (Fin 6)) := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    have hF : (min (c i) (c (i+1)),max (c i) (c (i+1)))∈sixPatternEdges c :=
      mem_image.mpr ⟨i,mem_univ _,rfl⟩
    rw [heq] at hF
    have hEq := mem_singleton.mp hF
    by_cases h : c i≤c (i+1)
    · rw [min_eq_left h] at hEq
      exact mem_insert.mpr (Or.inl (congrArg Prod.fst hEq))
    · rw [max_eq_left (le_of_not_ge h)] at hEq
      exact mem_insert.mpr (Or.inr (mem_singleton.mpr (congrArg Prod.snd hEq)))
  exact (card_le_card hSub).trans (card_insert_le _ _ |>.trans_eq (by simp))

end
end JSP960.CriticalQuery.FixedSample

