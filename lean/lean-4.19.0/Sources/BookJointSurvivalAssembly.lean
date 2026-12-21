module

public import BookJointSurvivalGeometry
public import BookJointSurvivalLedger
@[expose] public section

/-!
# Two-book seed resources meet the moment interface

Only distinct seed resources are counted. Equal books, same-anchor
books and exchanged anchor-tip roles are handled by the same union count.
-/

namespace JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.CodegreeMomentAssembly JSP960.CodegreeDistinctOverlap

def spokes (A S : Finset ℕ) : Finset Edge :=
  (A ×ˢ S).image (fun x => edge x.1 x.2)

theorem mem_spokes_iff {A S : Finset ℕ} {x y : ℕ} :
    edge x y ∈ spokes A S ↔ (x ∈ A ∧ y ∈ S) ∨ (y ∈ A ∧ x ∈ S) := by
  constructor
  · intro h
    obtain ⟨⟨u,v⟩,huv,hu⟩ := Finset.mem_image.mp h
    have hh := Finset.mem_product.mp huv
    rcases edge_eq_iff.mp hu with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inl hh
    · exact Or.inr hh
  · rintro (h | h)
    · exact Finset.mem_image.mpr ⟨(x,y),Finset.mem_product.mpr h,rfl⟩
    · exact Finset.mem_image.mpr ⟨(y,x),Finset.mem_product.mpr h,edge_comm _ _⟩

theorem spokeMap_injOn (A S : Finset ℕ) (h : Disjoint A S) :
    Set.InjOn (fun x : ℕ × ℕ => edge x.1 x.2) ↑(A ×ˢ S) := by
  rintro ⟨x,y⟩ hxy ⟨u,v⟩ huv heq
  rcases edge_eq_iff.mp heq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rfl
  · exact (Finset.disjoint_left.mp h (Finset.mem_product.mp hxy).1
      (Finset.mem_product.mp huv).2).elim

theorem spokes_card (A S : Finset ℕ) (h : Disjoint A S) :
    (spokes A S).card = A.card*S.card := by
  unfold spokes
  rw [Finset.card_image_of_injOn (spokeMap_injOn A S h),Finset.card_product]

theorem within_spokes (U A S : Finset ℕ) :
    within U (spokes A S) = spokes (A ∩ U) (S ∩ U) := by
  ext e
  constructor
  · intro he
    obtain ⟨hm,h1,h2⟩ := Finset.mem_filter.mp he
    obtain ⟨⟨u,v⟩,huv,hEq⟩ := Finset.mem_image.mp hm
    obtain ⟨ha,hs⟩ := Finset.mem_product.mp huv
    have hu : u ∈ U ∧ v ∈ U := by
      change edge u v = e at hEq
      subst e
      rcases le_total u v with h | h
      · simpa only [edge_of_le h] using And.intro h1 h2
      · rw [edge_comm u v,edge_of_le h] at h1 h2
        exact ⟨h2,h1⟩
    exact Finset.mem_image.mpr ⟨(u,v),Finset.mem_product.mpr
      ⟨Finset.mem_inter.mpr ⟨ha,hu.1⟩,Finset.mem_inter.mpr ⟨hs,hu.2⟩⟩,hEq⟩
  · intro he
    obtain ⟨⟨u,v⟩,huv,hEq⟩ := Finset.mem_image.mp he
    obtain ⟨hau,hsv⟩ := Finset.mem_product.mp huv
    obtain ⟨ha,hu⟩ := Finset.mem_inter.mp hau
    obtain ⟨hs,hv⟩ := Finset.mem_inter.mp hsv
    change edge u v = e at hEq
    subst e
    refine Finset.mem_filter.mpr ⟨mem_spokes_iff.mpr (Or.inl ⟨ha,hs⟩),?_⟩
    rcases le_total u v with h | h
    · simpa only [edge_of_le h] using And.intro hu hv
    · rw [edge_comm u v,edge_of_le h]
      exact ⟨hv,hu⟩

theorem within_spokes_card_le (U A S : Finset ℕ) (ha : A.card ≤ 2) :
    (within U (spokes A S)).card ≤ 2*U.card := by
  rw [within_spokes,spokes]
  calc
    _ ≤ ((A ∩ U) ×ˢ (S ∩ U)).card := Finset.card_image_le
    _ = (A ∩ U).card*(S ∩ U).card := Finset.card_product ..
    _ ≤ 2*U.card := Nat.mul_le_mul
      ((Finset.card_le_card Finset.inter_subset_left).trans ha)
      (Finset.card_le_card Finset.inter_subset_right)

theorem within_two_books_sparse (U : Finset ℕ) (b c : Book ℕ)
    (hb : b.1.card = 2) (hc : c.1.card = 2) :
    (within U (spokes b.1 b.2 ∪ spokes c.1 c.2)).card ≤ 4*U.card := by
  have h : within U (spokes b.1 b.2 ∪ spokes c.1 c.2) =
      within U (spokes b.1 b.2) ∪ within U (spokes c.1 c.2) := by
    ext e
    simp only [within,Finset.mem_filter,Finset.mem_union]
    tauto
  rw [h]
  have h₁ := within_spokes_card_le U b.1 b.2 hb.le
  have h₂ := within_spokes_card_le U c.1 c.2 hc.le
  have hU := Finset.card_union_le (within U (spokes b.1 b.2)) (within U (spokes c.1 c.2))
  omega

theorem all_books_disjoint_roles {U : Finset ℕ} {k : ℕ} {b : Book ℕ}
    (hb : b ∈ allSecondBooks U k) : Disjoint b.1 b.2 := by
  apply Finset.disjoint_left.mpr
  intro x ha ht
  exact (Finset.mem_sdiff.mp ((mem_books.mp hb).2.1 ht)).2 ha

theorem book_spokes_card {U : Finset ℕ} {k : ℕ} {b : Book ℕ}
    (hb : b ∈ allSecondBooks U k) : (spokes b.1 b.2).card = 2*k := by
  rw [spokes_card _ _ (all_books_disjoint_roles hb),
    (mem_books.mp hb).1.2,(mem_books.mp hb).2.2]

theorem shared_spokes_card {U : Finset ℕ} {k : ℕ} {b c : Book ℕ}
    (hb : b ∈ allSecondBooks U k) (hc : c ∈ allSecondBooks U k) :
    (spokes b.1 b.2 ∩ spokes c.1 c.2).card = sharedEdges b.1 b.2 c := by
  let P := (b.1 ∩ c.1) ×ˢ (b.2 ∩ c.2)
  let Q := (b.1 ∩ c.2) ×ˢ (b.2 ∩ c.1)
  let f : Edge → Edge := fun x => edge x.1 x.2
  have hEq : spokes b.1 b.2 ∩ spokes c.1 c.2 = (P ∪ Q).image f := by
    ext e
    constructor
    · intro he
      have he' := Finset.mem_inter.mp he
      obtain ⟨⟨x,y⟩,hxy,hEq⟩ := Finset.mem_image.mp he'.1
      have hleft := Finset.mem_product.mp hxy
      have hright : edge x y ∈ spokes c.1 c.2 := by
        change edge x y = e at hEq
        exact hEq.symm ▸ he'.2
      apply Finset.mem_image.mpr
      refine ⟨(x,y),?_,hEq⟩
      simp only [P,Q,Finset.mem_union,Finset.mem_product,Finset.mem_inter]
      exact (mem_spokes_iff.mp hright).imp
        (fun h => ⟨⟨hleft.1,h.1⟩,⟨hleft.2,h.2⟩⟩)
        (fun h => ⟨⟨hleft.1,h.2⟩,⟨hleft.2,h.1⟩⟩)
    · intro he
      obtain ⟨⟨x,y⟩,hxy,hE⟩ := Finset.mem_image.mp he
      simp only [P,Q,Finset.mem_union,Finset.mem_product,Finset.mem_inter] at hxy
      change edge x y = e at hE
      subst e
      rcases hxy with hxy | hxy
      · exact Finset.mem_inter.mpr ⟨mem_spokes_iff.mpr (Or.inl ⟨hxy.1.1,hxy.2.1⟩),
          mem_spokes_iff.mpr (Or.inl ⟨hxy.1.2,hxy.2.2⟩)⟩
      · exact Finset.mem_inter.mpr ⟨mem_spokes_iff.mpr (Or.inl ⟨hxy.1.1,hxy.2.1⟩),
          mem_spokes_iff.mpr (Or.inr ⟨hxy.2.2,hxy.1.2⟩)⟩
  have hSubset : P ∪ Q ⊆ b.1 ×ˢ b.2 := by
    intro e he
    simp only [P,Q,Finset.mem_union,Finset.mem_product,Finset.mem_inter] at he ⊢
    tauto
  have hDis : Disjoint P Q := by
    apply Finset.disjoint_left.mpr
    intro x hP hQ
    exact Finset.disjoint_left.mp (all_books_disjoint_roles hc)
      (Finset.mem_inter.mp (Finset.mem_product.mp hP).1).2
      (Finset.mem_inter.mp (Finset.mem_product.mp hQ).1).2
  have hInj : Set.InjOn f ↑(P ∪ Q) :=
    (spokeMap_injOn b.1 b.2 (all_books_disjoint_roles hb)).mono hSubset
  have hV : c.2 ∩ (b.1 \ c.1) = c.2 ∩ b.1 := by
    ext x
    simp only [Finset.mem_inter,Finset.mem_sdiff]
    have hh : x ∈ c.2 → x ∉ c.1 := fun h₁ h₂ =>
      Finset.disjoint_left.mp (all_books_disjoint_roles hc) h₂ h₁
    tauto
  have hL : c.2 ∩ (b.2 \ c.1) = c.2 ∩ b.2 := by
    ext x
    simp only [Finset.mem_inter,Finset.mem_sdiff]
    have hh : x ∈ c.2 → x ∉ c.1 := fun h₁ h₂ =>
      Finset.disjoint_left.mp (all_books_disjoint_roles hc) h₂ h₁
    tauto
  rw [hEq,Finset.card_image_of_injOn hInj,Finset.card_union_of_disjoint hDis]
  simp only [P,Q,Finset.card_product,sharedEdges,overlapCoordinates,hV,hL]
  rw [Finset.inter_comm b.1 c.1,Finset.inter_comm b.2 c.2,Finset.inter_comm b.1 c.2,
    Finset.inter_comm b.2 c.1]

theorem two_book_spokes_card {U : Finset ℕ} {k : ℕ} {b c : Book ℕ}
    (hb : b ∈ allSecondBooks U k) (hc : c ∈ allSecondBooks U k) :
    (spokes b.1 b.2 ∪ spokes c.1 c.2).card = 4*k - sharedEdges b.1 b.2 c := by
  have h := Finset.card_union_add_card_inter (spokes b.1 b.2) (spokes c.1 c.2)
  rw [book_spokes_card hb,book_spokes_card hc,shared_spokes_card hb hc] at h
  omega

theorem disjoint_books_no_shared {b c : Book ℕ}
    (h : overlapSize b.1 b.2 c = 0) : sharedEdges b.1 b.2 c = 0 := by
  simp only [overlapSize,overlapCoordinates] at h
  simp only [sharedEdges,overlapCoordinates,show (c.1 ∩ b.1).card = 0 by omega,
    show (c.2 ∩ (b.1 \ c.1)).card = 0 by omega,zero_mul]
  simp

theorem survives_spokes_iff (g : Graph) (A S : Finset ℕ) :
    survives (spokes A S) g ↔ ∀ x ∈ A, ∀ y ∈ S, edge x y ∈ g := by
  constructor
  · intro h x hx y hy
    exact h _ (mem_spokes_iff.mpr (Or.inl ⟨hx,hy⟩))
  · intro h e he
    obtain ⟨⟨x,y⟩,hxy,hEq⟩ := Finset.mem_image.mp he
    exact hEq ▸ h x (Finset.mem_product.mp hxy).1 y (Finset.mem_product.mp hxy).2

noncomputable def graphBookHit {W : Type*} (good : W → Bool) (g : W → Graph) (w : W) (b : Book ℕ) :
    Bool := good w && bookPresent (fun x y => edge x y ∈ g w) b

noncomputable def seedHit {W : Type*} (good : W → Bool) (g : W → Graph)
    (F : Finset Edge) (w : W) : Bool := by
  classical
  exact good w && decide (survives F (g w))

/-- This consumes one uniform bound for a log-sized sparse seed on the
same good event (not separate events depending on the pair). The
hypothesis includes a genuine seed containing a triangle, for which
`seeded_triangle_impossible` supplies the exact zero alternative. -/
theorem relative_book_survival_of_uniform_seeds {W : Type*} (D : OutcomeLaw W)
    (U : Finset ℕ) (k : ℕ) (good : W → Bool) (g : W → Graph) (p d e : ℝ)
    (hLower : ∀ b ∈ allSecondBooks U k,
      (1-d)*p^(2*k) ≤ prob D (fun w => graphBookHit good g w b))
    (hUpper : ∀ F : Finset Edge, F.card ≤ 4*k →
      (∀ A, (within A F).card ≤ 4*A.card) →
      prob D (seedHit good g F) ≤ (1+e)*p^F.card) :
    RelativeBookSurvival D U k (graphBookHit good g) p d e (1+e) := by
  classical
  have pair (b : Book ℕ) (hb : b ∈ allSecondBooks U k)
      (c : Book ℕ) (hc : c ∈ allSecondBooks U k) :
      prob D (fun w => graphBookHit good g w b && graphBookHit good g w c) ≤
         (1+e)*p^(4*k-sharedEdges b.1 b.2 c) := by
    let F := spokes b.1 b.2 ∪ spokes c.1 c.2
    have hC : F.card = 4*k - sharedEdges b.1 b.2 c := two_book_spokes_card hb hc
    have hSparse : ∀ A, (within A F).card ≤ 4*A.card := fun A =>
      within_two_books_sparse A b c (mem_books.mp hb).1.2 (mem_books.mp hc).1.2
    have hH : (fun w => graphBookHit good g w b && graphBookHit good g w c) =
        (seedHit good g F) := by
      funext w
      apply Bool.eq_iff_iff.mpr
      simp only [graphBookHit,seedHit,Bool.and_eq_true,bookPresent,decide_eq_true_eq]
      have hEq : survives F (g w) ↔ survives (spokes b.1 b.2) (g w) ∧
          survives (spokes c.1 c.2) (g w) := by
        simp only [F,survives,Finset.mem_union]
        aesop
      rw [hEq,survives_spokes_iff,survives_spokes_iff]
      tauto
    rw [hH,← hC]
    exact hUpper F (hC ▸ Nat.sub_le ..) hSparse
  refine ⟨hLower,?_,fun b hb c hc _ => pair b hb c hc⟩
  intro b hb c hc hsep
  simpa [disjoint_books_no_shared hsep] using pair b hb c hc

end JSP960.BookJointSurvival

