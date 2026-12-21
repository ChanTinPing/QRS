module


public import BookPrivateCavitySameMStaticPositiveT4Endpoint
public import BookPrivateCavitySameMStaticObservedActualRankCarrier
public import BookPrivateCavitySameMStaticPositiveHostTests
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity JSP960.CodegreeMomentAssembly
open JSP960.BookSingleSurvival
open scoped BigOperators
noncomputable section

def t4PhysicalEdges {V : Type*} {n : ℕ} (f : V↪Fin n) (H : Finset (V×V)) : Finset Edge :=
  H.image (fun e=>edge (f e.1).val (f e.2).val)

theorem t4_edge_eq_iff (a b c d : ℕ) :
    edge a b=edge c d ↔ (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  by_cases hab : a≤b <;> by_cases hcd : c≤d
  · rw [edge_of_le hab,edge_of_le hcd]
    constructor
    · intro h; exact Or.inl (Prod.mk.inj h)
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · rfl
      · congr 1 <;> omega
  · rw [edge_of_le hab,edge_comm c d,edge_of_le (by omega : d≤c)]
    constructor
    · intro h; exact Or.inr (Prod.mk.inj h)
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · omega
      · rfl
  · rw [edge_comm a b,edge_of_le (by omega : b≤a),edge_of_le hcd]
    constructor
    · intro h; exact Or.inr ⟨(Prod.mk.inj h).2,(Prod.mk.inj h).1⟩
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · omega
      · rfl
  · rw [edge_comm a b,edge_of_le (by omega : b≤a),edge_comm c d,edge_of_le (by omega : d≤c)]
    constructor
    · intro h; exact Or.inl ⟨(Prod.mk.inj h).2,(Prod.mk.inj h).1⟩
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · rfl
      · omega

theorem t4PhysicalEdges_card {V : Type*} {n : ℕ} (f : V↪Fin n) (H : Finset (V×V))
    (rank : V→ℕ) (hRank : ∀ e∈H,rank e.1<rank e.2) :
    (t4PhysicalEdges f H).card=H.card := by
  unfold t4PhysicalEdges
  apply Finset.card_image_of_injOn
  intro e he g hg h
  rcases (t4_edge_eq_iff _ _ _ _).mp h with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact Prod.ext (f.injective (Fin.ext h1)) (f.injective (Fin.ext h2))
  · have h1' := f.injective (Fin.ext h1)
    have h2' := f.injective (Fin.ext h2)
    have he' := hRank e he
    rw [h1',h2'] at he'
    exact ((not_lt_of_ge (hRank g hg).le) he').elim

theorem t4PhysicalEdges_complete {V : Type*} {n : ℕ} (f : V↪Fin n) (H : Finset (V×V))
    (rank : V→ℕ) (hRank : ∀ e∈H,rank e.1<rank e.2) :
    ∀ e∈t4PhysicalEdges f H,e∈physicalCompleteGraph n := by
  intro e he
  obtain ⟨⟨a,b⟩,hAB,rfl⟩ := Finset.mem_image.mp he
  have hn : a≠b := by intro h; subst b; exact (Nat.lt_irrefl _) (hRank _ hAB)
  have hne : (f a).val≠(f b).val := fun h=>hn (f.injective (Fin.ext h))
  apply List.mem_toFinset.mp
  rw [physicalCompleteGraph,Finset.toList_toFinset]
  apply mem_physicalCompleteEdges.mpr
  by_cases h : (f a).val≤(f b).val
  · rw [edge_of_le h]
    exact ⟨h.lt_of_ne hne,(f b).isLt⟩
  · rw [edge_comm,edge_of_le (by omega : (f b).val≤(f a).val)]
    exact ⟨by omega,(f a).isLt⟩

theorem t4PhysicalEdges_hit_iff {V : Type*} {n : ℕ} (f : V≃Fin n) (H : Finset (V×V)) (g : Graph) :
    t4SeedHit (t4PhysicalEdges f.toEmbedding H) g=true ↔
       positiveHostHit (finiteTerminalGraphBool f g) H=true := by
  classical
  rw [t4SeedHit_spec]
  simp only [positiveHostHit,finiteTerminalGraphBool,decide_eq_true_eq,t4PhysicalEdges,
    Finset.image_subset_iff,List.mem_toFinset]
  rfl

def t4UnderlyingAdj {V : Type*} (H : Finset (V×V)) (x y : V) : Prop := (x,y)∈H ∨ (y,x)∈H

theorem t4_physical_edge_preimage {V : Type*} {n : ℕ} (f : V↪Fin n) (H : Finset (V×V))
    {a b : ℕ} (h : edge a b ∈ t4PhysicalEdges f H) :
    ∃ x y : V,(f x).val=a ∧ (f y).val=b ∧ t4UnderlyingAdj H x y := by
  obtain ⟨⟨x,y⟩,hxy,he⟩ := Finset.mem_image.mp h
  rcases (t4_edge_eq_iff _ _ _ _).mp he with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact ⟨x,y,h1,h2,Or.inl hxy⟩
  · exact ⟨y,x,h2,h1,Or.inr hxy⟩

theorem t4PhysicalEdges_triangleFree {V : Type*} {n : ℕ} (f : V↪Fin n) (H : Finset (V×V))
    (hTF : ∀ x y z : V,x≠y → y≠z → x≠z →
      t4UnderlyingAdj H x y → t4UnderlyingAdj H y z → ¬t4UnderlyingAdj H x z) :
    ∀ t : Offer, ¬faceEdges t⊆t4PhysicalEdges f H := by
  intro t ht
  have h₁ : edge t.a t.b ∈ t4PhysicalEdges f H := ht (by rw [edge_of_le t.ab.le]; simp [faceEdges,Offer.edges])
  have h₂ : edge t.b t.c ∈ t4PhysicalEdges f H := ht (by rw [edge_of_le t.bc.le]; simp [faceEdges,Offer.edges])
  have h₃ : edge t.a t.c ∈ t4PhysicalEdges f H := ht (by rw [edge_of_le (t.ab.trans t.bc).le]; simp [faceEdges,Offer.edges])
  obtain ⟨x,y,hx,hy,hxy⟩ := t4_physical_edge_preimage f H h₁
  obtain ⟨y',z,hy',hz,hyz⟩ := t4_physical_edge_preimage f H h₂
  obtain ⟨x',z',hx',hz',hxz⟩ := t4_physical_edge_preimage f H h₃
  have hyy : y'=y := f.injective (Fin.ext (hy'.trans hy.symm))
  have hxx : x'=x := f.injective (Fin.ext (hx'.trans hx.symm))
  have hzz : z'=z := f.injective (Fin.ext (hz'.trans hz.symm))
  rw [hyy] at hyz
  rw [hxx,hzz] at hxz
  have hneq (u v : V) {c d : ℕ} (hc : (f u).val=c) (hd : (f v).val=d)
      (hcd : c≠d) : u≠v := by
    intro h
    rw [h,hd] at hc
    exact hcd hc.symm
  exact hTF x y z (hneq x y hx hy t.ab.ne) (hneq y z hy hz t.bc.ne)
    (hneq x z hx hz (t.ab.trans t.bc).ne) hxy hyz hxz

theorem t4PhysicalEdges_labels {V : Type*} {v n : ℕ} (f : V↪Fin n) (H : Finset (V×V))
    (g : Fin v→V) (hG : ∀ e∈H,(∃ i,g i=e.1) ∧ (∃ i,g i=e.2)) :
    ∀ e∈t4PhysicalEdges f H,
      e.1∈Finset.univ.image (fun i=> (f (g i)).val) ∧ e.2∈Finset.univ.image (fun i=>(f (g i)).val) := by
  intro e he
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := hG _ hab
  have hi' : (f a).val ∈ Finset.univ.image (fun i=> (f (g i)).val) :=
    Finset.mem_image.mpr ⟨i,Finset.mem_univ _,by rw [hi]⟩
  have hj' : (f b).val ∈ Finset.univ.image (fun i=> (f (g i)).val) :=
    Finset.mem_image.mpr ⟨j,Finset.mem_univ _,by rw [hj]⟩
  by_cases h : (f a).val≤(f b).val
  · rw [edge_of_le h]
    exact ⟨hi',hj'⟩
  · rw [edge_comm,edge_of_le (by omega : (f b).val≤(f a).val)]
    exact ⟨hj',hi'⟩

end
end JSP960.BookPrivateCavity.SameM

