module

public import BookPrivateCavitySameMStaticPositiveT4Finish
public import CriticalQueryTrueResidualForestSixthTemplateMoment
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.RemovalProcess JSP960.TerminalInvariants
open scoped Classical
noncomputable section

def forestNativeGraph (g : Graph) : SimpleGraph ℕ where
  Adj x y := x≠y ∧ edge x y∈g
  symm := ⟨fun x y h => ⟨h.1.symm,by rw [edge_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def forestC6Support (f : Fin 6→ℕ) : Finset Edge :=
  univ.image (fun i=>edge (f i) (f (i+1)))

theorem forest_C6_support_card (f : Fin 6→ℕ) (hf : Function.Injective f) :
    (forestC6Support f).card=6 := by
  unfold forestC6Support
  rw [card_image_of_injective]
  · simp
  · intro i j h
    obtain ⟨h1,h2⟩|⟨h1,h2⟩ := edge_eq_iff.mp h
    · exact hf h1
    · have h1 := hf h1
      have h2 := hf h2
      have h : ∀ i j : Fin 6,i=j+1 → i+1=j → False := by decide
      exact (h i j h1 h2).elim

theorem forest_C6_support_complete (n : ℕ) (f : Fin 6→ℕ) (hf : Function.Injective f)
    (hn : ∀ i,f i<n) : ∀ e∈forestC6Support f,e∈physicalCompleteGraph n := by
  intro e he
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  let u : Fin n := ⟨f i,hn i⟩
  let v : Fin n := ⟨f (i+1),hn (i+1)⟩
  have huv : u≠v := fun h=>by
    have he := hf (congrArg Fin.val h)
    have hne : ∀ i : Fin 6,i≠i+1 := by decide
    exact hne _ he
  exact physicalCompleteGraph_pair n u v huv

private theorem forest_C6_support_adj_index (f : Fin 6→ℕ) (hf : Function.Injective f)
    {i j : Fin 6} (h : edge (f i) (f j)∈forestC6Support f) :
    i+1=j ∨ j+1=i := by
  obtain ⟨k,_,hk⟩ := mem_image.mp h
  obtain ⟨ha,hb⟩|⟨ha,hb⟩ := edge_eq_iff.mp hk
  · exact Or.inl (by rw [←hf ha,←hf hb])
  · exact Or.inr (by rw [←hf ha,←hf hb])

theorem forest_C6_support_no_triangle (f : Fin 6→ℕ) (hf : Function.Injective f) (t : Offer) :
    ¬faceEdges t⊆forestC6Support f := by
  intro hs
  have hab : edge t.a t.b∈faceEdges t := edge_mem_faceEdges_iff.mpr ⟨by simp,by simp,t.ab.ne⟩
  have hbc : edge t.b t.c∈faceEdges t := edge_mem_faceEdges_iff.mpr ⟨by simp,by simp,t.bc.ne⟩
  have hac : edge t.a t.c∈faceEdges t := edge_mem_faceEdges_iff.mpr ⟨by simp,by simp,(t.ab.trans t.bc).ne⟩
  obtain ⟨i,_,hi⟩ := mem_image.mp (hs hab)
  obtain ⟨j,_,hj⟩ := mem_image.mp (hs hbc)
  have hEnds : ∃ x y : Fin 6,f x=t.a ∧ f y=t.b := by
    obtain ⟨h1,h2⟩|⟨h1,h2⟩ := edge_eq_iff.mp hi
    · exact ⟨i,i+1,h1,h2⟩
    · exact ⟨i+1,i,h2,h1⟩
  obtain ⟨x,y,hx,hy⟩ := hEnds
  have hTail : ∃ z : Fin 6,f z=t.c := by
    obtain ⟨h1,h2⟩|⟨h1,h2⟩ := edge_eq_iff.mp hj
    · exact ⟨j+1,h2⟩
    · exact ⟨j,h1⟩
  obtain ⟨z,hz⟩ := hTail
  have h1 := forest_C6_support_adj_index f hf (i:=x) (j:=y) (by rw [hx,hy]; exact hs hab)
  have h2 := forest_C6_support_adj_index f hf (i:=y) (j:=z) (by rw [hy,hz]; exact hs hbc)
  have h3 := forest_C6_support_adj_index f hf (i:=x) (j:=z) (by rw [hx,hz]; exact hs hac)
  have h : ∀ x y z : Fin 6,(x+1=y∨y+1=x)→(y+1=z∨z+1=y)→(x+1=z∨z+1=x)→False := by decide
  exact h x y z h1 h2 h3

theorem forest_C6_support_endpoints (f : Fin 6→ℕ) (e : Edge) (he : e∈forestC6Support f) :
    e.1∈univ.image f ∧ e.2∈univ.image f := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  by_cases h : f i≤f (i+1)
  · rw [edge_of_le h]
    exact ⟨mem_image_of_mem _ (mem_univ i),mem_image_of_mem _ (mem_univ (i+1))⟩
  · rw [edge_comm,edge_of_le (le_of_not_ge h)]
    exact ⟨mem_image_of_mem _ (mem_univ (i+1)),mem_image_of_mem _ (mem_univ i)⟩

end
end JSP960.CriticalQuery.FixedSample

