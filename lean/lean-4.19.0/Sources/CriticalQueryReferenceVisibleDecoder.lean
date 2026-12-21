module

public import CriticalQueryTrueBirthRecord
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO
noncomputable section
variable {V : Type*} [DecidableEq V]

def literalInducedPairs (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) : Finset (V×V) :=
  (D ×ˢ D).filter (fun ab => G.Adj ab.1 ab.2)

def decodedForwardBirthPairs (parent : V) (born : Finset V) (marks : V→Finset V) : Finset (V×V) :=
  born.biUnion (fun z => (insert parent (marks z)).image (fun w => (z,w)))

def decodedBirthPairs (parent : V) (born : Finset V) (marks : V→Finset V) : Finset (V×V) :=
  let E := decodedForwardBirthPairs parent born marks
  E∪E.image Prod.swap

theorem decoded_forward_membership (parent a b : V) (born : Finset V) (marks : V→Finset V) :
    (a,b)∈decodedForwardBirthPairs parent born marks ↔ a∈born ∧ b∈insert parent (marks a) := by
  constructor
  · intro h
    obtain ⟨z,hz,hw⟩ := mem_biUnion.mp h
    obtain ⟨w,hw,he⟩ := mem_image.mp hw
    have h₁ : z=a := congrArg Prod.fst he
    have h₂ : w=b := congrArg Prod.snd he
    exact ⟨h₁ ▸ hz,h₂ ▸ h₁ ▸ hw⟩
  · rintro ⟨ha,hb⟩
    exact mem_biUnion.mpr ⟨a,ha,mem_image.mpr ⟨b,hb,rfl⟩⟩

theorem decoded_birth_pair_membership (parent a b : V) (born : Finset V) (marks : V→Finset V) :
    (a,b)∈decodedBirthPairs parent born marks ↔
      (a∈born ∧ b∈insert parent (marks a)) ∨ (b∈born ∧ a∈insert parent (marks b)) := by
  rw [decodedBirthPairs,mem_union,decoded_forward_membership]
  apply or_congr_right
  rw [show ((a,b)∈(decodedForwardBirthPairs parent born marks).image Prod.swap) =
    ((b,a)∈decodedForwardBirthPairs parent born marks) from propext (by
      constructor
      · rintro h
        obtain ⟨c,hc,he⟩ := mem_image.mp h
        have h' : c=(b,a) := by cases c; simp_all [Prod.ext_iff]
        exact h' ▸ hc
      · exact fun h => mem_image.mpr ⟨(b,a),h,rfl⟩)]
  exact decoded_forward_membership _ _ _ _ _

theorem decoded_birth_neighborhood_splice (G : SimpleGraph V) [DecidableRel G.Adj]
    (D B : Finset V) (p : V) (M : V→Finset V)
    (hM : ∀ z∈B, hostHits G z (D∪B)=insert p (M z)) :
    literalInducedPairs G (D∪B)=literalInducedPairs G D∪decodedBirthPairs p B M := by
  ext ab
  rcases ab with ⟨a,b⟩
  simp only [literalInducedPairs,mem_filter,Finset.mem_product,Prod.fst,Prod.snd,mem_union,decoded_birth_pair_membership]
  constructor
  · rintro ⟨⟨ha,hb⟩,hAdj⟩
    rcases ha with ha|ha <;> rcases hb with hb|hb
    · exact Or.inl ⟨⟨ha,hb⟩,hAdj⟩
    · refine Or.inr (Or.inr ⟨hb,?_⟩)
      rw [←hM b hb]
      exact mem_filter.mpr ⟨mem_union_left _ ha,hAdj.symm⟩
    · refine Or.inr (Or.inl ⟨ha,?_⟩)
      rw [←hM a ha]
      exact mem_filter.mpr ⟨mem_union_left _ hb,hAdj⟩
    · refine Or.inr (Or.inl ⟨ha,?_⟩)
      rw [←hM a ha]
      exact mem_filter.mpr ⟨mem_union_right _ hb,hAdj⟩
  · rintro (⟨⟨ha,hb⟩,he⟩|⟨ha,hb⟩|⟨hb,ha⟩)
    · exact ⟨⟨Or.inl ha,Or.inl hb⟩,he⟩
    · rw [←hM a ha] at hb
      exact ⟨⟨Or.inr ha,mem_union.mp (mem_filter.mp hb).1⟩,(mem_filter.mp hb).2⟩
    · rw [←hM b hb] at ha
      exact ⟨⟨mem_union.mp (mem_filter.mp ha).1,Or.inr hb⟩,(mem_filter.mp ha).2.symm⟩

/-- A true FIFO parent row reveals its tree edges and precisely the
additional exact old-active mark endpoints of each *ordered* newborn.
No edge among simultaneous births needs to be recorded in a triangle-free graph. -/
theorem true_fifo_pop_exact_marks_decoder (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (T : LiveState V) (hT : liveInvariant G S T) (hTF : NoTriangle G)
    (x : V) (old born : List V) (hOld : T.queue.current=x::old)
    (hBorn : born.toFinset=children G x T.unseen S) :
    let M (z : V) := hostHits G z (active T.queue).tail.toFinset
    literalInducedPairs G (knownRetained (actualPop G T x born))=
      literalInducedPairs G (knownRetained T)∪decodedBirthPairs x born.toFinset M := by
  dsimp only
  rw [knownRetained_pop G T x old born hOld]
  apply decoded_birth_neighborhood_splice
  intro z hz
  have hQ : active T.queue=x::(old++T.queue.next) := by simp [active,hOld]
  rw [hBorn] at hz ⊢
  unfold knownRetained oldActive
  simp only [hQ,List.tail_cons,List.toFinset_cons]
  exact born_neighborSet G x z _ _ _ _ hT.2.2.2.2.2.2.1 hTF hz

theorem true_fifo_restart_no_new_edges (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (T : LiveState V) (hT : liveInvariant G S T)
    (x : V) (hx : x∈S∩T.unseen) (hEmpty : active T.queue=[]) :
    literalInducedPairs G (knownRetained (actualRestart T x))=literalInducedPairs G (knownRetained T) := by
  rw [knownRetained_restart T x hEmpty]
  have hD : knownRetained T=T.processed := by simp [knownRetained,oldActive,hEmpty]
  rw [hD]
  have hm := hT.2.2.2.2.2.2.1
  ext ab
  rcases ab with ⟨a,b⟩
  simp only [literalInducedPairs,mem_filter,Finset.mem_product,Prod.fst,Prod.snd,mem_insert]
  constructor
  · rintro ⟨⟨ha|ha,hb|hb⟩,he⟩
    · subst a; subst b; exact (G.loopless _ he).elim
    · subst a; exact (hm b hb x hx he.symm).elim
    · subst b; exact (hm a ha x hx he).elim
    · exact ⟨⟨ha,hb⟩,he⟩
  · exact fun h => ⟨⟨Or.inr h.1.1,Or.inr h.1.2⟩,h.2⟩

end
end JSP960.CriticalQuery.FixedSample
