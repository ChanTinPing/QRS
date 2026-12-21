module

public import Response.Cube.Feasible
@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Response.Cube
variable {d : ℕ} {K : Finset (Edge d)} {C : Finset (Finset (Edge d))}
    {Q : Pairs d} {o : Vertex d} {I : Finset (Fin d)} {i j k l : Fin d}
    {e f : Edge d} {A : Edge d → Prop}

def face (e : Edge d) (k : Fin d) := square e.val.2 e.val.1 k
theorem face_eq (e : Edge d) (k : Fin d) : face e k = insert e (others e k) := by
  unfold face square
  rw [edge_base]
  rfl

theorem misses_self (h : k ≠ e.val.1) : e ∉ others e k := by
  have b := children_avoid e.val.2 h
  rw [edge_base] at b
  exact b

theorem face_unique (p : k ≠ e.val.1) (q : l ≠ e.val.1)
    (h : face e k = face e l) : k = l := by
  have u := congrArg (fun S : Finset (Edge d) => S.erase e) h
  simp only [face_eq,erase_insert (misses_self p),erase_insert (misses_self q)] at u
  exact (same_test p q u).2

theorem others_unique (p : k ≠ e.val.1) (q : l ≠ f.val.1)
    (h : others e k = others f l) : e = f ∧ k = l := by
  obtain ⟨a,b⟩ := same_test p q h
  rw [edge_base,edge_base] at a
  exact ⟨a,b⟩

def ProvedRows (A : Edge d → Prop) (K : Finset (Edge d)) (C : Finset (Finset (Edge d))) :=
  ∀ W ∈ C, ∀ e ∈ W, A e → ∃ f ∈ K, ∃ l, l ≠ f.val.1 ∧ W = others f l

theorem early_provenance (h : rowOnly K C) : ProvedRows (fun _ => True) K C :=
  fun W hw _ _ _ => h W hw

theorem pair_provenance (hi : i ∈ I) (hj : j ∈ I) (hQ : eligible I Q)
    (fresh : ({i,j} : Finset (Fin d)) ∉ Q)
    (rec : Recorded o I K Q C) : ProvedRows (blockEdge o I i j) K C := by
  intro W hw e he inside
  rcases rec W hw with ⟨k,_,rfl⟩|⟨u,v,hq,rfl⟩|⟨f,hf,l,hl,rfl,_⟩
  · rw [mem_singleton.mp he] at inside
    exact False.elim (outside_spoke hi hj _ inside)
  · obtain ⟨sub,card⟩ := mem_powersetCard.mp (hQ _ hq)
    have hu := sub (show u ∈ ({u,v} : Finset (Fin d)) by simp)
    have hv := sub (show v ∈ ({u,v} : Finset (Fin d)) by simp)
    have ne : u ≠ v := by rintro rfl; simp at card
    exfalso
    apply fresh
    simp only [roots,mem_insert,mem_singleton] at he
    rcases he with rfl|rfl
    · rwa [← only_roots hu hv inside ne]
    · rwa [← only_roots hv hu inside ne.symm,pair_comm v u]
  · exact ⟨f,hf,l,hl,rfl⟩

def interiorTest (A : Edge d → Prop) (e : Edge d) (k : Fin d) :=
  ∀ f ∈ others e k, A f

structure Pending (A : Edge d → Prop) (K : Finset (Edge d)) (C : Finset (Finset (Edge d)))
    (e : Edge d) (k : Fin d) : Prop where
  proper : k ≠ e.val.1
  known : e ∈ K
  interior : A e
  incomplete : ¬others e k ⊆ K
  once : interiorTest A e k → others e k ∉ C

structure Safe (A : Edge d → Prop) (K : Finset (Edge d)) (e : Edge d) (k : Fin d) : Prop where
  inside : interiorTest A e k
  new : Disjoint (others e k) K
  unique : ¬extra e.val.2 e.val.1 k K

theorem unseen_from_new (rows : ProvedRows A K C) (new : e ∉ K)
    (p : k ≠ e.val.1) (h : interiorTest A e k) : others e k ∉ C := by
  intro a
  have g : side e.val.2 k ∈ others e k := by simp [others,children]
  obtain ⟨f,hf,l,hl,u⟩ := rows _ a _ g (h _ g)
  exact new ((others_unique p hl u).1.symm ▸ hf)

theorem Pending.after_no (p : Pending A K C e k) (q : Pending A K C f l)
    (ne : (f,l) ≠ (e,k)) : Pending A K (insert (others e k) C) f l := by
  refine ⟨q.proper,q.known,q.interior,q.incomplete,?_⟩
  intro a h
  rcases mem_insert.mp h with eq|u
  · obtain ⟨rfl,rfl⟩ := others_unique q.proper p.proper eq
    contradiction
  · exact q.once a u

theorem Pending.success (p : Pending A K C e k) (h : negative C K)
    (rows : ProvedRows A K C) (s : Safe A K e k) :
    negative C (K ∪ others e k) := by
  apply safe_feasible h p.proper _ s.new s.unique (p.once s.inside)
  intro W hw nd
  obtain ⟨a,aw,b⟩ := not_disjoint_iff.mp nd
  exact rows _ hw a aw (s.inside _ b)

theorem Safe.no_completion (s : Safe A K e k)
    {F : Finset (Edge d)} (hF : isSquare F) (ne : F ≠ face e k) (prior : ¬F ⊆ K) :
    ¬F ⊆ K ∪ others e k := by
  intro sub
  obtain ⟨g,gf,gn⟩ := not_subset.mp prior
  exact s.unique ⟨F,g,hF,ne,sub.trans (union_subset_union Subset.rfl (subset_insert _ _)),
    gf,(mem_union.mp (sub gf)).resolve_left gn⟩

theorem Pending.after_yes (p : Pending A K C e k) (s : Safe A K e k)
    (q : Pending A K C f l) (ne : (f,l) ≠ (e,k)) :
    Pending A (K ∪ others e k) C f l := by
  refine ⟨q.proper,mem_union.mpr (.inl q.known),q.interior,?_,q.once⟩
  have diff : face f l ≠ face e k := by
    intro eq
    have a : f ∈ face e k := by rw [←eq,face_eq]; exact mem_insert_self _ _
    rw [face_eq] at a
    have fe := (mem_insert.mp a).resolve_right (fun b => disjoint_left.mp s.new b q.known)
    subst f
    exact ne (Prod.ext rfl (face_unique q.proper p.proper eq))
  have prior : ¬face f l ⊆ K := by
    rw [face_eq,insert_subset_iff]
    exact fun h => q.incomplete h.2
  intro h
  apply s.no_completion (F:=face f l) ⟨_,_,_,q.proper,rfl⟩ diff prior
  rw [face_eq,insert_subset_iff]
  exact ⟨mem_union.mpr (.inl q.known),h⟩

theorem Pending.open_child (p : Pending A K C e k) (s : Safe A K e k)
    (rows : ProvedRows A K C) (hf : f ∈ others e k) :
    ∃ parent : Fin d, parent ≠ f.val.1 ∧ face f parent = face e k ∧
      ∀ l ≠ f.val.1, l ≠ parent → Pending A (K ∪ others e k) C f l := by
  have hg : isSquare (face e k) := ⟨_,_,_,p.proper,rfl⟩
  have fg : f ∈ face e k := by rw [face_eq]; exact mem_insert_of_mem hf
  have fn := disjoint_left.mp s.new hf
  obtain ⟨a,ha,ea⟩ := square_at hg fg
  refine ⟨a,ha,ea.symm,?_⟩
  intro l hl ne
  refine ⟨hl,mem_union.mpr (.inr hf),s.inside _ hf,?_,unseen_from_new rows fn hl⟩
  have diff : face f l ≠ face e k := fun g => ne (face_unique hl ha (g.trans ea))
  have prior : ¬face f l ⊆ K := by
    rw [face_eq,insert_subset_iff]
    exact fun h => fn h.1
  intro h
  apply s.no_completion (F:=face f l) ⟨_,_,_,hl,rfl⟩ diff prior
  rw [face_eq,insert_subset_iff]
  exact ⟨mem_union.mpr (.inr hf),h⟩

theorem pending_roots {W : Finset (Edge d)} (rows : ProvedRows A K C)
    (pre : accounted K (K ∪ W) ∅) (dis : Disjoint W K) (inside : ∀ f ∈ W, A f)
    (he : e ∈ W) (proper : k ≠ e.val.1) : Pending A (K ∪ W) C e k := by
  have new := disjoint_left.mp dis he
  refine ⟨proper,mem_union.mpr (.inr he),inside _ he,?_,unseen_from_new rows new proper⟩
  apply pending_incomplete pre proper _ _ (notMem_empty _)
  · rw [edge_base]; exact mem_union.mpr (.inr he)
  · rw [edge_base]; exact new

end Response.Cube
