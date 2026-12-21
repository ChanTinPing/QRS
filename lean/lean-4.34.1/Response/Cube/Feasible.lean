module

public import Response.Cube.Link
@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Response.Cube
variable {d : ℕ} {t : ℝ} {K : Finset (Edge d)} {C : Finset (Finset (Edge d))}
    {Q : Pairs d} {o x : Vertex d} {I : Finset (Fin d)} {i j a k : Fin d}

theorem transcript_pos_iff (ht : 0 < t) (hu : t < 1) (ρ : Ranking K) :
    0 < mass (clockSampling d t ht.le hu.le) (transcript K ρ C) ↔ negative C K := by
  have p : 0 < (Fintype.card (Equiv.Perm K):ℝ) := by positivity
  have h := cell_mass ht.le hu.le K ρ C
  unfold clockBits at h
  rw [average_active t (fun A => if demand K (negative C) A then 1 else 0)] at h
  rw [← mul_pos_iff_of_pos_left p,h]
  have u := sub_pos.mpr hu
  constructor
  · intro h
    by_contra bad
    have no : ∀ A, ¬demand K (negative C) A :=
      fun _ e => bad (neg_decreasing C e.1 e.2)
    simp [no] at h
  · intro good
    apply sum_pos'
    · intro A _
      unfold weight
      split <;> positivity
    refine ⟨K,mem_univ _,?_⟩
    rw [ite_eq_left (show demand K (negative C) K from ⟨Subset.rfl,good⟩)]
    unfold weight
    positivity

theorem negative_step (h : negative C K) {W : Finset (Edge d)} (no : ¬W ⊆ K) :
    negative (insert W C) K := by
  intro V hv
  rcases mem_insert.mp hv with rfl|v
  · exact no
  · exact h _ v

theorem activate_feasible (h : negative C K)
    (rec : Recorded o I K Q C) (hi : i ∈ I) (hj : j ∈ I) (ne : i ≠ j)
    (fresh : ({i,j} : Finset (Fin d)) ∉ Q) (hk : clean o I i j K) :
    negative C (K ∪ roots o i j) := by
  intro W hw sub
  obtain ⟨e,ew,ek⟩ := not_subset.mp (h W hw)
  have er := (mem_union.mp (sub ew)).resolve_left ek
  have nd : ¬Disjoint (W \ K) (roots o i j) :=
    not_disjoint_iff.mpr ⟨e,mem_sdiff.mpr ⟨ew,ek⟩,er⟩
  obtain ⟨r,_,l,hl,eq,_,act,ci,cj⟩ :=
    recorded_history rec hi hj ne fresh _ (mem_image.mpr ⟨W,hw,rfl⟩) nd
  have es : e ∈ triple r l := (mem_sdiff.mp
    (eq ▸ (show e ∈ W \ K from mem_sdiff.mpr ⟨ew,ek⟩) : e ∈ triple r l \ K)).1
  have full : square r.1 r.2 l ⊆ K ∪ roots o i j := by
    intro f hf
    rcases mem_insert.mp hf with rfl|b
    · exact mem_union.mpr (.inl act)
    by_cases fk : f ∈ K
    · exact mem_union.mpr (.inl fk)
    have a : f ∈ W \ K := by rw [eq]; exact mem_sdiff.mpr ⟨b,fk⟩
    exact sub (mem_sdiff.mp a).1
  exact disjoint_left.mp (no_new_square hi hj ne hk ⟨r.1,r.2,l,hl,rfl⟩ ci cj full)
    (mem_insert_of_mem es) er

theorem safe_feasible (h : negative C K) (_ne : k ≠ a)
    (rows : ∀ W ∈ C, ¬Disjoint W (children x a k) →
      ∃ e ∈ K, ∃ l, l ≠ e.val.1 ∧ W = others e l)
    (unk : Disjoint (children x a k) K)
    (safe : ¬extra x a k K) (once : unseen x a k C) :
    negative C (K ∪ children x a k) := by
  intro W hw sub
  obtain ⟨f,fw,fk⟩ := not_subset.mp (h W hw)
  have fc := (mem_union.mp (sub fw)).resolve_left fk
  obtain ⟨e,he,l,hl,rfl⟩ := rows W hw (not_disjoint_iff.mpr ⟨f,fw,fc⟩)
  let F := square e.val.2 e.val.1 l
  have eq : F = insert e (others e l) := by unfold F square; rw [edge_base]; rfl
  have full : F ⊆ K ∪ square x a k := by
    rw [eq]
    exact insert_subset_iff.mpr ⟨mem_union.mpr (.inl he),
      sub.trans (union_subset_union Subset.rfl (subset_insert _ _))⟩
  have en : e ∉ others e l := by
    have m := children_avoid e.val.2 hl
    rw [edge_base] at m
    exact m
  have fe : f ∈ F := by rw [eq]; exact mem_insert_of_mem fw
  have diff : F ≠ square x a k := by
    intro same
    have ep : e ∈ square x a k := by rw [← same,eq]; exact mem_insert_self _ _
    have base := (mem_insert.mp ep).resolve_right (fun g => disjoint_left.mp unk g he)
    have child := congrArg (fun A : Finset (Edge d) => A.erase e) same
    simp only [eq,square,← base,erase_insert en] at child
    rw [erase_insert (show e ∉ children x a k from
      fun ec => disjoint_left.mp unk ec he)] at child
    exact once (child ▸ hw)
  exact safe ⟨F,f,⟨_,_,_,hl,rfl⟩,diff,full,fe,fc⟩

end Response.Cube
