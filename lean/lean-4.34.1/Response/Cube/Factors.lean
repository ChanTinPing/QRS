module

public import Response.Cube.Rows
@[expose] public section

open Finset
namespace Response.Cube
variable {d : ℕ} {x : Vertex d} {i k l : Fin d}

def square (x : Vertex d) (i k : Fin d) := insert (side x i) (children x i k)
def isSquare (F : Finset (Edge d)) := ∃ x i k, k ≠ i ∧ F = square x i k

theorem square_card (h : k ≠ i) (x : Vertex d) : (square x i k).card = 4 := by
  rw [square,card_insert_of_notMem (children_avoid x h),children_card x h]

theorem side_flip (x : Vertex d) (i : Fin d) : side (flip x i) i = side x i := by
  apply Subtype.ext
  simp [side,flip]

theorem flip_flip (x : Vertex d) (i : Fin d) : flip (flip x i) i = x := by
  funext j
  by_cases h : j = i <;> simp [flip,h]

theorem flip_comm (x : Vertex d) (h : k ≠ i) :
    flip (flip x i) k = flip (flip x k) i := by
  funext j
  by_cases h1 : j = i
  · subst j
    simp [flip,h.symm]
  · by_cases h2 : j = k
    · subst j
      simp [flip,h]
    · simp [flip,h1,h2]

theorem square_symm (x : Vertex d) (i k : Fin d) : square x i k = square x k i := by
  ext e
  simp only [square,children,mem_insert,mem_singleton]
  tauto

theorem square_flip (x : Vertex d) (h : k ≠ i) :
    square (flip x i) i k = square x i k := by
  ext e
  simp only [square,children,mem_insert,mem_singleton,flip_flip,side_flip,flip_comm x h]
  tauto

theorem square_translate (x : Vertex d) (h : k ≠ i) :
    square (flip x k) i k = square x i k := by
  rw [square_symm, square_flip x h.symm, square_symm]

theorem side_base (x : Vertex d) (i : Fin d) :
    (side x i).val.2 = x ∨ (side x i).val.2 = flip x i := by
  cases h : x i
  · exact .inl (by simp [side,← h])
  · exact .inr (by simp [side,flip,h])

theorem canonical (x : Vertex d) (h : k ≠ i) :
    square (side x i).val.2 (side x i).val.1 k = square x i k := by
  change square (side x i).val.2 i k = _
  rcases side_base x i with e|e
  · rw [e]
  · rw [e,square_flip x h]

theorem square_at {F : Finset (Edge d)} (h : isSquare F) {e : Edge d} (he : e ∈ F) :
    ∃ l, l ≠ e.val.1 ∧ F = square e.val.2 e.val.1 l := by
  obtain ⟨x,i,k,h,rfl⟩ := h
  simp only [square,children,mem_insert,mem_singleton] at he
  rcases he with rfl|rfl|rfl|rfl
  · exact ⟨k,h,(canonical x h).symm⟩
  · exact ⟨i,h.symm,(square_symm x i k).trans (canonical x h.symm).symm⟩
  · exact ⟨i,h.symm,by rw [canonical _ h.symm,square_symm,square_translate x h.symm]⟩
  · exact ⟨k,h,by rw [canonical _ h,square_translate x h]⟩

theorem square_linear {F G : Finset (Edge d)} (hf : isSquare F) (hg : isSquare G)
    {p q : Edge d} (ne : p ≠ q) (pf : p ∈ F) (qf : q ∈ F)
    (pg : p ∈ G) (qg : q ∈ G) : F = G := by
  obtain ⟨k,hk,rfl⟩ := square_at hf pf
  obtain ⟨l,hl,rfl⟩ := square_at hg pg
  have p0 : side p.val.2 p.val.1 = p := by
    rcases p with ⟨⟨i,x⟩,hp⟩
    apply Subtype.ext
    change x i = false at hp
    simp [side,← hp]
  have neq : q ≠ side p.val.2 p.val.1 := by rwa [p0,ne_comm]
  have eq := unique_direction hk hl ((mem_insert.mp qf).resolve_left neq)
    ((mem_insert.mp qg).resolve_left neq)
  rw [eq]

open scoped Classical
noncomputable section
def through (p q : Edge d) : Finset (Edge d) :=
  univ.filter fun e => p ≠ q ∧ ∃ F, isSquare F ∧ p ∈ F ∧ q ∈ F ∧ e ∈ F

theorem through_le (p q : Edge d) : (through p q).card ≤ 4 := by
  by_cases h : (through p q).Nonempty
  · obtain ⟨e,he⟩ := h
    obtain ⟨ne,F,hf,pf,qf,_⟩ := (mem_filter.mp he).2
    have sub : through p q ⊆ F := by
      intro a ha
      obtain ⟨_,G,hg,pg,qg,ag⟩ := (mem_filter.mp ha).2
      exact (square_linear hg hf ne pg qg pf qf) ▸ ag
    apply (card_le_card sub).trans
    obtain ⟨x,i,k,hk,rfl⟩ := hf
    exact (square_card hk x).le
  · simp [not_nonempty_iff_eq_empty.mp h]

def closure (H : Finset (Edge d)) := H.biUnion fun p => H.biUnion (through p)

theorem closure_le (H : Finset (Edge d)) : (closure H).card ≤ H.card * (H.card * 4) := by
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _ ∈ H, H.card * 4 := by
      apply sum_le_sum
      intro p _
      exact card_biUnion_le.trans ((sum_le_sum (s:=H) fun q _ => through_le p q).trans_eq
        (by simp))
    _ = _ := by simp

def blockEdge (o : Vertex d) (I : Finset (Fin d)) (a b : Fin d) (e : Edge d) :=
  inside o e.val.2 I a b e.val.1

theorem inside_canonical {o : Vertex d} {I : Finset (Fin d)} {a b : Fin d}
    (h : inside o x I a b i) : blockEdge o I a b (side x i) := by
  change inside o (side x i).val.2 I a b i
  rcases side_base x i with eq|eq
  · rwa [eq]
  · rw [eq]
    exact ⟨h.2,by rw [flip_flip]; exact h.1⟩

/-- A completed extra square is witnessed by two old labels from the
local set, even when the fourth edge has disjoint support. -/
theorem extra_local {o : Vertex d} {I : Finset (Fin d)} {a b : Fin d}
    (ha : a ∈ I) (hb : b ∈ I) {K H F G : Finset (Edge d)}
    (hH : ∀ p ∈ K, hits o I a b p → p ∈ H)
    (hf : isSquare F) (hg : isSquare G) (ne : F ≠ G)
    (full : F ⊆ K ∪ G) {e : Edge d} (ef : e ∈ F) (eg : e ∈ G)
    (he : blockEdge o I a b e) : e ∈ closure H := by
  obtain ⟨l,hl,eq⟩ := square_at hf ef
  let p := side e.val.2 l
  let q := side (flip e.val.2 e.val.1) l
  have pf : p ∈ F := by rw [eq]; simp [p,square,children]
  have qf : q ∈ F := by rw [eq]; simp [q,square,children]
  have local_mem : ∀ u ∈ F, u.val.1 = l → hits o I a b u → u ∈ H := by
    intro u hu haxis hit
    apply hH _ _ hit
    apply (mem_union.mp (full hu)).resolve_right
    intro ug
    have eu : u ≠ e := fun h => hl (haxis.symm.trans (congrArg (fun v : Edge d => v.val.1) h))
    exact ne (square_linear hf hg eu hu ef ug eg)
  have hh := three_hits ha hb he l
  have ph := local_mem p pf rfl hh.2.1
  have qh := local_mem q qf rfl hh.2.2
  have pq : p ≠ q := (distinct_shift _ hl.symm).symm
  exact mem_biUnion.mpr ⟨p,ph,mem_biUnion.mpr ⟨q,qh,
    mem_filter.mpr ⟨mem_univ _,pq,F,hf,pf,qf,ef⟩⟩⟩

theorem extra_count {o : Vertex d} {I : Finset (Fin d)} {a b : Fin d}
    (ha : a ∈ I) (hb : b ∈ I) {H : Finset (Edge d)}
    (x : Vertex d) (i : Fin d) (B : Finset (Fin d))
    (hex : ∀ k ∈ B, k ≠ i ∧ ∃ K F e,
      (∀ p ∈ K, hits o I a b p → p ∈ H) ∧ isSquare F ∧ F ≠ square x i k ∧
      F ⊆ K ∪ square x i k ∧ e ∈ F ∧ e ∈ children x i k ∧ blockEdge o I a b e) :
    B.card ≤ H.card * (H.card * 4) := by
  have sub : B ⊆ contacts x i (closure H) := by
    intro k hk
    obtain ⟨ki,K,F,e,locality,hf,ne,full,ef,eg,he⟩ := hex k hk
    have hg : isSquare (square x i k) := ⟨x,i,k,ki,rfl⟩
    have ec := extra_local ha hb locality hf hg ne full ef (mem_insert_of_mem eg) he
    exact mem_filter.mpr ⟨by simp [ki],not_disjoint_iff.mpr ⟨e,eg,ec⟩⟩
  exact (card_le_card sub).trans ((contacts_le x i _).trans (closure_le H))

end
end Response.Cube
