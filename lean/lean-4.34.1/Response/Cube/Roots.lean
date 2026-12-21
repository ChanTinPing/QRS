module

public import Response.Cube.Posterior
public import Response.Cube.Trials
public import Response.Cube.Locality
@[expose] public section

open Finset
namespace Response.Cube
variable {d : ℕ} {o : Vertex d} {I : Finset (Fin d)} {i j k : Fin d}

def roots (o : Vertex d) (i j : Fin d) := ({side (flip o i) j,side (flip o j) i} : Finset (Edge d))

theorem roots_swap (o : Vertex d) (i j : Fin d) : roots o i j = roots o j i :=
  pair_comm _ _

theorem roots_card (o : Vertex d) (h : i ≠ j) : (roots o i j).card = 2 := by
  have ne : side (flip o i) j ≠ side (flip o j) i := fun e => h (same_axis e).symm
  simp [roots,ne]

theorem root_block (o : Vertex d) (I : Finset (Fin d)) (h : i ≠ j) :
    ∀ e ∈ roots o i j, blockEdge o I i j e := by
  have a : ∀ u v : Fin d, u ≠ v → layer o (flip o u) I u v := by
    intro u v _
    refine ⟨.inl (flip_neq _ _),?_⟩
    intro w _ hw
    by_cases e : w = u
    · exact .inl e
    · exact False.elim (hw (by simp [flip,e]))
  have b : layer o (flip (flip o i) j) I i j := by
    refine ⟨.inr (by simp [flip,h.symm]),?_⟩
    intro w _ hw
    by_contra! ne
    exact hw (by simp [flip,ne.1,ne.2])
  intro e he
  simp only [roots,mem_insert,mem_singleton] at he
  rcases he with rfl|rfl
  · exact inside_canonical ⟨a i j h,b⟩
  · apply inside_canonical
    have h0 := a j i h.symm
    exact ⟨⟨h0.1.symm,fun u hu he => (h0.2 u hu he).symm⟩,by rw [flip_comm o h]; exact b⟩

/-- A square meeting a root away from the two inactive spokes
has an edge outside the entire root set carrying both directions. -/
theorem other_root_label (hi : i ∈ I) (hj : j ∈ I) (h : i ≠ j)
    {F : Finset (Edge d)} (hf : isSquare F)
    (he : side (flip o i) j ∈ F) (hc : side o j ∉ F) :
    ∃ e ∈ F, e ∉ roots o i j ∧ {i,j} ⊆ support o I e := by
  obtain ⟨k,hk,eq⟩ := square_at hf he
  change k ≠ j at hk
  rw [canonical _ hk] at eq
  subst F
  have hik : i ≠ k := by
    intro e
    subst k
    rw [square_translate _ h] at hc
    exact hc (mem_insert_self _ _)
  refine ⟨side (flip (flip o i) j) k,by simp [square,children],?_,(root_square hi hj h hik o).2⟩
  simp only [roots,mem_insert,mem_singleton]
  exact fun e => e.elim (fun a => hk (same_axis a)) (fun b => hik (same_axis b).symm)

theorem root_witness (hi : i ∈ I) (hj : j ∈ I) (h : i ≠ j)
    {F : Finset (Edge d)} (hf : isSquare F) (he : ¬Disjoint F (roots o i j))
    (ci : side o i ∉ F) (cj : side o j ∉ F) :
    ∃ e ∈ F, e ∉ roots o i j ∧ {i,j} ⊆ support o I e := by
  obtain ⟨e,ef,er⟩ := not_disjoint_iff.mp he
  simp only [roots,mem_insert,mem_singleton] at er
  rcases er with rfl|rfl
  · exact other_root_label hi hj h hf ef cj
  · rw [roots_swap, pair_comm i j]
    exact other_root_label hj hi h.symm hf ef ci

def clean (o : Vertex d) (I : Finset (Fin d)) (i j : Fin d) (K : Finset (Edge d)) :=
  ∀ e ∈ K, ¬ ({i,j} : Finset (Fin d)) ⊆ support o I e

theorem no_new_square (hi : i ∈ I) (hj : j ∈ I) (h : i ≠ j)
    {K F : Finset (Edge d)} (hk : clean o I i j K) (hf : isSquare F)
    (ci : side o i ∉ F) (cj : side o j ∉ F)
    (sub : F ⊆ K ∪ roots o i j) : Disjoint F (roots o i j) := by
  by_contra he
  obtain ⟨e,ef,ne,sup⟩ := root_witness hi hj h hf he ci cj
  exact hk e ((mem_union.mp (sub ef)).resolve_right ne) sup

open scoped Classical
/-- History for an untried pair. Root failures of other pairs do
not touch the new roots. Every other relevant test belongs to an
initialized, known-active row and contains neither inactive spoke. -/
def RootHistory (o : Vertex d) (I : Finset (Fin d)) (i j : Fin d)
    (K : Finset (Edge d)) (R : Finset (Row d)) (C : Finset (Finset (Edge d))) :=
  ∀ V ∈ C, ¬Disjoint V (roots o i j) →
    ∃ r ∈ R, ∃ l, l ≠ r.2 ∧ V = triple r l \ K ∧ initialized o I (side r.1 r.2) ∧
      side r.1 r.2 ∈ K ∧ side o i ∉ square r.1 r.2 l ∧ side o j ∉ square r.1 r.2 l

theorem root_contact (hi : i ∈ I) (hj : j ∈ I) (h : i ≠ j)
    {K : Finset (Edge d)} {R : Finset (Row d)} {C : Finset (Finset (Edge d))}
    (hk : clean o I i j K) (hist : RootHistory o I i j K R C)
    {τ : ℝ} (ht : 0 ≤ τ) (hu : τ ≤ 1) :
    contact τ C (roots o i j) ≤
      ((R.filter fun r => hits o I i j (side r.1 r.2)).card * (2:ℕ) : ℕ) * τ := by
  let A := R.filter fun r => hits o I i j (side r.1 r.2)
  have info : ∀ V ∈ C, ¬Disjoint V (roots o i j) →
      V ∈ tracked A K (roots o i j) ∧ ¬ V ⊆ roots o i j := by
    intro V hv nd
    obtain ⟨r,hr,l,hl,rfl,init,act,ci,cj⟩ := hist V hv nd
    have hit := (local_failure hi hj hl init (root_block o I h) nd).1
    have nde : ¬Disjoint (triple r l) (roots o i j) :=
      fun g => nd (disjoint_of_subset_left sdiff_subset g)
    refine ⟨mem_biUnion.mpr ⟨r,mem_filter.mpr ⟨hr,hit⟩,
      mem_image.mpr ⟨l,mem_filter.mpr ⟨by simp [hl],nde⟩,rfl⟩⟩,?_⟩
    intro sub
    have full : square r.1 r.2 l ⊆ K ∪ roots o i j := by
      intro e he
      rcases mem_insert.mp he with rfl|e'
      · exact mem_union.mpr (.inl act)
      by_cases ec : e ∈ K
      · exact mem_union.mpr (.inl ec)
      · exact mem_union.mpr (.inr (sub (mem_sdiff.mpr ⟨e',ec⟩)))
    have hf : isSquare (square r.1 r.2 l) := ⟨r.1,r.2,l,hl,rfl⟩
    exact nde (disjoint_of_subset_left (subset_insert _ _) (no_new_square hi hj h hk hf ci cj full))
  apply negative_cost ht hu _ _ _ _ (fun V hv hn => (info V hv hn).2)
  have aux := tracked_card A K (roots o i j)
  rw [roots_card o h] at aux
  exact (card_le_card fun V hv => (info V (mem_filter.mp hv).1 (mem_filter.mp hv).2).1).trans aux

theorem root_fresh (hi : i ∈ I) (hj : j ∈ I) {K : Finset (Edge d)}
    (hk : clean o I i j K) : Disjoint (roots o i j) K := by
  apply disjoint_left.mpr
  intro e he hK
  apply hk _ hK
  simp only [roots,mem_insert,mem_singleton] at he
  rcases he with rfl|rfl
  · exact root_support hi hj o
  · rw [pair_comm i j]
    exact root_support hj hi o

/-- Instantiate the local witness using the original product law,
before conditioning on the recorded positives and negatives. -/
theorem trial_from_transcript (hi : i ∈ I) (hj : j ∈ I) (h : i ≠ j)
    {K U : Finset (Edge d)} {R : Finset (Row d)} {C : Finset (Finset (Edge d))}
    (hk : clean o I i j K) (hist : RootHistory o I i j K R (shorten K C))
    {τ b x r z : ℝ} (ht : 0 < τ) (hu : τ ≤ 1)
    {P : Law (Edge d)} (law : Bits τ U P) (sub : K ⊆ U) (hw : roots o i j ⊆ U)
    (hc : ∀ V ∈ C, V ⊆ U) (hp : 0 < P (demand K (negative C)))
    (small : ((R.filter fun t => hits o I i j (side t.1 t.2)).card * (2:ℕ) : ℕ) * τ ≤ 1/4)
    (cmp : Comparison x (b^2) r z) (err : r+z ≤ b^2/4) :
    let a := P (demand K (demand (roots o i j) (negative C))) / P (demand K (negative C))
    RootTrial d τ b a (a*x) := by
  intro a
  obtain ⟨Q,hQ,pos,eq⟩ := posterior law K sub C hp ht
  have dis := root_fresh hi hj hk
  refine ⟨U \ K,Q,roots o i j,shorten K C,x,r,z,hQ,?_,roots_card o h,?_,pos,
    (root_contact hi hj h hk hist ht.le hu).trans small,cmp,err,?_,rfl⟩
  · exact fun e he => mem_sdiff.mpr ⟨hw he,disjoint_left.mp dis he⟩
  · intro V hv
    obtain ⟨W,hw,rfl⟩ := mem_image.mp hv
    exact sdiff_subset_sdiff (hc W hw) Subset.rfl
  · simpa [a,actual,sdiff_eq_self_of_disjoint dis] using eq (roots o i j)

end Response.Cube
