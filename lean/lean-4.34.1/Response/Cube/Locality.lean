module

public import Response.Cube.Factors
@[expose] public section

open Finset
namespace Response.Cube
variable {d : ℕ} {x o : Vertex d} {I : Finset (Fin d)} {i j k l : Fin d}

def initialized (o : Vertex d) (I : Finset (Fin d)) (e : Edge d) :=
  ∃ a ∈ I, ∃ b ∈ I, blockEdge o I a b e

theorem crossing_impossible (h : ∀ u ∈ I, flip x l u = o u) :
    ¬initialized o I (side x l) := by
  rintro ⟨a,ha,b,hb,hblock⟩
  change inside o (side x l).val.2 I a b l at hblock
  have e : layer o (flip x l) I a b := by
    rcases side_base x l with eq|eq
    · rw [eq] at hblock
      exact hblock.2
    · rw [eq] at hblock
      exact hblock.1
  exact e.1.elim (fun he => he (h _ ha)) (fun he => he (h _ hb))

theorem empty_external (h : ∀ u ∈ I, x u = o u) (hk : k ∉ I) :
    ∀ u ∈ I, flip x k u = o u := by
  intro u hu
  have ne : u ≠ k := fun e => hk (e ▸ hu)
  simp [flip,ne,h u hu]

/-- If an inside edge has a disjoint opposite, no *other* edge of this
square can ever have been initialized in any three-layer block. -/
theorem exceptional_isolated (hi : i ∈ I) (hj : j ∈ I)
    (h : inside o x I i j k) (hl : l ≠ k)
    (hm : ¬ hits o I i j (side (flip x l) k))
    {y : Edge d} (hy : y ∈ children x k l) : ¬ initialized o I y := by
  obtain ⟨hk,_,_,he⟩ := exceptional_opposite hi hj h hm
  have h2 := empty_external he hk
  simp only [children,mem_insert,mem_singleton] at hy
  rcases hy with rfl|rfl|rfl
  · exact crossing_impossible he
  · exact crossing_impossible (by rw [flip_comm x hl]; exact h2)
  · exact crossing_impossible h2

theorem local_square (hi : i ∈ I) (hj : j ∈ I)
    {F : Finset (Edge d)} {e y : Edge d}
    (hf : isSquare F) (he : e ∈ F) (hy : y ∈ F) (ne : e ≠ y)
    (h : blockEdge o I i j e) (init : initialized o I y) :
    ∀ u ∈ F, hits o I i j u := by
  obtain ⟨l,hl,rfl⟩ := square_at hf he
  have eq : side e.val.2 e.val.1 = e := by
    rcases e with ⟨⟨a,x⟩,hx⟩
    apply Subtype.ext
    change x a = false at hx
    simp [side,← hx]
  have child := (mem_insert.mp hy).resolve_left (show y ≠ side e.val.2 e.val.1 by
    rw [eq]; exact ne.symm)
  obtain ⟨a,b,c⟩ := three_hits hi hj h l
  intro u hu
  simp only [square,children,mem_insert,mem_singleton] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact a
  · exact b
  · exact c
  · by_contra miss
    exact exceptional_isolated hi hj h hl miss child init

/-- Every past failure touching a current inside child is wholly local.
In particular none of its shortened positive labels requires a global
charge, even if the current and previous blocks differ. -/
theorem local_failure (hi : i ∈ I) (hj : j ∈ I) (hl : l ≠ k)
    (hy : initialized o I (side x k)) {W : Finset (Edge d)}
    (hw : ∀ e ∈ W, blockEdge o I i j e) {K : Finset (Edge d)}
    (touch : ¬Disjoint (children x k l \ K) W) :
    hits o I i j (side x k) ∧ ∀ u ∈ children x k l, hits o I i j u := by
  obtain ⟨e,he,ew⟩ := not_disjoint_iff.mp touch
  have hf : isSquare (square x k l) := ⟨x,k,l,hl,rfl⟩
  have ec := (mem_sdiff.mp he).1
  have ne : e ≠ side x k := fun eq => children_avoid x hl (eq ▸ ec)
  have z := local_square hi hj hf (mem_insert_of_mem ec) (mem_insert_self _ _) ne (hw e ew) hy
  exact ⟨z _ (mem_insert_self _ _),fun u hu => z u (mem_insert_of_mem hu)⟩

theorem same_test {y : Vertex d} (hk : k ≠ i) (hl : l ≠ j)
    (eq : children x i k = children y j l) :
    side x i = side y j ∧ k = l := by
  have hf : isSquare (square x i k) := ⟨x,i,k,hk,rfl⟩
  have hg : isSquare (square y j l) := ⟨y,j,l,hl,rfl⟩
  have e : side x k ∈ children x i k := by simp [children]
  have f : side (flip x i) k ∈ children x i k := by simp [children]
  have e' : side x k ∈ children y j l := eq ▸ e
  have f' : side (flip x i) k ∈ children y j l := eq ▸ f
  have z := square_linear hf hg (distinct_shift x hk.symm).symm (mem_insert_of_mem e)
    (mem_insert_of_mem f) (mem_insert_of_mem e') (mem_insert_of_mem f')
  have h1 : side x i ∈ square y j l := z ▸ (show side x i ∈ square x i k from mem_insert_self _ _)
  have h2 := (mem_insert.mp h1).resolve_right (show side x i ∉ children y j l by
    rw [← eq]; exact children_avoid _ hk)
  refine ⟨h2,?_⟩
  simp only [children,mem_insert,mem_singleton] at e'
  rcases e' with t|t|t
  · exact same_axis t
  · exact same_axis t
  · exact False.elim (hk ((same_axis t).trans (same_axis h2).symm))

open scoped Classical
/-- A local version of the evolving row bound. Only the row and label
sets touching the currently tested pair appear on the right. -/
theorem local_row_error {τ : ℝ} (ht : 0 ≤ τ) (hu : τ ≤ 1)
    (hi : i ∈ I) (hj : j ∈ I) (x : Vertex d) (a : Fin d)
    (S : Finset (Fin d)) (hS : a ∉ S)
    (hin : ∀ k ∈ S, ∀ e ∈ children x a k, blockEdge o I i j e)
    (R : Finset (Row d)) (H : Finset (Edge d))
    (K U : Fin d → Finset (Edge d)) (C : Fin d → Finset (Finset (Edge d)))
    (P : Fin d → Law (Edge d))
    (law : ∀ k ∈ S, Bits τ (U k) (P k))
    (hw : ∀ k ∈ S, children x a k ⊆ U k)
    (hc : ∀ k ∈ S, ∀ V ∈ C k, V ⊆ U k)
    (hp : ∀ k ∈ S, 0 < P k (negative (C k)))
    (grow : ∀ k ∈ S, K k ⊆ H)
    (history : ∀ k ∈ S, ∀ V ∈ C k, ¬Disjoint V (children x a k) →
      ∃ r ∈ R, ∃ l, l ≠ r.2 ∧ V = triple r l \ K k ∧
        initialized o I (side r.1 r.2) ∧ (side r.1 r.2 = side x a → l ≠ k)) :
    let n := (R.filter fun r => hits o I i j (side r.1 r.2)).card
    let m := (H.filter (hits o I i j)).card
    ∑ k ∈ S, |actual (P k) (C k) (children x a k) - τ^3| ≤
      S.card * ((n:ℝ) * 3 * τ^4) + (n:ℝ) * ((m + (1:ℝ)) * 3) * τ^3 := by
  intro n m
  apply row_error ht hu x a S hS (R.filter fun r => hits o I i j (side r.1 r.2))
    (H.filter (hits o I i j)) (fun _ => ∅) (by simp) K U C P law hw hc hp
  intro k hk V hv nd
  obtain ⟨r,hr,l,hl,rfl,init,once⟩ := history k hk V hv nd
  obtain ⟨touch,locality⟩ := local_failure hi hj hl init (hin k hk) nd
  refine ⟨r,mem_filter.mpr ⟨hr,touch⟩,l,hl,rfl,?_,?_⟩
  · intro eq
    have h := same_test hl (show k ≠ a from fun e => hS (e ▸ hk)) eq
    exact once h.1 h.2
  · intro h
    obtain ⟨u,hu,hk'⟩ := not_disjoint_iff.mp h
    exact .inl (not_disjoint_iff.mpr ⟨u,hu,mem_filter.mpr ⟨grow k hk hk',locality _ hu⟩⟩)

end Response.Cube
