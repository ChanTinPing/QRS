module

public import Response.Cube.Process
@[expose] public section

namespace Response.Cube
open Finset
variable {d : ℕ} {i j k l : Fin d} {o x : Vertex d} {I : Finset (Fin d)}

def support (o : Vertex d) (I : Finset (Fin d)) (e : Edge d) : Finset (Fin d) :=
  I.filter fun u => u = e.val.1 ∨ e.val.2 u ≠ o u

@[simp] theorem side_support (o x : Vertex d) (I : Finset (Fin d)) (k u : Fin d) :
    u ∈ support o I (side x k) ↔ u ∈ I ∧ (u = k ∨ x u ≠ o u) := by
  unfold support
  rw [mem_filter]
  by_cases e : u = k
  · simp [side,e]
  · simp [side,e]

def layer (o x : Vertex d) (I : Finset (Fin d)) (i j : Fin d) : Prop :=
  (x i ≠ o i ∨ x j ≠ o j) ∧ ∀ u ∈ I, x u ≠ o u → u = i ∨ u = j

def inside (o x : Vertex d) (I : Finset (Fin d)) (i j k : Fin d) : Prop :=
  layer o x I i j ∧ layer o (flip x k) I i j

def hits (o : Vertex d) (I : Finset (Fin d)) (i j : Fin d) (e : Edge d) : Prop :=
  i ∈ support o I e ∨ j ∈ support o I e

theorem touches (hi : i ∈ I) (hj : j ∈ I) (h : layer o x I i j) (k : Fin d) :
    hits o I i j (side x k) := by
  simp only [hits,side_support,hi,hj,true_and]
  exact h.1.imp Or.inr Or.inr

theorem flip_neq (x : Vertex d) (k : Fin d) : flip x k k ≠ x k := by
  simp [flip]

/-- Three of the four supports always meet the pair. -/
theorem three_hits (hi : i ∈ I) (hj : j ∈ I) (h : inside o x I i j k) (l : Fin d) :
    hits o I i j (side x k) ∧ hits o I i j (side x l) ∧
    hits o I i j (side (flip x k) l) :=
  ⟨touches hi hj h.1 _,touches hi hj h.1 _,touches hi hj h.2 _⟩

theorem inside_support (h : inside o x I i j k) : support o I (side x k) ⊆ {i,j} := by
  intro u hu
  rw [side_support] at hu
  simp only [mem_insert,mem_singleton]
  by_cases e : x u = o u
  · have uk := hu.2.resolve_right (not_not.mpr e)
    subst u
    exact h.2.2 k hu.1 (e ▸ flip_neq x k)
  · exact h.1.2 _ hu.1 e

/-- The only disjoint opposite side lies in an external direction.
The second direction is forced by any nonzero bit of the initial layer. -/
theorem exceptional_opposite (hi : i ∈ I) (hj : j ∈ I)
    (h : inside o x I i j k) (hm : ¬hits o I i j (side (flip x l) k)) :
    k ∉ I ∧ (l = i ∨ l = j) ∧ (∀ u ∈ I, x u ≠ o u → u = l) ∧
    (∀ u ∈ I, flip x l u = o u) := by
  simp only [hits,side_support,hi,hj,true_and,not_or,not_not] at hm
  have hl : ∀ u ∈ I, x u ≠ o u → u = l := by
    intro u hu he
    by_contra ne
    have t : flip x l u ≠ o u := by simpa [flip,ne] using he
    rcases h.1.2 _ hu he with rfl|rfl
    · exact t hm.1.2
    · exact t hm.2.2
  have mem : l = i ∨ l = j := by
    rcases h.1.1 with a|a
    · exact .inl (hl _ hi a).symm
    · exact .inr (hl _ hj a).symm
  refine ⟨?_,mem,hl,?_⟩
  · intro hk
    have sub := inside_support h ((side_support _ _ _ _ k).mpr ⟨hk,.inl rfl⟩)
    simp only [mem_insert,mem_singleton] at sub
    exact sub.elim (fun e => hm.1.1 e.symm) (fun e => hm.2.1 e.symm)
  · intro u hu
    by_cases e : u = l
    · subst u
      rcases mem with rfl|rfl
      · exact hm.1.2
      · exact hm.2.2
    · have eq : x u = o u := by_contra fun he => e (hl _ hu he)
      simp [flip,e,eq]

theorem root_support (hi : i ∈ I) (hj : j ∈ I) (o : Vertex d) :
    {i,j} ⊆ support o I (side (flip o i) j) := by
  simp [insert_subset_iff,hi,hj,flip_neq]

/-- Outside the central square two additional sides contain the entire pair. -/
theorem root_square (hi : i ∈ I) (hj : j ∈ I) (hij : i ≠ j)
    (hik : i ≠ k) (o : Vertex d) :
    {i,j} ⊆ support o I (side (flip (flip o i) k) j) ∧
    {i,j} ⊆ support o I (side (flip (flip o i) j) k) := by
  simp [insert_subset_iff,hi,hj,flip,hik,hij,hij.symm]

theorem exceptional_unique (hi : i ∈ I) (hj : j ∈ I)
    (h : inside o x I i j k) {r : Fin d}
    (hl : ¬hits o I i j (side (flip x l) k))
    (hr : ¬hits o I i j (side (flip x r) k)) : l = r := by
  have el := (exceptional_opposite hi hj h hl).2.2.1
  have er := (exceptional_opposite hi hj h hr).2.2.1
  rcases h.1.1 with a|a
  · exact (el _ hi a).symm.trans (er _ hi a)
  · exact (el _ hj a).symm.trans (er _ hj a)

/-- Every factor in an external second direction stays inside. -/
theorem external_internal (hi : i ∈ I) (hj : j ∈ I) (hl : l ∉ I)
    (h : inside o x I i j k) (hkl : k ≠ l) :
    inside o x I i j l ∧ inside o (flip x k) I i j l ∧ inside o (flip x l) I i j k := by
  have keep : ∀ y : Vertex d, layer o y I i j → layer o (flip y l) I i j := by
    intro y hy
    have eq : ∀ u ∈ I, flip y l u = y u := by
      intro u hu
      have ne : u ≠ l := fun e => hl (e ▸ hu)
      simp [flip,ne]
    refine ⟨by rw [eq i hi,eq j hj]; exact hy.1,?_⟩
    intro u hu
    rw [eq u hu]
    exact hy.2 u hu
  have comm : flip (flip x l) k = flip (flip x k) l := by
    funext u
    by_cases ek : u = k
    · subst u
      simp [flip,hkl]
    · by_cases el : u = l
      · subst u
        simp [flip,hkl.symm]
      · simp [flip,ek,el]
  exact ⟨⟨h.1,keep _ h.1⟩,⟨h.2,keep _ h.2⟩,⟨keep _ h.1,comm.symm ▸ keep _ h.2⟩⟩

end Response.Cube
