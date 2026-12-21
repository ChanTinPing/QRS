module

public import Response.Cube.Transcript
@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Response.Cube
variable {d : ℕ} {o : Vertex d} {I : Finset (Fin d)} {i j u v : Fin d}

theorem no_spoke (h : i ≠ j) (o : Vertex d) (k : Fin d) :
    side o k ∉ roots o i j := by
  simp only [roots,mem_insert,mem_singleton]
  rintro (a|a)
  · have e := same_axis a
    subst k
    exact distinct_shift o h a.symm
  · have e := same_axis a
    subst k
    exact distinct_shift o h.symm a.symm

theorem root_eq (h : i ≠ j) (eq : side (flip o i) j = side (flip o u) v) :
    i = u ∧ j = v := by
  have a := same_axis eq
  subst v
  refine ⟨?_,rfl⟩
  by_contra ne
  exact flip_neq o i ((side_at h eq).trans (by simp [flip,ne]))

theorem pairs_eq (h : i ≠ j) (nd : ¬Disjoint (roots o u v) (roots o i j)) :
    ({i,j} : Finset (Fin d)) = {u,v} := by
  obtain ⟨e,he,hf⟩ := not_disjoint_iff.mp nd
  simp only [roots,mem_insert,mem_singleton] at he hf
  rcases hf with rfl|rfl <;> rcases he with e|e
  · rw [(root_eq h e).1,(root_eq h e).2]
  · rw [(root_eq h e).1,(root_eq h e).2,pair_comm]
  · rw [(root_eq h.symm e).1,(root_eq h.symm e).2,pair_comm]
  · rw [(root_eq h.symm e).1,(root_eq h.symm e).2]

def Recorded (o : Vertex d) (I : Finset (Fin d)) (K : Finset (Edge d)) (Q : Pairs d)
    (C : Finset (Finset (Edge d))) : Prop :=
  ∀ W ∈ C,
    (∃ k ∈ I, W = {side o k}) ∨
    (∃ u v, ({u,v} : Finset (Fin d)) ∈ Q ∧ W = roots o u v) ∨
    (∃ e ∈ K, ∃ l, l ≠ e.val.1 ∧ W = others e l ∧
      initialized o I e ∧ ∀ k ∈ I, side o k ∉ square e.val.2 e.val.1 l)

def rows (K : Finset (Edge d)) : Finset (Row d) := K.image fun e => (e.val.2,e.val.1)

theorem recorded_history {K : Finset (Edge d)} {Q : Pairs d}
    {C : Finset (Finset (Edge d))} (rec : Recorded o I K Q C)
    (hi : i ∈ I) (hj : j ∈ I) (h : i ≠ j) (fresh : ({i,j} : Finset (Fin d)) ∉ Q) :
    RootHistory o I i j K (rows K) (shorten K C) := by
  intro V hv nd
  obtain ⟨W,hw,rfl⟩ := mem_image.mp hv
  have nd' : ¬ Disjoint W (roots o i j) :=
    fun g => nd (disjoint_of_subset_left sdiff_subset g)
  rcases rec W hw with ⟨k,_,rfl⟩|⟨u,v,hq,rfl⟩|⟨e,he,l,hl,rfl,init,avoid⟩
  · exact False.elim (nd' (disjoint_singleton_left.mpr (no_spoke h o k)))
  · exact False.elim (fresh ((pairs_eq h nd').symm ▸ hq))
  · refine ⟨(e.val.2,e.val.1),mem_image.mpr ⟨e,he,rfl⟩,l,hl,rfl,?_,?_,avoid _ hi,avoid _ hj⟩
    · simpa [edge_base] using init
    · simpa [edge_base] using he

def inactiveTests (o : Vertex d) (I : Finset (Fin d)) : Finset (Finset (Edge d)) :=
  I.image fun k => {side o k}

theorem initial_recorded (o : Vertex d) (I : Finset (Fin d)) :
    Recorded o I ∅ ∅ (inactiveTests o I) := by
  intro W hw
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hw
  exact .inl ⟨k,hk,rfl⟩

theorem record_failure {K : Finset (Edge d)} {Q : Pairs d}
    {C : Finset (Finset (Edge d))} (r : Recorded o I K Q C) (i j : Fin d) :
    Recorded o I K (insert {i,j} Q) (insert (roots o i j) C) := by
  intro W hw
  rcases mem_insert.mp hw with rfl|hc
  · exact .inr (.inl ⟨i,j,mem_insert_self _ _,rfl⟩)
  rcases r W hc with a|⟨u,v,hq,e⟩|a
  · exact .inl a
  · exact .inr (.inl ⟨u,v,mem_insert_of_mem hq,e⟩)
  · exact .inr (.inr a)

theorem charged_rows (K : Finset (Edge d)) (o : Vertex d) (I : Finset (Fin d)) (i j : Fin d) :
    ((rows K).filter fun t => hits o I i j (side t.1 t.2)).card ≤
      charge (charges o I K) i + charge (charges o I K) j := by
  let A := fun k => univ.filter fun e : K => k ∈ charges o I K e
  let f := fun e : K => (e.val.val.2,e.val.val.1)
  have sub : ((rows K).filter fun t => hits o I i j (side t.1 t.2)) ⊆
      (A i ∪ A j).image f := by
    intro t ht
    obtain ⟨hr,hh⟩ := mem_filter.mp ht
    obtain ⟨e,he,rfl⟩ := mem_image.mp hr
    change hits o I i j (side e.val.2 e.val.1) at hh
    rw [edge_base] at hh
    refine mem_image.mpr ⟨⟨e,he⟩,mem_union.mpr ?_,rfl⟩
    exact hh.imp (fun a => mem_filter.mpr ⟨mem_univ _,a⟩)
      (fun a => mem_filter.mpr ⟨mem_univ _,a⟩)
  exact (card_le_card sub).trans (card_image_le.trans (card_union_le _ _))

theorem initial_transcript (o : Vertex d) (I : Finset (Fin d)) :
    inactiveStar o I = transcript ∅ (ranking 1 ∅) (inactiveTests o I) := by
  funext ω
  have eq : ranking ω.1 ∅ = ranking 1 ∅ := by
    apply Equiv.ext
    intro t
    have h := t.isLt
    simp at h
  simp [inactiveStar,transcript,negative,inactiveTests,eq]

theorem failure_transcript (K : Finset (Edge d)) (ρ : Ranking K)
    (C : Finset (Finset (Edge d))) (W : Finset (Edge d)) :
    (fun ω => transcript K ρ C ω ∧ ¬query W ω) = transcript K ρ (insert W C) := by
  funext ω
  simp [transcript,query,negative]
  tauto

/-- No conditional root probability and no bound on the number of
contacting constraints is needed from the algorithm. Both follow from
the observed cell, the test types and the direction charges. -/
theorem observed_root {τ : ℝ} (ht : 0 < τ) (hu : τ ≤ 1)
    {K : Finset (Edge d)} {ρ : Ranking K} {C : Finset (Finset (Edge d))}
    (h : 0 < mass (clockSampling d τ ht.le hu) (transcript K ρ C))
    (hi : i ∈ I) (hj : j ∈ I) (ne : i ≠ j)
    {Q : Pairs d} {H : ℕ} (rec : Recorded o I K Q C)
    (fresh : ({i,j} : Finset (Fin d)) ∉ Q)
    (hk : clean o I i j K)
    (ci : charge (charges o I K) i ≤ H) (cj : charge (charges o I K) j ≤ H)
    (small : 4*(H:ℝ)*τ ≤ 1/4)
    {x b r z : ℝ} (cmp : Comparison x (b^2) r z) (err : r+z ≤ b^2/4) :
    ∃ a, RootTrial d τ b a (a*x) ∧
      loss (clockSampling d τ ht.le hu) (activated o i j) (transcript K ρ C) =
        mass (clockSampling d τ ht.le hu) (transcript K ρ C) * a := by
  apply concrete_root ht hu K ρ C h hi hj ne hk (recorded_history rec hi hj ne fresh) _ cmp err
  apply le_trans _ small
  apply mul_le_mul_of_nonneg_right _ ht.le
  have h1 := (charged_rows K o I i j).trans (Nat.add_le_add ci cj)
  exact_mod_cast (show ((rows K).filter fun t => hits o I i j (side t.1 t.2)).card * 2 ≤
    4*H by omega)

end Response.Cube
