module

public import Response.Cube.Seeds
@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Response.Cube
variable {d : ℕ} {o x : Vertex d} {I : Finset (Fin d)}
    {i j a k : Fin d} {τ : ℝ}
    {S : Sampling d} {G : Objective d} {c : ℝ}
    {K W : Finset (Edge d)} {ρ : Ranking K} {C : Finset (Finset (Edge d))}

theorem positive_rate (p : ℝ) (T : Region d) (W : Finset (Edge d))
    (h : 0 < mass S T) : probability S T (query W) p = rate S T W := by
  rw [probability,ite_eq_right h.ne']
  rfl

/-- A scan step for an actual history cell. The false branch adds one
negative constraint, the true branch inserts the active set W and
reveals the uniform extension of the order. -/
theorem test_step (ht : 0 ≤ τ) (hu : τ ≤ 1)
    (pos : 0 < mass S (transcript K ρ C))
    (Y Z : Ranking (K ∪ W) → ℝ) (v w : ℝ)
    (yes : ∀ σ ∈ extensions ρ (K ∪ W),
      Program S G (transcript (K ∪ W) σ C)
        (c + |rate S (transcript K ρ C) W - τ^3|) (Y σ) (Z σ))
    (no : Program S G (transcript K ρ (insert W C))
      (c + |rate S (transcript K ρ C) W - τ^3|) v w) :
    let L := extensions ρ (K ∪ W)
    Program S G (transcript K ρ C) c
      (blend (τ^3) ((∑ σ ∈ L, Y σ)/L.card) v)
      (blend (τ^3) ((∑ σ ∈ L, Z σ)/L.card) w) := by
  intro L
  apply Program.test W _ (pow_nonneg ht _) (pow_le_one₀ ht hu)
  · rw [positive_rate _ _ _ pos,positive_refinement]
    exact Program.reveal _ C L (extensions_nonempty _ _) Y Z yes
  · rw [positive_rate _ _ _ pos,failure_transcript]
    exact no

theorem bad_step (ht : 0 ≤ τ) (hu : τ ≤ 1)
    (pos : 0 < mass S (transcript K ρ C))
    (A : Region d) {y : ℝ} (lo : 0 ≤ y) (hi : y ≤ 1) (v w : ℝ)
    (abort : sound G (fun ω => transcript K ρ C ω ∧ query W ω) A)
    (no : Program S G (transcript K ρ (insert W C))
      (c + (rate S (transcript K ρ C) W + τ^3)) v w) :
    Program S G (transcript K ρ C) c (blend (τ^3) y v) ((1-τ^3)*w) := by
  apply Program.discard W A _ _ (pow_nonneg ht _) (pow_le_one₀ ht hu) lo hi abort
  rw [positive_rate _ _ _ pos,failure_transcript]
  exact no

theorem next_support (h : inside o x I i j a) (e : Edge d) (he : e ∈ children x a k) :
    support o I e ⊆ {k,i,j} := by
  have sub := inside_support h
  intro u hu
  by_cases uk : u = k
  · simp [uk]
  apply mem_insert_of_mem
  apply sub
  rw [side_support]
  simp only [children,mem_insert,mem_singleton] at he
  rcases he with rfl|rfl|rfl
  · rw [side_support] at hu
    exact ⟨hu.1,.inr (hu.2.resolve_left uk)⟩
  · rw [side_support] at hu
    by_cases ua : u = a
    · exact ⟨hu.1,.inl ua⟩
    · exact ⟨hu.1,.inr (by simpa [flip,ua] using hu.2.resolve_left uk)⟩
  · rw [side_support] at hu
    simpa [flip,uk] using hu

theorem register_support (h : inside o x I i j a)
    (old : ∀ e ∈ K, (support o I e).card ≤ 3) :
    ∀ e ∈ K ∪ children x a k, (support o I e).card ≤ 3 := by
  intro e he
  rcases mem_union.mp he with t|t
  · exact old e t
  · exact (card_le_card (next_support h e t)).trans ((card_insert_le _ _).trans
      (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) _))

theorem negative_automatic (W : Finset (Edge d))
    (late : ∀ ω, transcript K ρ C ω → inactiveStar o I ω)
    (hk : k ∈ I) (hw : side o k ∈ W) :
    transcript K ρ (insert W C) = transcript K ρ C := by
  rw [← failure_transcript]
  funext ω
  apply propext
  exact and_iff_left_of_imp (fun h a => late ω h k hk (a hw))

theorem recorded_grow {Q Q' : Pairs d} {K' : Finset (Edge d)}
    (r : Recorded o I K Q C) (hk : K ⊆ K') (hq : Q ⊆ Q') :
    Recorded o I K' Q' C := by
  intro V hv
  rcases r V hv with a|⟨u,v,h,e⟩|⟨e,he,b⟩
  · exact .inl a
  · exact .inr (.inl ⟨u,v,hq h,e⟩)
  · exact .inr (.inr ⟨e,hk he,b⟩)

theorem record_row {Q : Pairs d} (r : Recorded o I K Q C)
    (h : inside o x I i j a) (hi : i ∈ I) (hj : j ∈ I) (ne : k ≠ a)
    (row : side x a ∈ K) (avoid : ∀ l ∈ I, side o l ∉ square x a k) :
    Recorded o I K Q (insert (children x a k) C) := by
  intro V hv
  rcases mem_insert.mp hv with rfl|v
  · refine .inr (.inr ⟨side x a,row,k,ne,?_,⟨i,hi,j,hj,inside_canonical h⟩,?_⟩)
    · have eq := canonical x ne
      unfold square at eq
      rw [edge_base] at eq
      have u := congrArg (fun D : Finset (Edge d) => D.erase (side x a)) eq
      have ha : side x a ∉ others (side x a) k := by
        have h0 := children_avoid (side x a).val.2 (show k ≠ (side x a).val.1 from ne)
        rw [edge_base] at h0
        exact h0
      unfold others at ha
      rw [erase_insert ha,erase_insert (children_avoid x ne)] at u
      exact u.symm
    · rw [canonical x ne]
      exact avoid
  · exact r _ v

theorem eligible_insert {Q : Pairs d} (q : eligible I Q)
    (hi : i ∈ I) (hj : j ∈ I) (ne : i ≠ j) : eligible I (insert {i,j} Q) := by
  intro p hp
  rcases mem_insert.mp hp with rfl|h
  · exact mem_powersetCard.mpr ⟨by simp [insert_subset_iff,hi,hj],by simp [ne]⟩
  · exact q _ h

/-- On abort all positive labels, including off-block labels, are
kept. An order need not be exposed physically, but we can split the
history by that order without changing the star event. -/
theorem recover_abort {Q : Pairs d} {K₀ : Finset (Edge d)} {B : ℕ}
    (hi : i ∈ I) (hj : j ∈ I) (ne : i ≠ j)
    (r : Recorded o I K Q C) (q : eligible I Q)
    (late : ∀ ω, transcript K ρ C ω → inactiveStar o I ω)
    (h : inside o x I i j a)
    (old : ∀ e ∈ K, (support o I e).card ≤ 3)
    (grow : K₀ ⊆ K) (cap : K.card+3 ≤ K₀.card+B) :
    sound (pairGoal S τ B o I i j K₀ Q)
      (fun ω => transcript K ρ C ω ∧ query (children x a k) ω) (fun _ => False) := by
  refine ⟨fun _ _ hf => False.elim hf,fun _ _ _ => trivial,?_⟩
  simp only [not_false_eq_true,and_true]
  rw [positive_refinement]
  apply refine_ranking _ _ (extensions_nonempty _ _)
  intro σ compat
  apply Refinement.leaf
  · refine ⟨K ∪ children x a k,grow.trans subset_union_left,?_,
      register_support h old,eligible_insert q hi hj ne,?_,σ,C,rfl,
      recorded_grow r subset_union_left (subset_insert _ _)⟩
    · exact (card_union_le _ _).trans ((Nat.add_le_add_left
        (show (children x a k).card ≤ 3 from (card_insert_le _ _).trans
          (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) _)) _).trans cap)
    · intro ω hv
      apply late
      exact ⟨⟨subset_union_left.trans hv.1.1,hv.1.2⟩,
        (extension_iff subset_union_left ω.1).mp (hv.2.symm ▸ compat)⟩

theorem pair_answer {Q : Pairs d} {K₀ : Finset (Edge d)} {B : ℕ}
    (hi : i ∈ I) (hj : j ∈ I) (ne : i ≠ j)
    (r : Recorded o I K Q C) (q : eligible I Q)
    (late : ∀ ω, transcript K ρ C ω → inactiveStar o I ω)
    (sup : ∀ e ∈ K, (support o I e).card ≤ 3)
    (grow : K₀ ⊆ K) (cap : K.card ≤ K₀.card+B) (roots_in : roots o i j ⊆ K)
    (b : Bool)
    (yes : b = true → ∀ ω, transcript K ρ C ω →
      ∀ e ∈ roots o i j, ∃ n, verifies (normalized ω) n e true) :
    sound (pairGoal S τ B o I i j K₀ Q) (transcript K ρ C) (fun _ => b = true) := by
  refine ⟨fun ω h t => yes t ω h,fun _ _ _ => trivial,Refinement.leaf ?_⟩
  refine ⟨K,grow,cap,sup,eligible_insert q hi hj ne,fun ω h => late ω h.1,?_⟩
  cases b with
  | false =>
    exact ⟨ρ,C,by simp,recorded_grow r Subset.rfl (subset_insert _ _)⟩
  | true =>
    refine ⟨ρ,insert (roots o i j) C,?_,record_failure r i j⟩
    rw [← failure_transcript]
    funext ω
    apply propext
    exact ⟨fun h => False.elim (h.2 rfl),fun h => False.elim (h.2 (roots_in.trans h.1.1.1))⟩

end Response.Cube
