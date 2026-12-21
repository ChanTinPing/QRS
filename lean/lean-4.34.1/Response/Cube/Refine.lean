module

public import Response.Cube.Paths
@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Response.Cube
variable {d : ℕ} {K J : Finset (Edge d)} {ρ : Ranking K} {σ : Ranking J}

theorem ranking_eq_iff (π π' : Order d) (K : Finset (Edge d)) :
    ranking π K = ranking π' K ↔ subsequence π K = subsequence π' K := by
  constructor
  · intro h
    apply List.ext_getElem
    · rw [sub_length,sub_length]
    intro n hn hm
    let j : Fin K.card := ⟨n,by rwa [← sub_length π K]⟩
    exact congrArg Subtype.val (Equiv.congr_fun h j)
  · intro e
    apply Equiv.ext
    intro n
    apply Subtype.ext
    change (atRank π K n).val = (atRank π' K n).val
    simp only [atRank,e]

theorem sub_restrict (h : K ⊆ J) (π : Order d) :
    subsequence π K = (subsequence π J).filter fun e => decide (e ∈ K) := by
  unfold subsequence
  rw [List.filter_filter]
  congr 1
  funext e
  by_cases he : e ∈ K
  · simp [he,h he]
  · simp [he]

theorem ranking_restrict (h : K ⊆ J) {π π' : Order d}
    (e : ranking π J = ranking π' J) : ranking π K = ranking π' K := by
  rw [ranking_eq_iff] at e ⊢
  rw [sub_restrict h π,sub_restrict h π',e]

def extensions {K : Finset (Edge d)} (ρ : Ranking K) (J : Finset (Edge d)) :
    Finset (Ranking J) :=
  univ.filter fun σ => ∃ π : Order d, ranking π K = ρ ∧ ranking π J = σ

theorem extension_iff (h : K ⊆ J) (π : Order d) :
    ranking π J ∈ extensions ρ J ↔ ranking π K = ρ := by
  constructor
  · intro he
    obtain ⟨π',hk,hj⟩ := (mem_filter.mp he).2
    exact (ranking_restrict h hj).symm.trans hk
  · exact fun e => mem_filter.mpr ⟨mem_univ _,π,e,rfl⟩

theorem extensions_nonempty (ρ : Ranking K) (J : Finset (Edge d)) :
    (extensions ρ J).Nonempty := by
  obtain ⟨σ,hσ,_⟩ := rank_unique 1 K ρ
  let π := liftPerm K σ * 1
  exact ⟨ranking π J,mem_filter.mpr ⟨mem_univ _,π,hσ,rfl⟩⟩

def rankCell (J : Finset (Edge d)) (C : Finset (Finset (Edge d)))
    (L : Finset (Ranking J)) : Region d :=
  fun ω => (J ⊆ ω.2 ∧ negative C ω.2) ∧ ranking ω.1 J ∈ L

theorem positive_refinement (C : Finset (Finset (Edge d))) (W : Finset (Edge d)) :
    (fun ω => transcript K ρ C ω ∧ query W ω) =
      rankCell (K ∪ W) C (extensions ρ (K ∪ W)) := by
  funext ω
  simp only [transcript,query,rankCell,extension_iff (subset_union_left : K ⊆ K ∪ W),
    union_subset_iff]
  apply propext
  tauto

theorem same_mass (S : Sampling d) (K : Finset (Edge d)) (C : Finset (Finset (Edge d)))
    (h : ∀ ρ : Ranking K, ∀ σ : Ranking K,
      mass S (transcript K ρ C) = mass S (transcript K σ C))
    (L : Finset (Ranking K)) (ρ : Ranking K) :
    mass S (rankCell K C L) = L.card * mass S (transcript K ρ C) := by
  have eq : (fun ω => if rankCell K C L ω then (1:ℝ) else 0) =
      ∑ σ ∈ L, fun ω => if transcript K σ C ω then (1:ℝ) else 0 := by
    funext ω
    rw [Finset.sum_apply]
    by_cases he : K ⊆ ω.2 ∧ negative C ω.2
    · simp [rankCell,transcript,he,sum_ite_eq]
    · simp [rankCell,transcript,he]
  unfold mass at *
  rw [eq,map_sum]
  exact (sum_congr rfl fun σ _ => h σ ρ).trans (by rw [sum_const,nsmul_eq_mul])

def rankTest (J : Finset (Edge d)) (σ : Ranking J) : Region d :=
  fun ω => ranking ω.1 J = σ

theorem rank_yes {L : Finset (Ranking J)} (C : Finset (Finset (Edge d)))
    (h : σ ∈ L) : (fun ω => rankCell J C L ω ∧ rankTest J σ ω) = transcript J σ C := by
  funext ω
  apply propext
  simp only [rankCell,rankTest,transcript]
  exact ⟨fun e => ⟨e.1.1,e.2⟩,fun e => ⟨⟨e.1,e.2.symm ▸ h⟩,e.2⟩⟩

theorem rank_no (L : Finset (Ranking J)) (C : Finset (Finset (Edge d))) (σ : Ranking J) :
    (fun ω => rankCell J C L ω ∧ ¬rankTest J σ ω) = rankCell J C (L.erase σ) := by
  funext ω
  apply propext
  simp only [rankCell,rankTest,mem_erase]
  tauto

theorem uniform_rank {τ : ℝ} (ht : 0 ≤ τ) (hu : τ ≤ 1)
    (C : Finset (Finset (Edge d))) (L : Finset (Ranking J)) (h : σ ∈ L) :
    probability (clockSampling d τ ht hu) (rankCell J C L) (rankTest J σ) (1/L.card) =
      1/L.card := by
  let S := clockSampling d τ ht hu
  have same : ∀ u v : Ranking J, mass S (transcript J u C) = mass S (transcript J v C) := by
    intro u v
    apply mul_left_cancel₀ (by positivity : (Fintype.card (Equiv.Perm J):ℝ) ≠ 0)
    rw [cell_mass,cell_mass]
  have n : (0:ℝ) < L.card := by exact_mod_cast card_pos.mpr ⟨σ,h⟩
  unfold probability loss
  rw [rank_yes C h,same_mass S J C same L σ]
  split
  · rfl
  next e =>
    have p : mass S (transcript J σ C) ≠ 0 := right_ne_zero_of_mul e
    field_simp
    rfl

theorem refine_ranking {P : Region d → Prop} (C : Finset (Finset (Edge d)))
    (L : Finset (Ranking J)) (hn : L.Nonempty)
    (leaves : ∀ σ ∈ L, Refinement P (transcript J σ C)) :
    Refinement P (rankCell J C L) := by
  induction L using Finset.induction_on with
  | empty => simp at hn
  | @insert σ L hσ ih =>
    by_cases h : L.Nonempty
    · apply Refinement.cut (rankTest J σ)
      · rw [rank_yes C (mem_insert_self _ _)]
        exact leaves _ (mem_insert_self _ _)
      · rw [rank_no,erase_insert hσ]
        exact ih h fun u hu => leaves u (mem_insert_of_mem hu)
    · have hem := not_nonempty_iff_eq_empty.mp h
      subst L
      have eq : rankCell J C (insert σ ∅) = transcript J σ C := by
        funext ω
        simp [rankCell,transcript]
      rw [eq]
      exact leaves σ (by simp)

end Response.Cube
