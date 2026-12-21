module

public import Response.Cube.Refine
@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Response.Cube
variable {d : ℕ} {J : Finset (Edge d)} {τ : ℝ}

private theorem weighted_merge {n a b c : ℝ} (hn : 0 < n) (h : n*b = c) :
    (n+1)*blend (1/(n+1)) a b = a+c := by
  rw [← h]
  unfold blend
  field_simp
  ring

/-- Reveal the relative order of all registered clocks. Each admissible
extension receives the same probability on both sides. This creates no
additional path cost, and averages both the ideal value and cap mass. -/
theorem merge_ranks (ht : 0 ≤ τ) (hu : τ ≤ 1)
    (C : Finset (Finset (Edge d))) (L : Finset (Ranking J)) (hn : L.Nonempty)
    (f : Ranking J → QueryTree d) (valid : ∀ σ ∈ L, admissible (f σ)) :
    ∃ t : QueryTree d, admissible t ∧
      (L.card:ℝ)*t.ideal = ∑ σ ∈ L, (f σ).ideal ∧
      (L.card:ℝ)*t.overflow = ∑ σ ∈ L, (f σ).overflow ∧
      (∀ ω, rankCell J C L ω → (t.real ω ↔ (f (ranking ω.1 J)).real ω)) ∧
      ∀ r, Path (clockSampling d τ ht hu) (rankCell J C L) t r →
        ∃ σ ∈ L, Path (clockSampling d τ ht hu) (transcript J σ C) (f σ) r := by
  induction L using Finset.induction_on with
  | empty => simp at hn
  | @insert σ L hσ ih =>
    by_cases ne : L.Nonempty
    · obtain ⟨v,ok,id,ov,real,paths⟩ := ih ne (fun r hr => valid r (mem_insert_of_mem hr))
      let p : ℝ := 1/(insert σ L).card
      have n : (0:ℝ) < L.card := by exact_mod_cast card_pos.mpr ne
      have hp : 0 ≤ p := by unfold p; positivity
      have hp' : p ≤ 1 := by
        unfold p
        rw [card_insert_of_notMem hσ,Nat.cast_add,Nat.cast_one]
        exact (div_le_one (by linarith)).mpr (by linarith)
      have u := uniform_rank ht hu C _ (mem_insert_self σ L)
      refine ⟨.split (rankTest J σ) p (f σ) v,
        ⟨hp,hp',valid _ (mem_insert_self _ _),ok⟩,?_,?_,?_,?_⟩
      · rw [QueryTree.ideal,show p = 1/(insert σ L).card by rfl,
          card_insert_of_notMem hσ,Nat.cast_add,Nat.cast_one,sum_insert hσ]
        exact weighted_merge n id
      · rw [QueryTree.overflow,show p = 1/(insert σ L).card by rfl,
          card_insert_of_notMem hσ,Nat.cast_add,Nat.cast_one,sum_insert hσ]
        exact weighted_merge n ov
      · intro ω hw
        by_cases rank : ranking ω.1 J = σ
        · simp [QueryTree.real,chooseEvent,rankTest,rank]
        · have a : rankCell J C L ω :=
            ⟨hw.1,(mem_insert.mp hw.2).resolve_left rank⟩
          simpa [QueryTree.real,chooseEvent,rankTest,rank] using real ω a
      · intro r hr
        cases hr with
        | left y =>
          rw [rank_yes C (mem_insert_self σ L)] at y
          unfold p
          rw [u,sub_self,abs_zero,zero_add]
          exact ⟨σ,mem_insert_self _ _,y⟩
        | right y =>
          rw [rank_no,erase_insert hσ] at y
          obtain ⟨a,ha,z⟩ := paths _ y
          unfold p
          rw [u,sub_self,abs_zero,zero_add]
          exact ⟨a,mem_insert_of_mem ha,z⟩
    · have hem := not_nonempty_iff_eq_empty.mp ne
      subst L
      have eq : rankCell J C (insert σ ∅) = transcript J σ C := by
        funext ω
        simp [rankCell,transcript]
      refine ⟨f σ,valid σ (by simp),by simp,by simp,?_,?_⟩
      · intro ω h
        rw [eq] at h
        rw [h.2]
      · intro r hr
        rw [eq] at hr
        exact ⟨σ,by simp,hr⟩

end Response.Cube
