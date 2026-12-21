module

public import Response.Cube.Bernoulli
public import Response.Cube.Trials
@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Response.Cube
variable {d : ℕ}

def subsequence (π : Order d) (K : Finset (Edge d)) :=
  (schedule π).filter fun e => decide (e ∈ K)

theorem sub_mem (π : Order d) (K : Finset (Edge d)) (e : Edge d) :
    e ∈ subsequence π K ↔ e ∈ K := by simp [subsequence,mem_schedule]

theorem sub_length (π : Order d) (K : Finset (Edge d)) :
    (subsequence π K).length = K.card := by
  have hd : (subsequence π K).Nodup := (nodup_schedule π).filter _
  have eq : (subsequence π K).toFinset = K := by ext e; simp [sub_mem]
  rw [← List.toFinset_card_of_nodup hd,eq]

def atRank (π : Order d) (K : Finset (Edge d)) (n : Fin K.card) : K :=
  ⟨(subsequence π K)[n.val]'(by rw [sub_length]; exact n.isLt),
    (sub_mem π K _).mp (List.getElem_mem _)⟩

abbrev Ranking (K : Finset (Edge d)) := Fin K.card ≃ K

def ranking (π : Order d) (K : Finset (Edge d)) : Ranking K :=
  Equiv.ofBijective (atRank π K) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_,by simp⟩
    intro i j h
    have hd : (subsequence π K).Nodup := (nodup_schedule π).filter _
    exact Fin.ext (hd.getElem_inj_iff.mp (congrArg Subtype.val h)))

def liftPerm (K : Finset (Edge d)) (σ : Equiv.Perm K) : Order d :=
  Equiv.Perm.ofSubtype (p:=fun e => e ∈ K) σ

theorem lift_mem (K : Finset (Edge d)) (σ : Equiv.Perm K) (e : Edge d) :
    liftPerm K σ e ∈ K ↔ e ∈ K := by
  unfold liftPerm
  by_cases h : e ∈ K
  · rw [Equiv.Perm.ofSubtype_apply_of_mem σ h]
    exact iff_of_true (Subtype.property _) h
  · rw [Equiv.Perm.ofSubtype_apply_of_not_mem σ h]

theorem sub_action (π : Order d) (K : Finset (Edge d)) (σ : Equiv.Perm K) :
    subsequence (liftPerm K σ * π) K = (subsequence π K).map (liftPerm K σ) := by
  have eq : schedule (liftPerm K σ * π) = (schedule π).map (liftPerm K σ) := by
    rw [schedule,schedule,List.map_ofFn]; rfl
  have h : (fun e => decide (e ∈ K)) ∘ (liftPerm K σ) = fun e => decide (e ∈ K) := by
    funext e
    simp [lift_mem]
  rw [subsequence,eq,List.filter_map,h]
  rfl

theorem rank_action (π : Order d) (K : Finset (Edge d)) (σ : Equiv.Perm K) :
    ranking (liftPerm K σ * π) K = (ranking π K).trans σ := by
  apply Equiv.ext
  intro n
  apply Subtype.ext
  change (atRank (liftPerm K σ * π) K n).val = (σ (atRank π K n)).val
  rw [← Equiv.Perm.ofSubtype_apply_of_mem σ (atRank π K n).property]
  have eq := sub_action π K σ
  simp only [atRank]
  simp only [eq,List.getElem_map]
  rfl

theorem rank_unique (π : Order d) (K : Finset (Edge d)) (ρ : Ranking K) :
    ∃! σ : Equiv.Perm K, ranking (liftPerm K σ * π) K = ρ := by
  refine ⟨(ranking π K).symm.trans ρ,?_,?_⟩
  · dsimp only
    rw [rank_action]
    apply Equiv.ext
    intro n
    simp
  · intro σ h
    rw [rank_action] at h
    subst ρ
    apply Equiv.ext
    intro n
    simp

theorem draw_mul (σ π : Order d) (A : Finset (Edge d)) :
    (draw (σ*π) A).2 = (draw π A).2.map σ.toEmbedding := by
  rw [draw_action,draw_action π, map_map]
  rfl

theorem lift_preserves (K : Finset (Edge d)) (σ : Equiv.Perm K)
    (A : Finset (Edge d)) (h : K ⊆ A) : A.map (liftPerm K σ).toEmbedding = A := by
  apply eq_of_subset_of_card_le _ (by rw [card_map])
  intro e he
  obtain ⟨x,hx,rfl⟩ := mem_map.mp he
  by_cases t : x ∈ K
  · exact h ((lift_mem K σ x).mpr t)
  · change liftPerm K σ x ∈ A
    unfold liftPerm
    rwa [Equiv.Perm.ofSubtype_apply_of_not_mem σ t]

theorem lift_iff (K : Finset (Edge d)) (σ : Equiv.Perm K)
    (A : Finset (Edge d)) : K ⊆ A.map (liftPerm K σ).toEmbedding ↔ K ⊆ A := by
  constructor
  · intro h x hx
    obtain ⟨y,hy,eq⟩ := mem_map.mp (h ((lift_mem K σ x).mpr hx))
    exact (liftPerm K σ).injective eq ▸ hy
  · intro h
    rwa [lift_preserves K σ A h]

def rename (σ : Order d) (ω : Outcome d) : Outcome d := (σ*ω.1,ω.2.map σ.toEmbedding)

theorem average_invariant (σ : Order d) (τ : ℝ) (f : Outcome d → ℝ) :
    average d τ (fun ω => f (rename σ ω)) = average d τ f := by
  change (∑ π, ∑ A, weight τ A * f (rename σ (draw π A))) / _ =
      (∑ π, ∑ A, weight τ A * f (draw π A)) / _
  have eq : ∀ π A, rename σ (draw π A) = draw (σ * π) A := by
    intro π A
    exact Prod.ext rfl (draw_mul σ π A).symm
  simp_rw [eq]
  exact congrArg (fun x : ℝ => x / (Fintype.card (Order d) : ℝ))
    (Equiv.sum_comp (Equiv.mulLeft σ) fun π => ∑ A, weight τ A * f (draw π A))

def cell (K : Finset (Edge d)) (ρ : Ranking K) (F : Event (Edge d)) (ω : Outcome d) : ℝ :=
  if (K ⊆ ω.2 ∧ F ω.2) ∧ ranking ω.1 K = ρ then 1 else 0

theorem cell_sum (K : Finset (Edge d)) (ρ : Ranking K) (F : Event (Edge d)) :
    (∑ σ : Equiv.Perm K, fun ω => cell K ρ F (rename (liftPerm K σ) ω)) =
      fun ω => if demand K F ω.2 then 1 else 0 := by
  funext ω
  rw [Finset.sum_apply]
  obtain ⟨σ,hσ,uniq⟩ := rank_unique ω.1 K ρ
  rw [sum_eq_single_of_mem σ (mem_univ _)]
  · by_cases t : K ⊆ ω.2
    · simp [cell,rename,lift_preserves K σ ω.2 t,demand,t,hσ]
    · simp [cell,rename,lift_iff,demand,t]
  · intro σ' _ ne
    have g : ranking (liftPerm K σ' * ω.1) K ≠ ρ := fun h => ne (uniq σ' h)
    simp [cell,rename,g]

theorem order_factor (τ : ℝ) (K : Finset (Edge d)) (ρ : Ranking K) (F : Event (Edge d)) :
    (Fintype.card (Equiv.Perm K) : ℝ) * average d τ (cell K ρ F) =
      average d τ (fun ω => if demand K F ω.2 then 1 else 0) := by
  rw [← cell_sum K ρ F, map_sum]
  simp_rw [average_invariant]
  simp

end Response.Cube
