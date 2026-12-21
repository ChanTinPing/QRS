module

public import Response.Cube.Scan
@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Response.Cube
variable {d : ℕ} {o x : Vertex d} {I : Finset (Fin d)} {i j a k : Fin d}

def internal (o : Vertex d) (I : Finset (Fin d)) (i j : Fin d) (x : Vertex d) (a k : Fin d) :=
  ∀ e ∈ children x a k, blockEdge o I i j e

theorem outside_bound (hi : i ∈ I) (hj : j ∈ I)
    (hx : inside o x I i j a) (ha : k ≠ a) (hb : ¬internal o I i j x a k) : k ∈ I := by
  by_contra hk
  obtain ⟨u,v,w⟩ := external_internal hi hj hk hx ha.symm
  apply hb
  intro e he
  simp only [children,mem_insert,mem_singleton] at he
  rcases he with rfl|rfl|rfl
  · exact inside_canonical u
  · exact inside_canonical v
  · exact inside_canonical w

theorem collisions (hi : i ∈ I) (hj : j ∈ I) (hx : inside o x I i j a)
    (H : Finset (Edge d)) :
    (contacts x a H).card ≤ (H.filter (hits o I i j)).card + 1 := by
  let E := univ.filter fun k => ¬ hits o I i j (side (flip x k) a)
  have he : E.card ≤ 1 := by
    apply card_le_one.mpr
    intro k hk l hl
    exact exceptional_unique hi hj hx (mem_filter.mp hk).2 (mem_filter.mp hl).2
  have sub : contacts x a H ⊆ contacts x a (H.filter (hits o I i j)) ∪ E := by
    intro k hk
    obtain ⟨ha,nd⟩ := mem_filter.mp hk
    obtain ⟨e,hc,hH⟩ := not_disjoint_iff.mp nd
    by_cases h : hits o I i j e
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨ha,not_disjoint_iff.mpr
        ⟨e,hc,mem_filter.mpr ⟨hH,h⟩⟩⟩))
    · apply mem_union.mpr
      obtain ⟨_,u,v⟩ := three_hits hi hj hx k
      simp only [children,mem_insert,mem_singleton] at hc
      rcases hc with rfl|rfl|rfl
      · exact False.elim (h u)
      · exact False.elim (h v)
      · exact .inr (mem_filter.mpr ⟨mem_univ _,h⟩)
  exact (card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add (contacts_le _ _ _) he))

theorem rate_upper {τ : ℝ} (ht : 0 < τ) (hu : τ ≤ 1)
    (K : Finset (Edge d)) (ρ : Ranking K) (C : Finset (Finset (Edge d)))
    (pos : 0 < mass (clockSampling d τ ht.le hu) (transcript K ρ C))
    (W : Finset (Edge d)) :
    rate (clockSampling d τ ht.le hu) (transcript K ρ C) W ≤ τ^(W \ K).card := by
  obtain ⟨P,hP,hc,e⟩ := transcript_kernel ht hu K ρ C pos
  unfold rate
  rw [e,mul_div_cancel_left₀ _ pos.ne']
  have sub : W \ K ⊆ univ \ K := sdiff_subset_sdiff (subset_univ _) Subset.rfl
  have cond : ∀ V ∈ shorten K C, V ⊆ univ \ K := by
    intro V hv
    obtain ⟨U,_,rfl⟩ := mem_image.mp hv
    exact sdiff_subset_sdiff (subset_univ _) Subset.rfl
  exact (negative_tests hP ht.le hu _ sub _ cond hc).2

def extra (x : Vertex d) (a k : Fin d) (K : Finset (Edge d)) :=
  ∃ F e, isSquare F ∧ F ≠ square x a k ∧ F ⊆ K ∪ square x a k ∧
    e ∈ F ∧ e ∈ children x a k

/-- Work through the row in any chosen order. Only the local part of
the final active set H enters the upper bound. -/
theorem abort_sum {τ : ℝ} (ht : 0 < τ) (hu : τ ≤ 1)
    (hi : i ∈ I) (hj : j ∈ I) (hx : inside o x I i j a)
    (S : Finset (Fin d)) (hS : a ∉ S)
    (H : Finset (Edge d)) (K : Fin d → Finset (Edge d))
    (C : Fin d → Finset (Finset (Edge d))) (ρ : ∀ k, Ranking (K k))
    (grow : ∀ k ∈ S, K k ⊆ H)
    (bad : ∀ k ∈ S, ¬internal o I i j x a k ∨
      ¬Disjoint (children x a k) (K k) ∨ extra x a k (K k))
    (incomplete : ∀ k ∈ S, ¬children x a k ⊆ K k)
    (pos : ∀ k ∈ S, 0 < mass (clockSampling d τ ht.le hu) (transcript (K k) (ρ k) (C k))) :
    let m := (H.filter (hits o I i j)).card
    ∑ k ∈ S, (rate (clockSampling d τ ht.le hu) (transcript (K k) (ρ k) (C k))
      (children x a k) + τ^3) ≤
      ((m:ℝ) + 1 + m*(m*4)) * (2*τ) + I.card * (2*τ^3) := by
  intro m
  let J := H.filter (hits o I i j)
  let E := S.filter fun k => internal o I i j x a k ∧ extra x a k (K k)
  have hne : ∀ k ∈ S, k ≠ a := fun k hk e => hS (e ▸ hk)
  have eh : E.card ≤ J.card * (J.card * 4) := by
    apply extra_count hi hj x a
    intro k hk
    obtain ⟨hs,hin,F,e,hf,ne,full,ef,eg⟩ := mem_filter.mp hk
    exact ⟨hne _ hs,K k,F,e,fun p hp hit => mem_filter.mpr ⟨grow k hs hp,hit⟩,
      hf,ne,full,ef,eg,hin _ eg⟩
  let A := contacts x a H ∪ E
  have ca : A.card ≤ m + 1 + m*(m*4) :=
    (card_union_le _ _).trans (Nat.add_le_add (collisions hi hj hx H) eh)
  let f := fun k => rate (clockSampling d τ ht.le hu) (transcript (K k) (ρ k) (C k))
    (children x a k) + τ^3
  have aux : ∀ k ∈ S, f k ≤ (if k ∈ A then 2*τ else 0) +
      (if k ∈ I then 2*τ^3 else 0) := by
    intro k hk
    have u := rate_upper ht hu (K k) (ρ k) (C k) (pos k hk) (children x a k)
    unfold f
    by_cases ka : k ∈ A
    · rw [ite_eq_left ka]
      have u1 := u.trans (pow_le_of_le_one ht.le hu
        (card_pos.mpr (sdiff_nonempty.mpr (incomplete k hk))).ne')
      have u2 := pow_le_of_le_one ht.le hu (by decide : 3 ≠ 0)
      split <;> linarith [pow_nonneg ht.le 3]
    have dis : Disjoint (children x a k) (K k) := by
      by_contra nd
      apply ka
      exact mem_union.mpr (.inl (mem_filter.mpr ⟨by simp [hne k hk],
        fun g => nd (disjoint_of_subset_right (grow k hk) g)⟩))
    have out : ¬internal o I i j x a k := by
      intro hin
      have e := ((bad k hk).resolve_left (not_not.mpr hin)).resolve_left (not_not.mpr dis)
      exact ka (mem_union.mpr (.inr (mem_filter.mpr ⟨hk,hin,e⟩)))
    rw [sdiff_eq_self_of_disjoint dis,children_card x (hne k hk)] at u
    rw [ite_eq_right ka,ite_eq_left (outside_bound hi hj hx (hne k hk) out)]
    linarith
  apply (sum_le_sum aux).trans
  rw [sum_add_distrib,← sum_filter,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  have ca' : (S.filter fun k => k ∈ A).card ≤ m + 1 + m*(m*4) :=
    (card_le_card (show S.filter (fun k => k ∈ A) ⊆ A from fun k hk => (mem_filter.mp hk).2)).trans ca
  have ci : (S.filter fun k => k ∈ I).card ≤ I.card := card_le_card fun k hk => (mem_filter.mp hk).2
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast ca') (by positivity)
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast ci) (by positivity)

/-- Complete squares among old labels are unrestricted. A square
meeting a new label must already be on the discovered list. -/
def accounted (old K : Finset (Edge d)) (found : Finset (Finset (Edge d))) :=
  ∀ F, isSquare F → F ⊆ K → F ⊆ old ∨ F ∈ found

theorem account_roots (hi : i ∈ I) (hj : j ∈ I) (ne : i ≠ j)
    {K : Finset (Edge d)} (hk : clean o I i j K) (ci : side o i ∉ K) (cj : side o j ∉ K) :
    accounted K (K ∪ roots o i j) ∅ := by
  intro F hf sub
  have a : side o i ∉ F :=
    fun h => (mem_union.mp (sub h)).elim ci (no_spoke ne o _)
  have b : side o j ∉ F :=
    fun h => (mem_union.mp (sub h)).elim cj (no_spoke ne o _)
  have dis := no_new_square hi hj ne hk hf a b sub
  exact .inl fun e he => (mem_union.mp (sub he)).resolve_right (disjoint_left.mp dis he)

theorem account_safe {K old : Finset (Edge d)} {found : Finset (Finset (Edge d))}
    (h : accounted old K found) (safe : ¬ extra x a k K) :
    accounted old (K ∪ children x a k) (insert (square x a k) found) := by
  intro F hf sub
  by_cases orig : F ⊆ K
  · exact (h _ hf orig).imp_right (fun z => mem_insert_of_mem z)
  by_cases eq : F = square x a k
  · exact .inr (mem_insert.mpr (.inl eq))
  obtain ⟨e,ef,en⟩ := not_subset.mp orig
  have full : F ⊆ K ∪ square x a k :=
    sub.trans (union_subset_union Subset.rfl (subset_insert _ _))
  exact False.elim (safe ⟨F,e,hf,eq,full,ef,(mem_union.mp (sub ef)).resolve_left en⟩)

theorem pending_incomplete {K old : Finset (Edge d)} {found : Finset (Finset (Edge d))}
    (h : accounted old K found) (hk : k ≠ a) (registered : side x a ∈ K)
    (newLabel : side x a ∉ old) (pending : square x a k ∉ found) :
    ¬children x a k ⊆ K := by
  intro sub
  have hs : square x a k ⊆ K := insert_subset_iff.mpr ⟨registered,sub⟩
  have hf : isSquare (square x a k) := ⟨x,a,k,hk,rfl⟩
  exact newLabel (((h _ hf hs).resolve_right pending) (mem_insert_self _ _))

end Response.Cube
