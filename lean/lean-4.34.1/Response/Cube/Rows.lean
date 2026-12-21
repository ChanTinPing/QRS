module

public import Response.Cube.Geometry
public import Response.Cube.Comparison
@[expose] public section

open Finset
namespace Response.Cube
variable {d : ℕ} {x : Vertex d} {i k l : Fin d}

def children (x : Vertex d) (i k : Fin d) : Finset (Edge d) :=
  {side x k,side (flip x i) k,side (flip x k) i}

theorem same_axis {x y : Vertex d} (h : side x i = side y k) : i = k :=
  congrArg (fun e : Edge d => e.val.1) h

theorem side_at {x y : Vertex d} (ne : k ≠ i) (h : side x i = side y i) : x k = y k := by
  have e := congrArg (fun e : Edge d => e.val.2 k) h
  simpa [side,ne] using e

theorem distinct_shift (x : Vertex d) (ne : k ≠ i) :
    side (flip x k) i ≠ side x i :=
  fun h => flip_neq x k (side_at ne h)

theorem children_card (x : Vertex d) (ne : k ≠ i) :
    (children x i k).card = 3 := by
  have e : side (flip x i) k ≠ side (flip x k) i := fun h => ne (same_axis h)
  have f : side x k ≠ side (flip x k) i := fun h => ne (same_axis h)
  simp [children,e,f,(distinct_shift x ne.symm).symm]

theorem children_avoid (x : Vertex d) (ne : k ≠ i) :
    side x i ∉ children x i k := by
  have a : side x i ≠ side x k := fun h => ne (same_axis h).symm
  have b : side x i ≠ side (flip x i) k := fun h => ne (same_axis h).symm
  simp [children,a,b,(distinct_shift x ne).symm]

theorem unique_direction {e : Edge d} (ki : k ≠ i) (li : l ≠ i)
    (hk : e ∈ children x i k) (hl : e ∈ children x i l) : k = l := by
  simp only [children,mem_insert,mem_singleton] at hk hl
  rcases hk with rfl|rfl|rfl
  · rcases hl with h|h|h
    · exact same_axis h
    · exact same_axis h
    · exact False.elim (ki (same_axis h))
  · rcases hl with h|h|h
    · exact same_axis h
    · exact same_axis h
    · exact False.elim (ki (same_axis h))
  · rcases hl with h|h|h
    · exact False.elim (li (same_axis h).symm)
    · exact False.elim (li (same_axis h).symm)
    · by_contra kl
      have eq := side_at ki h
      exact flip_neq x k (eq.trans (by simp [flip,kl]))

/-- The proposal indices of a row whose children meet an arbitrary label set. -/
def contacts (x : Vertex d) (i : Fin d) (A : Finset (Edge d)) : Finset (Fin d) :=
  (univ.erase i).filter (fun k => ¬Disjoint (children x i k) A)

theorem contacts_le (x : Vertex d) (i : Fin d) (A : Finset (Edge d)) :
    (contacts x i A).card ≤ A.card := by
  let touched := fun e : Edge d => (univ.erase i).filter fun k => e ∈ children x i k
  have h : ∀ e, (touched e).card ≤ 1 := by
    intro e
    apply card_le_one.mpr
    intro k hk l hl
    exact unique_direction (mem_erase.mp (mem_filter.mp hk).1).1
      (mem_erase.mp (mem_filter.mp hl).1).1 (mem_filter.mp hk).2 (mem_filter.mp hl).2
  have sub : contacts x i A ⊆ A.biUnion touched := by
    intro k hk
    obtain ⟨h1,h2⟩ := mem_filter.mp hk
    obtain ⟨e,he,hA⟩ := not_disjoint_iff.mp h2
    exact mem_biUnion.mpr ⟨e,hA,mem_filter.mpr ⟨h1,he⟩⟩
  exact (card_le_card sub).trans (card_biUnion_le.trans
    ((sum_le_sum (s:=A) fun e _ => h e).trans_eq (by simp)))

abbrev Row (d : ℕ) := Vertex d × Fin d
def triple (r : Row d) (l : Fin d) := children r.1 r.2 l

def tracked (R : Finset (Row d)) (K W : Finset (Edge d)) :=
  R.biUnion fun r => (contacts r.1 r.2 W).image fun l => triple r l \ K

theorem tracked_card (R : Finset (Row d)) (K W : Finset (Edge d)) :
    (tracked R K W).card ≤ R.card * W.card := by
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _ ∈ R, W.card := sum_le_sum fun r _ =>
      card_image_le.trans (contacts_le r.1 r.2 W)
    _ = _ := by simp

/-- The active set in the kth test may be different at every test.
H records the final locally relevant positives. The exceptions E r cover
disjoint-support positives. Each exceptional direction is stored once. -/
def affected (x : Vertex d) (i : Fin d) (R : Finset (Row d))
    (H : Finset (Edge d)) (E : Row d → Finset (Fin d)) :=
  R.biUnion fun r => (contacts r.1 r.2 H ∪ E r).biUnion fun l => contacts x i (triple r l)

theorem affected_card (x : Vertex d) (i : Fin d) (R : Finset (Row d))
    (H : Finset (Edge d)) (E : Row d → Finset (Fin d))
    (he : ∀ r ∈ R, (E r).card ≤ 1) :
    (affected x i R H E).card ≤ R.card * ((H.card + 1) * 3) := by
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _ ∈ R, (H.card + 1) * 3 := by
      apply sum_le_sum
      intro r hr
      apply card_biUnion_le.trans
      calc
        _ ≤ ∑ _ ∈ contacts r.1 r.2 H ∪ E r, 3 := by
          apply sum_le_sum
          intro l _
          apply (contacts_le x i _).trans
          unfold triple children
          exact (card_insert_le _ _).trans (Nat.add_le_add_right
            ((card_insert_le _ _).trans (by simp)) _)
        _ = (contacts r.1 r.2 H ∪ E r).card * 3 := by simp
        _ ≤ _ := Nat.mul_le_mul_right 3 ((card_union_le _ _).trans
          (Nat.add_le_add (contacts_le _ _ H) (he r hr)))
    _ = _ := by simp

theorem affected_of_contains (ki : k ≠ i)
    {r : Row d} {R : Finset (Row d)} {H K : Finset (Edge d)}
    {E : Row d → Finset (Fin d)} (hr : r ∈ R) (hl : l ≠ r.2)
    (h : ¬Disjoint (triple r l) (children x i k))
    (hsub : triple r l \ K ⊆ children x i k) (hne : triple r l ≠ children x i k)
    (hlocal : ¬Disjoint (triple r l) K → ¬Disjoint (triple r l) H ∨ l ∈ E r) :
    k ∈ affected x i R H E := by
  have hit : ¬Disjoint (triple r l) K := by
    intro hdis
    rw [sdiff_eq_self_of_disjoint hdis] at hsub
    apply hne
    apply eq_of_subset_of_card_le hsub
    rw [children_card x ki, show (triple r l).card = 3 from children_card r.1 hl]
  apply mem_biUnion.mpr
  refine ⟨r,hr,mem_biUnion.mpr ⟨l,?_,?_⟩⟩
  · apply mem_union.mpr
    exact (hlocal hit).imp_left fun h1 => mem_filter.mpr ⟨by simp [hl],h1⟩
  · exact mem_filter.mpr ⟨by simp [ki],fun d => h d.symm⟩

open scoped Classical

theorem negative_cost {τ : ℝ} (ht : 0 ≤ τ) (hu : τ ≤ 1)
    (W : Finset (Edge d)) (C : Finset (Finset (Edge d))) (m : ℕ)
    (hm : (C.filter (fun U => ¬ Disjoint U W)).card ≤ m)
    (hc : ∀ U ∈ C, ¬Disjoint U W → ¬U ⊆ W) :
    contact τ C W ≤ m * τ := by
  calc
    _ ≤ ∑ _ ∈ C.filter (fun U => ¬ Disjoint U W), τ := by
      apply sum_le_sum
      intro U hU
      have ne := hc U (mem_filter.mp hU).1 (mem_filter.mp hU).2
      exact pow_le_of_le_one ht hu (card_pos.mpr (sdiff_nonempty.mpr ne)).ne'
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) ht

/-- One full row of safe tests. All laws and constraints are indexed by
the current proposal. The sum bound therefore applies to the evolving
transcript, with no assumption that successive answers are independent. -/
theorem row_error {τ : ℝ} (ht : 0 ≤ τ) (hu : τ ≤ 1)
    (x : Vertex d) (i : Fin d) (S : Finset (Fin d)) (hS : i ∉ S)
    (R : Finset (Row d)) (H : Finset (Edge d)) (E : Row d → Finset (Fin d))
    (he : ∀ r ∈ R, (E r).card ≤ 1)
    (K U : Fin d → Finset (Edge d)) (C : Fin d → Finset (Finset (Edge d)))
    (P : Fin d → Law (Edge d))
    (law : ∀ k ∈ S, Bits τ (U k) (P k))
    (hw : ∀ k ∈ S, children x i k ⊆ U k)
    (hc : ∀ k ∈ S, ∀ V ∈ C k, V ⊆ U k)
    (hp : ∀ k ∈ S, 0 < P k (negative (C k)))
    (history : ∀ k ∈ S, ∀ V ∈ C k, ¬Disjoint V (children x i k) →
      ∃ r ∈ R, ∃ l, l ≠ r.2 ∧ V = triple r l \ K k ∧ triple r l ≠ children x i k ∧
        (¬Disjoint (triple r l) (K k) → ¬Disjoint (triple r l) H ∨ l ∈ E r)) :
    ∑ k ∈ S, |actual (P k) (C k) (children x i k) - τ^3| ≤
      S.card * ((R.card:ℝ) * 3 * τ^4) + (R.card:ℝ) * ((H.card + (1:ℝ)) * 3) * τ^3 := by
  let bad := affected x i R H E
  let f := fun k => |actual (P k) (C k) (children x i k) - τ^3|
  have step : ∀ k ∈ S, f k ≤ (R.card:ℝ)*3*τ^4 + (if k ∈ bad then τ^3 else 0) := by
    intro k hk
    have ki : k ≠ i := fun e => hS (e ▸ hk)
    have eq := children_card x ki
    by_cases b : k ∈ bad
    · rw [ite_eq_left b]
      have l : 0 ≤ actual (P k) (C k) (children x i k) :=
        div_nonneg (law_nonneg (law k hk) ht hu _) (hp k hk).le
      have u := (negative_tests (law k hk) ht hu _ (hw k hk) _ (hc k hk) (hp k hk)).2
      rw [eq] at u
      unfold f actual
      unfold actual at l
      rw [abs_of_nonpos (sub_nonpos.mpr u)]
      linarith [show 0 ≤ (R.card:ℝ)*3*τ^4 by positivity]
    rw [ite_eq_right b,add_zero]
    have info : ∀ V ∈ C k, ¬Disjoint V (children x i k) →
        V ∈ tracked R (K k) (children x i k) ∧ ¬ V ⊆ children x i k := by
      intro V hv hd
      obtain ⟨r,hr,l,hl,rfl,hne,locality⟩ := history k hk V hv hd
      have nd : ¬Disjoint (triple r l) (children x i k) :=
        fun g => hd (disjoint_of_subset_left sdiff_subset g)
      refine ⟨mem_biUnion.mpr ⟨r,hr,mem_image.mpr ⟨l,?_,rfl⟩⟩,
        fun h => b (affected_of_contains ki hr hl nd h hne locality)⟩
      exact mem_filter.mpr ⟨by simp [hl],nd⟩
    have sz : ((C k).filter fun V => ¬Disjoint V (children x i k)).card ≤ R.card * 3 := by
      apply le_trans _ (show (tracked R (K k) (children x i k)).card ≤ R.card * 3 by
        simpa [eq] using tracked_card R (K k) (children x i k))
      exact card_le_card fun V hv => (info V (mem_filter.mp hv).1 (mem_filter.mp hv).2).1
    have bound := negative_cost ht hu _ _ _ sz (fun V hv hd => (info V hv hd).2)
    have c := cost (law k hk) ht hu _ (hw k hk) _ (hc k hk) (hp k hk)
    rw [eq] at c
    exact c.trans ((mul_le_mul_of_nonneg_left bound (pow_nonneg ht 3)).trans_eq (by push_cast; ring))
  apply (sum_le_sum step).trans
  rw [sum_add_distrib, sum_const,nsmul_eq_mul,← sum_filter,sum_const,nsmul_eq_mul]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have m : (S.filter fun k => k ∈ bad).card ≤ R.card * ((H.card+1)*3) :=
    (card_le_card (show (S.filter fun k => k ∈ bad) ⊆ bad from
      fun k hk => (mem_filter.mp hk).2)).trans (affected_card x i R H E he)
  exact_mod_cast m

end Response.Cube
