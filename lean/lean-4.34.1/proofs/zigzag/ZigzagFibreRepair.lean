module

public import Response.Zigzag.Conditional
@[expose] public section

/-!
# One step of the actual graph reconstruction

The reconstruction conditions on the full observed family and the edges
already revealed. The branch in which the next edge is present is counted
by removing that edge while testing the observation with it restored.
-/

noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Finset
open scoped Classical
open Residue (fibre tally)

variable {n b : ℕ} {e : Fin n × Fin n}

/-- Graphs in the actual observation fibre that agree with the revealed edges. -/
def completions (Y : Finset (Label n b)) (present absent : ER.Edges n) : Finset (Graph n) :=
  (fibre Y).filter fun G => present ⊆ G.val ∧ Disjoint G.val absent

theorem mem_completions {Y : Finset (Label n b)} {present absent : ER.Edges n} {G : Graph n} :
    G ∈ completions Y present absent ↔ seen G b = Y ∧ present ⊆ G.val ∧ Disjoint G.val absent := by
  simp [completions, fibre]

private def edgeOn (he : e ∈ ER.pairs n) (G : Graph n) : Graph n :=
  ⟨insert e G.val, mem_powerset.mpr (insert_subset_iff.mpr ⟨he, mem_powerset.mp G.property⟩)⟩

/-- A completion in the branch where the next edge is absent. -/
def miss (Y : Finset (Label n b)) (present absent : ER.Edges n) (e : Fin n × Fin n) :=
  (completions Y present absent).filter fun G => e ∉ G.val

/-- A completion in the branch where the next edge is present. -/
def hit (Y : Finset (Label n b)) (present absent : ER.Edges n) (e : Fin n × Fin n) :=
  (completions Y present absent).filter fun G => e ∈ G.val

/-- Completions with the next edge absent, tested after adding that edge back. -/
def relaxed (Y : Finset (Label n b)) (present absent : ER.Edges n)
    (he : e ∈ ER.pairs n) : Finset (Graph n) :=
  univ.filter fun G => e ∉ G.val ∧ edgeOn he G ∈ completions Y present absent

/-- Relaxed completions where the edge cannot remain absent. -/
def danger (Y : Finset (Label n b)) (present absent : ER.Edges n) (he : e ∈ ER.pairs n) :=
  relaxed Y present absent he \ miss Y present absent e

private theorem clear_edgeOn (he : e ∈ ER.pairs n) {G : Graph n} (hg : e ∉ G.val) :
    cleared {e} (edgeOn he G) = G := by
  apply Subtype.ext
  change insert e G.val \ {e} = G.val
  ext x
  by_cases hx : x = e
  · subst x
    simp [hg]
  · simp [hx]

private theorem edgeOn_clear (he : e ∈ ER.pairs n) {G : Graph n} (hg : e ∈ G.val) :
    edgeOn he (cleared {e} G) = G := by
  apply Subtype.ext
  change insert e (G.val \ {e}) = G.val
  ext x
  by_cases hx : x = e
  · subst x
    simp [hg]
  · simp [hx]

theorem relaxed_card (Y : Finset (Label n b)) (present absent : ER.Edges n)
    (he : e ∈ ER.pairs n) :
    (relaxed Y present absent he).card = (hit Y present absent e).card := by
  refine card_bij (fun G _ => edgeOn he G) ?_ ?_ ?_
  · intro G hG
    exact mem_filter.mpr ⟨(mem_filter.mp hG).2.2, mem_insert_self _ _⟩
  · intro G hG H hH h
    have hG' := (mem_filter.mp hG).2.1
    have hH' := (mem_filter.mp hH).2.1
    exact (clear_edgeOn he hG').symm.trans ((congrArg (cleared {e}) h).trans (clear_edgeOn he hH'))
  · intro G hG
    have h := edgeOn_clear he (mem_filter.mp hG).2
    exact ⟨cleared {e} G, mem_filter.mpr ⟨mem_univ _,
      fun hp => (mem_sdiff.mp hp).2 (mem_singleton_self e), h.symm ▸ (mem_filter.mp hG).1⟩, h⟩

theorem miss_subset_relaxed (Y : Finset (Label n b)) (present absent : ER.Edges n)
    (he : e ∈ ER.pairs n) (hA : e ∉ absent) (hY : e ∉ Zigzag.holes Y) :
    miss Y present absent e ⊆ relaxed Y present absent he := by
  intro G hG
  obtain ⟨h, hg⟩ := mem_filter.mp hG
  obtain ⟨hobs, hpresent, habsent⟩ := mem_completions.mp h
  have ho : seen (edgeOn he G) b = Y :=
    Residue.restore (disjoint_singleton_left.mpr hY) _ (by rw [clear_edgeOn he hg, hobs])
  refine mem_filter.mpr ⟨mem_univ _, hg, mem_completions.mpr ⟨ho, hpresent.trans (subset_insert _ _), ?_⟩⟩
  exact disjoint_insert_left.mpr ⟨hA, habsent⟩

theorem count_decompose (Y : Finset (Label n b)) (present absent : ER.Edges n)
    (he : e ∈ ER.pairs n) (hA : e ∉ absent) (hY : e ∉ Zigzag.holes Y) :
    (completions Y present absent).card + (danger Y present absent he).card =
      2 * (relaxed Y present absent he).card := by
  have hsplit : (hit Y present absent e).card + (miss Y present absent e).card =
      (completions Y present absent).card :=
    card_filter_add_card_filter_not (s := completions Y present absent) (fun G => e ∈ G.val)
  have hcut : (danger Y present absent he).card + (miss Y present absent e).card =
      (relaxed Y present absent he).card :=
    card_sdiff_add_card_eq_card (miss_subset_relaxed Y present absent he hA hY)
  rw [← relaxed_card Y present absent he] at hsplit
  omega

/-- The hazard is measured in precisely the relaxed fibre of this decision. -/
def eta (Y : Finset (Label n b)) (present absent : ER.Edges n) (he : e ∈ ER.pairs n) : ℝ :=
  (danger Y present absent he).card / (relaxed Y present absent he).card

/-- The conditional threshold in the actual uniform graph, with no product
assumption on the observation fibre. -/
theorem conditional_threshold (Y : Finset (Label n b)) (present absent : ER.Edges n)
    (he : e ∈ ER.pairs n) (hA : e ∉ absent) (hY : e ∉ Zigzag.holes Y)
    (h : (completions Y present absent).Nonempty) :
    (hit Y present absent e).card / ((completions Y present absent).card : ℝ) =
      1 / (2 - eta Y present absent he) := by
  have hP : (0 : ℝ) < (completions Y present absent).card := by exact_mod_cast card_pos.mpr h
  have hsum : ((completions Y present absent).card : ℝ) + (danger Y present absent he).card =
      2 * (relaxed Y present absent he).card := by
    exact_mod_cast count_decompose Y present absent he hA hY
  have hR : (0 : ℝ) < (relaxed Y present absent he).card := by
    linarith only [hsum, hP, Nat.cast_nonneg (α := ℝ) (danger Y present absent he).card]
  have hd : 2 - eta Y present absent he =
      (completions Y present absent).card / ((relaxed Y present absent he).card : ℝ) := by
    unfold eta
    field_simp [hR.ne']
    linarith only [hsum]
  rw [hd, one_div_div, relaxed_card Y present absent he]

private theorem clear_edgeOn_comm (he : e ∈ ER.pairs n) {R : ER.Edges n} (heR : e ∉ R)
    (G : Graph n) : cleared R (edgeOn he G) = edgeOn he (cleared R G) := by
  apply Subtype.ext
  change insert e G.val \ R = insert e (G.val \ R)
  ext x
  by_cases hx : x = e
  · subst x
    simp [heR]
  · simp [hx]

private theorem completions_restore {Y : Finset (Label n b)} {present absent R : ER.Edges n}
    (hH : Disjoint R (Zigzag.holes Y)) (hA : Disjoint R absent) {G : Graph n}
    (h : cleared R G ∈ completions Y present absent) : G ∈ completions Y present absent := by
  obtain ⟨hobs, hP, hG⟩ := mem_completions.mp h
  refine mem_completions.mpr ⟨Residue.restore hH G hobs, hP.trans sdiff_subset, ?_⟩
  exact disjoint_left.mpr fun x hx hxA => disjoint_left.mp hG
    (mem_sdiff.mpr ⟨hx, fun hxR => disjoint_left.mp hA hxR hxA⟩) hxA

/-- In the relaxed fibre, absence of any set of unrevealed free edges costs
at most its product probability. The labels are still tested exactly. -/
theorem relaxed_absence (Y : Finset (Label n b)) (present absent R : ER.Edges n)
    (he : e ∈ ER.pairs n) (hR : R ⊆ ER.pairs n) (heR : e ∉ R)
    (hH : Disjoint R (Zigzag.holes Y)) (hA : Disjoint R absent) :
    tally (relaxed Y present absent he) (fun G => Disjoint G.val R) ≤
      (relaxed Y present absent he).card / (2 : ℝ)^R.card := by
  let Ω := relaxed Y present absent he
  have hrestore (G : Graph n) (hG : cleared R G ∈ Ω) : G ∈ Ω := by
    obtain ⟨hm, hp⟩ := (mem_filter.mp hG).2
    refine mem_filter.mpr ⟨mem_univ _, fun hg => hm (mem_sdiff.mpr ⟨hg, heR⟩), ?_⟩
    apply completions_restore hH hA
    rw [clear_edgeOn_comm he heR]
    exact hp
  have hclear : (∑ G : Graph n, if cleared R G ∈ Ω then (1 : ℝ) else 0) =
      2^R.card * tally Ω (fun G => Disjoint G.val R) := by
    rw [cleared_sum R hR (fun G => if G ∈ Ω then (1 : ℝ) else 0)]
    simp only [← sum_filter, sum_const, nsmul_eq_mul, mul_one, tally]
    congr 3
    ext G
    simp only [mem_filter, mem_univ, true_and, and_comm]
  change tally Ω _ ≤ (Ω.card : ℝ) / (2 : ℝ)^R.card
  rw [le_div_iff₀' (by positivity), ← hclear]
  have hs : (∑ G : Graph n, if G ∈ Ω then (1 : ℝ) else 0) = Ω.card := by
    simp only [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext G
    simp only [mem_filter, mem_univ, true_and]
  rw [← hs]
  refine sum_le_sum fun G _ => ?_
  by_cases hG : cleared R G ∈ Ω
  · simp only [ite_eq_left hG, ite_eq_left (hrestore G hG), le_refl]
  · rw [ite_eq_right hG]
    split <;> norm_num

/-- An extra label that can appear when the next edge is absent must
contain that edge and avoid every previously revealed present edge. -/
def candidates (Y : Finset (Label n b)) (present : ER.Edges n) (e : Fin n × Fin n) :=
  univ.filter fun B : Label n b => B ∉ Y ∧ e ∈ inside B.val ∧ Disjoint present (inside B.val)

/-- The still unrevealed edges whose absence would complete the extra label. -/
def required (Y : Finset (Label n b)) (absent : ER.Edges n) (e : Fin n × Fin n)
    (B : Label n b) : ER.Edges n :=
  inside B.val \ (Zigzag.holes Y ∪ absent ∪ {e})

private theorem danger_witness {Y : Finset (Label n b)} {present absent : ER.Edges n}
    (he : e ∈ ER.pairs n) (hP : e ∉ present) {G : Graph n}
    (hG : G ∈ danger Y present absent he) :
    ∃ B ∈ candidates Y present e, Disjoint G.val (required Y absent e B) := by
  obtain ⟨hr, hm⟩ := mem_sdiff.mp hG
  obtain ⟨hne, hp⟩ := (mem_filter.mp hr).2
  obtain ⟨hobs, hpres, habs⟩ := mem_completions.mp hp
  have hpres' : present ⊆ G.val := by
    intro x hx
    rcases mem_insert.mp (hpres hx) with rfl|hxG
    · exact (hP hx).elim
    · exact hxG
  have hY : Y ⊆ seen G b := by
    intro B hB
    have hB' : B ∈ seen (edgeOn he G) b := hobs.symm ▸ hB
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hB').2.mono_left (subset_insert _ _)⟩
  have hnot : ¬seen G b ⊆ Y := by
    intro h
    exact hm (mem_filter.mpr ⟨mem_completions.mpr
      ⟨Subset.antisymm h hY, hpres', habs.mono_left (subset_insert _ _)⟩, hne⟩)
  obtain ⟨B, hB, hBY⟩ := not_subset.mp hnot
  have hB' := (mem_filter.mp hB).2
  have heB : e ∈ inside B.val := by
    by_contra hE
    have hh : B ∈ seen (edgeOn he G) b :=
      mem_filter.mpr ⟨mem_univ _, disjoint_insert_left.mpr ⟨hE, hB'⟩⟩
    exact hBY (hobs ▸ hh)
  exact ⟨B, mem_filter.mpr ⟨mem_univ _, hBY, heB, hB'.mono_left hpres'⟩, hB'.mono_right sdiff_subset⟩

/-- The one-step repair hazard is bounded by the sum of the completion
probabilities of the candidate extra labels. -/
theorem eta_le (Y : Finset (Label n b)) (present absent : ER.Edges n)
    (he : e ∈ ER.pairs n) (hP : e ∉ present) :
    eta Y present absent he ≤ ∑ B ∈ candidates Y present e, 1 / (2 : ℝ)^(required Y absent e B).card := by
  let Ω := relaxed Y present absent he
  let C := candidates Y present e
  let E (B : Label n b) := required Y absent e B
  have hlocal (B : Label n b) :
      tally Ω (fun G => Disjoint G.val (E B)) ≤ Ω.card / (2 : ℝ)^(E B).card := by
    refine relaxed_absence Y present absent (E B) he (sdiff_subset.trans (inside_subset _)) ?_ ?_ ?_
    · exact fun h => (mem_sdiff.mp h).2 (mem_union_right _ (mem_singleton_self e))
    · exact disjoint_left.mpr fun _ h hH => (mem_sdiff.mp h).2 (mem_union_left _ (mem_union_left _ hH))
    · exact disjoint_left.mpr fun _ h hA => (mem_sdiff.mp h).2 (mem_union_left _ (mem_union_right _ hA))
  have hcard : ((danger Y present absent he).card : ℝ) =
      tally Ω (fun G => G ∈ danger Y present absent he) := by
    unfold tally
    congr 2
    ext G
    rw [@Finset.mem_filter (Graph n) (fun G => G ∈ danger Y present absent he)
      (fun _ => Classical.propDecidable _) Ω G]
    exact ⟨fun hG => ⟨(mem_sdiff.mp hG).1, hG⟩, And.right⟩
  have hcount : ((danger Y present absent he).card : ℝ) ≤
      ∑ B ∈ C, Ω.card / (2 : ℝ)^(E B).card := by
    rw [hcard]
    exact (Residue.tally_le Ω (fun _ _ hG => danger_witness he hP hG)).trans
      (Residue.unions Ω C (fun B G => Disjoint G.val (E B)) _ (fun B _ => hlocal B))
  change (danger Y present absent he).card / (Ω.card : ℝ) ≤
    ∑ B ∈ C, 1 / (2 : ℝ)^(E B).card
  by_cases hz : (Ω.card : ℝ) = 0
  · rw [hz, div_zero]
    exact sum_nonneg fun B _ => by positivity
  · apply (div_le_iff₀ (lt_of_le_of_ne (by positivity) (Ne.symm hz))).mpr
    rw [mul_comm, mul_sum]
    simpa only [mul_one_div] using hcount

/-- Conditional on a fresh fair-coin edge being absent, the probability of
adding it in the common-uniform reconstruction is bounded by the same
candidate sum. The exact length of the added interval is the true graph
threshold minus one half, normalized by the absent half. -/
theorem repair_extra_probability_le (Y : Finset (Label n b)) (present absent : ER.Edges n)
    (he : e ∈ ER.pairs n) (hP : e ∉ present) (hA : e ∉ absent) (hY : e ∉ Zigzag.holes Y)
    (h : (completions Y present absent).Nonempty) :
    0 ≤ 2 * ((hit Y present absent e).card / ((completions Y present absent).card : ℝ) - 1/2) ∧
      2 * ((hit Y present absent e).card / ((completions Y present absent).card : ℝ) - 1/2) ≤
        ∑ B ∈ candidates Y present e, 1 / (2 : ℝ)^(required Y absent e B).card := by
  let a := eta Y present absent he
  have ha : 0 ≤ a := div_nonneg (by positivity) (by positivity)
  have ha' : a ≤ 1 := by
    change (danger Y present absent he).card / ((relaxed Y present absent he).card : ℝ) ≤ 1
    by_cases hz : ((relaxed Y present absent he).card : ℝ) = 0
    · rw [hz, div_zero]
      exact zero_le_one
    · exact (div_le_one (lt_of_le_of_ne (by positivity) (Ne.symm hz))).mpr
        (Nat.cast_le.mpr (card_le_card sdiff_subset))
  have hd : 0 < 2 - a := by linarith only [ha']
  rw [conditional_threshold Y present absent he hA hY h]
  change 0 ≤ 2 * (1 / (2 - a) - 1/2) ∧ 2 * (1 / (2 - a) - 1/2) ≤ _
  have heq : 2 * (1 / (2 - a) - 1/2) = a / (2 - a) := by
    field_simp [hd.ne']
    ring
  rw [heq]
  have hle : a / (2 - a) ≤ a := by
    apply (div_le_iff₀ hd).mpr
    nlinarith only [mul_nonneg ha (sub_nonneg.mpr ha')]
  exact ⟨div_nonneg ha hd.le, hle.trans (eta_le Y present absent he hP)⟩

end Response.Zigzag.Replica.FibreRepair
