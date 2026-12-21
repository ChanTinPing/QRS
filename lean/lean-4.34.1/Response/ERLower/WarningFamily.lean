module

public import Response.ERLower.WarningPairs
@[expose] public section

/-! The pair count only needs plentiful true extensions, not their
particular choice of centring. In particular the forward family can be
balanced against the uniform *input lists*. -/
open Finset Equiv Real Response.ER Response.ER.Profile Response.ER.Warning Response.Regular
open scoped Classical
noncomputable section
namespace Response.ERLower

theorem bound_pairs_family {S V C : Type} [Fintype S] [Fintype V] [Fintype C]
    (G : Net S V) {bad : Finset S} {g r b : ℕ} (hg : 0 < g)
    (hs : G.locallySparse bad g)
    (u : Finset (S → Option C)) (s : Finset ((S → Option C) × (S → Option C)))
    (w : Finset ((V → C) × (V → C))) (F : (S → Option C) → Finset (V → C))
    (hvalid : ∀ m ∈ u, ∃ h, G.Valid m h)
    (hfew : ∀ m ∈ u, (G.exceptional m).card ≤ r)
    (hlarge : ∀ m ∈ u, 2^b ≤ 2*(F m).card)
    (hadm : ∀ m ∈ u, ∀ a ∈ F m, G.admissible m a)
    (ha : ∀ p ∈ s, p.1 ∈ u ∧ p.2 ∈ u)
    (hw : ∀ p ∈ s, ∀ a ∈ F p.1, ∀ d ∈ F p.2, (a,d) ∈ w)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    (s.card : ℝ) * (2^b * t^r)^2 ≤
      w.card * (2 * ((t+1)^Fintype.card V * 2^(bad.card + Fintype.card S / g)))^2 := by
  have hl : ∀ m ∈ u, (2^b+1)/2 ≤ (F m).card := fun m hm => by
    have h := hlarge m hm
    omega
  let J := fun a => u.filter (fun m => a ∈ F m)
  let M := univ.sup (fun a => (J a).card)
  have hM : (M:ℝ) * t^r ≤ (t+1)^Fintype.card V * 2^(bad.card + Fintype.card S / g) := by
    by_cases hn : (univ : Finset (V → C)).Nonempty
    · obtain ⟨a,_,he⟩ := exists_mem_eq_sup _ hn (fun a => (J a).card)
      unfold M
      rw [he]
      apply G.multiplicity hg hs _ a _ _ _ ht ht'
      · intro m hm
        exact hvalid m (mem_filter.mp hm).1
      · intro m hm
        exact (hadm m (mem_filter.mp hm).1 a (mem_filter.mp hm).2).1
      · exact fun m hm => hfew _ (mem_filter.mp hm).1
    simp [M,not_nonempty_iff_eq_empty.mp hn]
    positivity
  apply Balance.rescale (pow_nonneg ht.le r) hM
  apply Balance.pair_count s w u F ha hl hw
  intro a
  refine le_trans ?_ (le_sup (f := fun x => (J x).card) (mem_univ a))
  apply card_le_card
  intro m hm
  simpa only [J,mem_filter] using hm

variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C] {m : ℕ}

omit [Fintype V] [DecidableEq V] in
theorem admissible_conflicts {k : ℕ} (w : Slots m → V) (e : Perm (Slots m))
    (a : Slots m → Option (Fin k)) (c : V → Fin k)
    (hab : (Warning.network w e).admissible a c) :
    Delay.conflicts (read (w ∘ e)) c ⊆ Warning.defects w e a := by
  intro i hi
  have hn : (Warning.network w e).dst (e (i,false)) = w (e (i,true)) := by
    simp [Net.dst,Warning.network,Warning.mate]
  have he := (mem_filter.mp hi).2
  have hh := hab.2 (e (i,false)) (by rw [hn]; exact he)
  rw [hn] at hh
  exact mem_filter.mpr ⟨mem_univ _,hh⟩

omit [DecidableEq V] in
/-- Same actual uniform pairing and same multiplicity cap, but any
plentiful admissible extension family may supply the lower count. -/
theorem warning_pairs_transfer_family
    (w : Slots m → V) (W : Finset (V → C × C))
    (u : Perm (Slots m) → Finset (Slots m → Option C))
    (pairs : Perm (Slots m) →
      Finset ((Slots m → Option C) × (Slots m → Option C)))
    (bad : Perm (Slots m) → Finset (Slots m))
    (S : Perm (Slots m) → (Slots m → Option C) → Finset (V → C))
    (R : ℝ) {g b r B : ℕ} (hg : 0 < g)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (hbad : ∀ e, (pairs e).Nonempty → (bad e).card ≤ B)
    (hsparse : ∀ e, (pairs e).Nonempty → (Warning.network w e).locallySparse (bad e) g)
    (hvalid : ∀ e a, a ∈ u e → ∃ h,(Warning.network w e).Valid a h)
    (hfew : ∀ e a, a ∈ u e → ((Warning.network w e).exceptional a).card ≤ r)
    (hlarge : ∀ e a, a ∈ u e → 2^b ≤ 2*(S e a).card)
    (hadm : ∀ e a, a ∈ u e → ∀ c ∈ S e a, (Warning.network w e).admissible a c)
    (hpair : ∀ e q, q ∈ pairs e → q.1 ∈ u e ∧ q.2 ∈ u e)
    (hout : ∀ e q, q ∈ pairs e → ∀ a ∈ S e q.1, ∀ b ∈ S e q.2,
        packPair V C (a,b) ∈ admissiblePairs w W R e) :
    mean (permWeight m) (fun e => ((pairs e).card : ℝ)) * ((2 : ℝ)^b * t^r)^2 ≤
      pairCount w W R * (2 * ((t+1)^Fintype.card V * 2^(B + Fintype.card (Slots m) / g)))^2 := by
  let F : ℝ := (2^b * t^r)^2
  let J : ℝ := (2 * ((t+1)^Fintype.card V * 2^(B+Fintype.card (Slots m)/g)))^2
  have hpoint (e : Perm (Slots m)) :
      ((pairs e).card : ℝ) * F ≤ ((admissiblePairs w W R e).card : ℝ) * J := by
    rcases (pairs e).eq_empty_or_nonempty with hz|hz
    · simp only [hz,card_empty,Nat.cast_zero,zero_mul]
      exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    let U := (admissiblePairs w W R e).map ((packPair V C).symm.toEmbedding)
    have hU : ∀ q ∈ pairs e, ∀ a ∈ S e q.1, ∀ b ∈ S e q.2, (a,b) ∈ U := by
      intro q hq a ha b hb
      exact mem_map.mpr ⟨_,hout e q hq a ha b hb,(packPair V C).symm_apply_apply _⟩
    have h := bound_pairs_family (Warning.network w e) hg (hsparse e hz)
      (u e) (pairs e) U (S e) (hvalid e) (hfew e)
      (hlarge e) (hadm e) (hpair e) hU ht ht'
    rw [show U.card = (admissiblePairs w W R e).card by simp [U]] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    unfold J
    have hpow : (2:ℝ)^((bad e).card + Fintype.card (Slots m)/g) ≤
      2^(B + Fintype.card (Slots m)/g) :=
      pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right (hbad e hz) _)
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by positivity)) (by norm_num)) 2
  change mean (permWeight m) (fun e => ((pairs e).card : ℝ)) * F ≤
    pairCount w W R * J
  rw [pairCount_expectation]
  simp only [mean,sum_mul,mul_assoc]
  exact sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (hpoint e)
    ((Probe.uniform _).nonneg e))

end Response.ERLower

#print axioms Response.ERLower.warning_pairs_transfer_family
#print axioms Response.ERLower.admissible_conflicts
