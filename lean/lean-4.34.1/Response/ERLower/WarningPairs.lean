module

public import Response.ER.Realize
public import Response.ER.Fibre
public import Response.ER.ExtensionPairs
@[expose] public section

open Finset Equiv Real Response.ER Response.ER.Profile Response.ER.Warning Response.Regular
open scoped Classical
noncomputable section
namespace Response.ERLower

/-- Pair-valued assignments are equivalent to ordered pairs of assignments. -/
def packPair (V C : Type) : ((V → C) × (V → C)) ≃ (V → C × C) where
  toFun x v := (x.1 v,x.2 v)
  invFun x := (fun v => (x v).1,fun v => (x v).2)
  left_inv := by rintro ⟨a,b⟩; rfl
  right_inv x := by
    funext v
    exact Prod.eta _

variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C] {m : ℕ}

/-- The extensions are filtered on the *actual* permuted endpoint word. -/
def admissiblePairs (w : Slots m → V) (W : Finset (V → C × C)) (r : ℝ)
    (e : Perm (Slots m)) : Finset (V → C × C) :=
  W.filter (fun a => mistakes clash (a ∘ (w ∘ e)) ≤ r)

omit [Fintype V] [Fintype C] [DecidableEq V] in
theorem pairCount_expectation (w : Slots m → V) (W : Finset (V → C × C)) (r : ℝ) :
    pairCount w W r = mean (permWeight m) (fun e => ((admissiblePairs w W r e).card : ℝ)) := by
  have h (e : Perm (Slots m)) :
      (∑ a ∈ W, budget clash r (a ∘ (w ∘ e))) = ((admissiblePairs w W r e).card : ℝ) := by
    simp only [budget,admissiblePairs,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  unfold pairCount shuffled mean permWeight Probe.uniform
  rw [Finset.sum_div]
  apply sum_congr rfl
  intro e _
  change (∑ a ∈ W, budget clash r (a ∘ (w ∘ e))) / (Fintype.card (Perm (Slots m)) : ℝ) =
    ((Fintype.card (Perm (Slots m)) : ℝ)⁻¹) * ((admissiblePairs w W r e).card : ℝ)
  rw [h e,div_eq_mul_inv,mul_comm]

variable {T L : Type} [Fintype T]

omit [Fintype V] [DecidableEq V] in
/-- With both extensions read on the same edge list, a double clash costs at
most one conflict from each ordinary colouring, counting repeated edges. -/
theorem mistakes_le_conflict_sum {k : ℕ} (w : Slots m → V) (a b : V → Fin k) :
    mistakes clash (packPair V (Fin k) (a,b) ∘ w) ≤
      ((Delay.conflicts (read w) a).card : ℝ) + (Delay.conflicts (read w) b).card := by
  have h (f : V → Fin k) : ((Delay.conflicts (Profile.read w) f).card : ℝ) =
      ∑ i : Fin m, if f (w (i,false)) = f (w (i,true)) then (1 : ℝ) else 0 := by
    unfold Delay.conflicts Profile.read
    rw [Finset.card_filter]
    simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  rw [h a,h b,← sum_add_distrib]
  simp only [mistakes,clash,packPair,Function.comp_apply,Equiv.coe_fn_mk]
  apply sum_le_sum
  intro i _
  by_cases ha : a (w (i,false)) = a (w (i,true)) <;>
    by_cases hb : b (w (i,false)) = b (w (i,true)) <;> simp [ha,hb]

theorem colours_admissible {S X A U : Type} [Fintype S] [Fintype X] [Fintype A] [Fintype U]
    (G : Net S X) (f : U → X → A → ℝ) (δ : ℝ)
    (a : S → Option A) (c : X → A) (hc : c ∈ G.colours f δ a) : G.admissible a c := by
  obtain ⟨c',_,rfl⟩ := mem_image.mp hc
  exact c'.property

omit [DecidableEq V] in
/-- The balanced extension still belongs to the genuine list-extension family,
so all its monochromatic pairs have two exposed endpoints. -/
theorem colours_conflicts {k : ℕ} (w : Slots m → V) (e : Perm (Slots m))
    (f : T → V → Fin k → ℝ) (δ : ℝ)
    (a : Slots m → Option (Fin k)) (c : V → Fin k)
    (hc : c ∈ (Warning.network w e).colours f δ a) :
    Delay.conflicts (read (w ∘ e)) c ⊆ Warning.defects w e a := by
  have hab := colours_admissible (Warning.network w e) f δ a c hc
  intro i hi
  have hn : (Warning.network w e).dst (e (i,false)) = w (e (i,true)) := by
    simp [Net.dst,Warning.network,Warning.mate]
  have he := (mem_filter.mp hi).2
  have hh := hab.2 (e (i,false)) (by rw [hn]; exact he)
  rw [hn] at hh
  exact mem_filter.mpr ⟨mem_univ _,hh⟩

theorem colours_pair_budget {k : ℕ} (w : Slots m → V) (e : Perm (Slots m))
    (f : T → V → Fin k → ℝ) (δ R : ℝ)
    (a b : Slots m → Option (Fin k)) (c d : V → Fin k)
    (hc : c ∈ (Warning.network w e).colours f δ a)
    (hd : d ∈ (Warning.network w e).colours f δ b)
    (hr : ((Warning.defects w e a).card : ℝ) + (Warning.defects w e b).card ≤ R) :
    mistakes clash (packPair V (Fin k) (c,d) ∘ (w ∘ e)) ≤ R := by
  apply (mistakes_le_conflict_sum (w ∘ e) c d).trans
  refine (add_le_add ?_ ?_).trans hr
  · exact_mod_cast card_le_card (colours_conflicts w e f δ a c hc)
  · exact_mod_cast card_le_card (colours_conflicts w e f δ b d hd)


/-- The existing finite warning fibre inequality and the true uniform-pairing
expectation are applied in the same experiment. The remaining hypotheses are
about which warning words are counted and where their balanced extensions land. -/
theorem warning_pairs_transfer
    (w : Slots m → V) (W : Finset (V → C × C))
    (u : Perm (Slots m) → Finset (Slots m → Option C))
    (pairs : Perm (Slots m) →
      Finset ((Slots m → Option C) × (Slots m → Option C)))
    (bad : Perm (Slots m) → Finset (Slots m))
    (label : Perm (Slots m) → (Slots m → Option C) → V → L)
    (f : T → V → C → ℝ) (δ R : ℝ) {g b r B : ℕ} (hg : 0 < g)
    (hd : 0 < δ) (hf : ∀ t v c, f t v c ∈ Set.Icc (0 : ℝ) 1)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (hbad : ∀ e, (pairs e).Nonempty → (bad e).card ≤ B)
    (hsparse : ∀ e, (pairs e).Nonempty → (Warning.network w e).locallySparse (bad e) g)
    (hel : ∀ e a, a ∈ u e → (Warning.network w e).Eligible (T := T) δ (label e a) r b a)
    (hpair : ∀ e q, q ∈ pairs e → q.1 ∈ u e ∧ q.2 ∈ u e)
    (hout : ∀ e q, q ∈ pairs e →
      ∀ a ∈ (Warning.network w e).colours f δ q.1,
      ∀ b ∈ (Warning.network w e).colours f δ q.2,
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
    have hU : ∀ q ∈ pairs e,
      ∀ a ∈ (Warning.network w e).colours f δ q.1,
      ∀ b ∈ (Warning.network w e).colours f δ q.2, (a,b) ∈ U := by
      intro q hq a ha b hb
      exact mem_map.mpr ⟨_,hout e q hq a ha b hb,(packPair V C).symm_apply_apply _⟩
    have h := (Warning.network w e).bound_pairs f δ hg (hsparse e hz)
      (Warning.mate_ne w e) (u e) (pairs e) U (label e) (hel e) (hpair e) hU hf hd ht ht'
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

#print axioms Response.ERLower.pairCount_expectation
#print axioms Response.ERLower.warning_pairs_transfer
#print axioms Response.ERLower.colours_pair_budget
