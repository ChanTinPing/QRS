module

public import BookSingleSurvivalPairScore
@[expose] public section

/-! # An exact linear expectation operator on the real deletion prefixValue -/
namespace JSP960.BookSingleSurvival.PrefixExpectation
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw
open AnnealFixed
open scoped BigOperators
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P

/-- No fake independence of the terminal score and prefixValue guards:
a score is simply evaluated at the actual stopped state. -/
def prefixValue (T : Finset Offer) (good : ℕ → Graph → Prop) (q : Graph → ℝ)
    (steps i : ℕ) (g : Graph) : ℝ :=
  guardedQueryMass T ∅ good q steps i g

theorem prefix_zero (T : Finset Offer) (good : ℕ → Graph → Prop)
    (steps i : ℕ) (g : Graph) : prefixValue T good (fun _ => 0) steps i g = 0 := by
  induction steps generalizing i g with
  | zero => simp [prefixValue,guardedQueryMass]
  | succ n ih => simp [prefixValue,guardedQueryMass,show ∀ i g, guardedQueryMass T ∅ good (fun _ => 0) n i g = 0
    from ih]

theorem prefix_mono (T : Finset Offer) (good : ℕ → Graph → Prop)
    (q w : Graph → ℝ) (h : ∀ G, q G ≤ w G)
    (steps i : ℕ) (g : Graph) :
    prefixValue T good q steps i g ≤ prefixValue T good w steps i g := by
  induction steps generalizing i g with
  | zero =>
    simp only [prefixValue,guardedQueryMass]
    split <;> simp only [le_refl,h]
  | succ n ih =>
    simp only [prefixValue,guardedQueryMass]
    split
    · apply div_le_div_of_nonneg_right _ (by positivity)
      exact Finset.sum_le_sum (fun a _ => ih (i+1) (removeOffer g a))
    · exact le_rfl

theorem prefix_add (T : Finset Offer) (good : ℕ → Graph → Prop) (q w : Graph → ℝ)
    (steps i : ℕ) (g : Graph) :
    prefixValue T good (fun x => q x + w x) steps i g =
      prefixValue T good q steps i g + prefixValue T good w steps i g := by
  induction steps generalizing i g with
  | zero =>
    simp only [prefixValue,guardedQueryMass]
    split <;> simp
  | succ n ih =>
    simp only [prefixValue,guardedQueryMass]
    split
    · have h := fun a : Offer => ih (i+1) (removeOffer g a)
      simp only [prefixValue] at h
      simp only [h,Finset.sum_add_distrib,add_div]
    · simp

theorem prefix_sum {I : Type*} (s : Finset I) (T : Finset Offer)
    (good : ℕ → Graph → Prop) (q : I → Graph → ℝ) (steps i : ℕ) (g : Graph) :
    prefixValue T good (fun G => ∑ j ∈ s, q j G) steps i g =
        ∑ j ∈ s, prefixValue T good (q j) steps i g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [prefix_zero]
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    rw [prefix_add,ih]

def pay (F : Finset Edge) (w : ℝ) (G : Graph) : ℝ :=
  if ∀ e ∈ F, e ∈ G then w else 0

theorem prefix_pay (T : Finset Offer) (F : Finset Edge) (good : ℕ → Graph → Prop)
    (w : ℝ) (steps i : ℕ) (g : Graph) :
    prefixValue T good (pay F w) steps i g = w * guardedSeedSurvival T F good steps i g := by
  induction steps generalizing i g with
  | zero =>
    simp only [prefixValue,guardedQueryMass,guardedSeedSurvival,pay]
    by_cases hG : good i g
    · simp [hG, mul_ite]
    · simp [hG]
  | succ n ih =>
    simp only [prefixValue,guardedQueryMass,guardedSeedSurvival]
    by_cases hG : good i g
    · have hG₀ : good i g ∧ ∀ e ∈ (∅ : Finset Edge), e ∈ g := ⟨hG,by simp⟩
      rw [ite_eq_left hG₀]
      by_cases hF : ∀ e ∈ F, e ∈ g
      · rw [ite_eq_left ⟨hG,hF⟩,← mul_div_assoc,Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        exact fun a _ => ih (i+1) (removeOffer g a)
      · rw [ite_eq_right (fun h : good i g ∧ ∀ e ∈ F, e ∈ g => hF h.2),mul_zero]
        have hZero (a : Offer) :
            guardedQueryMass T ∅ good (pay F w) n (i+1) (removeOffer g a) = 0 := by
          change prefixValue T good (pay F w) n (i+1) (removeOffer g a) = 0
          rw [ih (i+1) (removeOffer g a),guardedSeedSurvival_failed]
          · ring
          · intro h
            exact hF (fun e he => mem_of_mem_remove (h.2 e he))
        simp [hZero]
    · rw [ite_eq_right (fun h => hG h.1),ite_eq_right (fun h => hG h.1),mul_zero]

/-- Deterministic support requirements can be summed before or after
the real prefixValue expectation. This applies to code requirements of
different sizes with the same unprotected graph tracking guard. -/
theorem prefix_sum_pay_bound {I : Type*} (s : Finset I)
    (T : Finset Offer) (good : ℕ → Graph → Prop) (steps i : ℕ) (g : Graph)
    (F : I → Finset Edge) (w : I → ℝ) (W : I → ℝ) (q : Graph → ℝ)
    (hQ : ∀ G, q G ≤ ∑ j ∈ s, pay (F j) (w j) G)
    (hW : ∀ j ∈ s, 0 ≤ w j)
    (hGuard : ∀ j ∈ s, guardedSeedSurvival T (F j) good steps i g ≤ W j) :
    prefixValue T good q steps i g ≤ ∑ j ∈ s, w j * W j := by
  refine (prefix_mono T good _ _ hQ steps i g).trans ?_
  rw [prefix_sum]
  apply Finset.sum_le_sum
  intro j hj
  rw [prefix_pay]
  exact mul_le_mul_of_nonneg_left (hGuard j hj) (hW j hj)

theorem prefix_fixed_code_score {n v₀ a b c : ℕ}
    (code : CodeEvent.Code n v₀ a b c) (physical : Fin 4 → Finset Edge)
    (seed : Finset Edge) (labels : Fin v₀ → Nat)
    (T : Finset Offer) (good : ℕ → Graph → Prop) (steps i : ℕ) (g : Graph)
    (D p S : ℝ) (hD : 0 < D) (hp : 0 ≤ p) (hS : 0 ≤ S)
    (hSpread : ∀ F : Finset Edge, F.card = seed.card+2*(a+b+c)+1 →
      guardedSeedSurvival T F good steps i g ≤ S*p^F.card) :
    prefixValue T good (fun H => if PairScore.isLive code physical seed labels H
      then PairScore.clockCoef D a b c else 0) steps i g ≤
       S*p^(seed.card+2*(a+b+c)+1) * PairScore.clockCoef D a b c := by
  classical
  let F := FixedGate.guard code physical seed labels
  let w := PairScore.clockCoef D a b c
  have hW : 0 ≤ w := by
    have hscale := OffPathEnvelope.scale_pos hD.le
    have hbudget := AnnealedBudget.timeBudget_nonneg hD
    unfold w PairScore.clockCoef
    positivity
  by_cases hE : FixedGate.Enabled code physical seed labels
  · have hCard : F.card = seed.card+2*(a+b+c)+1 := (FixedGate.guard_spec _ _ _ _ hE).2.1
    have he : (fun H => if PairScore.isLive code physical seed labels H then w else 0) =
        pay F w := by
      funext H
      have hSubset : (F ⊆ H.toFinset) ↔ (∀ e ∈ F, e ∈ H) := by
        simp only [Finset.subset_iff,List.mem_toFinset]
      simp only [PairScore.isLive,hE,true_and,pay,← hSubset,F]
    change prefixValue T good (fun H => if PairScore.isLive code physical seed labels H then w else 0)
      steps i g ≤ _
    rw [he,prefix_pay]
    have hh := mul_le_mul_of_nonneg_left (hSpread F hCard) hW
    rw [hCard] at hh
    simpa only [mul_comm w] using hh
  · have he : (fun H => if PairScore.isLive code physical seed labels H then w else 0) =
        (fun _ : Graph => 0) := by
      funext H
      simp [PairScore.isLive,hE]
    change prefixValue T good (fun H => if PairScore.isLive code physical seed labels H then w else 0)
      steps i g ≤ S*p^(seed.card+2*(a+b+c)+1)*w
    rw [he,prefix_zero]
    positivity

open JSP960.BookJointSurvival

theorem prefix_seed_extra_score
    (seed : Finset Edge) (U : Finset Nat)
    (T : Finset Offer) (good : ℕ → Graph → Prop) (steps i : ℕ) (g : Graph)
    (p S : ℝ) (hp : 0 ≤ p) (hS : 0 ≤ S)
    (hSpread : ∀ F : Finset Edge, F.card = seed.card+1 →
      guardedSeedSurvival T F good steps i g ≤ S*p^F.card) :
    prefixValue T good (fun H => if seed ⊆ H.toFinset ∧ PairScore.seedExtra H seed U
      then 1 else 0) steps i g ≤ ((U.card:ℝ)^2) * (S*p^(seed.card+1)) := by
  classical
  let X := (U ×ˢ U).filter (fun a => a.1 ≠ a.2 ∧ edge a.1 a.2 ∉ seed)
  let F (a : Nat × Nat) := insert (edge a.1 a.2) seed
  have hQ (H : Graph) : (if seed ⊆ H.toFinset ∧ PairScore.seedExtra H seed U then (1:ℝ) else 0)
      ≤ ∑ a ∈ X, pay (F a) 1 H := by
    have hnon (a : Nat × Nat) : 0 ≤ pay (F a) 1 H := by unfold pay; split <;> norm_num
    by_cases h : seed ⊆ H.toFinset ∧ PairScore.seedExtra H seed U
    · obtain ⟨hsub,x,hx,y,hy,hxy,he,hn⟩ := h
      have hX : (x,y) ∈ X := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩,hxy,hn⟩
      have hh : ∀ e ∈ F (x,y), e ∈ H := by
        intro e he'
        rcases Finset.mem_insert.mp he' with rfl|hm
        · exact List.mem_toFinset.mp he
        · exact List.mem_toFinset.mp (hsub hm)
      have hb := Finset.single_le_sum (fun a _ => hnon a) hX
      rw [pay,ite_eq_left hh] at hb
      exact (ite_eq_left (show seed ⊆ H.toFinset ∧ PairScore.seedExtra H seed U from
        ⟨hsub,x,hx,y,hy,hxy,he,hn⟩)).trans_le hb
    · rw [ite_eq_right h]
      exact Finset.sum_nonneg (fun a _ => hnon a)
  have hG (a : Nat × Nat) (ha : a ∈ X) :
      guardedSeedSurvival T (F a) good steps i g ≤ S*p^(seed.card+1) := by
    have hc : (F a).card = seed.card+1 :=
      Finset.card_insert_of_notMem (Finset.mem_filter.mp ha).2.2
    simpa only [hc] using hSpread (F a) hc
  have h := prefix_sum_pay_bound X T good steps i g F (fun _ => 1) (fun _ => S*p^(seed.card+1))
    (fun H => if seed ⊆ H.toFinset ∧ PairScore.seedExtra H seed U then 1 else 0) hQ
    (fun _ _ => by norm_num) hG
  have hCard : (X.card:ℝ) ≤ (U.card:ℝ)^2 := by
    have h := Finset.card_filter_le (s:=U ×ˢ U) (fun a : Nat × Nat => a.1 ≠ a.2 ∧ edge a.1 a.2 ∉ seed)
    rw [Finset.card_product] at h
    exact_mod_cast (show X.card ≤ U.card^2 from by simpa [pow_two] using h)
  simpa using h.trans (show (∑ _ ∈ X, 1*(S*p^(seed.card+1))) ≤ _ by
    simp only [one_mul,Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hCard (by positivity))

/-- Total genuine prefix weight of all short static codes for one
fixed marked seed. Thirty separate apparent choices are compressed
to the three factorials and one extra survival factor. -/
theorem prefix_all_short_codes
    (v₀ n d m : ℕ) (hv : v₀ ≤ 4)
    (physical : Fin 4 → Finset Edge) (seed : Finset Edge) (labels : Fin v₀ → Nat)
    (hSeed : seed.card = 2*m)
    (T : Finset Offer) (good : ℕ → Graph → Prop) (steps i : ℕ) (g : Graph)
    (D p S : ℝ) (hD : 0 < D) (hp : 0 ≤ p) (hS : 0 ≤ S)
    (hDcal : D = (n:ℝ)*p^2)
    (hSpread : ∀ F : Finset Edge, F.card ≤ seed.card+6*d+1 →
      guardedSeedSurvival T F good steps i g ≤ S*p^F.card) :
    prefixValue T good (fun H =>
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
        ∑ code : CodeEvent.Code n v₀ a.1 b.1 c.1,
          if PairScore.isLive code physical seed labels H
          then PairScore.clockCoef D a.1 b.1 c.1 else 0) steps i g ≤
      ((64:ℝ)/((3:ℝ)/4)^2) * S * p^(2*m+1) * (OffPathEnvelope.scale D)^27 := by
  classical
  let codeMass (a b c : ℕ) (code : CodeEvent.Code n v₀ a b c) :=
    prefixValue T good (fun H => if PairScore.isLive code physical seed labels H
        then PairScore.clockCoef D a b c else 0) steps i g
  let bins (a b c : ℕ) := ∑ code : CodeEvent.Code n v₀ a b c, codeMass a b c code
  have hBnd (a : ℕ) (ha : a < d) (b : ℕ) (hb : b < d) (c : ℕ) (hc : c < d) :
      let j := a+b+c
      bins a b c ≤ ((16:ℝ)/((3:ℝ)/4)^2) * S * p^(2*m+1) * (OffPathEnvelope.scale D)^3 *
        ((v₀:ℝ)+(j:ℝ)) * (j:ℝ) *
          WitnessMass.coeff (4*D*WitnessMass.timeBudget D) a *
          WitnessMass.coeff (4*D*WitnessMass.timeBudget D) b *
          WitnessMass.coeff (4*D*WitnessMass.timeBudget D) c := by
    have hCount :
        ((Finset.univ : Finset (CodeEvent.Code n v₀ a b c)).card:ℝ) ≤
          16*(2*(n:ℝ))^(a+b+c)*((v₀:ℝ)+(a+b+c:ℕ))*((a+b+c:ℕ):ℝ) := by
      rw [Finset.card_univ,EncodedBudget.enlarged_encoding_count n v₀ a b c]
      norm_cast
      simp only [Nat.add_assoc, le_refl]
    apply AnnealFixed.one_shape_bin _ _ _ p D S hp hD hS hDcal m v₀ a b c hCount
    intro code _
    have hh := prefix_fixed_code_score code physical seed labels T good steps i g D p S hD hp hS
      (fun F hF => hSpread F (by rw [hF]; omega))
    rw [hSeed] at hh
    change codeMass a b c code ≤ _

    simpa only [codeMass, PairScore.clockCoef, ← mul_div_assoc] using hh

  have hEach : ∀ a ∈ Finset.range d, ∀ b ∈ Finset.range d, ∀ c ∈ Finset.range d,
      let j := a+b+c
      bins a b c ≤ ((16:ℝ)/((3:ℝ)/4)^2) * S * p^(2*m+1) * (OffPathEnvelope.scale D)^3 *
        ((v₀:ℝ)+(j:ℝ)) * (j:ℝ) *
          WitnessMass.coeff (4*D*WitnessMass.timeBudget D) a *
          WitnessMass.coeff (4*D*WitnessMass.timeBudget D) b *
          WitnessMass.coeff (4*D*WitnessMass.timeBudget D) c :=
    fun a ha b hb c hc => hBnd a (Finset.mem_range.mp ha) b (Finset.mem_range.mp hb) c (Finset.mem_range.mp hc)
  calc
    _ = ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, bins a.1 b.1 c.1 := by
      simp only [prefix_sum,bins,codeMass]
    _ = ∑ a ∈ Finset.range d, ∑ b ∈ Finset.range d, ∑ c ∈ Finset.range d, bins a b c := by
      rw [Fin.sum_univ_eq_sum_range (fun a : ℕ => ∑ b : Fin d, ∑ c : Fin d, bins a b.1 c.1) d]
      apply Finset.sum_congr rfl
      intro a ha
      rw [Fin.sum_univ_eq_sum_range (fun b : ℕ => ∑ c : Fin d, bins a b c.1) d]
      apply Finset.sum_congr rfl
      intro b hb
      exact Fin.sum_univ_eq_sum_range (bins a b) d
    _ ≤ _ := AnnealFixed.short_bins_sum _ _ _ bins p D S hp hD hS m v₀ hv hEach

end
end JSP960.BookSingleSurvival.PrefixExpectation

