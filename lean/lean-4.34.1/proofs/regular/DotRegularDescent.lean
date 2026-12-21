module

public import DotRegularBlueAverage
public import DotRegularRawTransfer
public import DotRegularAssemble
public import Response.Regular.DotRegularLowJoinMean
@[expose] public section

/-! Deterministic comparison of the already verified independent
two-port augmentation and the tilted high configurations. -/
open Finset Filter Equiv Real SimpleGraph
open scoped Classical Topology
noncomputable section
namespace Response.Regular.DotOuter
open Response.Regular.LowDegree

attribute [local irreducible] Finset.univ

def layoutRawBlueMean {D n : ℕ} (a : Layout D n) (k : ℕ) : ℝ :=
  (∑ R : Pairing (Sockets (D-2) n), ∑ B : Pairing (Blue.Port n),
    @ite ℝ (∃ G : SimpleGraph (Fin n), realizes G (joinedRaw a R B) ∧ ¬ G.Colorable k)
      (Classical.propDecidable _) 1 0) /
      ((Fintype.card (Pairing (Sockets (D-2) n)) : ℝ) * Fintype.card (Pairing (Blue.Port n)))

theorem layout_raw_bad_eq_augment {D n : ℕ} (a : Layout D n) (k : ℕ) :
    layoutRawBlueMean a k = augmentMean (layoutRowPorts a) k := by
  unfold layoutRawBlueMean augmentMean
  have cardB : (Fintype.card (Pairing (Blue.Port n)):ℝ) = Fintype.card (Blue.Pairing n) := by
    exact_mod_cast Fintype.card_congr (Blue.rawEquiv n).symm
  rw [cardB]
  apply congrArg (fun z : ℝ => z /
    ((Fintype.card (Pairing (Sockets (D-2) n)) : ℝ) * Fintype.card (Blue.Pairing n)))
  apply sum_congr rfl
  intro R _
  let funB (B : Pairing (Blue.Port n)) : ℝ :=
    @ite ℝ (∃ G : SimpleGraph (Fin n), realizes G (joinedRaw a R B) ∧ ¬ G.Colorable k)
      (Classical.propDecidable _) 1 0
  calc
    _ = ∑ P : Blue.Pairing n, funB (Blue.rawEquiv n P) :=
      (Equiv.sum_comp (Blue.rawEquiv n) funB).symm
    _ = _ := by
      apply sum_congr rfl
      intro P _
      have same : joinedRaw a R (Blue.rawEquiv n P) = Blue.join (layoutRowPorts a) R.val P := by
        funext u
        rcases u with ⟨v,i⟩
        unfold joinedRaw
        cases h : layoutRowPorts a v i with
        | inl r => rw [Blue.join_red _ _ _ h]
        | inr b => rw [Blue.join_blue _ _ _ h]; rfl
      have hp : (∃ G : SimpleGraph (Fin n), realizes G (joinedRaw a R (Blue.rawEquiv n P)) ∧
          ¬ G.Colorable k) ↔ AugmentBad (layoutRowPorts a) k R P := by
        rw [same]
        rfl
      by_cases z : AugmentBad (layoutRowPorts a) k R P
      · dsimp only [funB]
        rw [ite_eq_left (hp.mpr z),ite_eq_left z]
      · dsimp only [funB]
        rw [ite_eq_right (fun h => z (hp.mp h)),ite_eq_right z]

/-- The already verified uniform-layout expansion and an explicit
pairing-fibre sum suffice to transfer the clean lower bound. -/
theorem rawBad_le_planted_of_layout_mean {D n k : ℕ} (hD : 2 < D) (ht : Even (D*n))
    (hn : 2*(4*((D-2)+1)+6)+8*((D-2)+3) ≤ n)
    (pairMean : ∀ a : Layout D n, conditionalLayoutMass a (BadSimple k) =
      layoutRawBlueMean a k) :
    rawBadProbability (n:=n) (d:=D-2) k ≤
      (cleanInverse (D-2) : ℝ) * plantedMass (BadSimple (n:=n) (d:=D) k) := by
  let C : ℝ := cleanInverse (D-2)
  let q := rawBadProbability (n:=n) (d:=D-2) k
  have dcard (a : Layout D n) :
      q ≤ C * conditionalLayoutMass a (BadSimple k) := by
    have τexists : Nonempty (Pairing (Sockets (D-2) n)) := by
      have E : Even ((D-2)*n) := by
        obtain ⟨m,hm⟩ := ht
        refine ⟨m-n,?_⟩
        have E : D = D-2+2 := by omega
        conv at hm => lhs; rw [E,Nat.add_mul]
        omega
      obtain ⟨m,hm⟩ := E
      let e : (Fin m × Bool) ≃ Sockets (D-2) n := Fintype.equivOfCardEq (by
        simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
        rw [Nat.mul_comm m 2,Nat.mul_comm n (D-2),hm]
        omega)
      exact ⟨pairingMap e (evenBase m)⟩
    obtain ⟨redτ⟩ := τexists
    rw [pairMean a,layout_raw_bad_eq_augment]
    exact bad_red_le_independent_augmentation (layoutRowPorts a) redτ hn
  have wt : ∀ a : Layout D n, 0 ≤ layoutWeight D n := by
    intro a
    unfold layoutWeight
    positivity
  change q ≤ C * plantedMass (BadSimple k)
  rw [planted_as_layout_mixture (by omega : 2 ≤ D) ht,mul_sum]
  calc
    q = ∑ _ : Layout D n, layoutWeight D n * q := by
      rw [← sum_mul,layoutWeight_sum D n (by omega),one_mul]
    _ ≤ _ := by
      apply sum_le_sum
      intro a _
      rw [mul_left_comm C]
      exact mul_le_mul_of_nonneg_left (dcard a) (wt a)

set_option maxHeartbeats 360000 in
theorem positive_down_two_from_pair_mean
    (pairMean : ∀ {D n k : ℕ} (a : Layout D n) (_hD : 2 < D),
      conditionalLayoutMass a (BadSimple k) = layoutRawBlueMean a k) :
    PositiveDownTwo := by
  intro k d hd high
  obtain ⟨K,hK,contig⟩ := true_planted_mass_contiguity (d+2) (by omega)
  let C : ℝ := cleanInverse d
  have cpos : 0 < C := by unfold C cleanInverse; positivity
  apply cdf_down_two_from_bad_mass (by omega : 0 < d) (C:=C^2*K) (mul_pos (pow_pos cpos 2) hK).le _ high
  have eventual_n := (eventually_ge_atTop (2*(4*(d+1)+6)+8*(d+3) : ℕ)).filter_mono
    (show admissible d ≤ atTop from inf_le_left)
  have pairsUp := explicitPairing_good (d+2)
  rw [admissible_add_two] at pairsUp
  have even : ∀ᶠ n in admissible d, Even (d*n) := by
    exact eventually_principal.mpr (fun _ h => h) |>.filter_mono inf_le_right
  filter_upwards [eventual_n, explicitPairing_good d, pairsUp, even] with n hn lo hi evenN
  have evenH : Even ((d+2)*n) := by
    rw [Nat.add_mul]
    obtain ⟨m,hm⟩ := evenN
    exact ⟨m+n,by omega⟩
  have posn : 0 < n := by omega
  let E := BadSimple (n:=n) (d:=d+2) k
  have bound := rawBad_le_planted_of_layout_mean (D:=d+2) (k:=k)
    (by omega) evenH (by simpa only [Nat.add_sub_cancel] using hn) (fun a => pairMean a (by omega))
  rw [show d+2-2 = d by omega] at bound
  have BLo := actualBadMass_as_raw (k:=k) (τ:=⟨explicitPairing d n,lo⟩)
  have BHi := actualBadMass_as_raw (k:=k) (τ:=⟨explicitPairing (d+2) n,hi⟩)
  change actualBadMass k (explicitPairing d n) = rawBadProbability (d:=d) k at BLo
  have BE : rawBadProbability (n:=n) (d:=d+2) k = matchingProbability E := by
    unfold rawBadProbability matchingProbability
    simp only [← Nat.card_eq_fintype_card]
    apply congrArg (fun z : ℕ => (z:ℝ) / (Nat.card (RawPair (socket n (d+2))) : ℝ))
    apply congrArg Finset.card
    ext P
    simp only [mem_filter,mem_univ,true_and,E]
  rw [BLo,BHi.trans BE]
  have p : 0 ≤ rawBadProbability (n:=n) (d:=d) k := by
    unfold rawBadProbability
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hp : 0 ≤ C*plantedMass E := p.trans bound
  calc
    _ ≤ (C*plantedMass E)^2 := (sq_le_sq₀ p hp).mpr bound
    _ = C^2 * plantedMass E^2 := by ring
    _ ≤ C^2*(K*matchingProbability E) :=
      mul_le_mul_of_nonneg_left (contig n posn evenH E) (sq_nonneg _)
    _ = _ := by ring

theorem degree_descent_actual : PositiveDownTwo := by
  apply positive_down_two_from_pair_mean
  intro D n k a hD
  let E (F : Sockets D n → Sockets D n) : Prop :=
    ∃ G : SimpleGraph (Fin n), realizes G F ∧ ¬G.Colorable k
  have pred : (fun f : Pairing (Sockets D n) => E f.val) = BadSimple (n:=n) (d:=D) k := rfl
  have aux := conditionalLayout_join_mean a hD E
  rw [pred] at aux
  unfold layoutRawBlueMean
  exact aux

#print axioms degree_descent_actual
end Response.Regular.DotOuter
