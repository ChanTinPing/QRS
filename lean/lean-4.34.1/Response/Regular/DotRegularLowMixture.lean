module

public import Response.Regular.DotRegularLowDensity
public import Response.Regular.DotRegularLowJoin
@[expose] public section

noncomputable section
open Finset Equiv
open scoped Classical
namespace Response.Regular.LowDegree
attribute [local irreducible] Finset.univ

def conditionalLayoutMass {D n : ℕ} (a : Layout D n) (E : Pairing (Sockets D n) → Prop) : ℝ :=
  (∑ f : CompatibleLayout a, if E f.val then (1:ℝ) else 0) /
    (Fintype.card (CompatibleLayout a) : ℝ)


theorem compatibleProb_card {I A : Type*} [Fintype I] (c : I → A) :
    compatibleProb c =
      (Nat.card {f : Pairing I // ∀ i, c (f.val i) = c i} : ℝ) / (Nat.card (Pairing I) : ℝ) := by
  unfold compatibleProb matchingProbability
  simp only [Nat.card_eq_fintype_card,Fintype.card_subtype]
  congr 2
  apply congrArg Finset.card
  ext f
  simp

theorem compatibleLayout_mass {D n : ℕ} (a : Layout D n) (hD : 2 ≤ D) (ht : Even (D*n)) :
    (Nat.card (CompatibleLayout a):ℝ)/(Nat.card (Pairing (Sockets D n)) : ℝ) =
      singleAccept D n := by
  exact (compatibleProb_card (layoutColor a)).symm.trans (compatible_layout hD ht a)



theorem conditionalPair_sum {X : Type*} [Fintype X] (P E : X → Prop) [Fintype (Subtype P)] :
    (∑ f : X, if P f then (if E f then (1:ℝ) else 0) else 0) =
      ∑ f : Subtype P, if E f.val then (1:ℝ) else 0 := by
  have h := Finset.sum_subtype (univ.filter P) (p := P) (F := ‹Fintype (Subtype P)›) (fun _ => by simp)
    (fun f => if E f then (1:ℝ) else 0)
  rwa [Finset.sum_filter] at h

theorem plantedMass_expand {D n : ℕ} (E : Pairing (Sockets D n) → Prop) :
    plantedMass E = ∑ a : Layout D n, layoutWeight D n *
      (uniformPairAvg (I := Sockets D n) (fun f => if E f then layoutIndicator a f else 0) / singleAccept D n) := by
  unfold plantedMass layoutDensity
  have e (f : Pairing (Sockets D n)) :
      (if E f then ∑ a : Layout D n, layoutWeight D n * layoutIndicator a f else 0) =
        ∑ a : Layout D n, layoutWeight D n * (if E f then layoutIndicator a f else 0) := by
    split_ifs <;> simp
  simp_rw [e]
  rw [uniformPairAvg_sum_mul,Finset.sum_div]
  exact Finset.sum_congr rfl (fun _ _ => by rw [mul_div_assoc])

theorem conditionalLayoutAvg {D n : ℕ} (a : Layout D n) (hD : 2 ≤ D) (ht : Even (D*n))
    (E : Pairing (Sockets D n) → Prop) :
    uniformPairAvg (I := Sockets D n) (fun f => if E f then layoutIndicator a f else 0) /
      singleAccept D n = conditionalLayoutMass a E := by
  let P (f : Pairing (Sockets D n)) : Prop := ∀ u,layoutColor a (f.val u) = layoutColor a u
  have hfilter : (∑ f : Pairing (Sockets D n), if E f then layoutIndicator a f else 0) =
      ∑ f : CompatibleLayout a, if E f.val then (1:ℝ) else 0 := by
    trans ∑ f : Pairing (Sockets D n), @ite ℝ (P f) (Classical.propDecidable _) (if E f then (1:ℝ) else 0) 0
    · apply Finset.sum_congr rfl
      intro f _
      unfold layoutIndicator P
      split_ifs <;> simp_all
    · exact @conditionalPair_sum (Pairing (Sockets D n)) _ P E _
  have htot : 0 < (Nat.card (Pairing (Sockets D n)) : ℝ) := by
    have h : Even (Fintype.card (Sockets D n)) := by simpa [mul_comm] using ht
    obtain ⟨m,hm⟩ := h
    rw [natPairing_count_eq (I := Sockets D n) (show Nat.card (Sockets D n) = 2*m by
      rw [Nat.card_eq_fintype_card]; omega)]
    exact evenPairCount_pos _
  have hp := compatibleLayout_mass a hD ht
  have hCompat : 0 < (Nat.card (CompatibleLayout a):ℝ) :=
    (div_pos_iff_of_pos_right htot).mp (hp.symm ▸ singleAccept_pos D n)
  unfold uniformPairAvg conditionalLayoutMass
  simp only [← Nat.card_eq_fintype_card]
  have k (r : ℝ) :
      r / (Nat.card (Pairing (Sockets D n)):ℝ) / singleAccept D n =
        r / (Nat.card (CompatibleLayout a):ℝ) := by
    rw [← hp]
    field_simp [htot.ne',hCompat.ne']
  rw [k]
  apply congrArg (fun z : ℝ => z/(Nat.card (CompatibleLayout a):ℝ))
  refine (Finset.sum_congr ?_ (fun f _ => ?_)).trans hfilter
  · ext f; simp
  · split_ifs <;> simp_all

theorem planted_as_layout_mixture {D n : ℕ} (hD : 2 ≤ D) (ht : Even (D*n))
    (E : Pairing (Sockets D n) → Prop) :
    plantedMass E = ∑ a : Layout D n, layoutWeight D n * conditionalLayoutMass a E := by
  rw [plantedMass_expand]
  exact Finset.sum_congr rfl (fun a _ => by rw [conditionalLayoutAvg a hD ht E])

#print axioms planted_as_layout_mixture
end Response.Regular.LowDegree