module

public import Response.Regular.DotRegularLowCount
public import Response.Regular.DotRegularLowActualRow
@[expose] public section

noncomputable section
open Finset Equiv
open scoped Classical
namespace Response.Regular.LowDegree

def fibreCard {I A : Type*} [Fintype I] (c : I → A) (a : A) : ℕ :=
  (univ.filter fun i => c i = a).card

theorem fibreCard_spec {I A : Type*} [Fintype I] (c : I → A) (a : A) :
    fibreCard c a = Nat.card {i : I // c i = a} := by
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_subtype _).symm

def matchingProbability {I : Type*} [Fintype I] (E : Pairing I → Prop) : ℝ :=
  (univ.filter E).card / (Fintype.card (Pairing I) : ℝ)

def compatibleProb {I A : Type*} [Fintype I] (c : I → A) : ℝ :=
  matchingProbability (fun f => ∀ i, c (f.val i) = c i)

theorem compatibleProb_key {I A : Type*} [Fintype I] [Fintype A] (c : I → A) :
    compatibleProb c = (∏ a : A, (Nat.card (Pairing {i : I // c i = a}) : ℝ)) /
      (Nat.card (Pairing I) : ℝ) := by
  unfold compatibleProb matchingProbability
  rw [← Fintype.card_subtype, pairingFibre_card,Nat.cast_prod]
  simp only [Nat.card_eq_fintype_card]

theorem natPairing_count_eq {I : Type*} [Finite I] {m : ℕ} (hI : Nat.card I = 2*m) :
    (Nat.card (Pairing I) : ℝ) = evenPairCount m := by
  let _ := Fintype.ofFinite I
  simp only [Nat.card_eq_fintype_card] at *
  exact pairing_count_eq hI

theorem compatible_evenProb {I A : Type*} [Fintype I] [Fintype A] (c : I → A)
    (m : A → ℕ) (M : ℕ) (h : Fintype.card I = 2*M)
    (hm : ∀ a, fibreCard c a = 2*m a) :
    compatibleProb c = (∏ a : A, evenPairCount (m a)) / evenPairCount M := by
  rw [compatibleProb_key,natPairing_count_eq (show Nat.card I = 2*M by simpa using h)]
  congr 1
  apply Finset.prod_congr rfl
  intro a _
  exact natPairing_count_eq (I := {i : I // c i = a}) ((fibreCard_spec c a).symm.trans (hm a))

theorem compatible_oddProb {I A : Type*} [Fintype I] [Fintype A] (c : I → A) (a : A)
    (ha : ¬ Even (fibreCard c a)) : compatibleProb c = 0 := by
  unfold compatibleProb matchingProbability
  have h : ¬ Even (Fintype.card {i : I // c i = a}) := by
    rw [← Nat.card_eq_fintype_card,← fibreCard_spec]
    exact ha
  rw [← Fintype.card_subtype,pairingFibre_empty_of_odd c a h,Nat.cast_zero,zero_div]

def layoutColor {D n : ℕ} (a : Layout D n) (u : Fin n × Fin D) : Bool :=
  decide (u.2 ∈ (a u.1).val)

def jointColor {D n : ℕ} (a b : Layout D n) (u : Fin n × Fin D) : Bool × Bool :=
  (layoutColor a u,layoutColor b u)

theorem compatible_joint_iff {D n : ℕ} (a b : Layout D n) (f : Pairing (Fin n × Fin D)) :
    (∀ u, jointColor a b (f.val u) = jointColor a b u) ↔
      (∀ u, layoutColor a (f.val u) = layoutColor a u) ∧
      (∀ u, layoutColor b (f.val u) = layoutColor b u) := by
  simp only [jointColor,Prod.mk.injEq,forall_and]


theorem fibreCard_prod {I J A : Type*} [Fintype I] [Fintype J]
    (c : I × J → A) (a : A) :
    fibreCard c a = ∑ i : I, fibreCard (fun j : J => c (i,j)) a := by
  simp only [fibreCard,Finset.card_eq_sum_ones,Finset.sum_filter,Fintype.sum_prod_type]

theorem layout_row_card {D n : ℕ} (a : Layout D n) (i : Fin n) :
    (a i).val.card = 2 := (Finset.mem_powersetCard.mp (a i).property).2

theorem layoutColor_true_card {D n : ℕ} (a : Layout D n) :
    fibreCard (layoutColor a) true = 2*n := by
  rw [fibreCard_prod]
  have e (i : Fin n) :
      (univ.filter fun j : Fin D => layoutColor a (i,j) = true) = (a i).val := by
    ext j
    simp [layoutColor]
  simp [fibreCard,e,layout_row_card,mul_comm]

theorem layoutColor_false_card {D n : ℕ} (a : Layout D n) (_hD : 2 ≤ D) :
    fibreCard (layoutColor a) false = (D-2)*n := by
  have h : fibreCard (layoutColor a) true + fibreCard (layoutColor a) false = n*D := by
    unfold fibreCard
    rw [Finset.card_eq_sum_ones,Finset.card_eq_sum_ones,Finset.sum_filter,Finset.sum_filter,
      ← Finset.sum_add_distrib]
    calc
      _ = ∑ _ : Fin n × Fin D, (1:ℕ) := by
        apply Finset.sum_congr rfl
        intro u _
        cases layoutColor a u <;> simp
      _ = _ := by simp
  rw [layoutColor_true_card] at h
  rw [Nat.sub_mul,mul_comm D n]
  omega

theorem joint_true_true_card {D n : ℕ} (a b : Layout D n) :
    fibreCard (jointColor a b) (true,true) = layoutOverlap a b := by
  rw [fibreCard_prod]
  unfold layoutOverlap
  apply Finset.sum_congr rfl
  intro i _
  unfold fibreCard
  congr 1
  ext j
  simp [layoutColor,jointColor]

theorem joint_true_split {D n : ℕ} (a b : Layout D n) :
    fibreCard (jointColor a b) (true,true) + fibreCard (jointColor a b) (true,false) = 2*n := by
  rw [← layoutColor_true_card a]
  unfold fibreCard
  rw [Finset.card_eq_sum_ones,Finset.card_eq_sum_ones,Finset.card_eq_sum_ones,Finset.sum_filter,
    Finset.sum_filter,Finset.sum_filter,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  unfold jointColor
  cases layoutColor a u <;> cases layoutColor b u <;> simp

theorem joint_false_true_card {D n : ℕ} (a b : Layout D n) :
    fibreCard (jointColor a b) (false,true) = 2*n-layoutOverlap a b := by
  have h := joint_true_split b a
  have h' : fibreCard (jointColor b a) (true,false) = fibreCard (jointColor a b) (false,true) := by
    unfold fibreCard
    congr 1
    ext u
    simp [jointColor,and_comm]
  rw [joint_true_true_card,h'] at h
  have symm : layoutOverlap b a = layoutOverlap a b := by
    unfold layoutOverlap
    simp only [Finset.inter_comm]
  rw [symm] at h
  omega

theorem joint_true_false_card {D n : ℕ} (a b : Layout D n) :
    fibreCard (jointColor a b) (true,false) = 2*n-layoutOverlap a b := by
  have h := joint_true_split a b
  rw [joint_true_true_card] at h
  omega

theorem joint_false_false_card {D n : ℕ} (a b : Layout D n) (hD : 4 ≤ D) :
    fibreCard (jointColor a b) (false,false) = (D-4)*n + layoutOverlap a b := by
  have s : fibreCard (jointColor a b) (false,true) + fibreCard (jointColor a b) (false,false) =
      fibreCard (layoutColor a) false := by
    unfold fibreCard
    rw [Finset.card_eq_sum_ones,Finset.card_eq_sum_ones,Finset.card_eq_sum_ones,Finset.sum_filter,
      Finset.sum_filter,Finset.sum_filter,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u _
    unfold jointColor
    cases layoutColor a u <;> cases layoutColor b u <;> simp
  rw [joint_false_true_card,layoutColor_false_card a (by omega),Nat.sub_mul] at s
  rw [Nat.sub_mul]
  have j := actual_layout_overlap_le a b
  have m : 4*n ≤ D*n := Nat.mul_le_mul_right n hD
  omega


theorem evenPairCount_pos (m : ℕ) : 0 < evenPairCount m := by unfold evenPairCount; positivity

def singleAccept (D n : ℕ) : ℝ := evenPairCount n * evenPairCount (((D-2)*n)/2) /
    evenPairCount ((D*n)/2)

theorem singleAccept_pos (D n : ℕ) : 0 < singleAccept D n :=
  div_pos (mul_pos (evenPairCount_pos _) (evenPairCount_pos _)) (evenPairCount_pos _)

theorem compatible_layout {D n : ℕ} (hD : 2 ≤ D) (ht : Even (D*n)) (a : Layout D n) :
    compatibleProb (layoutColor a) = singleAccept D n := by
  unfold singleAccept
  let m (u : Bool) := if u then n else ((D-2)*n)/2
  have e : (D-2)*n = D*n-2*n := Nat.sub_mul D 2 n
  have e2 : 2*n ≤ D*n := Nat.mul_le_mul_right n hD
  have hred : 2*(((D-2)*n)/2) = (D-2)*n := by
    obtain ⟨q,hq⟩ := ht
    omega
  have htot : Fintype.card (Fin n × Fin D) = 2*(D*n/2) := by
    simp only [Fintype.card_prod,Fintype.card_fin,mul_comm n D]
    obtain ⟨q,hq⟩ := ht
    omega
  rw [compatible_evenProb (layoutColor a) m (D*n/2) htot]
  · simp [m,mul_comm]
  · intro u; cases u <;> simp [m,layoutColor_false_card a hD,layoutColor_true_card,hred]

theorem compatible_joint_even {D n : ℕ} (hD : 4 ≤ D) (ht : Even (D*n))
    (a b : Layout D n) (hj : Even (layoutOverlap a b)) :
    compatibleProb (jointColor a b) =
      evenPairCount (layoutOverlap a b/2) *
      (evenPairCount ((2*n-layoutOverlap a b)/2))^2 *
      evenPairCount (((D-4)*n+layoutOverlap a b)/2) / evenPairCount (D*n/2) := by
  let m (u : Bool × Bool) := (fibreCard (jointColor a b) u)/2
  have htot : Fintype.card (Fin n × Fin D) = 2*(D*n/2) := by
    simp only [Fintype.card_prod,Fintype.card_fin,mul_comm n D]
    obtain ⟨q,hq⟩ := ht
    omega
  rw [compatible_evenProb (jointColor a b) m (D*n/2) htot]
  · simp only [Fintype.prod_prod_type, Fintype.prod_bool,m,joint_false_false_card a b hD,
      joint_true_true_card,joint_false_true_card,joint_true_false_card,pow_two]
    ring
  · rintro ⟨x,y⟩
    unfold m
    obtain ⟨q,hq⟩ := ht
    obtain ⟨r,hr⟩ := hj
    have hle := actual_layout_overlap_le a b
    have hle4 := Nat.mul_le_mul_right n hD
    cases x <;> cases y <;> simp only [joint_false_false_card a b hD, joint_true_true_card,
      joint_false_true_card,joint_true_false_card,Nat.sub_mul] <;> omega

theorem compatible_joint_odd {D n : ℕ} (a b : Layout D n) (hj : ¬ Even (layoutOverlap a b)) :
    compatibleProb (jointColor a b) = 0 := by
  apply compatible_oddProb (jointColor a b) (true,true)
  rwa [joint_true_true_card]

#print axioms compatible_joint_even
#print axioms compatible_joint_odd

end Response.Regular.LowDegree