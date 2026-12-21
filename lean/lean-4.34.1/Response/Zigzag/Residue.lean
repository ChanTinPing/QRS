module

public import Response.Zigzag.Location
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Residue
variable {n b : ℕ}

def fibre (Y : Finset (Label n b)) := univ.filter (fun G : Graph n => seen G b = Y)

theorem restore {Y : Finset (Label n b)} {E : ER.Edges n} (h : Disjoint E (Zigzag.holes Y))
    (G : Graph n) (hy : seen (cleared E G) b = Y) : seen G b = Y := by
  apply Subset.antisymm
  · rw [← hy]
    exact fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.mono_left sdiff_subset⟩
  apply (alive _ _).mpr
  have hh := (alive _ _).mp hy.ge
  exact disjoint_left.mpr fun e he hz =>
    disjoint_left.mp hh (mem_sdiff.mpr ⟨he,fun he' => disjoint_left.mp h he' hz⟩) hz

theorem conditional (Y : Finset (Label n b)) (E : ER.Edges n) (he : E ⊆ ER.pairs n) :
    (((fibre Y).filter fun G => Disjoint G.val E).card : ℝ) ≤
      (fibre Y).card / (2:ℝ)^(E \ Zigzag.holes Y).card := by
  let R := E \ Zigzag.holes Y
  let a (G : Graph n) : ℝ := if seen G b = Y then 1 else 0
  have hm (G : Graph n) : a (cleared R G) ≤ a G := by
    unfold a
    split_ifs with h h' h'
    · exact le_rfl
    · exact (h' (restore (disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 h') G h)).elim
    · norm_num
    · exact le_rfl
  have hs := sum_le_sum (s := (univ : Finset (Graph n))) fun G _ => hm G
  rw [cleared_sum R (sdiff_subset.trans he),← sum_filter] at hs
  unfold a at hs
  rw [← sum_filter,← sum_filter] at hs
  simp only [sum_const,nsmul_eq_mul,mul_one] at hs
  apply (le_div_iff₀' (by positivity)).mpr
  refine le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card ?_))
    (by positivity)) hs
  intro G h
  obtain ⟨hY,hG⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hG.mono_right sdiff_subset⟩,(mem_filter.mp hY).2⟩

theorem larger (hb : 2 ≤ b) {G H : Graph n} (h : seen G b = seen H b) {s : ℕ} (hs : b ≤ s) :
    seen G s = seen H s := by
  suffices ∀ G H : Graph n, seen G b = seen H b → seen G s ⊆ seen H s from
    Subset.antisymm (this G H h) (this H G h.symm)
  intro G H h D hD
  refine mem_filter.mpr ⟨mem_univ _, disjoint_left.mpr fun e he heD => ?_⟩
  have ha := mem_product.mp (mem_filter.mp heD).1
  obtain ⟨U,hu,hU,hb'⟩ := exists_subsuperset_card_eq
    (show ({e.1,e.2} : Finset (Fin n)) ⊆ D.val by intro x hx; simp at hx; rcases hx with rfl|rfl; exact ha.1; exact ha.2)
    (show ({e.1,e.2} : Finset (Fin n)).card ≤ b from
      (card_insert_le _ _).trans (by simpa using hb))
    ((mem_powersetCard.mp D.property).2.symm ▸ hs : b ≤ D.val.card)
  let i : Label n b := ⟨U,mem_powersetCard.mpr ⟨subset_univ _,hb'⟩⟩
  have hi : i ∈ seen G b := by
    refine mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hD).2.mono_right ?_⟩
    exact fun _ hx => mem_filter.mpr ⟨product_subset_product hU hU (mem_filter.mp hx).1,
      (mem_filter.mp hx).2⟩
  rw [h] at hi
  exact disjoint_left.mp (mem_filter.mp hi).2 he
    (mem_filter.mpr ⟨mem_product.mpr ⟨hu (by simp),hu (by simp)⟩,(mem_filter.mp heD).2⟩)

end Residue
namespace Residue
variable {n b k : ℕ}
abbrev Block (n : ℕ) := Finset (Fin n)
def blocks (V : Block n) (b : ℕ) := V.powerset.filter fun D => D.card ∈ Ico 1 b
def parts (V : Block n) (b k : ℕ) :=
  (blocks V b).powerset.filter fun P =>
    P.card = k ∧ P.biUnion id = V ∧ ∀ D ∈ P, ∀ U ∈ P, D ≠ U → Disjoint D U
variable {V D : Block n} {P : Finset (Block n)}

theorem drop (h : P ∈ parts V b (k+1)) (hD : D ∈ P) :
    P.erase D ∈ parts (V \ D) b k := by
  obtain ⟨hp,hc,hu,hd⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨mem_powerset.mpr ?_,by rw [card_erase_of_mem hD,hc]; omega,?_,
    fun i hi j hj => hd i (mem_erase.mp hi).2 j (mem_erase.mp hj).2⟩
  · intro U hU
    obtain ⟨hne,hu'⟩ := mem_erase.mp hU
    obtain ⟨hs,hb⟩ := mem_filter.mp (mem_powerset.mp hp hu')
    exact mem_filter.mpr ⟨mem_powerset.mpr (fun x hx =>
      mem_sdiff.mpr ⟨mem_powerset.mp hs hx,disjoint_left.mp (hd U hu' D hD hne) hx⟩),hb⟩
  ext x
  rw [mem_biUnion,← hu]
  change _ ↔ x ∈ ((P.biUnion id : Finset (Fin n)) \ D)
  constructor
  · rintro ⟨U,hU,hx⟩
    obtain ⟨hne,hu'⟩ := mem_erase.mp hU
    exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨U,hu',hx⟩,disjoint_left.mp (hd U hu' D hD hne) hx⟩
  intro hh
  obtain ⟨hh',hn⟩ := mem_sdiff.mp hh
  obtain ⟨U,hU,hx⟩ := mem_biUnion.mp hh'
  exact ⟨U,mem_erase.mpr ⟨by rintro rfl; exact hn hx,hU⟩,hx⟩

def mass (V : Block n) (b k : ℕ) (w : Block n → ℝ) :=
  ∑ P ∈ parts V b k, ∏ D ∈ P, w D

theorem step (V : Block n) (b k : ℕ) {w : Block n → ℝ} (hw : ∀ D, 0 ≤ w D) :
    ((k+1:ℕ):ℝ) * mass V b (k+1) w ≤
      ∑ D ∈ blocks V b, w D * mass (V \ D) b k w := by
  let a (P : Finset (Block n)) := ∏ U ∈ P, w U
  calc
    _ = ∑ P ∈ parts V b (k+1), ∑ D ∈ blocks V b, if D ∈ P then a P else 0 := by
      unfold mass
      rw [mul_sum]
      apply sum_congr rfl
      intro P hp
      have hh : (blocks V b).filter (· ∈ P) = P := by
        ext D
        rw [mem_filter,and_iff_right_of_imp (fun h => mem_powerset.mp (mem_filter.mp hp).1 h)]
      rw [← sum_filter,hh,sum_const,nsmul_eq_mul,(mem_filter.mp hp).2.1]
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro D _
      rw [← sum_filter,mass,mul_sum]
      let S := (parts V b (k+1)).filter (D ∈ ·)
      have hin : Set.InjOn (fun P => P.erase D) (S : Set (Finset (Block n))) := by
        intro P hp Q hq h
        exact (insert_erase (mem_filter.mp hp).2).symm.trans
          ((congrArg (insert D) h).trans (insert_erase (mem_filter.mp hq).2))
      refine le_trans (b := ∑ P ∈ S.image (fun P => P.erase D), w D * ∏ U ∈ P, w U) ?_ ?_
      · rw [sum_image hin]
        exact le_of_eq (sum_congr rfl fun P hp =>
          (mul_prod_erase P w (mem_filter.mp hp).2).symm)
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun P _ _ =>
        mul_nonneg (hw _) (prod_nonneg fun U _ => hw U))
      intro P hp
      obtain ⟨Q,hq,rfl⟩ := mem_image.mp hp
      exact drop (mem_filter.mp hq).1 (mem_filter.mp hq).2

end Residue

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Residue
variable {n b k : ℕ}

def fair (D : Block n) := ((2:ℝ)^(D.card.choose 2))⁻¹
def majorant (x b k : ℕ) (y : ℝ) :=
  (x.factorial:ℝ) / k.factorial * (Tilt.Z b y)^k * exp (-(x*y))

theorem ratio {i x : ℕ} (hi : i ≤ x) (b k : ℕ) (y : ℝ) :
    (x.choose i:ℝ) * (((2:ℝ)^(i.choose 2))⁻¹ * majorant (x-i) b k y) =
      majorant x b k y * Tilt.monomial y i := by
  have hc : (x.choose i:ℝ) * i.factorial * (x-i).factorial = x.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  have hp := Nat.factorial_pos i
  have hq := Nat.factorial_pos k
  unfold majorant Tilt.monomial Tilt.d
  rw [Nat.cast_sub hi,show -(((x:ℝ)-i)*y) = -(x*y)+i*y by ring,exp_add]
  rw [← hc]
  field_simp

theorem egf (V : Block n) (hb : 2 ≤ b) (k : ℕ) (y : ℝ) :
    mass V b k fair ≤ majorant V.card b k y := by
  have hz := Tilt.z_pos hb y
  induction k generalizing V with
  | zero =>
    by_cases h : (parts V b 0).Nonempty
    · obtain ⟨P,hP⟩ := h
      have hp := card_eq_zero.mp (mem_filter.mp hP).2.1
      have hv := (mem_filter.mp hP).2.2.1
      have hv : (∅ : Block n) = V := by simpa [hp] using hv
      have he : parts V b 0 = {∅} := by
        ext Q
        rw [mem_singleton]
        exact ⟨fun hq => card_eq_zero.mp (mem_filter.mp hq).2.1,
          by rintro rfl; exact hp ▸ hP⟩
      rw [mass,he,← hv]
      simp [majorant]
    rw [mass,not_nonempty_iff_eq_empty.mp h,sum_empty]
    unfold majorant
    simp
    positivity
  | succ k ih =>
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < ((k+1:ℕ):ℝ) by positivity)
    refine (step V b k (w := fair) (fun _ => by unfold fair; positivity)).trans ?_
    have hf : ∀ D ∈ blocks V b, D.card ∈ Ico 1 b := fun _ h => (mem_filter.mp h).2
    have hs : ((k+1:ℕ):ℝ) * majorant V.card b (k+1) y =
        majorant V.card b k y * Tilt.Z b y := by
      unfold majorant
      rw [Nat.factorial_succ,Nat.cast_mul,pow_succ]
      have := Nat.factorial_pos k
      field_simp
    rw [hs,show Tilt.Z b y = ∑ i ∈ Ico 1 b, Tilt.monomial y i from rfl,
      mul_sum,← sum_fiberwise_of_maps_to hf]
    apply sum_le_sum
    intro i hi
    have hset : ((blocks V b).filter (fun D => D.card = i)) = powersetCard i V := by
      ext D
      simp only [blocks,mem_filter,mem_powerset,mem_powersetCard]
      grind
    rw [hset]
    by_cases hx : i ≤ V.card
    · rw [← ratio hx, ← card_powersetCard,← nsmul_eq_mul,← sum_const]
      apply sum_le_sum
      intro D hd
      obtain ⟨hd',he⟩ := mem_powersetCard.mp hd
      have hh := ih (V \ D)
      rw [card_sdiff_of_subset hd',he] at hh
      rw [fair,he]
      exact mul_le_mul_of_nonneg_left hh (by positivity)
    have hzero : (powersetCard i V) = ∅ := by
      rw [← card_eq_zero,card_powersetCard]
      exact Nat.choose_eq_zero_of_lt (by omega)
    rw [hzero,sum_empty]
    exact mul_nonneg (by unfold majorant; positivity) (Tilt.pos y i).le

end Residue

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Residue
variable {n b k : ℕ}

theorem tilted (V : Block n) (hb : 2 ≤ b) (hk : 1 ≤ k) (hx : 1 ≤ V.card) (y : ℝ) :
    mass V b k fair ≤ V.card * exp (Tilt.logWeight b V.card k y) := by
  refine (egf V hb k y).trans ?_
  have hz := Tilt.z_pos hb y
  have hp := Nat.factorial_pos V.card
  have hq := Nat.factorial_pos k
  unfold majorant
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_div (by positivity) (by positivity),
    log_pow,log_exp,log_mul (by positivity) (by positivity),log_exp]
  unfold Tilt.logWeight Tilt.g Tilt.free
  linarith [(factorial_error hk).1,(factorial_error hx).2]

def internal (P : Finset (Block n)) := P.biUnion inside
theorem internal_card {V : Block n} {P : Finset (Block n)} (h : P ∈ parts V b k) :
    (internal P).card = ∑ D ∈ P, D.card.choose 2 := by
  rw [internal,card_biUnion]
  · simp [inside_size]
  intro D hd U hu hne
  exact disjoint_left.mpr fun _ he hf =>
    disjoint_left.mp ((mem_filter.mp h).2.2.2 D hd U hu hne)
      (mem_product.mp (mem_filter.mp he).1).1 (mem_product.mp (mem_filter.mp hf).1).1

def price (Y : Finset (Label n b)) (P : Finset (Block n)) :=
  (2:ℝ)^((internal P) ∩ Zigzag.holes Y).card

def survival (Y : Finset (Label n b)) (P : Finset (Block n)) :=
  ((fibre Y).filter (fun G => Disjoint G.val (internal P))).card

theorem single (Y : Finset (Label n b)) {V : Block n} {P : Finset (Block n)}
    (h : P ∈ parts V b k) :
    (survival Y P : ℝ) ≤ (fibre Y).card * (price Y P * ∏ D ∈ P, fair D) := by
  have he : internal P ⊆ ER.pairs n := by
    intro e he
    obtain ⟨D,_,he⟩ := mem_biUnion.mp he
    exact inside_subset _ he
  refine (conditional Y _ he).trans (le_of_eq ?_)
  simp only [fair,price,prod_inv_distrib,prod_pow_eq_pow_sum,← internal_card h]
  have hc : (internal P).card =
      (internal P \ Zigzag.holes Y).card + (internal P ∩ Zigzag.holes Y).card :=
    (card_sdiff_add_card_inter _ _).symm
  rw [hc,pow_add]
  field_simp

def admits (V : Block n) (b k : ℕ) (G : Graph n) :=
  ∃ P ∈ parts V b k, Disjoint G.val (internal P)

theorem union (Y : Finset (Label n b)) (V : Block n) (k : ℕ) :
    (((fibre Y).filter (admits V b k)).card : ℝ) ≤ ∑ P ∈ parts V b k, (survival Y P : ℝ) := by
  rw [← Nat.cast_sum,Nat.cast_le]
  let f (P : Finset (Block n)) := (fibre Y).filter (fun G => Disjoint G.val (internal P))
  have hc : ((parts V b k).biUnion f).card ≤ ∑ P ∈ parts V b k, (f P).card := card_biUnion_le
  refine le_trans (card_le_card ?_) hc
  intro G h
  obtain ⟨hg,P,hP,hd⟩ := mem_filter.mp h
  exact mem_biUnion.mpr ⟨P,hP,mem_filter.mpr ⟨hg,hd⟩⟩

end Residue

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Residue
variable {n b k : ℕ}

def control (Y : Finset (Label n b)) (V : Block n) (k : ℕ) (r : ℝ) :=
  ∑ P ∈ parts V b k, (survival Y P : ℝ) ≤ (fibre Y).card * exp r * mass V b k fair

theorem of_prices (Y : Finset (Label n b)) (V : Block n) (k : ℕ) (r : ℝ)
    (h : ∀ i ∈ (parts V b k).image (fun P => (internal P).card),
      let S := (parts V b k).filter (fun P => (internal P).card = i)
      ∑ P ∈ S, price Y P ≤ S.card * exp r) :
    control Y V k r := by
  let f (P : Finset (Block n)) := (internal P).card
  have hm : ∀ P ∈ parts V b k, f P ∈ (parts V b k).image f :=
    fun P hp => mem_image_of_mem f hp
  unfold control mass
  rw [← sum_fiberwise_of_maps_to hm,← sum_fiberwise_of_maps_to hm,mul_sum]
  apply sum_le_sum
  intro i hi
  let S := (parts V b k).filter (fun P => f P = i)
  have he (P) (hp : P ∈ S) : ∏ D ∈ P, fair D = ((2:ℝ)^i)⁻¹ := by
    obtain ⟨hp',hi'⟩ := mem_filter.mp hp
    simp only [fair,prod_inv_distrib,prod_pow_eq_pow_sum,← internal_card hp']
    rw [show (internal P).card = i from hi']
  calc
    _ ≤ ∑ P ∈ S, (fibre Y).card * (price Y P * ((2:ℝ)^i)⁻¹) := by
      exact sum_le_sum fun P hp => by
        rw [← he P hp]
        exact single Y (mem_filter.mp hp).1
    _ = (fibre Y).card * (∑ P ∈ S, price Y P) * ((2:ℝ)^i)⁻¹ := by
      rw [← mul_sum,← sum_mul,mul_assoc]
    _ ≤ (fibre Y).card * (S.card * exp r) * ((2:ℝ)^i)⁻¹ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h i hi) (by positivity)) (by positivity)
    _ = _ := by
      rw [sum_congr (s₁ := S) rfl he,sum_const,nsmul_eq_mul]
      ring

end Residue
#print axioms Residue.conditional
#print axioms Residue.larger
#print axioms Residue.tilted
#print axioms Residue.of_prices

end Response.Zigzag.Replica
end
