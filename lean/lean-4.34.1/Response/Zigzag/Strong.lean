module

public import Response.Zigzag.Entropy
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

def tariff (n r k i : ℕ) := (r:ℝ)/((i:ℝ)+1)+(if n ≤ i+k then (r:ℝ)/k else 0)

theorem tariff_sum (n r k : ℕ) (hk : 0 < k) :
    ∑ i ∈ range n, tariff n r k i ≤ r * (2+log (n:ℝ)) := by
  have hh : (range n).filter (fun i => n ≤ i+k) ⊆ Ico (n-k) n := by
    intro i hi
    simp only [mem_filter,mem_range,mem_Ico] at *
    omega
  have ht : ((range n).filter (fun i => n ≤ i+k)).card ≤ k :=
    (card_le_card hh).trans (by rw [Nat.card_Ico];omega)
  have ha := mul_le_mul_of_nonneg_left (estimate n) (by positivity : 0 ≤ (r:ℝ))
  have he (i : ℕ) : (r:ℝ)/((i:ℝ)+1) = r*(1/((i:ℝ)+1)) := by rw [← mul_div_assoc,mul_one]
  simp only [tariff,he,sum_add_distrib,← mul_sum,← sum_filter,sum_const,nsmul_eq_mul]
  unfold harm at ha
  have hv := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr ht)
    (show 0 ≤ (r:ℝ)/k by positivity)
  rw [mul_div_cancel₀ _ (by positivity)] at hv
  linarith

namespace System
variable (W : System I A)

omit [Fintype A] in
theorem support_common (S : Finset I) (x y : I → A) {s : ℕ}
    (hs : ∀ x T, W.w x T ≠ 0 → T.card ≤ s) :
    W.common S x y ≤ s := by
  apply le_trans (b := ∑ T, ∑ U, W.prob x T * W.prob y U * s)
  · apply sum_le_sum
    intro T _
    by_cases hz : W.w x T = 0
    · simp [prob,hz]
    have hh (U : Finset I) : ((S ∩ T ∩ U).card:ℝ) ≤ s := by
      exact_mod_cast (card_le_card (show S ∩ T ∩ U ⊆ T from
        inter_subset_left.trans inter_subset_right)).trans (hs _ _ hz)
    exact sum_le_sum fun U _ => mul_le_mul_of_nonneg_left
      (hh U) (mul_nonneg (W.prob_nn _ _) (W.prob_nn _ _))
  simp only [← sum_mul,← mul_sum,W.normalize,mul_one,one_mul,le_refl]

theorem wide {r k s : ℕ} {L : ℝ} (hl : ∀ i x, W.removal.gain i x ≤ L)
    (ht : ∀ x T, W.w x T ≠ 0 → T.card ≤ s) (hk : 0 < k) (hk' : 2*k ≤ Fintype.card I)
    (hs' : 2*k*s ≤ r*Fintype.card I)
    (h : ∀ S : Finset I, S.card+k ≤ Fintype.card I →
      ∑ z : Pair I A, W.common S z.1 (join S z) ≤ r * (Fintype.card (I → A):ℝ)^2) :
    ∑ z : Pair I A, (W.F z.1-W.F z.2)^2 ≤
      2*(1+L)^2*(Fintype.card (I → A):ℝ)^2 * (r*(2+log (Fintype.card I))) := by
  let a := (Fintype.card (I → A):ℝ)^2
  have ha : 0 ≤ a := by unfold a; positivity
  let B := fun i => (1+L)^2*a * tariff (Fintype.card I) r k i
  apply (W.removal.variance B ?_).trans
  · unfold B a
    rw [← mul_sum]
    apply le_trans _ (mul_le_mul_of_nonneg_left (tariff_sum _ _ k hk) (by positivity))
    exact le_of_eq (by ring)
  intro S hs
  have hp : 0 < (S.card:ℝ) := by exact_mod_cast card_pos.mpr hs
  apply (W.bound hl S).trans
  unfold B tariff
  rw [Nat.cast_sub (card_pos.mpr hs),Nat.cast_one,sub_add_cancel]
  split
  next hn =>
    have hh := sum_le_sum (s := univ) fun (z : Pair I A) _ => W.support_common S z.1 (join S z) ht
    rw [sum_const,card_univ,Fintype.card_prod,nsmul_eq_mul,Nat.cast_mul,← sq] at hh
    apply (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans
    change (1+L)^2*(a*s) ≤ _
    have hc : (s:ℝ) ≤ S.card * ((r:ℝ)/S.card + (r:ℝ)/k) := by
      apply le_trans _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hp.le)
      rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
      have hn' : Fintype.card I ≤ 2*S.card := by omega
      have hv := hs'.trans (Nat.mul_le_mul_left r hn')
      exact_mod_cast (show s*k ≤ S.card*r by nlinarith)
    linarith only [mul_le_mul_of_nonneg_left hc (show 0 ≤ (1+L)^2*a by positivity)]
  next hn =>
    apply (mul_le_mul_of_nonneg_left (h S (by omega)) (sq_nonneg _)).trans
    change (1+L)^2*(r*a) ≤ _
    field_simp
    exact le_of_eq (by ring)

end System

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

local instance (priority := 2000) slotsDec (I : Type) : DecidableEq (I ⊕ I) :=
  fun _ _ => Classical.propDecidable _
namespace Indexed
variable {n b : ℕ} {w : ℕ → ℝ}

def replica (S : Finset I) (i : I) : I ⊕ I := if i ∈ S then .inl i else .inr i

omit [Fintype I] in
theorem injective (S : Finset I) : Function.Injective (replica S) := by
  intro i j h
  unfold replica at h
  split_ifs at h <;> cases h <;> rfl

def left (U : Finset I) : Finset (I ⊕ I) := U.image Sum.inl
def right (S T : Finset I) : Finset (I ⊕ I) := T.image (replica S)

omit [Fintype I] in
theorem left_card (U : Finset I) : (left U).card = U.card :=
  card_image_of_injective _ Sum.inl_injective

omit [Fintype I] in
theorem right_card (S T : Finset I) : (right S T).card = T.card :=
  card_image_of_injective _ (injective _)

omit [Fintype I] in
theorem left_mem (U : Finset I) (i : I) : Sum.inl i ∈ left U ↔ i ∈ U := by simp [left]

omit [Fintype I] in
theorem meet (S T U : Finset I) :
    right S T ∩ left U = left (S ∩ U ∩ T) := by
  ext z
  cases z with
  | inl i =>
    simp only [mem_inter,left_mem,right,mem_image]
    constructor
    · rintro ⟨⟨j,hj,he⟩,hi⟩
      unfold replica at he
      split at he <;> cases he
      exact ⟨⟨by assumption,hi⟩,hj⟩
    rintro ⟨⟨hs,hu⟩,ht⟩
    exact ⟨⟨i,ht,by simp [replica,hs]⟩,hu⟩
  | inr i => simp [left]

def duo : ((I ⊕ I) → A) ≃ Pair I A where
  toFun x := (fun i => x (.inl i),fun i => x (.inr i))
  invFun z := Sum.elim z.1 z.2
  left_inv := by intro x;ext i;cases i <;> rfl
  right_inv := by intro z;rfl

omit [Fintype I] [Fintype A] in
theorem second (S : Finset I) (x : (I ⊕ I) → A) :
    join S (duo x) = x ∘ replica S := by
  ext i
  by_cases h : i ∈ S <;> simp [join,replica,h] <;> rfl

omit [Fintype I] in
theorem convert {J : Type} {f : I → J} (hf : Function.Injective f)
    (x : J → Label n b) (T : Finset I) :
    together (x ∘ f) T ↔ together x (T.image f) := by
  constructor
  · intro h i hi j hj hn
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hi
    obtain ⟨j,hj',rfl⟩ := mem_image.mp hj
    exact h _ hi' _ hj' (fun e => hn (congrArg _ e))
  intro h i hi j hj hn
  exact h _ (mem_image_of_mem _ hi) _ (mem_image_of_mem _ hj) (fun he => hn (hf he))

end Indexed
namespace Indexed
variable {n b : ℕ} {w : ℕ → ℝ}

variable {x : I → Label n b} {U T V : Finset I}

omit [Fintype I] in
theorem simultaneous (hu : together x U) (ht : together x T)
    (hv : V ⊆ T \ U) (hh : ∀ i ∈ V, ¬ hits (occupied x (U \ T)) (x i)) :
    together x (U ∪ V) := by
  have he (i) (hi : i ∈ V) (j) (hj : j ∈ U) (hn : i ≠ j) :
      Disjoint (x i).val (x j).val :=
    augment hu ht (hv hi) (hh i hi) _ (mem_insert_self _ _) _ (mem_insert_of_mem hj) hn
  intro i hi j hj hn
  rcases mem_union.mp hi with hi'|hi' <;> rcases mem_union.mp hj with hj'|hj'
  · exact hu _ hi' _ hj' hn
  · exact (he j hj' i hi' hn.symm).symm
  · exact he i hi' j hj' hn
  exact ht _ (mem_sdiff.mp (hv hi')).1 _ (mem_sdiff.mp (hv hj')).1 hn

omit [Fintype I] in
theorem force {p : ℕ} (hu : together x U) (ht : together x T) (hv : V ⊆ T \ U)
    (hp : ∀ Q ⊆ V, together x (U ∪ Q) → (U ∪ Q).card ≤ p) :
    ∃ R ∈ powersetCard (U.card+V.card-p) V, valid U T (U \ T) R x := by
  let D := V.filter (fun i => ¬ hits (occupied x (U \ T)) (x i))
  have hd : D ⊆ V := filter_subset _ _
  have hf := hp D hd (simultaneous hu ht (hd.trans hv) (fun i hi => (mem_filter.mp hi).2))
  have hj : Disjoint U D := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (hv (hd h'))).2 h
  rw [card_union_of_disjoint hj] at hf
  have hm : U.card+V.card-p ≤ (V \ D).card := by
    rw [card_sdiff_of_subset hd]
    omega
  obtain ⟨R,hr,hc⟩ := exists_subset_card_eq hm
  refine ⟨R,mem_powersetCard.mpr ⟨hr.trans sdiff_subset,hc⟩,⟨hu,ht⟩,?_⟩
  intro i hi
  obtain ⟨ha,hb⟩ := mem_sdiff.mp (hr hi)
  by_contra hn
  exact hb (mem_filter.mpr ⟨ha,hn⟩)

end Indexed
namespace Indexed
variable {n b : ℕ} {w : ℕ → ℝ}

def bounded (p : ℕ) (x : I → Label n b) := ∀ T, together x T → T.card ≤ p

def simultaneousEvent (S U T : Finset I) (p : ℕ) (x : I ⊕ I → Label n b) :=
  bounded p (duo x).1 ∧ together (duo x).1 U ∧ together (join S (duo x)) T

omit [Fintype I] in
theorem shared {S U T : Finset I} :
    left ((T ∩ S) \ U) ⊆ right S T \ left U := by
  intro z hz
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hi
  obtain ⟨ht,hs⟩ := mem_inter.mp ha
  exact mem_sdiff.mpr ⟨mem_image.mpr ⟨i,ht,by simp [replica,hs]⟩,by simpa [left_mem] using hb⟩

omit [Fintype I] in
theorem cover {S U T : Finset I} {p : ℕ} {x : I ⊕ I → Label n b}
    (he : simultaneousEvent S U T p x) :
    ∃ R ∈ powersetCard (U.card+((T ∩ S) \ U).card-p) (left ((T ∩ S) \ U)),
      valid (left U) (right S T) (left U \ right S T) R x := by
  obtain ⟨hp,hu,ht⟩ := he
  have hi : together x (left U) := (convert Sum.inl_injective x U).mp hu
  rw [second] at ht
  have hj : together x (right S T) := (convert (injective S) x T).mp ht
  rw [← left_card U,← left_card ((T ∩ S) \ U)]
  apply force hi hj shared
  intro Q hq h
  let V := (U ∪ T).filter (fun i => Sum.inl i ∈ left U ∪ Q)
  have hv : left V = left U ∪ Q := by
    ext z
    constructor
    · intro hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      exact (mem_filter.mp hi).2
    intro hz
    rcases mem_union.mp hz with h₁|h₂
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h₁
      exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_union_left _ hi,hz⟩)
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (hq h₂)
    exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_union_right _ (mem_inter.mp (mem_sdiff.mp hi).1).1,hz⟩)
  rw [← hv,left_card]
  exact hp V ((convert Sum.inl_injective x V).mpr (by change together x (left V);rwa [hv]))

end Indexed
namespace Indexed
variable {n b : ℕ} {w : ℕ → ℝ}

variable {T U V : Finset I}

def bump (m h : ℕ) (c : ℝ) := min (1:ℝ) (h.choose m * c^m)

theorem forced {m : ℕ} {P : (I → Label n b) → Prop}
    (hv : V ⊆ T \ U) (hc : ∀ x, P x → ∃ R ∈ powersetCard m V, valid U T (U \ T) R x)
    (hb : b ≤ n) (hn : 0 < n) (ht : 2*(T.card*b) ≤ n) (hu : 2*(U.card*b+b) ≤ n) :
    amount P ≤ amount (fun x : I → Label n b => together x U ∧ together x T) *
      bump m V.card (price n b (U \ T).card) := by
  have ha : 0 ≤ amount (fun x : I → Label n b => together x U ∧ together x T) := by
    unfold amount;positivity
  rw [bump,mul_min_of_nonneg _ _ ha,mul_one]
  apply le_min
  · apply amount_mono
    intro x hx
    obtain ⟨R,_,hr⟩ := hc x hx
    exact hr.1
  apply (union P _ _ hc).trans
  rw [mul_left_comm,← card_powersetCard,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro R hr
  obtain ⟨hs,he⟩ := mem_powersetCard.mp hr
  rw [← he]
  apply impacts_bound sdiff_subset (hs.trans hv) hb (by unfold price;positivity)
  intro t hx
  exact rate hn (le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right b hx.le)) ht)
    (le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right b
      (card_le_card sdiff_subset)) _)) hu)

end Indexed

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

attribute [local instance 2000] slotsDec
namespace Indexed
variable {n b : ℕ} {w : ℕ → ℝ}

def penalty (n b p s t j q : ℕ) :=
  bump (s+(t-j-q)-p) (t-j-q) (price n b (s-j)) / chance n b j

theorem pay (S U T : Finset I) (p : ℕ) (hb : b ≤ n) (hn : 0 < n)
    (ht : 2*(T.card*b) ≤ n) (hu : 2*(U.card*b+b) ≤ n) :
    amount (simultaneousEvent (n := n) (b := b) S U T p) ≤
      Fintype.card ((I ⊕ I) → Label n b) * chance n b U.card * chance n b T.card *
      penalty n b p U.card T.card (S ∩ U ∩ T).card (T \ S).card := by
  have hv := forced (P := simultaneousEvent (n := n) (b := b) S U T p)
    shared (fun _ => cover) hb hn (by rwa [right_card]) (by rwa [left_card])
  apply hv.trans
  have hh : (left U \ right S T).card = U.card-(S ∩ U ∩ T).card := by
    have hx := card_sdiff_add_card_inter (left U) (right S T)
    rw [inter_comm,meet,left_card,left_card] at hx
    omega
  have hw : ((T ∩ S) \ U).card = T.card-(S ∩ U ∩ T).card-(T \ S).card := by
    have he : T ∩ S ∩ U = S ∩ U ∩ T := by ext;simp;tauto
    have hx := card_sdiff_add_card_inter (T ∩ S) U
    rw [he] at hx
    have := card_sdiff_add_card_inter T S
    omega
  have hp : 0 < chance n b (S ∩ U ∩ T).card := by
    apply chance_pos hb
    have := Nat.mul_le_mul_right b (card_le_card (show S ∩ U ∩ T ⊆ T from inter_subset_right))
    omega
  have he := joint hb (left U) (right S T)
  rw [meet,left_card,left_card,right_card] at he
  rw [hh,left_card,hw,penalty,← he]
  exact le_of_eq (by field_simp)

end Indexed

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Indexed
variable {n b : ℕ} {w : ℕ → ℝ}

def family (S : Finset I) (s t j q : ℕ) :=
  ((choices I s) ×ˢ (choices I t)).filter fun z =>
    (S ∩ z.1 ∩ z.2).card = j ∧ (z.2 \ S).card = q

def code (S : Finset I) (z : Finset I × Finset I) :=
  (S ∩ z.1 ∩ z.2, z.1 \ (S ∩ z.1 ∩ z.2), z.2 \ S, (z.2 ∩ S) \ z.1)

omit [Fintype I] in
theorem unique_code (S : Finset I) : Function.Injective (code S) := by
  rintro ⟨U,T⟩ ⟨V,R⟩ h
  simp only [code,Prod.mk.injEq] at h
  obtain ⟨ha,hb,hc,hd⟩ := h
  have h₁ (X Y : Finset I) : S ∩ X ∩ Y ∪ (X \ (S ∩ X ∩ Y)) = X := by
    exact union_sdiff_of_subset (inter_subset_left.trans inter_subset_right)
  have h₂ (X Y : Finset I) : S ∩ X ∩ Y ∪ ((Y ∩ S) \ X) ∪ (Y \ S) = Y := by
    have hx (A B : Finset I) : A ∩ B ∪ (A \ B) = A := by
      ext i
      constructor
      · intro hi
        rcases mem_union.mp hi with h|h
        · exact (mem_inter.mp h).1
        exact (mem_sdiff.mp h).1
      intro hi
      by_cases h : i ∈ B
      · exact mem_union_left _ (mem_inter.mpr ⟨hi,h⟩)
      exact mem_union_right _ (mem_sdiff.mpr ⟨hi,h⟩)
    rw [show S ∩ X ∩ Y = Y ∩ S ∩ X by ext;simp;tauto,hx,hx]
  have he : U = V := (h₁ U T).symm.trans ((congrArg₂ (· ∪ ·) ha hb).trans (h₁ V R))
  have hf : T = R := (h₂ U T).symm.trans
    ((congrArg₂ (· ∪ ·) (congrArg₂ (· ∪ ·) ha hd) hc).trans (h₂ V R))
  exact Prod.ext he hf

def catalogue (N l s t j q : ℕ) :=
  l.choose j * (N.choose (s-j) * ((N-l).choose q * l.choose (t-j-q)))

theorem pair_count (S : Finset I) (s t j q : ℕ) :
    (family S s t j q).card ≤ catalogue (Fintype.card I) S.card s t j q := by
  let H := powersetCard j S ×ˢ (choices I (s-j) ×ˢ
    (powersetCard q Sᶜ ×ˢ powersetCard (t-j-q) S))
  have he : H.card = catalogue (Fintype.card I) S.card s t j q := by
    simp only [H,catalogue,card_product,count_choices,card_powersetCard,card_compl]
  rw [← he]
  apply card_le_card_of_injOn (code S) _ (unique_code S).injOn
  rintro ⟨U,T⟩ h
  obtain ⟨ha,hj,hq⟩ := mem_filter.mp h
  obtain ⟨hu,ht⟩ := mem_product.mp ha
  have hs := (mem_powersetCard.mp hu).2
  have ht' := (mem_powersetCard.mp ht).2
  have h1 : (U \ (S ∩ U ∩ T)).card = s-j := by
    rw [card_sdiff_of_subset ((inter_subset_left).trans inter_subset_right),hs,hj]
  have h2 : ((T ∩ S) \ U).card = t-j-q := by
    have hu' : T ∩ S ∩ U = S ∩ U ∩ T := by ext;simp;tauto
    have hx := card_sdiff_add_card_inter (T ∩ S) U
    rw [hu',hj] at hx
    have hv := card_sdiff_add_card_inter T S
    rw [hq,ht'] at hv
    omega
  exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_left.trans inter_subset_left,hj⟩,
    mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,h1⟩,
      mem_product.mpr ⟨mem_powersetCard.mpr ⟨fun _ hx => mem_compl.mpr (mem_sdiff.mp hx).2,hq⟩,
        mem_powersetCard.mpr ⟨fun _ hx => (mem_inter.mp (mem_sdiff.mp hx).1).2,h2⟩⟩⟩⟩

end Indexed
namespace Indexed
variable {n b : ℕ} {w : ℕ → ℝ}

def tag (S : Finset I) (z : Finset I × Finset I) :=
  (z.1.card,z.2.card,(S ∩ z.1 ∩ z.2).card,(z.2 \ S).card)

theorem classify (S : Finset I) (s t j q : ℕ) :
    (univ.filter fun z => tag S z = (s,t,j,q)) = family S s t j q := by
  ext z
  simp [tag,family,choices,and_assoc]

theorem peak_sum {J : Type} [Fintype J] {K : Type} [DecidableEq K] (code : J → K) (f : J → ℝ)
    (U : Finset K) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ x, f x ≠ 0 → code x ∈ U ∧
      ((univ.filter fun y => code y = code x).card:ℝ) * f x ≤ c) :
    ∑ x, f x ≤ U.card*c := by
  have hh (k : K) : ∑ x ∈ univ.filter (fun y => code y = k), f x ≤ c := by
    let V := univ.filter (fun y => code y = k)
    by_cases hv : V.Nonempty
    · obtain ⟨x,hx,hm⟩ := exists_max_image V f hv
      have he : code x = k := (mem_filter.mp hx).2
      have ht : (V.card:ℝ)*f x ≤ c := by
        by_cases hz : f x = 0
        · simpa [hz] using hc
        have hl := (h x hz).2
        rw [he] at hl
        exact hl
      rw [← nsmul_eq_mul,← sum_const] at ht
      exact (sum_le_sum hm).trans ht
    change ∑ x ∈ V, f x ≤ c
    simpa [not_nonempty_iff_eq_empty.mp hv] using hc
  have he := sum_le_sum (s := U) fun k _ => hh k
  rw [sum_fiberwise_eq_sum_filter,sum_const,nsmul_eq_mul] at he
  apply le_trans _ he
  apply le_of_eq
  symm
  apply sum_subset (filter_subset _ _)
  intro x hx hx'
  by_contra hz
  exact hx' (mem_filter.mpr ⟨hx,(h x hz).1⟩)

end Indexed
namespace Indexed
variable {n b : ℕ} {w : ℕ → ℝ}

variable {p s t j q r : ℕ} {L : ℝ}

def feasible (p S N s t j q : ℕ) :=
  s ≤ p ∧ t ≤ p ∧ j ≤ s ∧ j+q ≤ t ∧ j ≤ S ∧ q ≤ N-S

def upper (N l n b p s t j q : ℕ) (w : ℕ → ℝ) (L : ℝ) :=
  (catalogue N l s t j q:ℝ) * (w s * w t / L^2) *
    (chance n b s * chance n b t * penalty n b p s t j q)

def piece (S : Finset I) (p r : ℕ) (w : ℕ → ℝ) (L : ℝ)
    (x : I ⊕ I → Label n b) (z : Finset I × Finset I) :=
  if z.1.card ≤ p ∧ z.2.card ≤ p ∧ r < (S ∩ z.1 ∩ z.2).card ∧
      simultaneousEvent S z.1 z.2 p x then w z.1.card * w z.2.card / L^2 else 0

omit [Fintype I] in
theorem piece_nn (S : Finset I) (p r : ℕ) (L : ℝ) (h : ∀ s, 0 ≤ w s)
    (x : I ⊕ I → Label n b) (z : Finset I × Finset I) :
    0 ≤ piece S p r w L x z := by
  unfold piece
  split
  · exact div_nonneg (mul_nonneg (h _) (h _)) (sq_nonneg _)
  exact le_rfl

theorem allowed {S U T : Finset I} (hu : U.card ≤ p) (ht : T.card ≤ p) :
    feasible p S.card (Fintype.card I) U.card T.card (S ∩ U ∩ T).card (T \ S).card := by
  have hh : (S ∩ U ∩ T).card ≤ (T ∩ S).card := by
    apply card_le_card
    intro i hi
    exact mem_inter.mpr ⟨(mem_inter.mp hi).2,(mem_inter.mp (mem_inter.mp hi).1).1⟩
  refine ⟨hu,ht,card_le_card (inter_subset_left.trans inter_subset_right),?_,
    card_le_card (inter_subset_left.trans inter_subset_left),?_⟩
  · have := card_sdiff_add_card_inter T S;omega
  rw [← card_compl]
  exact card_le_card fun _ h => mem_compl.mpr (mem_sdiff.mp h).2

end Indexed

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

attribute [local instance 2000] slotsDec
namespace Indexed
variable {n b : ℕ} {w : ℕ → ℝ}

variable {p s t j q r : ℕ} {L C : ℝ}

def loadSum (S : Finset I) (n b p r : ℕ) (w : ℕ → ℝ) (L : ℝ) (z : Finset I × Finset I) :=
  ∑ x : I ⊕ I → Label n b, piece S p r w L x z

theorem cap (S U T : Finset I) (hb : b ≤ n) (hn : 0 < n)
    (hp : 2*(p*b+b) ≤ n) (h : ∀ s, 0 ≤ w s)
    (he : loadSum S n b p r w L (U,T) ≠ 0) :
    feasible p S.card (Fintype.card I) U.card T.card (S ∩ U ∩ T).card (T \ S).card ∧
    r < (S ∩ U ∩ T).card ∧
    ((family S U.card T.card (S ∩ U ∩ T).card (T \ S).card).card:ℝ) * loadSum S n b p r w L (U,T) ≤
      Fintype.card ((I ⊕ I) → Label n b) *
        upper (Fintype.card I) S.card n b p U.card T.card
          (S ∩ U ∩ T).card (T \ S).card w L := by
  have hh : U.card ≤ p ∧ T.card ≤ p ∧ r < (S ∩ U ∩ T).card := by
    by_contra hg
    apply he
    exact sum_eq_zero fun x _ => by
      unfold piece;split
      next h' => exact (hg ⟨h'.1,h'.2.1,h'.2.2.1⟩).elim
      rfl
  refine ⟨allowed hh.1 hh.2.1,hh.2.2,?_⟩
  have ht := pay S U T p hb hn
    (by have := Nat.mul_le_mul_right b hh.2.1;omega)
    (by have := Nat.mul_le_mul_right b hh.1;omega)
  let D := w U.card*w T.card/L^2
  have hd : 0 ≤ D := div_nonneg (mul_nonneg (h _) (h _)) (sq_nonneg _)
  have hx : loadSum S n b p r w L (U,T) =
      amount (simultaneousEvent (n := n) (b := b) S U T p) * D := by
    rw [loadSum,amount_eq,sum_mul]
    apply sum_congr rfl
    intro x _
    simp only [piece,hh.1,hh.2.1,hh.2.2,true_and]
    split <;> simp [D]
  have hj := Nat.cast_le (α := ℝ) |>.mpr (pair_count S U.card T.card
    (S ∩ U ∩ T).card (T \ S).card)
  rw [hx]
  apply (mul_le_mul hj (mul_le_mul_of_nonneg_right ht hd)
    (mul_nonneg (by unfold amount;positivity) hd) (by positivity)).trans
  unfold D upper
  exact le_of_eq (by ring)

end Indexed
namespace Indexed
variable {n b : ℕ} {w : ℕ → ℝ}

variable {p r : ℕ} {L C : ℝ}

def envelope (N l n b p r : ℕ) (w : ℕ → ℝ) (L C : ℝ) :=
  ∀ s t j q, feasible p l N s t j q → r < j →
    upper N l n b p s t j q w L ≤ C

theorem table (S : Finset I) (hb : b ≤ n) (hn : 0 < n)
    (hp : 2*(p*b+b) ≤ n) (h : ∀ s, 0 ≤ w s) (hc : 0 ≤ C)
    (he : envelope (Fintype.card I) S.card n b p r w L C) :
    ∑ x : I ⊕ I → Label n b, ∑ z, piece S p r w L x z ≤
      (p+1:ℝ)^4 * (Fintype.card ((I ⊕ I) → Label n b) * C) := by
  let H := range (p+1)
  let U := H ×ˢ H ×ˢ H ×ˢ H
  have hx : (U.card:ℝ) = (p+1:ℝ)^4 := by
    simp only [U,H,card_product,card_range,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    ring
  rw [sum_comm,← hx]
  apply peak_sum (tag S) (loadSum S n b p r w L) U _ (by positivity)
  rintro ⟨A,T⟩ hh
  obtain ⟨ha,hj,hp'⟩ := cap S A T hb hn hp h hh
  constructor
  · simp only [tag,U,H,mem_product,mem_range]
    unfold feasible at ha
    omega
  change ((univ.filter fun y => tag S y = (A.card,T.card,(S ∩ A ∩ T).card,(T \ S).card)).card:ℝ) * _ ≤ _
  rw [classify S A.card T.card (S ∩ A ∩ T).card (T \ S).card]
  exact hp'.trans (mul_le_mul_of_nonneg_left (he _ _ _ _ ha hj) (by positivity))

end Indexed

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

attribute [local instance 2000] slotsDec
namespace Indexed
variable {n b : ℕ} {w : ℕ → ℝ}

variable {p r : ℕ} {L : ℝ}
open Tensor

def bad (p : ℕ) (W : System I (Label n b)) (L : ℝ) (x : I → Label n b) :=
  ¬bounded p x ∨ W.Z x < L

def miss (p : ℕ) (W : System I (Label n b)) (L : ℝ) (x : I → Label n b) : ℝ :=
  if bad p W L x then 1 else 0

theorem point (S : Finset I) (L : ℝ) (hL : 0 < L) (p r : ℕ)
    (h : ∀ s, 0 ≤ w s) (hp : 0 < w 0) (x : I ⊕ I → Label n b)
    (U T : Finset I)
    (hl : ¬ bad p (model I n b h hp) L (duo x).1)
    (hr : ¬ bad p (model I n b h hp) L (join S (duo x))) :
    let W := model I n b h hp
    W.prob (duo x).1 U * W.prob (join S (duo x)) T * ((S ∩ U ∩ T).card:ℝ) ≤
      W.prob (duo x).1 U * W.prob (join S (duo x)) T * r +
      (Fintype.card I:ℝ) * piece S p r w L x (U,T) := by
  let W := model I n b h hp
  let y := (duo x).1
  let z := join S (duo x)
  have ht : 0 ≤ W.prob y U * W.prob z T := mul_nonneg (W.prob_nn _ _) (W.prob_nn _ _)
  have hz : 0 ≤ (Fintype.card I:ℝ)*piece S p r w L x (U,T) :=
    mul_nonneg (by positivity) (piece_nn _ _ _ _ h _ _)
  change W.prob y U * W.prob z T * _ ≤ W.prob y U * W.prob z T * _ + _
  by_cases hh : (S ∩ U ∩ T).card ≤ r
  · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (by exact_mod_cast hh) ht) hz
  by_cases hs : together y U ∧ together z T
  · obtain ⟨hx,ha⟩ := not_or.mp hl
    obtain ⟨hy,hb⟩ := not_or.mp hr
    have hb₁ : bounded p y := not_not.mp hx
    have hb₂ : bounded p z := not_not.mp hy
    have hv : piece S p r w L x (U,T) = w U.card*w T.card/L^2 := by
      unfold piece
      exact ite_eq_left ⟨hb₁ _ hs.1,hb₂ _ hs.2,lt_of_not_ge hh,hb₁,hs.1,hs.2⟩
    have hd : W.prob y U * W.prob z T ≤ piece S p r w L x (U,T) := by
      rw [hv,System.prob,System.prob,div_mul_div_comm]
      have ha' : L ≤ W.Z y := le_of_not_gt ha
      have hb' : L ≤ W.Z z := le_of_not_gt hb
      change W.w y U * W.w z T / _ ≤ _
      rw [show W.w y U = w U.card by simp [W,model,hs.1],
          show W.w z T = w T.card by simp [W,model,hs.2]]
      exact div_le_div_of_nonneg_left (mul_nonneg (h _) (h _)) (by positivity)
        (by rw [sq];exact mul_le_mul ha' hb' hL.le (W.strict _).le)
    apply le_add_of_nonneg_of_le (mul_nonneg ht (by positivity))
    rw [mul_comm (Fintype.card I:ℝ)]
    exact mul_le_mul hd (by exact_mod_cast card_le_univ (S ∩ U ∩ T)) (by positivity) (ht.trans hd)
  have he : W.prob y U * W.prob z T = 0 := by
    by_cases h' : together y U
    · have ha : ¬ together z T := fun h'' => hs ⟨h',h''⟩
      simp [System.prob,W,model,ha]
    simp [System.prob,W,model,h']
  rw [he,zero_mul,zero_mul,zero_add]
  exact hz

end Indexed
namespace Indexed
variable {n b : ℕ} {w : ℕ → ℝ}

variable {p r : ℕ} {L : ℝ}

theorem cover_cost (S : Finset I) (L : ℝ) (hL : 0 < L) (p r : ℕ)
    (h : ∀ s, 0 ≤ w s) (hp : 0 < w 0) (x : I ⊕ I → Label n b) :
    let W := model I n b h hp
    W.common S (duo x).1 (join S (duo x)) ≤
      r + (Fintype.card I:ℝ) * ((∑ z, piece S p r w L x z) +
        (miss p W L (duo x).1 + miss p W L (join S (duo x)))) := by
  let W := model I n b h hp
  let y := (duo x).1
  let z := join S (duo x)
  have hn : 0 ≤ ∑ u, piece S p r w L x u :=
    sum_nonneg fun _ _ => piece_nn _ _ _ _ h _ _
  have hh : W.common S y z ≤ (Fintype.card I:ℝ) :=
    (W.common_le _ _ _).trans (by exact_mod_cast card_le_univ S)
  change W.common S y z ≤ _ + _ * (_ + (miss p W L y + miss p W L z))
  by_cases hb : bad p W L y ∨ bad p W L z
  · have ht : 1 ≤ miss p W L y + miss p W L z := by
      unfold miss;split_ifs <;> norm_num; tauto
    apply hh.trans
    apply le_add_of_nonneg_of_le (by positivity)
    exact le_mul_of_one_le_right (by positivity) (by linarith)
  obtain ⟨h1,h2⟩ := not_or.mp hb
  rw [miss,miss,ite_eq_right h1,ite_eq_right h2,zero_add,add_zero,Fintype.sum_prod_type]
  have ht := sum_le_sum (s := univ) fun U _ =>
    sum_le_sum (s := univ) fun T _ => point S L hL p r h hp x U T h1 h2
  apply ht.trans
  simp only [sum_add_distrib,← sum_mul,← mul_sum,System.normalize,mul_one,one_mul,le_refl]

end Indexed

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

attribute [local instance 2000] slotsDec
namespace Indexed
variable {n b : ℕ} {w : ℕ → ℝ}

def commute (S : Finset I) (z : Pair I A) : Pair I A := (join S z,join S (z.2,z.1))

omit [Fintype I] [Fintype A] in
theorem commute_twice (S : Finset I) : Function.Involutive (commute S (A := A)) := by
  intro z
  ext i <;> by_cases h : i ∈ S <;> simp [commute,join,h]

theorem project (S : Finset I) (f : (I → A) → ℝ) :
    ∑ x : I ⊕ I → A, (f (duo x).1 + f (join S (duo x))) =
      2*Fintype.card (I → A)*∑ y, f y := by
  let e : Equiv.Perm (Pair I A) := ⟨commute S,commute S,commute_twice _,commute_twice _⟩
  have h := Equiv.sum_comp e (fun z => f z.1)
  change ∑ z : Pair I A, f (join S z) = _ at h
  have ht := Equiv.sum_comp (duo (I := I) (A := A)) (fun z => f z.1 + f (join S z))
  rw [ht,sum_add_distrib,h,Fintype.sum_prod_type]
  simp [← mul_sum]
  ring

theorem projected (S : Finset I) (g : (I → A) → (I → A) → ℝ) :
    ∑ z : Pair I A, g z.1 (join S z) =
      ∑ x : I ⊕ I → A, g (duo x).1 (join S (duo x)) :=
  (Equiv.sum_comp duo (fun z => g z.1 (join S z))).symm

end Indexed

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

attribute [local instance 2000] slotsDec
namespace Indexed
variable {n b : ℕ} {w : ℕ → ℝ}

variable {p r : ℕ} {L C : ℝ}

theorem slots (I A : Type) [Fintype I] [Fintype A] :
    (Fintype.card ((I ⊕ I) → A):ℝ) = (Fintype.card (I → A):ℝ)^2 := by
  rw [Fintype.card_congr (duo (I := I) (A := A)),Fintype.card_prod,Nat.cast_mul,sq]

theorem common_sum (S : Finset I) (hb : b ≤ n) (hn : 0 < n)
    (hp : 2*(p*b+b) ≤ n) (h : ∀ s, 0 ≤ w s) (hw : 0 < w 0) (hc : 0 ≤ C)
    (hL : 0 < L) (he : envelope (Fintype.card I) S.card n b p r w L C) :
    let W := model I n b h hw
    let M := (Fintype.card (I → Label n b):ℝ)
    ∑ z : Pair I (Label n b), W.common S z.1 (join S z) ≤
      r*M^2 + Fintype.card I * ((p+1:ℝ)^4*(M^2*C) +
        2*M*∑ y, miss p W L y) := by
  let W := model I n b h hw
  have hh := sum_le_sum (s := univ) fun x _ => cover_cost (n := n) (b := b) S L hL p r h hw x
  dsimp only at hh ⊢
  rw [projected S (W.common S)]
  apply hh.trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,slots,← mul_sum,sum_add_distrib,
    project S (miss p W L),mul_comm _ (r:ℝ)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (by simpa only [slots] using table S hb hn hp h hc he) le_rfl) (by positivity))

end Indexed
namespace Indexed
variable {n b : ℕ} {w : ℕ → ℝ}

variable {p r R k cut : ℕ} {L C D c : ℝ}

theorem fluctuation (I : Type) [Fintype I] (hb : b ≤ n) (hn : 0 < n)
    (hp : 2*(p*b+b) ≤ n) (h : ∀ s, 0 ≤ w s) (hw : 0 < w 0) (hc : 0 ≤ C)
    (hc' : 0 ≤ c) (hs : ∀ s, w (s+1) ≤ c*w s)
    (hk : 0 < k) (hk' : 2*k ≤ Fintype.card I) (hs' : 2*k*cut ≤ R*Fintype.card I)
    (support : ∀ s, w s ≠ 0 → s ≤ cut)
    (hL : 0 < L) (he : ∀ l, l+k ≤ Fintype.card I →
      envelope (Fintype.card I) l n b p r w L C)
    (hm : ∑ x, miss p (model I n b h hw) L x ≤ D * Fintype.card (I → Label n b))
    (ht : (r:ℝ) + Fintype.card I * ((p+1:ℝ)^4*C + 2*D) ≤ R) :
    let W := model I n b h hw
    ∑ z : Pair I (Label n b), (W.F z.1 - W.F z.2)^2 ≤
      2*(1+log (1+c))^2*(Fintype.card (I → Label n b):ℝ)^2 *
        (R*(2+log (Fintype.card I))) := by
  let M := (Fintype.card (I → Label n b):ℝ)
  have hM : 0 ≤ M := by unfold M; positivity
  have limited : ∀ x T, (model I n b h hw).w x T ≠ 0 → T.card ≤ cut := by
    intro x T ht
    apply support
    intro hz
    simp [model,hz] at ht
  apply System.wide _ (fun i x => increment h hw hc' hs i x) limited hk hk' hs'
  intro S hS
  apply (common_sum S hb hn hp h hw hc hL (he _ hS)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right ht (sq_nonneg M))
  have hh := mul_le_mul_of_nonneg_left hm
    (show 0 ≤ (Fintype.card I:ℝ)*(2*M) by positivity)
  unfold M at *
  linarith only [hh]

end Indexed

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Indexed
variable {n b : ℕ} {w : ℕ → ℝ}

theorem exceed (I : Type) [Fintype I] (p : ℕ) (hb : b ≤ n) :
    amount (fun x : I → Label n b => ¬ bounded p x) ≤
      (Fintype.card I).choose (p+1) * (Fintype.card (I → Label n b)*chance n b (p+1)) := by
  rw [← count_choices I,← nsmul_eq_mul,← sum_const]
  have hh (x : I → Label n b) (hx : ¬bounded p x) :
      ∃ T ∈ choices I (p+1), together x T := by
    unfold bounded at hx
    push Not at hx
    obtain ⟨U,hu,he⟩ := hx
    obtain ⟨T,ht,hc⟩ := exists_subset_card_eq he
    exact ⟨T,mem_powersetCard.mpr ⟨subset_univ _,hc⟩,shrink hu ht⟩
  apply (union _ _ (fun T x => together x T) hh).trans
  apply sum_le_sum
  intro T hT
  rw [single hb,(mem_powersetCard.mp hT).2]

open Tensor
theorem missing (I : Type) [Fintype I] (p : ℕ) (hb : b ≤ n)
    (W : System I (Label n b)) {L D : ℝ} (_hL : 0 < L)
    (hh : freq (fun x => W.F x ≤ log L) ≤ D) :
    ∑ x, miss p W L x ≤
      ((Fintype.card I).choose (p+1)*chance n b (p+1)+D)*Fintype.card (I → Label n b) := by
  have he := exceed I p hb
  have hl : 0 < Fintype.card (Label n b) := by
    rw [Fintype.card_coe,card_powersetCard,card_univ,Fintype.card_fin]
    exact Nat.choose_pos hb
  rw [freq,av,div_le_iff₀ (by rw [Fintype.card_fun];positivity)] at hh
  have hx (x : I → Label n b) : miss p W L x ≤
      (@ite ℝ (¬ bounded p x) (Classical.propDecidable _) 1 0) + (@ite ℝ (W.F x ≤ log L) (Classical.propDecidable _) 1 0) := by
    by_cases hy : bounded p x
    · by_cases hz : W.Z x < L
      · have hf : W.F x ≤ log L := log_le_log (W.strict x) hz.le
        simp [miss,bad,hy,hz,hf]
      simp [miss,bad,hy,hz]
      split <;> norm_num
    simp [miss,bad,hy]
    split <;> norm_num
  apply (sum_le_sum (s := univ) fun x _ => hx x).trans
  rw [sum_add_distrib]
  rw [amount_eq] at he
  linarith

end Indexed
namespace Indexed
variable {n b : ℕ} {w : ℕ → ℝ}

structure Budget (N n b : ℕ) (w : ℕ → ℝ) where
  hn : 0 < n
  hb : b ≤ n
  nn : ∀ s, 0 ≤ w s
  pos : 0 < w 0
  c : ℝ
  cost : 0 ≤ c
  ratio : ∀ s, w (s+1) ≤ c*w s
  cut : ℕ
  support : ∀ k, w k ≠ 0 → k ≤ cut
  s : ℕ
  a : ℕ
  p : ℕ
  r : ℕ
  R : ℕ
  k : ℕ
  hk : 0 < k
  hk' : 2*k ≤ N
  last : 2*k*cut ≤ R*N
  width : 2*(p*b+b) ≤ n
  usable : s ≤ p
  active : 0 < w s
  t : ℝ
  tilt : 0 ≤ t
  small : t * log (1+c) ≤ 1
  m : ℝ
  d : ℝ
  enough : 0 < m
  mean : (a+1:ℝ)*(2*m) ≤ N.choose s * ((a+1:ℝ)-((N-s:ℕ):ℝ)*share n b s) * chance n b s
  D : ℝ
  tail : N.choose s * chance n b s ^ 2 * row n b N a s *
    exp (4*t^2*((1+log (1+c))^2*cut)-t*d) ≤ m^2*D
  C : ℝ
  price : 0 ≤ C
  cover : ∀ l, l+k ≤ N → envelope N l n b p r w (exp (log (w s*m)-d)) C
  sum : (r:ℝ)+N*((p+1:ℝ)^4*C+2*(N.choose (p+1)*chance n b (p+1)+D)) ≤ R

theorem Budget.variance (B : Budget (Fintype.card I) n b w) :
    let W := model I n b B.nn B.pos
    ∑ z : Pair I (Label n b), (W.F z.1-W.F z.2)^2 ≤
      2*(1+log (1+B.c))^2*(Fintype.card (I → Label n b):ℝ)^2 *
        (B.R*(2+log (Fintype.card I))) := by
  have hr : 2*(B.s*b+b) ≤ n :=
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right b B.usable) _)).trans B.width
  have ht := left_tail I B.hb B.hn hr B.nn B.pos B.cost B.ratio B.support B.tilt
    B.small B.enough B.active B.mean B.d
  have hl := le_of_mul_le_mul_left (ht.trans B.tail) (pow_pos B.enough 2)
  refine fluctuation I B.hb B.hn B.width B.nn B.pos B.price B.cost B.ratio
    B.hk B.hk' B.last B.support (exp_pos _) B.cover (missing I _ B.hb _ (exp_pos _) ?_) B.sum
  rw [log_exp]
  exact hl

end Indexed

end Response.Zigzag.Replica
end
