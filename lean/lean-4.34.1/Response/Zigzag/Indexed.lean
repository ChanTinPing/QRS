module

public import Response.Zigzag.Replica
public import Response.Zigzag.Match
public import Response.Zigzag.Share
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Indexed
variable {n b : ℕ} {w : ℕ → ℝ}

def together (x : I → Label n b) (T : Finset I) :=
  ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (x i).val (x j).val

omit [Fintype I] in
theorem shrink {x : I → Label n b} {T U : Finset I} (h : together x T) (hu : U ⊆ T) :
    together x U := fun i hi j hj => h i (hu hi) j (hu hj)

def model (I : Type) (n b : ℕ) (h : ∀ s, 0 ≤ w s) (hp : 0 < w 0) : System I (Label n b) where
  w := fun x T => if together x T then w T.card else 0
  nn := by intro x T;split;exact h _;exact le_rfl
  pos := by intro x;simpa [together] using hp
  depends := by
    intro T x y he
    have hh : together x T ↔ together y T := by
      constructor
      · intro hx i hi j hj hn
        rw [← he i hi,← he j hj]
        exact hx i hi j hj hn
      intro hy i hi j hj hn
      rw [he i hi,he j hj]
      exact hy i hi j hj hn
    rw [hh]

omit [Fintype I] in
theorem deletion (h : ∀ s, 0 ≤ w s) (hp : 0 < w 0) {c : ℝ} (hc : 0 ≤ c)
    (hs : ∀ s, w (s+1) ≤ c*w s) (i : I) (x : I → Label n b) (T : Finset I)
    (hi : i ∈ T) :
    (model I n b h hp).w x T ≤ c * (model I n b h hp).w x (T.erase i) := by
  by_cases ht : together x T
  · have he := shrink ht (erase_subset i T)
    have hy := hs (T.erase i).card
    rw [card_erase_add_one hi] at hy
    simpa [model,ht,he] using hy
  have hn := mul_nonneg hc ((model I n b h hp).nn x (T.erase i))
  simpa [model,ht] using hn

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

omit [Fintype A] in
theorem remove_sum (W : System I A) (i : I) (x : I → A) :
    (∑ T : Finset I, if i ∈ T then W.w x (T.erase i) else 0) = W.deleted i x := by
  rw [← sum_filter,System.deleted]
  have he (T : Finset I) : (if i ∈ T then 0 else W.w x T) = (if i ∉ T then W.w x T else 0) := by simp
  simp only [he]
  rw [← sum_filter]
  refine sum_bij' (fun T _ => T.erase i) (fun T _ => insert i T) ?_ ?_ ?_ ?_ ?_
  · simp
  · simp
  · intro T hT
    exact insert_erase (mem_filter.mp hT).2
  · intro T hT
    exact erase_insert (mem_filter.mp hT).2
  · intros;rfl

theorem increment (h : ∀ s, 0 ≤ w s) (hp : 0 < w 0) {c : ℝ} (hc : 0 ≤ c)
    (hs : ∀ s, w (s+1) ≤ c*w s) (i : I) (x : I → Label n b) :
    (model I n b h hp).removal.gain i x ≤ log (1+c) := by
  let W := model I n b h hp
  change log (W.Z x) - log (W.deleted i x) ≤ log (1+c)
  rw [← log_div (W.strict x).ne' (W.positive i x).ne']
  apply log_le_log (div_pos (W.strict x) (W.positive i x))
  have he : c * W.deleted i x = ∑ T : Finset I, c * (if i ∈ T then W.w x (T.erase i) else 0) := by
    rw [← remove_sum W i x,mul_sum]
  rw [div_le_iff₀ (W.positive i x),add_mul,one_mul,he,System.deleted,← sum_add_distrib]
  apply sum_le_sum
  intro T _
  by_cases hi : i ∈ T
  · simpa [hi] using deletion h hp hc hs i x T hi
  simp [hi]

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

def windows (P : (I → A) → Prop) := univ.filter P

def shuffle (i : I) (u : (I → A) × A) :=
  (Function.update u.1 i u.2,u.1 i)

omit [Fintype A] [Fintype I] in
theorem twice (i : I) : Function.Involutive (shuffle (A := A) i) := by
  intro x
  simp [shuffle]

theorem exchange (i : I) (P : (I → A) → Prop) :
    (windows P).card * Fintype.card A =
    ∑ x : I → A, (univ.filter fun y => P (Function.update x i y)).card := by
  let e : Equiv.Perm ((I → A) × A) :=
    ⟨shuffle i,shuffle i,twice i,twice i⟩
  have hh := Equiv.sum_comp e (fun u => if P u.1 then 1 else (0:ℕ))
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at hh
  change (∑ x : I → A, ∑ y : A, if P (Function.update x i y) then 1 else (0:ℕ)) = _ at hh
  simp only [← sum_filter,sum_const,smul_eq_mul,mul_one] at hh
  rw [hh]
  have hc (x : I → A) : (univ.filter fun _ : A => P x).card =
      if P x then Fintype.card A else 0 := by by_cases hx : P x <;> simp [hx]
  simp only [hc,← sum_filter,sum_const,smul_eq_mul,windows]

theorem expose (i : I) (P Q : (I → A) → Prop) (k : ℕ)
    (h : ∀ x, (univ.filter fun y => P (Function.update x i y)).card = if Q x then k else 0) :
    (windows P).card * Fintype.card A = (windows Q).card * k := by
  rw [exchange i P]
  simp only [h,← sum_filter,sum_const,smul_eq_mul,windows]

def occupied (x : I → Label n b) (T : Finset I) := T.biUnion fun i => (x i).val

omit [Fintype I] in
theorem filled {x : I → Label n b} {T : Finset I} (h : together x T) :
    (occupied x T).card = T.card*b := by
  rw [occupied,card_biUnion]
  · have he (i : I) : (x i).val.card = b := (mem_powersetCard.mp (x i).property).2
    simp [he]
  exact fun i hi j hj hne => h i hi j hj hne

end Indexed
namespace Indexed
variable {n b : ℕ} {w : ℕ → ℝ}

variable {P : (I → Label n b) → Prop} {T U : Finset I} {i : I}

omit [Fintype I] in
theorem expose_label (hi : i ∉ T) (x : I → Label n b) (y : Label n b) :
    together (Function.update x i y) (insert i T) ↔
    together x T ∧ y ∈ fresh (occupied x T) b := by
  have hx (j) (hj : j ∈ T) : Function.update x i y j = x j :=
    Function.update_of_ne (by rintro rfl;contradiction) _ _
  simp only [fresh,mem_filter,mem_univ,true_and,occupied,disjoint_biUnion_right]
  constructor
  · intro h
    constructor
    · intro j hj k hk hjk
      simpa only [hx j hj,hx k hk] using h j (mem_insert_of_mem hj) k (mem_insert_of_mem hk) hjk
    intro j hj
    simpa only [hx j hj,Function.update_self] using
      h i (mem_insert_self i T) j (mem_insert_of_mem hj) (by rintro rfl; contradiction)
  rintro ⟨ha,hb⟩ j hj k hk hn
  rcases mem_insert.mp hj with rfl|hj' <;> rcases mem_insert.mp hk with rfl|hk'
  · contradiction
  · rw [Function.update_self,hx _ hk']
    exact hb _ hk'
  · rw [Function.update_self,hx _ hj']
    exact (hb _ hj').symm
  rw [hx _ hj',hx _ hk']
  exact ha _ hj' _ hk' hn

omit [Fintype I] in
theorem untouched (hi : i ∉ T) (x : I → Label n b) (y : Label n b) :
    together (Function.update x i y) T ↔ together x T := by
  have hx (j) (hj : j ∈ T) : Function.update x i y j = x j :=
    Function.update_of_ne (by rintro rfl;contradiction) _ _
  constructor <;> intro h j hj k hk hn <;>
    simpa only [hx j hj,hx k hk] using h j hj k hk hn

theorem extend (hi : i ∉ T)
    (hp : ∀ x y, P (Function.update x i y) ↔ P x) :
    (windows (fun x => P x ∧ together x (insert i T))).card * Fintype.card (Label n b) =
      (windows (fun x => P x ∧ together x T)).card * (n-T.card*b).choose b := by
  apply expose i
  intro x
  simp only [hp,expose_label hi,← and_assoc]
  by_cases h : P x ∧ together x T
  · have he : univ.filter (fun y => y ∈ fresh (occupied x T) b) = fresh (occupied x T) b := by
      ext;simp
    simp only [h,true_and,he,num_fresh,filled h.2,ite_true]
  simp [h]

end Indexed
namespace Indexed
variable {n b : ℕ} {w : ℕ → ℝ}

def share (n b s : ℕ) := ((n-s*b).choose b:ℝ) / Fintype.card (Label n b)
def chance (n b s : ℕ) := ∏ j ∈ range s, share n b j

def amount (P : (I → A) → Prop) : ℝ := (windows P).card

variable {T U : Finset I} {i : I}

theorem add_label (hb : b ≤ n) (hi : i ∉ T) {P : (I → Label n b) → Prop}
    (hp : ∀ x y, P (Function.update x i y) ↔ P x) :
    amount (fun x => P x ∧ together x (insert i T)) =
      amount (fun x => P x ∧ together x T) * share n b T.card := by
  have hn : 0 < Fintype.card (Label n b) := by
    rw [Fintype.card_coe,card_powersetCard,card_univ,Fintype.card_fin]
    exact Nat.choose_pos hb
  rw [share,← mul_div_assoc,eq_div_iff (by positivity)]
  unfold amount
  exact_mod_cast extend hi hp

theorem single (hb : b ≤ n) (T : Finset I) :
    amount (fun x : I → Label n b => together x T) =
      Fintype.card (I → Label n b) * chance n b T.card := by
  induction T using Finset.induction_on with
  | empty => simp [chance,amount,windows,together]
  | @insert i T hi ih =>
    have hx := add_label (P := fun _ => True) hb hi (by simp)
    simp only [true_and] at hx
    rw [hx,ih,card_insert_of_notMem hi]
    unfold chance
    rw [prod_range_succ,mul_assoc]

theorem joint (hb : b ≤ n) (U T : Finset I) :
    amount (fun x : I → Label n b => together x U ∧ together x T) *
      chance n b (T ∩ U).card =
      Fintype.card (I → Label n b) * chance n b U.card * chance n b T.card := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases hs : T ⊆ U
    · have he (x : I → Label n b) : together x U ∧ together x T ↔ together x U :=
        and_iff_left_of_imp (fun h => shrink h hs)
      simp only [he,inter_eq_left.mpr hs,single hb]
    obtain ⟨i,hi,hj⟩ := not_subset.mp hs
    have hh := ih (T.erase i) (erase_ssubset hi)
    have he : T ∩ U = T.erase i ∩ U := by ext x;simp;grind
    have ht := add_label (P := fun x => together x U) hb (notMem_erase i T) (untouched hj)
    rw [insert_erase hi] at ht
    have hc : chance n b T.card = chance n b (T.erase i).card * share n b (T.erase i).card := by
      unfold chance
      conv_lhs => rw [← card_erase_add_one hi,prod_range_succ]
    rw [ht,he,hc, mul_right_comm,hh,mul_assoc]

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

def options (x : I → Label n b) (T : Finset I) :=
  Tᶜ.filter fun i => together x (insert i T)

def keep (a : ℕ) (x : I → Label n b) (T : Finset I) :=
  together x T ∧ (options x T).card ≤ a

theorem amount_eq (P : (I → A) → Prop) :
    amount P = ∑ x, if P x then (1:ℝ) else 0 := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rfl

theorem expected_more (hb : b ≤ n) (T : Finset I) :
    ∑ x : I → Label n b, ((options x T).card:ℝ) =
      ((Tᶜ).card:ℝ) * (amount (fun x : I → Label n b => together x T) * share n b T.card) := by
  have he (x : I → Label n b) : ((options x T).card:ℝ) =
      ∑ i ∈ Tᶜ, if together x (insert i T) then (1:ℝ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one];rfl
  simp only [he]
  rw [sum_comm,← nsmul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro i hi
  have ht := add_label (P := fun _ => True) hb (mem_compl.mp hi) (by simp)
  simp only [true_and] at ht
  rw [← ht,amount_eq]

theorem retained (hb : b ≤ n) (T : Finset I) (a : ℕ) :
    ((a:ℝ)+1-(Tᶜ).card*share n b T.card) *
      (Fintype.card (I → Label n b)*chance n b T.card) ≤
      (a+1:ℝ)*amount (fun x : I → Label n b => keep a x T) := by
  have hh (x : I → Label n b) :
      (a+1:ℝ)*(if together x T then (1:ℝ) else 0) ≤
      (a+1:ℝ)*(if keep a x T then (1:ℝ) else 0) + (options x T).card := by
    unfold keep
    by_cases ht : together x T
    · by_cases h : (options x T).card ≤ a
      · simp [ht,h]
      have he : (a:ℝ)+1 ≤ (options x T).card := by exact_mod_cast Nat.lt_of_not_ge h
      simpa [ht,h] using he
    simp [ht]
  have hs := sum_le_sum (s := univ) fun x _ => hh x
  rw [sum_add_distrib,← mul_sum,← mul_sum,expected_more hb,← amount_eq,← amount_eq,single hb] at hs
  linarith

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

variable {T U : Finset I} {i : I}

def hits (U : Finset (Fin n)) (s : Label n b) := ¬ Disjoint s.val U

theorem count_hits (W U : Finset (Fin n)) :
    (univ.filter (fun y : Label n b => y ∈ fresh W b ∧ hits U y)).card ≤
       (n-W.card).choose b - (n-W.card-U.card).choose b := by
  have he : (univ.filter (fun y : Label n b => y ∈ fresh W b ∧ hits U y)) =
      fresh W b \ fresh (W ∪ U) b := by
    ext y
    simp [fresh,hits,disjoint_union_right]
    tauto
  have hu : fresh (W ∪ U) b ⊆ fresh W b := by
    intro y hy
    exact mem_filter.mpr ⟨mem_univ _,(disjoint_union_right.mp (mem_filter.mp hy).2).1⟩
  rw [he,card_sdiff_of_subset hu,num_fresh,num_fresh]
  exact Nat.sub_le_sub_left (Nat.choose_mono _ (by have := card_union_le W U;omega)) _

omit [Fintype I] in
theorem occupied_mono (x : I → Label n b) (h : U ⊆ T) : occupied x U ⊆ occupied x T := by
  intro j hj
  obtain ⟨i,hi,hj⟩ := mem_biUnion.mp hj
  exact mem_biUnion.mpr ⟨i,h hi,hj⟩

omit [Fintype I] in
theorem fixed (hi : i ∉ U) (x : I → Label n b) (y : Label n b) :
    occupied (Function.update x i y) U = occupied x U := by
  apply biUnion_congr rfl
  intro j hj
  rw [Function.update_of_ne (by rintro rfl; contradiction : j ≠ i)]

def impacts (x : I → Label n b) (D R : Finset I) :=
  ∀ j ∈ R, hits (occupied x D) (x j)

omit [Fintype I] in
theorem impacts_step {D R : Finset I} (hi : i ∉ D) (hj : i ∉ R)
    (x : I → Label n b) (y : Label n b) :
    impacts (Function.update x i y) D (insert i R) ↔
      impacts x D R ∧ hits (occupied x D) y := by
  simp only [impacts,fixed hi,forall_mem_insert,Function.update_self]
  rw [and_comm]
  refine and_congr ?_ Iff.rfl
  exact forall_congr' fun j => forall_congr' fun h => by
    rw [Function.update_of_ne (by rintro rfl; contradiction : j ≠ i)]

end Indexed
namespace Indexed
variable {n b : ℕ} {w : ℕ → ℝ}

variable {T U D R : Finset I} {i : I}

def valid (U T D R : Finset I) (x : I → Label n b) :=
  (together x U ∧ together x T) ∧ impacts x D R

def loss (n b d t : ℕ) := (n-t*b).choose b - (n-t*b-d*b).choose b

theorem hits_extend (hd : D ⊆ U) (hi : i ∉ T) (hj : i ∉ U) (hk : i ∉ R) :
    (windows (valid (n := n) (b := b) U (insert i T) D (insert i R))).card *
      Fintype.card (Label n b) ≤
    (windows (valid (n := n) (b := b) U T D R)).card * loss n b D.card T.card := by
  rw [exchange i]
  have he : (windows (valid (n := n) (b := b) U T D R)).card * loss n b D.card T.card =
      ∑ x : I → Label n b, if valid U T D R x then loss n b D.card T.card else 0 := by
    rw [← sum_filter,sum_const,smul_eq_mul];rfl
  rw [he]
  apply sum_le_sum
  intro x _
  have hn : i ∉ D := fun h => hj (hd h)
  have hh (y : Label n b) :
      valid U (insert i T) D (insert i R) (Function.update x i y) ↔
        valid U T D R x ∧ (y ∈ fresh (occupied x T) b ∧ hits (occupied x D) y) := by
    rw [valid,valid,untouched hj,expose_label hi,impacts_step hn hk]
    tauto
  simp only [hh]
  by_cases hv : valid U T D R x
  · simp only [hv,true_and,ite_true]
    have ht := count_hits (b := b) (occupied x T) (occupied x D)
    rw [filled hv.1.2,filled (shrink hv.1.1 hd)] at ht
    exact ht
  simp [hv]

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

variable {T U D R : Finset I}

theorem impacts_bound {c : ℝ} (hd : D ⊆ U) (hr : R ⊆ T \ U) (hb : b ≤ n)
    (hc : 0 ≤ c) (hx : ∀ t < T.card, (loss n b D.card t:ℝ) ≤ c*(n-t*b).choose b) :
    amount (valid (n := n) (b := b) U T D R) ≤
      amount (fun x : I → Label n b => together x U ∧ together x T) * c^R.card := by
  induction R using Finset.induction_on generalizing T with
  | empty =>
    have hv : valid (n := n) (b := b) U T D ∅ = (fun x => together x U ∧ together x T) := by
      funext x;apply propext;simp [valid,impacts]
    rw [hv,card_empty,pow_zero,mul_one]
  | @insert i R hi ih =>
    obtain ⟨ht,hu⟩ := mem_sdiff.mp (hr (mem_insert_self _ _))
    have hk : R ⊆ T.erase i \ U := by
      intro j hj
      have h := mem_sdiff.mp (hr (mem_insert_of_mem hj))
      exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨by rintro rfl;contradiction,h.1⟩,h.2⟩
    have hl := card_erase_lt_of_mem ht
    have hs := ih hk (fun t h => hx t (h.trans hl))
    have he := hits_extend (n := n) (b := b) hd (notMem_erase i T) hu hi
    have hh := extend (T := T.erase i) (P := fun x : I → Label n b => together x U)
      (notMem_erase i T) (untouched hu)
    rw [insert_erase ht] at he hh
    have hp : 0 < Fintype.card (Label n b) := by
      rw [Fintype.card_coe,card_powersetCard,card_univ,Fintype.card_fin]
      exact Nat.choose_pos hb
    apply le_of_mul_le_mul_right _ (show 0 < (Fintype.card (Label n b):ℝ) by positivity)
    rw [card_insert_of_notMem hi,pow_succ]
    unfold amount at *
    have ha := Nat.cast_le (α := ℝ) |>.mpr he
    have ha' := congrArg (Nat.cast : ℕ → ℝ) hh
    simp only [Nat.cast_mul] at ha ha'
    apply ha.trans
    apply (mul_le_mul hs (hx _ hl) (by positivity) (by positivity)).trans
    rw [mul_right_comm _ (c^R.card*c),ha']
    exact le_of_eq (by ring)

end Indexed
namespace Indexed
variable {n b : ℕ} {w : ℕ → ℝ}

variable {T U : Finset I} {a : ℕ} {x : I → Label n b}

omit [Fintype I] in
theorem augment {i : I} (hs : together x U) (ht : together x T) (hi : i ∈ T \ U)
    (hn : ¬ hits (occupied x (U \ T)) (x i)) :
    together x (insert i U) := by
  have he : Disjoint (x i).val (occupied x (U \ T)) := not_not.mp hn
  rw [occupied,disjoint_biUnion_right] at he
  obtain ⟨hi,hj⟩ := mem_sdiff.mp hi
  have hd (k) (hk : k ∈ U) : Disjoint (x i).val (x k).val := by
    by_cases hl : k ∈ T
    · exact ht i hi k hl (by rintro rfl;contradiction)
    exact he k (mem_sdiff.mpr ⟨hk,hl⟩)
  intro j h k h' hjk
  rcases mem_insert.mp h with rfl|h1 <;> rcases mem_insert.mp h' with rfl|h2
  · contradiction
  · exact hd _ h2
  · exact (hd _ h1).symm
  exact hs _ h1 _ h2 hjk

theorem crowded (hs : keep a x U) (ht : together x T) :
    ∃ R ∈ powersetCard ((T \ U).card-a) (T \ U), valid U T (U \ T) R x := by
  let H := (T \ U) \ options x U
  have hh : (T \ U).card-a ≤ H.card :=
    (Nat.sub_le_sub_left hs.2 _).trans (le_card_sdiff _ _)
  obtain ⟨R,hr,hc⟩ := exists_subset_card_eq hh
  refine ⟨R,mem_powersetCard.mpr ⟨hr.trans sdiff_subset,hc⟩,⟨hs.1,ht⟩,?_⟩
  intro i hi
  obtain ⟨ht',ho⟩ := mem_sdiff.mp (hr hi)
  by_contra hn
  exact ho (mem_filter.mpr ⟨mem_compl.mpr (mem_sdiff.mp ht').2,augment hs.1 ht ht' hn⟩)

theorem union (P : (I → A) → Prop) {J : Type} (s : Finset J) (Q : J → (I → A) → Prop)
    (h : ∀ x, P x → ∃ j ∈ s, Q j x) :
    amount P ≤ ∑ j ∈ s, amount (Q j) := by
  simp only [amount_eq]
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  split
  next hx =>
    obtain ⟨j,hj,hq⟩ := h x hx
    apply le_trans _ (single_le_sum (f := fun j => if Q j x then (1:ℝ) else 0)
      (fun _ _ => by split <;> norm_num) hj)
    simp [hq]
  exact sum_nonneg fun _ _ => by split <;> norm_num

end Indexed
namespace Indexed
variable {n b : ℕ} {w : ℕ → ℝ}

variable {T U : Finset I}

theorem retained_pair {c : ℝ} (a : ℕ) (hb : b ≤ n) (hc : 0 ≤ c)
    (hx : ∀ t < T.card, (loss n b (U \ T).card t:ℝ) ≤ c*(n-t*b).choose b) :
    amount (fun x : I → Label n b => keep a x U ∧ together x T) ≤
      ((T \ U).card.choose ((T \ U).card-a):ℝ) *
        (amount (fun x : I → Label n b => together x U ∧ together x T) *
         c^((T \ U).card-a)) := by
  let s := powersetCard ((T \ U).card-a) (T \ U)
  apply (union _ s (fun R => valid U T (U \ T) R) (fun _ h => crowded h.1 h.2)).trans
  rw [← card_powersetCard,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro R hR
  obtain ⟨hr,he⟩ := mem_powersetCard.mp hR
  have ht := impacts_bound (show U \ T ⊆ U from sdiff_subset) hr hb hc hx
  rw [he] at ht
  exact ht

theorem rate_base (m z b : ℕ) (h : z+b ≤ m) (hm : 0 < m) :
    ((m.choose b - (m-z).choose b : ℕ) : ℝ) ≤
      ((b:ℝ)*((z:ℝ)+b)/m) * m.choose b := by
  have hb : 0 < m.choose b := Nat.choose_pos (by omega)
  have hh := choose_lower (m := m-z) hm (b := b) (by omega) (by omega)
  rw [Nat.sub_sub,Nat.cast_sub h,Nat.cast_add] at hh
  have hr : 0 < (m:ℝ) := by positivity
  have h0 : ((m:ℝ)-(z+b:ℝ))/m = 1+(-((z:ℝ)+b)/m) := by field_simp;ring
  rw [h0] at hh
  have hs : -2 ≤ -((z:ℝ)+b)/m := by
    rw [le_div_iff₀ hr]
    linarith [show (z:ℝ)+b ≤ m by exact_mod_cast h]
  have hu := (one_add_mul_le_pow hs b).trans hh
  rw [le_div_iff₀ (by positivity)] at hu
  rw [Nat.cast_sub (Nat.choose_mono _ (Nat.sub_le _ _))]
  field_simp at hu ⊢
  linarith

end Indexed
namespace Indexed
variable {n b : ℕ} {w : ℕ → ℝ}

def price (n b d : ℕ) : ℝ := 2*b^2*((d:ℝ)+1)/n

theorem rate {t d : ℕ} (hn : 0 < n)
    (ht : 2*(t*b) ≤ n) (hd : 2*(d*b+b) ≤ n) :
    (loss n b d t:ℝ) ≤ price n b d * (n-t*b).choose b := by
  apply (rate_base (n-t*b) (d*b) b (by omega) (by omega)).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [price,div_le_div_iff₀ (by exact_mod_cast (show 0 < n-t*b by omega)) (by positivity)]
  have hh : (n:ℝ) ≤ 2*((n-t*b:ℕ):ℝ) := by exact_mod_cast (show n ≤ 2*(n-t*b) by omega)
  push_cast
  have hp := mul_le_mul_of_nonneg_left hh (show 0 ≤ (b:ℝ)^2*(d+1) by positivity)
  linarith

theorem amount_mono {P Q : (I → A) → Prop} (h : ∀ x, P x → Q x) :
    amount P ≤ amount Q := by
  rw [amount_eq,amount_eq]
  exact sum_le_sum fun x _ => by
    by_cases hp : P x
    · simp [hp,h x hp]
    simp only [hp,ite_false];split <;> norm_num

theorem pair_estimate (hb : b ≤ n) (hn : 0 < n) (a : ℕ) (T U : Finset I)
    (ht : 2*(T.card*b) ≤ n) (hu : 2*(U.card*b+b) ≤ n) :
    amount (fun x : I → Label n b => keep a x U ∧ keep a x T) *
      chance n b (T ∩ U).card ≤
      ((T \ U).card.choose ((T \ U).card-a):ℝ) *
        (Fintype.card (I → Label n b) * chance n b U.card * chance n b T.card *
         price n b (U \ T).card ^ ((T \ U).card-a)) := by
  have hh : amount (fun x : I → Label n b => keep a x U ∧ keep a x T) ≤
      amount (fun x : I → Label n b => keep a x U ∧ together x T) := by
    exact amount_mono fun _ h => ⟨h.1,h.2.1⟩
  have hm := retained_pair (T := T) (U := U) (c := price n b (U \ T).card)
    a hb (by unfold price;positivity) fun t hx => rate hn
      (le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right b hx.le)) ht)
      (le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right b
       (card_le_card sdiff_subset)) _)) hu)
  have hp : 0 ≤ chance n b (T ∩ U).card := prod_nonneg fun _ _ => by unfold share;positivity
  apply (mul_le_mul_of_nonneg_right (hh.trans hm) hp).trans
  rw [← joint hb U T]
  exact le_of_eq (by ring)

end Indexed
namespace Indexed
variable {n b : ℕ} {w : ℕ → ℝ}

variable {T U : Finset I} {s j : ℕ}

def choices (I : Type) [Fintype I] (s : ℕ) := powersetCard s (univ : Finset I)

theorem count_choices (I : Type) [Fintype I] (s : ℕ) :
    (choices I s).card = (Fintype.card I).choose s := by rw [choices,card_powersetCard,card_univ]

theorem layers (U : Finset I) (s j : ℕ) :
    ((choices I s).filter fun T => (T ∩ U).card = j).card ≤
      U.card.choose j * (Fintype.card I-U.card).choose (s-j) := by
  let A := powersetCard j U ×ˢ powersetCard (s-j) Uᶜ
  have ha : A.card = U.card.choose j * (Fintype.card I-U.card).choose (s-j) := by
    unfold A
    rw [card_product,card_powersetCard,card_powersetCard,card_compl]
  rw [← ha]
  apply card_le_card_of_injOn (fun T => (T ∩ U,T \ U))
  · intro T hT
    obtain ⟨ht,hj⟩ := mem_filter.mp hT
    have he := (mem_powersetCard.mp ht).2
    have hc : (T \ U).card = s-j := by
      have hh := card_sdiff_add_card_inter T U
      omega
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right,hj⟩,
      mem_powersetCard.mpr ⟨fun _ hx => mem_compl.mpr (mem_sdiff.mp hx).2,hc⟩⟩
  intro T _ V _ h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  ext i
  by_cases hU : i ∈ U
  · exact (show i ∈ T ↔ i ∈ T ∩ U by simp [hU]).trans
      ((Finset.ext_iff.mp h₁ i).trans (by simp [hU]))
  exact (show i ∈ T ↔ i ∈ T \ U by simp [hU]).trans
    ((Finset.ext_iff.mp h₂ i).trans (by simp [hU]))

theorem layer_sum (U : Finset I) (s : ℕ) (q : ℕ → ℝ) (hq : ∀ j, 0 ≤ q j) :
    ∑ T ∈ choices I s, q (T ∩ U).card ≤
      ∑ j ∈ range (s+1), U.card.choose j * ((Fintype.card I-U.card).choose (s-j):ℝ) * q j := by
  have hh : ∀ T ∈ choices I s, (T ∩ U).card ∈ range (s+1) := by
    intro T ht
    exact mem_range.mpr (Nat.lt_succ_of_le ((card_le_card inter_subset_left).trans_eq
      (mem_powersetCard.mp ht).2))
  rw [← sum_fiberwise_of_maps_to (g := fun T => (T ∩ U).card) hh]
  apply sum_le_sum
  intro j _
  have ht := Nat.cast_le (α := ℝ) |>.mpr (layers U s j)
  rw [Nat.cast_mul] at ht
  apply le_trans _ (mul_le_mul_of_nonneg_right ht (hq j))
  rw [← nsmul_eq_mul,← sum_const]
  exact le_of_eq (sum_congr rfl fun _ h => congrArg q (mem_filter.mp h).2)

end Indexed
namespace Indexed
variable {n b : ℕ} {w : ℕ → ℝ}

def premium (n b a d : ℕ) := min (1:ℝ) (d.choose (d-a) * price n b d ^ (d-a))
def charge (n b a s j : ℕ) := premium n b a (s-j) / chance n b j

theorem charge_nn (n b a s j : ℕ) : 0 ≤ charge n b a s j := by
  apply div_nonneg
  · exact le_min zero_le_one (by unfold price;positivity)
  exact prod_nonneg fun _ _ => by unfold share; positivity

theorem chance_pos (hb : b ≤ n) (s : ℕ) (hs : s*b ≤ n) :
    0 < chance n b s := by
  have hh : 0 < Fintype.card (Label n b) := by
    rw [Fintype.card_coe,card_powersetCard,card_univ,Fintype.card_fin]
    exact Nat.choose_pos hb
  apply prod_pos
  intro j hj
  have hu := (Nat.mul_le_mul_right b (mem_range.mp hj)).trans hs
  rw [Nat.succ_mul] at hu
  have hn := Nat.choose_pos (show b ≤ n-j*b by omega)
  unfold share; positivity

theorem adjusted {s : ℕ} (hb : b ≤ n) (hn : 0 < n) (a : ℕ) (T U : Finset I)
    (ht : T.card = s) (hu : U.card = s) (hs : 2*(s*b+b) ≤ n) :
    amount (fun x : I → Label n b => keep a x U ∧ keep a x T) ≤
      Fintype.card (I → Label n b) * chance n b s ^ 2 * charge n b a s (T ∩ U).card := by
  have hm := pair_estimate hb hn a T U (by rw [ht];omega) (by rw [hu];omega)
  have ht' : (T \ U).card = s-(T ∩ U).card := by
    have := card_sdiff_add_card_inter T U;omega
  have hu' : (U \ T).card = s-(T ∩ U).card := by
    have hh := card_sdiff_add_card_inter U T
    rw [inter_comm U T] at hh;omega
  rw [ht',hu',ht,hu] at hm
  have hj : (T ∩ U).card*b ≤ n := by
    have := Nat.mul_le_mul_right b (card_le_card (show T ∩ U ⊆ T from inter_subset_left))
    rw [ht] at this;omega
  have hp := chance_pos hb _ hj
  rw [charge,← mul_div_assoc,le_div_iff₀ hp,premium]
  have ho : 0 ≤ (Fintype.card (I → Label n b):ℝ) * chance n b s ^ 2 := by positivity
  rw [mul_min_of_nonneg _ _ ho,mul_one]
  refine le_min ?_ (hm.trans_eq (by ring))
  have hh : amount (fun x : I → Label n b => keep a x U ∧ keep a x T) ≤
      amount (fun x : I → Label n b => together x U ∧ together x T) :=
    amount_mono fun _ h => ⟨h.1.1,h.2.1⟩
  apply (mul_le_mul_of_nonneg_right hh hp.le).trans
  rw [joint hb,ht,hu,sq,mul_assoc]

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

def count (a s : ℕ) (x : I → Label n b) : ℝ :=
  ∑ T ∈ choices I s, if keep a x T then (1:ℝ) else 0

def row (n b N a s : ℕ) :=
  ∑ j ∈ range (s+1), s.choose j * ((N-s).choose (s-j):ℝ) * charge n b a s j

theorem mean (hb : b ≤ n) (a s : ℕ) :
    (Fintype.card I).choose s *
      ((a+1:ℝ)-((Fintype.card I-s:ℕ):ℝ)*share n b s) *
      (Fintype.card (I → Label n b)*chance n b s) ≤
        (a+1:ℝ)* ∑ x : I → Label n b, count a s x := by
  unfold count
  rw [sum_comm,mul_sum]
  rw [mul_assoc,← count_choices I,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro T hT
  have he := (mem_powersetCard.mp hT).2
  have ht := retained hb T a
  rw [amount_eq,card_compl,he] at ht
  exact ht

theorem square (hb : b ≤ n) (hn : 0 < n) (a s : ℕ) (hs : 2*(s*b+b) ≤ n) :
    ∑ x : I → Label n b, (count a s x)^2 ≤
      (Fintype.card I).choose s *
        (Fintype.card (I → Label n b) * chance n b s ^ 2 * row n b (Fintype.card I) a s) := by
  unfold count
  simp only [sq,sum_mul]
  simp only [mul_sum]
  rw [sum_comm,← count_choices I,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro U hU
  have hu := (mem_powersetCard.mp hU).2
  have hl := layer_sum U s (charge n b a s) (charge_nn n b a s)
  rw [hu] at hl
  rw [sum_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left hl
    (show 0 ≤ (Fintype.card (I → Label n b):ℝ) * (chance n b s * chance n b s)
      by exact mul_nonneg (by positivity) (mul_self_nonneg _)))
  rw [mul_sum]
  apply sum_le_sum
  intro T ht
  have ha := adjusted hb hn a T U (mem_powersetCard.mp ht).2 hu hs
  rw [amount_eq,sq] at ha
  apply le_trans _ ha
  apply sum_le_sum
  intro x _
  by_cases h : keep a x U <;> by_cases h' : keep a x T <;> simp [h,h']

end Indexed

end Response.Zigzag.Replica
end
