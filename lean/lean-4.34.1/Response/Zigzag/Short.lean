module

public import Response.Zigzag.Occupancy
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Short
variable {n b : ℕ}

def collision (s t : Label n b) := s ≠ t ∧ ¬Disjoint (inside s.val) (inside t.val)

def spoiled (G : Graph n) (b : ℕ) :=
  (seen G b).filter (fun s => ∃ t ∈ seen G b, collision s t)

theorem twice (s t : Label n b) :
    (∑ G : Graph n, if collision s t then miss (inside s.val) G * miss (inside t.val) G else 0) ≤
      @ite ℝ (s=t) (Classical.propDecidable _) 0 ((cand n b).cov s t * 2) := by
  by_cases h : collision s t
  · have hs : (inside (s.val ∩ t.val)).Nonempty := by
      rw [inside_inter]
      exact not_disjoint_iff_nonempty_inter.mp h.2
    have hc := card_pos.mpr hs
    rw [inside_size] at hc
    have he : (2:ℝ) ≤ (2:ℝ)^((s.val ∩ t.val).card.choose 2) := by
      simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ _ from hc)
    simp only [ite_eq_left h,ite_eq_right h.1,cand,labels_cov,labels_p,
      (mem_powersetCard.mp s.property).2,(mem_powersetCard.mp t.property).2]
    have hh := joint s t
    field_simp
    linarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) (Fintype.card (Graph n)))]
  simp only [ite_eq_right h,sum_const_zero]
  split
  · exact le_rfl
  exact mul_nonneg (Palm.cov_nonneg _ _ _) (by norm_num)

theorem expectation (n b : ℕ) :
    ∑ G : Graph n, ((spoiled G b).card:ℝ) ≤ 2*(cand n b).price univ (fun _ _ => 2) := by
  have he (G : Graph n) : ((spoiled G b).card:ℝ) ≤
      ∑ s : Label n b, ∑ t : Label n b, if collision s t then
        miss (inside s.val) G * miss (inside t.val) G else 0 := by
    have hn (s t : Label n b) :
        0 ≤ if collision s t then miss (inside s.val) G * miss (inside t.val) G else 0 := by
      unfold miss;split_ifs <;> norm_num
    rw [← mul_one ((spoiled G b).card:ℝ),← nsmul_eq_mul,← sum_const]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (spoiled G b))
      (fun s _ _ => sum_nonneg (fun t _ => hn s t)))
    apply sum_le_sum
    intro s hs
    obtain ⟨hs',t,ht,hc⟩ := mem_filter.mp hs
    apply le_trans _ (single_le_sum (fun j _ => hn s j) (mem_univ t))
    simp [hc,miss,(mem_filter.mp hs').2,(mem_filter.mp ht).2]
  apply (sum_le_sum (s := univ) (fun G _ => he G)).trans
  rw [sum_comm,Palm.price,mul_div_cancel₀ _ (by norm_num)]
  apply sum_le_sum
  intro s _
  rw [sum_comm]
  exact sum_le_sum fun t _ => twice s t

end Short
namespace Short
variable {n b : ℕ} {u j : ℕ → ℕ} {a : ℝ}

def loss (n b : ℕ) :=
  univ.filter (fun G : Graph n => (n:ℝ)^(0.8:ℝ) < (spoiled G b).card)

theorem loss_rare (h : Peak u j a) (ha : 1 ≤ a) (ha' : a ≤ 4/3) :
    Residue.rare (u := u) fun i => loss (u i) (j i) := by
  have ht := (OrderAt.base h.large).power 0.8
  have he := (((OrderAt.fixed h.large (by norm_num : (0:ℝ) < 2)).mul
    (total_rate h ha)).div ht).zero h.large (by linarith)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
  · exact Eventually.of_forall fun _ => fraction_nonneg _
  filter_upwards [ht.pos,eventual_charge h] with i hi hh
  have hc : (loss (u i) (j i)).card * (u i:ℝ)^(0.8:ℝ) ≤
      ∑ G : Graph (u i), ((spoiled G (j i)).card:ℝ) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply le_trans (sum_le_sum (fun G hg => (mem_filter.mp hg).2.le))
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
  rw [fraction,div_le_div_iff₀ (by positivity) hi]
  apply (hc.trans (expectation _ _)).trans
  exact (mul_le_mul_of_nonneg_left (hh 2 (by norm_num)) (by norm_num : (0:ℝ)≤2)).trans_eq (by ring)
end Short

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Short
variable {n b r s : ℕ}

def choices (b : ℕ) (T : Finset (Label n r)) :=
  Fintype.piFinset (fun i : T => fresh i.val.val (b-r))

theorem choices_size (b : ℕ) (T : Finset (Label n r)) :
    (choices b T).card = (n-r).choose (b-r) ^ T.card := by
  have he (i : T) : (fresh i.val.val (b-r)).card = (n-r).choose (b-r) := by
    rw [num_fresh,(mem_powersetCard.mp i.val.property).2]
  simp [choices,Fintype.card_piFinset,he]

def full (b : ℕ) (T : Finset (Label n r)) (f : T → Label n (b-r)) (i : T) :=
  inside (i.val.val ∪ (f i).val)

def succeeds (b : ℕ) (T : Finset (Label n r)) (f : T → Label n (b-r)) (G : Graph n) :=
  (↑(univ : Finset T) : Set T).PairwiseDisjoint (full b T f) ∧
  Disjoint G.val (univ.biUnion (full b T f))

def many (n b r s : ℕ) (G : Graph n) :=
  ∃ T ∈ mats n r s, ∃ f ∈ choices b T, succeeds b T f G

theorem fixed (hr : r ≤ b) {T : Finset (Label n r)} (ht : T ∈ mats n r s)
    {f : T → Label n (b-r)} (hf : f ∈ choices b T) :
    Residue.tally univ (succeeds b T f) ≤ Fintype.card (Graph n) / (2^(b.choose 2):ℝ)^s := by
  by_cases hh : (↑(univ : Finset T) : Set T).PairwiseDisjoint (full b T f)
  · have hs : univ.biUnion (full b T f) ⊆ ER.pairs n := by
      intro e he
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
      exact inside_subset _ hi
    have hc (i : T) : (full b T f i).card = b.choose 2 := by
      have hd := (mem_filter.mp (Fintype.mem_piFinset.mp hf i)).2
      rw [full,inside_size,card_union_of_disjoint hd.symm,(mem_powersetCard.mp i.val.property).2,
        (mem_powersetCard.mp (f i).property).2,Nat.add_sub_of_le hr]
    have he := mass_miss hs
    unfold miss at he
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,card_biUnion hh,
      sum_congr rfl (fun i _ => hc i),sum_const,card_univ,Fintype.card_coe T,(mem_mats.mp ht).1,
      smul_eq_mul,Nat.mul_comm s,pow_mul] at he
    rw [← he]
    exact Nat.cast_le.mpr (card_le_card fun G hG => mem_filter.mpr
      ⟨mem_univ _,(mem_filter.mp hG).2.2⟩)
  have he : univ.filter (succeeds b T f) = ∅ :=
    eq_empty_of_forall_notMem fun G hG => hh (mem_filter.mp hG).2.1
  unfold Residue.tally
  rw [he,card_empty,Nat.cast_zero]
  positivity

end Short
namespace Short
variable {n b r s : ℕ}

def amount (n b r s : ℕ) :=
  ((mats n r s).card:ℝ) * ((n-r).choose (b-r):ℝ)^s / (2^(b.choose 2):ℝ)^s

theorem union (hr : r ≤ b) :
    fraction (univ.filter (many n b r s)) ≤ amount n b r s := by
  rw [fraction,div_le_iff₀ (by positivity)]
  let c := Fintype.card (Graph n) / (2^(b.choose 2):ℝ)^s
  refine le_trans (Residue.unions univ (mats n r s)
    (fun T G => ∃ f ∈ choices b T, succeeds b T f G)
    (fun _ => ((n-r).choose (b-r):ℝ)^s*c) ?_) ?_
  · intro T ht
    refine le_trans (Residue.unions univ (choices b T) (succeeds b T) (fun _ => c)
      (fun f hf => fixed hr ht hf)) ?_
    rw [sum_const,choices_size,nsmul_eq_mul,Nat.cast_pow,(mem_mats.mp ht).1]
  rw [sum_const,nsmul_eq_mul,amount]
  unfold c
  exact le_of_eq (by ring)
end Short

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Short
variable {n b r s : ℕ}

theorem moment (hn : 0 < n) (hr : 0 < r) (hb : r ≤ b) :
    (s.factorial:ℝ) * amount n b r s ≤
      (expected n b * (b.choose r:ℝ))^s * exp (-packingCost n r s) := by
  let c := (2^(r.choose 2):ℝ) * ((n-r).choose (b-r):ℝ) / 2^(b.choose 2)
  have he : expected n r * c = expected n b * b.choose r := by
    have hh := Nat.cast_inj (R := ℝ) |>.mpr (Nat.choose_mul (n := n) hb)
    push_cast at hh
    unfold c expected
    field_simp
    linarith
  have hh : amount n b r s = annealed n r s * c^s := by
    unfold c amount annealed
    rw [div_pow,mul_pow]
    field_simp
  rw [hh,← he,mul_pow,← mul_assoc,mul_right_comm (expected n r ^ s)]
  exact mul_le_mul_of_nonneg_right (first_moment hn hr s) (by unfold c;positivity)

def rate (n b r s : ℕ) :=
  log (expected n b * (b:ℝ)^20) - log s + 1 - (r:ℝ) * ((s:ℝ)*r/n - r/n) / 2

theorem upper (hn : 0 < n) (hb : 20 < b) (hbn : b ≤ n) {s : ℕ} (hs : 1 ≤ s) :
    fraction (univ.filter (many n b (b-20) s)) ≤ exp (s * rate n b (b-20) s) := by
  have he : 0 < expected n b := by
    have := Nat.choose_pos hbn
    unfold expected; positivity
  have hf : 0 < (s.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos s
  apply (union (Nat.sub_le b 20)).trans
  apply le_of_mul_le_mul_left _ hf
  apply (moment hn (by omega : 0 < b-20) (Nat.sub_le b 20)).trans
  have hh : (b.choose (b-20):ℝ) ≤ (b:ℝ)^20 := by
    rw [Nat.choose_symm (by omega : 20 ≤ b)]
    exact_mod_cast Nat.choose_le_pow b 20
  refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left hh he.le) s) (exp_pos _).le) ?_
  nth_rw 1 [← exp_log (by positivity : 0 < expected n b * (b:ℝ)^20)]
  rw [← exp_natCast_mul,← exp_add,← exp_log hf,← exp_add]
  apply exp_le_exp.mpr
  unfold packingCost rate
  simp only [div_eq_mul_inv,mul_inv_rev]
  linarith [(factorial_error hs).1]

end Short

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Short
variable {u b : ℕ → ℕ} {a : ℝ} (h : Peak u b a)

def threshold (n b : ℕ) := ⌊(0.24:ℝ)*n/b⌋₊

include h
theorem scale : OrderAt u (fun i => (threshold (u i) (b i):ℝ)) 1 := by
  have hh := (((OrderAt.fixed h.large (by norm_num : (0:ℝ)<0.24)).mul (OrderAt.base h.large)).div h.small)
  simp only [zero_add,sub_zero] at hh
  exact hh.round_down zero_lt_one h.large

theorem limiting :
    Tendsto (fun i => rate (u i) (b i) (b i-20) (threshold (u i) (b i)) / log (u i))
      atTop (𝓝 (a-1-0.24/log 2)) := by
  have hm := h.amount.mul (h.small.nat 20)
  norm_num at hm
  have he := hm.rate.sub (scale h).rate
  have hi := (tendsto_const_nhds (x := (1:ℝ))).div_atTop (large_log.comp h.large)
  have hz := (tendsto_const_nhds (x := (20:ℝ))).div_atTop (large_log.comp h.large)
  have hb : ∀ᶠ i in atTop, 20 ≤ b i := by
    filter_upwards [h.big.eventually (eventually_ge_atTop 20)] with i hi using by exact_mod_cast hi
  have hq : Tendsto (fun i => ((b i-20:ℕ):ℝ)/log (u i)) atTop (𝓝 (2/log 2)) := by
    have hh := h.size.sub hz
    rw [sub_zero] at hh
    apply hh.congr'
    filter_upwards [hb] with i hi
    rw [Nat.cast_sub hi,Nat.cast_ofNat,sub_div];rfl

  have hl := (tendsto_const_nhds (x := (20:ℝ))).div_atTop (tendsto_natCast_atTop_atTop.comp h.large)
  have ht := (tendsto_const_nhds (x := (20:ℝ))).div_atTop h.big
  have hh := (Large.cutoff h (by norm_num : (0:ℝ) < 0.24)).mul
    ((tendsto_const_nhds (x := (1:ℝ))).sub ht)
  have hx := (he.add hi).sub ((hq.mul (hh.sub (h.little.sub hl))).div_const 2)
  rw [show a-1+0-(2/log 2*(0.24*(1-0)-(0-0)))/2 = a-1-0.24/log 2 by ring] at hx
  apply hx.congr'
  filter_upwards [hb,h.small.pos,(OrderAt.base h.large).pos] with i hbi hp hn
  simp only [Function.comp_apply,rate,threshold,Nat.cast_sub hbi,Nat.cast_ofNat]
  field_simp

end Short
namespace Short
variable {u b : ℕ → ℕ} {a : ℝ} (h : Peak u b a)

def wide (n b : ℕ) := univ.filter (many n b (b-20) (threshold n b))

include h
theorem wide_rare (ha : a ≤ 4/3) : Residue.rare (u := u) fun i => wide (u i) (b i) := by
  have he := (scale h).grows h.large zero_lt_one
  have hp : (a-1)*log 2 < 0.24 := by nlinarith [Real.log_two_lt_d9,base_pos]
  have hv := (limiting h).neg_mul_atTop (sub_neg.mpr ((lt_div_iff₀ base_pos).mpr hp))
    (large_log.comp h.large)
  have hz : Tendsto (fun i => rate (u i) (b i) (b i-20) (threshold (u i) (b i))) atTop atBot := by
    apply hv.congr'
    filter_upwards [(large_log.comp h.large).eventually (eventually_gt_atTop 0)] with i hi
    exact div_mul_cancel₀ _ hi.ne'
  have hu := Real.tendsto_exp_atBot.comp (he.atTop_mul_atBot₀ hz)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · exact Eventually.of_forall fun _ => fraction_nonneg _
  filter_upwards [h.lt,h.big.eventually (eventually_gt_atTop 20),
    he.eventually (eventually_ge_atTop 1)] with i hi hb hi'
  exact upper (Nat.zero_lt_of_lt hi) (by exact_mod_cast hb) hi.le (by exact_mod_cast hi')

end Short
namespace Short
variable {n b r s : ℕ} {G : Graph n}

def clean (G : Graph n) (b : ℕ) := seen G b \ spoiled G b

theorem certificate {T : Finset (Label n r)} (ht : T ∈ mats n r s)
    (hh : b < 2*r)
    (h : ∀ i ∈ T, ∃ t ∈ clean G b, i.val ⊆ t.val) :
    many n b r s G := by
  choose t hclean hsub using (show ∀ i : T, ∃ t ∈ clean G b, i.val.val ⊆ t.val from
    fun i => h i.val i.property)
  let d (i : T) := (t i).val \ i.val.val
  have hc (i : T) : (d i).card = b-r := by
    unfold d
    rw [card_sdiff_of_subset (hsub i),(mem_powersetCard.mp (t i).property).2,
      (mem_powersetCard.mp i.val.property).2]
  let f (i : T) : Label n (b-r) := ⟨d i,mem_powersetCard.mpr ⟨subset_univ _,hc i⟩⟩
  have he (i : T) : full b T f i = inside (t i).val := by
    unfold full
    rw [show (f i).val = (t i).val \ i.val.val from rfl,union_sdiff_of_subset (hsub i)]
  refine ⟨T,ht,f,Fintype.mem_piFinset.mpr ?_,?_,?_⟩
  · intro i
    exact mem_filter.mpr ⟨mem_univ _,disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 h'⟩
  · intro i _ j _ hne
    change Disjoint (full b T f i) (full b T f j)
    rw [he,he]
    have hn : t i ≠ t j := by
      intro h'
      have hi := hsub i
      rw [h'] at hi
      have hh' := card_le_card (union_subset hi (hsub j))
      rw [card_union_of_disjoint ((mem_mats.mp ht).2 _ i.property _ j.property
        (fun h => hne (Subtype.ext h))),
        (mem_powersetCard.mp i.val.property).2,(mem_powersetCard.mp j.val.property).2,
        (mem_powersetCard.mp (t j).property).2] at hh'
      omega
    by_contra hd
    exact (mem_sdiff.mp (hclean i)).2 (mem_filter.mpr ⟨(mem_sdiff.mp (hclean i)).1,
      t j,(mem_sdiff.mp (hclean j)).1,hn,hd⟩)
  apply disjoint_left.mpr
  intro e hG he'
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp he'
  rw [he] at hi
  have hx := (mem_filter.mp (mem_sdiff.mp (hclean i)).1).2
  exact disjoint_left.mp hx hG hi

end Short
namespace Short
open Residue
variable {n b r s : ℕ} {G : Graph n} {S : I → Block n}

def near (Y : Finset (Label n b)) (D : Block n) :=
  ∃ t ∈ Y, b-20 ≤ (D ∩ t.val).card

def score (Y : Finset (Label n b)) (D : Block n) :=
  if near Y D then D.card else 0

theorem thin (hb : 40 < b) (hd : (↑(univ : Finset I) : Set I).PairwiseDisjoint S)
    (hg : G ∉ wide n b) :
    (univ.filter fun i => near (clean G b) (S i)).card ≤ threshold n b := by
  let J := univ.filter fun i => near (clean G b) (S i)
  have he (i : J) : ∃ t : Label n (b-20), t.val ⊆ S i ∧
      ∃ s ∈ clean G b, t.val ⊆ s.val := by
    obtain ⟨_,s,hs,hh⟩ := mem_filter.mp i.property
    obtain ⟨U,hu,hc⟩ := exists_subset_card_eq hh
    exact ⟨⟨U,mem_powersetCard.mpr ⟨subset_univ _,hc⟩⟩,hu.trans inter_subset_left,
      s,hs,hu.trans inter_subset_right⟩
  choose t hsub hlabel using he
  let T := univ.image t
  have ha (i j : J) (hne : i ≠ j) : Disjoint (t i).val (t j).val :=
    (hd (mem_univ i.val) (mem_univ j.val) (fun h => hne (Subtype.ext h))).mono (hsub i) (hsub j)
  have ht : Function.Injective t := by
    intro i j h
    by_contra hn
    have hh := ha i j hn
    rw [h,disjoint_self] at hh
    have hc := (mem_powersetCard.mp (t j).property).2
    rw [hh] at hc
    change 0 = b-20 at hc
    omega
  have hT : T.card = J.card := by
    unfold T
    rw [card_image_of_injective _ ht,card_univ,Fintype.card_coe]
  by_contra! hh
  have hi : threshold n b ≤ T.card := hh.le.trans hT.ge
  obtain ⟨U,hu,hc⟩ := exists_subset_card_eq hi
  apply hg
  refine mem_filter.mpr ⟨mem_univ _,certificate (T := U) (mem_mats.mpr ⟨hc,?_⟩) (by omega) ?_⟩
  · intro x hx y hy hn
    obtain ⟨i,_,rfl⟩ := mem_image.mp (hu hx)
    obtain ⟨j,_,rfl⟩ := mem_image.mp (hu hy)
    exact ha i j (fun h => hn (congrArg t h))
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp (hu hx)
  exact hlabel i

end Short
namespace Short
open Residue
variable {n b : ℕ} {G : Graph n} {S : I → Block n}

theorem distinct (hb : 40 < b) (hd : (↑(univ : Finset I) : Set I).PairwiseDisjoint S)
    (Y : Finset (Label n b)) :
    (univ.filter fun i => near Y (S i)).card ≤ Y.card := by
  let J := univ.filter fun i => near Y (S i)
  choose t ht hl using (show ∀ i : J, ∃ t ∈ Y, b-20 ≤ (S i ∩ t.val).card
    from fun i => (mem_filter.mp i.property).2)
  have he : Function.Injective t := by
    intro i j h
    by_contra hn
    have hh : Disjoint (S i) (S j) :=
      hd (mem_univ i.val) (mem_univ j.val) (fun h => hn (Subtype.ext h))
    have hg : (S i ∩ (t j).val) ∪ (S j ∩ (t j).val) ⊆ (t j).val :=
      union_subset inter_subset_right inter_subset_right
    have hm := card_le_card hg
    rw [card_union_of_disjoint (hh.mono inter_subset_left inter_subset_left),
      (mem_powersetCard.mp (t j).property).2] at hm
    have hi := hl i
    rw [h] at hi
    have hj := hl j
    omega
  have hc := card_le_card (show univ.image t ⊆ Y from
    image_subset_iff.mpr (fun i _ => ht i))
  rw [card_image_of_injective _ he,card_univ,Fintype.card_coe] at hc
  exact hc

theorem cover (hb : 40 < b) (hd : (↑(univ : Finset I) : Set I).PairwiseDisjoint S)
    (hg : G ∉ wide n b) :
    (univ.filter fun i => near (seen G b) (S i)).card ≤ threshold n b + (spoiled G b).card := by
  refine le_trans ?_ (Nat.add_le_add (thin hb hd hg) (distinct hb hd (spoiled G b)))
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro i hi
  obtain ⟨hu,t,ht,hc⟩ := mem_filter.mp hi
  by_cases hh : t ∈ spoiled G b
  · exact mem_union_right _ (mem_filter.mpr ⟨hu,t,hh,hc⟩)
  exact mem_union_left _ (mem_filter.mpr ⟨hu,t,mem_sdiff.mpr ⟨ht,hh⟩,hc⟩)

end Short

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Short
open Residue
variable {n b k : ℕ} {G : Graph n} {V : Block n} {u j : ℕ → ℕ} {a : ℝ}

theorem sparse (hb : 40 < b) (hh : G ∉ wide n b) (hl : G ∉ loss n b)
    (ht : (n:ℝ)^(0.8:ℝ)*b ≤ 0.001*n) (hx : 949*n ≤ 1000*V.card) :
    Slots.sparse (Zigzag.holes (seen G b)) V b k (score (seen G b)) := by
  intro P _hp S _ hd hs
  have hc : ∑ i, score (seen G b) (S i) ≤ (threshold n b + (spoiled G b).card)*b := by
    unfold score
    rw [← sum_filter]
    refine le_trans (sum_le_sum (g := fun _ => b) (fun i _ => (hs i).le)) ?_
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (cover hb hd hh)
  have he : 1000*((spoiled G b).card*b) ≤ n := by
    have hu : ((spoiled G b).card:ℝ) ≤ (n:ℝ)^(0.8:ℝ) :=
      le_of_not_gt fun h => hl (mem_filter.mpr ⟨mem_univ _,h⟩)
    exact_mod_cast (show 1000*((spoiled G b).card*(b:ℝ)) ≤ n by
      linarith [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) b)])
  have hu : 1000*(threshold n b * b) ≤ 240*n := by
    have h := (le_div_iff₀ (show (0:ℝ)<b by positivity)).mp
      (Nat.floor_le (by positivity : 0 ≤ (0.24:ℝ)*n/b))
    unfold threshold
    exact_mod_cast (show (1000:ℝ)*(⌊(0.24:ℝ)*n/b⌋₊*b) ≤ 240*n by linarith)
  rw [Nat.add_mul] at hc
  omega

def fail (n b : ℕ) := univ.filter (fun G : Graph n =>
  ∃ (V : Block n) (k : ℕ), 949*n ≤ 1000*V.card ∧
  ¬Slots.sparse (Zigzag.holes (seen G b)) V b k (score (seen G b)))

theorem uniform (h : Peak u j a) (ha : 1 ≤ a) (ha' : a ≤ 4/3) :
    Residue.rare (u := u) fun i => fail (u i) (j i) := by
  have hn := OrderAt.base h.large
  have he := ((hn.power 0.8).mul h.small).smaller
    ((OrderAt.fixed h.large (by norm_num : (0:ℝ)<0.001)).mul hn) h.large (by norm_num)
  refine Residue.rare.sub ((wide_rare h ha').add (loss_rare h ha ha')) ?_
  filter_upwards [he,h.big.eventually (eventually_gt_atTop 40)] with i hi hb
  intro G hG
  obtain ⟨_,V,k,hv,hk⟩ := mem_filter.mp hG
  by_contra hn
  obtain ⟨hw,hl⟩ := not_or.mp (mt mem_union.mpr hn)
  exact hk (sparse (by exact_mod_cast hb) hw hl hi.le hv)

end Short
#print axioms Short.uniform

end Response.Zigzag.Replica
end
