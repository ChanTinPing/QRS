module

public import Response.Zigzag.Cutoff
public import Response.Zigzag.Anchor
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Cutoff
open Residue
variable {n b k s : ℕ}

theorem internal_subset (P : Finset (Block n)) : internal P ⊆ ER.pairs n := by
  intro e he
  obtain ⟨D,_,he⟩ := mem_biUnion.mp he
  exact inside_subset _ he

theorem independent {T : Finset (Label n b)} {P : Finset (Block n)}
    (hp : P ∈ parts (used T)ᶜ b k) : Disjoint (Zigzag.holes T) (internal P) := by
  apply disjoint_left.mpr
  intro e h h'
  obtain ⟨i,hi,he⟩ := mem_biUnion.mp h
  obtain ⟨D,hd,hD⟩ := mem_biUnion.mp h'
  have hs : D ⊆ (used T)ᶜ :=
    mem_powerset.mp (mem_filter.mp (mem_powerset.mp (mem_filter.mp hp).1 hd)).1
  exact mem_compl.mp (hs (mem_product.mp (mem_filter.mp hD).1).1)
    (mem_biUnion.mpr ⟨i,hi,(mem_product.mp (mem_filter.mp he).1).1⟩)

def event (T : Finset (Label n b)) (P : Finset (Block n)) (G : Graph n) :=
  Disjoint G.val (Zigzag.holes T ∪ internal P)

theorem one {T : Finset (Label n b)} {P : Finset (Block n)}
    (ht : T ∈ mats n b s) (hp : P ∈ parts (used T)ᶜ b k) :
    tally univ (event T P) = (Fintype.card (Graph n) / (2^(b.choose 2):ℝ)^s) *
      ∏ D ∈ P, fair D := by
  have he := mass_miss (union_subset (holes_pairs T) (internal_subset P))
  unfold Zigzag.miss at he
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,card_union_of_disjoint (independent hp),
    holes_card (mem_mats.mp ht).2,(mem_mats.mp ht).1,pow_add,Nat.mul_comm s,pow_mul] at he
  unfold tally event
  simp only [fair,prod_inv_distrib,prod_pow_eq_pow_sum,← internal_card hp,div_eq_mul_inv,
    mul_inv_rev,mul_assoc,mul_left_comm,mul_comm] at he ⊢
  convert he using 1
  congr! 5

def piece (n b k s : ℕ) (G : Graph n) :=
  ∃ T ∈ mats n b s, ∃ P ∈ parts (used T)ᶜ b (k-s), event T P G

theorem piece_cost (hb : 2 ≤ b) (y : ℝ) :
    tally univ (piece n b k s) ≤ Fintype.card (Graph n) * cost n b k y s := by
  have he : Fintype.card (Graph n) * cost n b k y s =
      ∑ _T ∈ mats n b s, (Fintype.card (Graph n) / (2^(b.choose 2):ℝ)^s) *
        majorant (n-s*b) b (k-s) y := by
    rw [sum_const,nsmul_eq_mul,cost,annealed];ring
  rw [he]
  refine unions univ (mats n b s)
    (fun T G => ∃ P ∈ parts (used T)ᶜ b (k-s), event T P G) _ ?_
  intro T ht
  have hx := egf (used T)ᶜ hb (k-s) y
  rw [card_compl,Fintype.card_fin,covered (mem_mats.mp ht).2,(mem_mats.mp ht).1] at hx
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hx (by positivity))
  rw [mass,mul_sum]
  exact unions univ _ (event T) _ fun P hp => (one ht hp).le

end Cutoff
namespace Cutoff
open Residue
variable {n b k s : ℕ} {G : Graph n} {P : Finset (Block n)}

theorem produce (hp : Colour G P) (hc : ∀ D ∈ P, D.card ≤ b) :
    piece n b P.card (chosen b P).card G := by
  obtain ⟨hl,ha⟩ := hp.chosen_ok b
  have he : chosen (b+1) P = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi
    have hh := hc i.val (mem_filter.mp hi).2
    rw [(mem_powersetCard.mp i.property).2] at hh
    omega
  have hh := hp.rest (b := b) (fun D hd => Nat.le_succ_of_le (hc D hd))
  rw [he,left,show used (∅ : Finset (Label n (b+1))) = ∅ by simp [used],
    union_empty,card_empty,Nat.sub_zero] at hh
  obtain ⟨Q,hq,hu⟩ := hh
  exact ⟨chosen b P,mem_mats.mpr ⟨rfl,ha⟩,Q,hq,disjoint_union_right.mpr ⟨(alive _ _).mp hl,hu⟩⟩

theorem selected (hp : Colour G P) (hb : 1 ≤ b) :
    ∃ Q, Colour G Q ∧ P.card ≤ Q.card ∧ Q.card ≤ P.card + (giants b P).card ∧
      (∀ D ∈ Q, D.card ≤ b) ∧ chosen b P ⊆ chosen b Q := by
  generalize hn : (giants b P).card = a
  induction a using Nat.strong_induction_on generalizing P with
  | ind a ih =>
    by_cases h : ∀ D ∈ P, D.card ≤ b
    · exact ⟨P,hp,le_rfl,by omega,h,Subset.refl _⟩
    push Not at h
    obtain ⟨D,hd,hs⟩ := h
    obtain ⟨i,hi⟩ := hp.full D hd
    have hh := hp.loss hd hi hb hs
    obtain ⟨hp',hc⟩ := hp.split hd hi (by omega)
    rw [hn] at hh
    obtain ⟨Q,hq,he,hu,hu',hv⟩ := ih _ hh hp' rfl
    refine ⟨Q,hq,by omega,by omega,hu',Subset.trans ?_ hv⟩
    intro t ht
    have hne : t.val ≠ D := by
      intro hx
      rw [← hx,(mem_powersetCard.mp t.property).2] at hs
      omega
    exact mem_filter.mpr ⟨mem_univ _,mem_insert_of_mem
      (mem_insert_of_mem (mem_erase.mpr ⟨hne,(mem_filter.mp ht).2⟩))⟩

end Cutoff
namespace Cutoff
open Residue
variable {n b k s : ℕ} {G : Graph n}

theorem extract (hb : 1 ≤ b) (h : heavy b k G) :
    ∃ j s, k ≤ j ∧ j ≤ k + count (b+1) G ∧ j ≤ n ∧ s ≤ j ∧ s*b ≤ n ∧
      ¬Tilt.fits n b s ∧ piece n b j s G := by
  obtain ⟨P,hp,rfl,ht⟩ := h
  obtain ⟨Q,hq,hl,hu,hc,hv⟩ := selected hp hb
  have he : Q.card ≤ n := by
    have hh := sum_le_sum (s := Q) (f := fun _ => 1) (g := card)
      (fun D hd => card_pos.mpr (hq.full D hd))
    rw [hq.sum,sum_const,smul_eq_mul,mul_one] at hh
    exact hh
  have hs : (chosen b Q).card ≤ Q.card := by rw [chosen_count];exact card_filter_le _ _
  have hx : (chosen b Q).card * b ≤ n := by
    rw [← covered (hq.chosen_ok b).2]
    simpa using card_le_univ (used (chosen b Q))
  refine ⟨Q.card,(chosen b Q).card,hl,hu.trans (Nat.add_le_add_left (hp.giants_le b) _),he,
    hs,hx,?_,produce hq hc⟩
  exact fun hf => ht ((Nat.mul_le_mul_right b (Nat.mul_le_mul_left 20 (card_le_card hv))).trans hf)

def term (n b k : ℕ) :=
  annealed n b (start n b) * Tilt.termWeight n b k (start n b)

def viable (n b k : ℕ) := Tilt.narrow n b k ∧ 2.54 ≤ (b:ℝ)-n/k

def risky (n b : ℕ) :=
  (range (n+1)).filter fun k => viable n b k ∧ exp (4*(n:ℝ)^(0.99:ℝ)) < term n b k

def light (n b : ℕ) :=
  (range (n+1)).filter fun k => viable n b k ∧ term n b k ≤ exp (4*(n:ℝ)^(0.99:ℝ))

def excessSize (n b k : ℕ) :=
  (range (n+1)).filter fun s => s ≤ k ∧ s*b ≤ n ∧ ¬Tilt.fits n b s

def largeColour (b : ℕ) (G : Graph n) :=
  ∃ k ∈ light n b, ∃ s ∈ excessSize n b k, piece n b k s G

end Cutoff

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Cutoff
open Residue
variable {n b k s : ℕ}

theorem finite (hb : 1000 ≤ b) (hn : 1000*b ≤ n)
    (hx : 4*(n:ℝ)^(0.99:ℝ) + 4*log (n+1) ≤ n/(4000*b:ℝ)) :
    fraction (univ.filter (largeColour (n := n) b)) ≤ 1/(n+1:ℝ) := by
  let c := (Fintype.card (Graph n):ℝ)/(n+1:ℝ)^3
  have hc : 0 ≤ c := by unfold c;positivity
  have hh (k) (hk : k ∈ light n b) (s) (hs : s ∈ excessSize n b k) :
      tally univ (piece n b k s) ≤ c := by
    obtain ⟨_,⟨ha,hg⟩,ht⟩ := mem_filter.mp hk
    obtain ⟨_,hu,hv,hw⟩ := mem_filter.mp hs
    refine (piece_cost (by omega : 2 ≤ b) (angle n b k)).trans ?_
    unfold c
    rw [← mul_one_div]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (heavy_bound ha hb hn hg hw hu hv).trans ?_
    rw [← mul_assoc,mul_right_comm]
    have he : exp (-(n:ℝ)/(4000*b)) * term n b k ≤ (1:ℝ)/(n+1)^4 := by
      refine (mul_le_mul_of_nonneg_left ht (exp_pos _).le).trans ?_
      rw [← exp_add,← exp_log (by positivity : 0 < (1:ℝ)/(n+1)^4),
        exp_le_exp,log_div one_ne_zero (by positivity),log_one,log_pow,neg_div]
      push_cast
      linarith
    refine (mul_le_mul he (by linarith : (n:ℝ) ≤ n+1) (by positivity) (by positivity)).trans_eq ?_
    field_simp
  have hu : tally univ (largeColour (n := n) b) ≤ (n+1:ℝ)*((n+1:ℝ)*c) := by
    refine le_trans (unions univ (light n b)
      (fun k G => ∃ s ∈ excessSize n b k, piece n b k s G)
      (fun _ => (n+1:ℝ)*c) ?_) ?_
    · intro k hk
      refine le_trans (unions univ (excessSize n b k) (piece n b k) (fun _ => c) (hh k hk)) ?_
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show (excessSize n b k).card ≤ n+1 from (card_filter_le _ _).trans_eq (card_range _))) hc
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show (light n b).card ≤ n+1 from (card_filter_le _ _).trans_eq (card_range _))) (by positivity)
  rw [fraction,div_le_iff₀ (by positivity)]
  refine hu.trans_eq ?_
  unfold c
  field_simp

end Cutoff
namespace Cutoff
open Residue Tilt
variable {n b k m : ℕ} {G : Graph n} {t : ℝ}

def first (n b : ℕ) : ℝ :=
  if h : (risky n b).Nonempty then (risky n b).min' h else Root.low n b

theorem first_good (hn : 0 < n) (hb : 50 ≤ b) : narrow n b (first n b) := by
  unfold first
  split
  · rename_i h
    exact (mem_filter.mp (min'_mem _ h)).2.1.1
  exact Root.narrow_gap hn hb (by norm_num : (2:ℝ) ≤ 9/4) (by norm_num)

theorem high (hb : 1000 ≤ b) (hn : 1000*b ≤ n) (hm : 20*m*(b+1) ≤ n)
    (hr : k ∈ risky n b) (hf : G ∉ Sampling.failure n b (first n b)) :
    2*(n:ℝ)^(0.99:ℝ) < mixed b m (first n b) G ∧ first n b ≤ k := by
  have hh : (risky n b).Nonempty := ⟨k,hr⟩
  have he := (mem_filter.mp (min'_mem (risky n b) hh)).2.2
  have ht := small (n := n) (by omega : 0 < b)
  have hc : term n b ((risky n b).min' hh) ≤ exp (F b (first n b) G + 2*(n:ℝ)^(0.99:ℝ)) := by
    by_contra! h
    rw [first,dite_eq_left hh] at h
    apply hf
    rw [first,dite_eq_left hh]
    exact mem_filter.mpr ⟨mem_univ _,start n b,ht,h⟩
  have hy := exp_lt_exp.mp (he.trans_le hc)
  have hx := (Mixed.sandwich (first_good (by omega : 0 < n) (by omega : 50 ≤ b))
    (by omega) hm G).1
  exact ⟨by linarith,by rw [first,dite_eq_left hh];exact_mod_cast min'_le (risky n b) k hr⟩

end Cutoff

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Cutoff
open Residue Tilt
variable {n b k m : ℕ} {G : Graph n} {t : ℝ}

theorem avoid (hb : 1000 ≤ b) (hn : 1000*b ≤ n) (hm : 20*m*(b+1) ≤ n)
    (hs : Mixed.steep n b) (hv : Root.valid b m G)
    (hc : (count (b+1) G:ℝ) * Tilt.slope n b ≤ (n:ℝ)^(0.99:ℝ))
    (hf : G ∉ Sampling.failure n b (first n b))
    (hk : (k:ℝ) ≤ Root.root b m G + count (b+1) G) : k ∉ risky n b := by
  intro hr
  obtain ⟨hh,he⟩ := high hb hn hm hr hf
  have ha := first_good (by omega : 0 < n) (by omega : 50 ≤ b)
  have hg := Root.fits_Icc (by omega : 0 < n) (by omega : 50 ≤ b) hv.1
  have hp : (0:ℝ) ≤ (n:ℝ)^(0.99:ℝ) := by positivity
  rcases le_total (first n b) (Root.root b m G) with h|h
  · linarith [Root.mixed_rise ha hg hs hm h G,hv.2.1]
  have hx := mixed_side ha hg (by omega) hm G
  rw [abs_of_nonneg (sub_nonneg.mpr h)] at hx
  have hq : first n b - Root.root b m G ≤ count (b+1) G := by linarith
  linarith [mul_le_mul_of_nonneg_right hq (slope_nn n b),hv.2.1]

theorem near (hb : 1000 ≤ b) (hn : 1000*b ≤ n) (hv : Root.valid b m G)
    (hg : 2.55 ≤ (b:ℝ)-n/Root.root b m G)
    (ht : 0 ≤ t) (hk : |(k:ℝ) - Root.root b m G| ≤ t+1)
    (he : 100*(t+1)*(b:ℝ)^2 ≤ n) : viable n b k := by
  have hh : 4*(t+1)*(b:ℝ)^2 ≤ n := by nlinarith [sq_nonneg (b:ℝ)]
  have hs := safe (by omega) (by omega) ht hh hv hk
  have hr := Root.fits_Icc (by omega : 0 < n) (by omega : 50 ≤ b) hv.1
  refine ⟨hs,?_⟩
  rw [le_sub_comm,div_le_iff₀ hr.1.pos] at hg
  rw [le_sub_comm,div_le_iff₀ hs.1.pos]
  have hq : 100*(t+1)*(b:ℝ) ≤ Root.root b m G := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ)<b by positivity)
    linarith [hr.1.pos]
  have hl := (abs_le.mp hk).1
  have hh' : (1000:ℝ) ≤ b := by exact_mod_cast hb
  linarith [mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ (b:ℝ)-2.54)]

end Cutoff

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Cutoff
open Residue
variable {n b m : ℕ} {G : Graph n} {t d : ℝ}

theorem point (hb : 1000 ≤ b) (hn : 1000*b ≤ n) (hm : 20*m*(b+1) ≤ n)
    (hs : Mixed.steep n b) (hv : Root.valid b m G)
    (hg : 2.55 ≤ (b:ℝ)-n/Root.root b m G)
    (hc : (count (b+1) G:ℝ) ≤ d) (hd : d * Tilt.slope n b ≤ (n:ℝ)^(0.99:ℝ))
    (hf : G ∉ Sampling.failure n b (first n b))
    (ht : 0 ≤ t) (he : 100*(t+d+1)*(b:ℝ)^2 ≤ n)
    (hx : G ∈ Residue.excess n b m t) : largeColour b G := by
  obtain ⟨k,s,hl,hu,hk,hj,hs',hs'',hp⟩ :=
    extract (by omega : 1 ≤ b) (mem_filter.mp hx).2
  have hd' := (Nat.cast_nonneg (α := ℝ) (count (b+1) G)).trans hc
  have hr := (Root.fits_Icc (by omega : 0 < n) (by omega : 50 ≤ b) hv.1).1.pos
  have hq : (lower b m t G:ℝ) ≤ Root.root b m G := by
    unfold lower
    rcases le_total 0 (Root.root b m G - t) with h|h
    · exact (Nat.floor_le h).trans (sub_le_self _ ht)
    rw [Nat.floor_of_nonpos h,Nat.cast_zero]
    exact hr.le
  have hu' : (k:ℝ) ≤ Root.root b m G + count (b+1) G :=
    le_trans (by exact_mod_cast hu : (k:ℝ) ≤ (lower b m t G:ℝ) + count (b+1) G)
      (add_le_add hq le_rfl)
  have hl' : Root.root b m G - t < (k:ℝ) + 1 :=
    (Nat.lt_floor_add_one _).trans_le (add_le_add (Nat.cast_le.mpr hl) le_rfl)
  have hh := near hb hn hv hg (add_nonneg ht hd')
    (k := k) (abs_le.mpr ⟨by linarith,by linarith⟩) he
  have hn' := avoid hb hn hm hs hv
    ((mul_le_mul_of_nonneg_right hc (Tilt.slope_nn n b)).trans hd) hf hu'
  have he' : k ∈ range (n+1) := mem_range.mpr (by omega)
  exact ⟨k,mem_filter.mpr ⟨he',hh,le_of_not_gt (fun h => hn' (mem_filter.mpr ⟨he',hh,h⟩))⟩,
    s,mem_filter.mpr ⟨mem_range.mpr (by omega),hj,hs',hs''⟩,hp⟩

end Cutoff
namespace Cutoff
open Residue
variable {u b m : ℕ → ℕ} {a v : ℝ} {w : ℕ → ℝ} (h : Peak u b a)
include h

theorem sizes : ∀ᶠ i in atTop, 1000 ≤ b i ∧ 1000*b i ≤ u i := by
  have hh := (OrderAt.fixed h.large (by norm_num : (0:ℝ) < 1000)).mul h.small
  filter_upwards [hh.smaller (OrderAt.base h.large) h.large (by norm_num),
    h.big.eventually (eventually_ge_atTop 1000)] with i hi hb
  exact ⟨by exact_mod_cast hb,by exact_mod_cast hi.le⟩

theorem few : rare (u := u) fun i => univ.filter (largeColour (b i)) := by
  have hn := OrderAt.base h.large
  have h1 := OrderAt.fixed h.large zero_lt_one
  have he := (h1.div (hn.add h1 h.large)).zero h.large (by norm_num)
  have hl : OrderAt u (fun i => log (u i)) 0 :=
    ⟨(large_log.comp h.large).eventually (eventually_gt_atTop 0),log_ratio.comp (large_log.comp h.large)⟩
  have h4 := OrderAt.fixed h.large (by norm_num : (0:ℝ)<4)
  have hx := (h4.mul (hn.power 0.99)).add (h4.mul (hl.add h1 h.large)) h.large
  have hc := hn.div ((OrderAt.fixed h.large (by norm_num : (0:ℝ) < 4000)).mul h.small)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
  · exact Eventually.of_forall fun _ => fraction_nonneg _
  filter_upwards [sizes h,hx.smaller hc h.large (by norm_num)] with i hi hh
  have hp : (1:ℝ) ≤ u i := by exact_mod_cast (show 1 ≤ u i by omega)
  have ht : log (u i+1:ℝ) ≤ log (u i) + 1 := by
    have hg := log_le_log (show (0:ℝ) < u i+1 by positivity)
      (by linarith : (u i:ℝ)+1 ≤ u i*2)
    rw [log_mul (by positivity) (by norm_num)] at hg
    linarith [Real.log_two_lt_d9]
  apply finite hi.1 hi.2
  linarith

theorem safe (hw : OrderAt u w v) (hv : v < 1) :
    ∀ᶠ i in atTop,
      (u i:ℝ)^(0.5:ℝ)*Tilt.slope (u i) (b i) ≤ (u i:ℝ)^(0.99:ℝ) ∧
      100*(w i+(u i:ℝ)^(0.5:ℝ)+1)*(b i:ℝ)^2 ≤ u i := by
  have hn := OrderAt.base h.large
  have hd := hn.power 0.5
  have hc := (hw.add hd h.large).add (OrderAt.fixed h.large zero_lt_one) h.large
  have hx := ((OrderAt.fixed h.large (by norm_num : (0:ℝ) < 100)).mul hc).mul (h.small.nat 2)
  filter_upwards [(hd.mul (Tilt.slow h)).smaller (hn.power 0.99) h.large (by norm_num),
    hx.smaller hn h.large (by push_cast; simp only [mul_zero,add_zero,zero_add,max_lt_iff];norm_num;exact hv)]
    with i hi hh
  exact ⟨hi.le,hh.le⟩

end Cutoff

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Cutoff
open Residue
variable {u b m : ℕ → ℕ} {a v : ℝ} {w : ℕ → ℝ} (h : Peak u b a)
include h

theorem excluded (ha : 1 ≤ a) (ha' : a ≤ 4/3)
    (hm : ∀ᶠ i in atTop, (m i)^2 ≤ u i) (hw : OrderAt u w v) (hv : v < 1) :
    rare (u := u) fun i => Residue.excess (u i) (b i) (m i) (w i) := by
  rcases le_or_gt a 1.07 with hh|hh
  · exact sparse h hh m w
  have hc := count_tail (Residue.shift h) ((OrderAt.base h.large).power 0.5) (by linarith)
  have he := Root.gap_window h ha ha' hm (by norm_num : (0:ℝ) < 0.001)
  have hu : ∀ᶠ i in atTop, Tilt.Bracket (u i) (b i) (first (u i) (b i)) := by
    filter_upwards [sizes h] with i hi
    exact (first_good (by omega) (by omega)).1
  have hf := Sampling.actual h hh ha' hu
  refine rare.sub (((((few h).add hf).add hc).add he).add (Root.located h ha ha' hm)) ?_
  filter_upwards [sizes h,safe h hw hv,Tilt.mix_sizes h (Tilt.smaller_cutoff h hm),
    Mixed.eventual_steep h,hw.pos] with i hi hs ht hu hp
  intro G hG
  by_contra hn
  simp only [mem_union,not_or,Root.invalid,Root.errorSet,mem_filter,mem_univ,true_and,
    not_not,not_le,not_lt] at hn
  obtain ⟨⟨⟨⟨hl,hf⟩,hc⟩,hg⟩,hv⟩ := hn
  have hgap : 2.55 ≤ (b i:ℝ) - u i/Root.root (b i) (m i) G := by
    have hh : 2.885 < 2/log 2 := (lt_div_iff₀ base_pos).mpr (by linarith [Real.log_two_lt_d9])
    unfold Root.gapLimit at hg
    linarith [(abs_lt.mp hg).1]
  exact hl (point hi.1 hi.2 ht.2.2.2 hu hv hgap hc hs.1 hf hp.le hs.2 hG)

end Cutoff
namespace Residue
variable {u b m : ℕ → ℕ} {a v d : ℝ} {w : ℕ → ℝ} (h : Peak u b a)
include h

theorem single_bound (ha : 1 ≤ a) (ha' : a ≤ 4/3)
    (hw : OrderAt u w v) (hv : a-1 < v) (hv' : v < 1) :
    rare (u := u) fun i => below (u i) (b i) 0 (w i) \ irregular (u i) (b i) 0 (w i) := by
  have hm : ∀ᶠ i in atTop, (0:ℕ)^2 ≤ u i := Eventually.of_forall fun _ => by simp
  refine rare.sub ((low_single h ha ha' hw hv hv').add
    (Cutoff.excluded (m := fun _ => 0) h ha ha' hm hw hv')) ?_
  refine Eventually.of_forall fun i G hG => ?_
  by_cases hh : G ∈ excess (u i) (b i) 0 (w i)
  · exact mem_union_right _ hh
  obtain ⟨hl,hn⟩ := mem_sdiff.mp hG
  exact mem_union_left _ (mem_sdiff.mpr ⟨hl,fun hm => (mem_union.mp hm).elim hn hh⟩)

theorem transition_bound (ha : 1 ≤ a) (ha' : a ≤ 4/3)
    (hw : OrderAt u w v) (hv : 0 < v) (hv' : v < 1)
    (hm : ∀ᶠ i in atTop, (m i)^2 ≤ u i) (hm' : OrderAt u (fun i => (m i:ℝ)) d)
    (hd : a-1 < d) :
    rare (u := u) fun i => below (u i) (b i) (m i) (w i) \ irregular (u i) (b i) (m i) (w i) := by
  refine rare.sub ((low_transition h ha ha' hw hv hv' hm hm' hd).add
    (Cutoff.excluded h ha ha' hm hw hv')) ?_
  refine Eventually.of_forall fun i G hG => ?_
  by_cases hh : G ∈ excess (u i) (b i) (m i) (w i)
  · exact mem_union_right _ hh
  obtain ⟨hl,hn⟩ := mem_sdiff.mp hG
  exact mem_union_left _ (mem_sdiff.mpr ⟨hl,fun hm => (mem_union.mp hm).elim hn hh⟩)

end Residue
#print axioms Cutoff.excluded
#print axioms Residue.single_bound
#print axioms Residue.transition_bound

end Response.Zigzag.Replica
end
