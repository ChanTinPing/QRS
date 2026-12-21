module

public import Response.Zigzag.Critical
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Menu
variable {X : Type} [DecidableEq X]

theorem split_cube (B : Finset X) (x : X) (hx : x ∉ B) (f : Finset X → ℝ) :
    ∑ S ∈ (insert x B).powerset, f S = ∑ S ∈ B.powerset, f S +
      ∑ S ∈ B.powerset, f (insert x S) := by
  rw [powerset_insert,sum_union,sum_image]
  · intro S hs T ht he
    have hh := congrArg (fun U : Finset X => U.erase x) he
    simp only [erase_insert (show x ∉ S from fun h => hx (mem_powerset.mp hs h)),
      erase_insert (show x ∉ T from fun h => hx (mem_powerset.mp ht h))] at hh
    exact hh
  exact disjoint_left.mpr fun S hs ht => by
    obtain ⟨U,_,rfl⟩ := mem_image.mp ht
    exact hx (mem_powerset.mp hs (mem_insert_self _ _))

theorem harris (B : Finset X) (f g : Finset X → ℝ)
    (hf : ∀ S T, S ⊆ T → T ⊆ B → f T ≤ f S)
    (hg : ∀ S T, S ⊆ T → T ⊆ B → g T ≤ g S) :
    (∑ S ∈ B.powerset, f S) * (∑ S ∈ B.powerset, g S) ≤
      (B.powerset.card:ℝ) * ∑ S ∈ B.powerset, f S*g S := by
  induction B using Finset.induction_on generalizing f g with
  | empty => simp
  | @insert x B hx ih =>
    have hh := ih f g (fun S T h h' => hf S T h (h'.trans (subset_insert _ _)))
      (fun S T h h' => hg S T h (h'.trans (subset_insert _ _)))
    have hu := ih (fun S => f (insert x S)) (fun S => g (insert x S))
      (fun S T h h' => hf _ _ (insert_subset_insert x h) (insert_subset_insert x h'))
      (fun S T h h' => hg _ _ (insert_subset_insert x h) (insert_subset_insert x h'))
    have hl (v : Finset X → ℝ) (hv : ∀ S T, S ⊆ T → T ⊆ insert x B → v T ≤ v S) :
        ∑ S ∈ B.powerset, v (insert x S) ≤ ∑ S ∈ B.powerset, v S :=
      sum_le_sum fun S hs => hv _ _ (subset_insert _ _) (insert_subset_insert x (mem_powerset.mp hs))
    have hc : ((insert x B).powerset.card:ℝ) = 2*B.powerset.card := by
      rw [card_powerset,card_insert_of_notMem hx,card_powerset,pow_succ']
      push_cast
      rfl
    rw [hc,split_cube B x hx f,split_cube B x hx g,split_cube B x hx]
    linarith [mul_nonneg (sub_nonneg.mpr (hl f hf)) (sub_nonneg.mpr (hl g hg))]
end Menu

namespace Menu
variable {n b : ℕ}

theorem graph_harris (f g : Graph n → ℝ)
    (hf : ∀ G H : Graph n, G.val ⊆ H.val → f H ≤ f G)
    (hg : ∀ G H : Graph n, G.val ⊆ H.val → g H ≤ g G) :
    (∑ G, f G) * (∑ G, g G) ≤ (Fintype.card (Graph n):ℝ) * ∑ G, f G*g G := by
  let a (f : Graph n → ℝ) (S : ER.Edges n) :=
    if h : S ∈ (ER.pairs n).powerset then f ⟨S,h⟩ else 0
  have hh (f : Graph n → ℝ) (h : ∀ G H : Graph n, G.val ⊆ H.val → f H ≤ f G)
      (S T : ER.Edges n) (hs : S ⊆ T) (ht : T ⊆ ER.pairs n) : a f T ≤ a f S := by
    dsimp only [a]
    rw [dite_eq_left (mem_powerset.mpr ht),dite_eq_left (mem_powerset.mpr (hs.trans ht))]
    exact h _ _ hs
  have he := harris (ER.pairs n) (a f) (a g) (hh f hf) (hh g hg)
  rw [← graph_sum,← graph_sum,← graph_sum,← Fintype.card_coe] at he
  have hx (f : Graph n → ℝ) (G : Graph n) : a f G.val = f G := dite_eq_left G.property
  simpa only [hx] using he

def average (f : Graph n → ℝ) := (∑ G, f G)/Fintype.card (Graph n)

theorem shrink (f : Graph n → ℝ) (L : ℝ)
    (hf : ∀ G H : Graph n, G.val ⊆ H.val →
      |f G-f H| ≤ L*((count b G:ℝ)-count b H)) :
    ∑ G, (f G-average f)^2 ≤ L^2*∑ G : Graph n, ((count b G:ℝ)-expected n b)^2 := by
  let X (G : Graph n) := f G-average f
  let Y (G : Graph n) := L*((count b G:ℝ)-expected n b)
  have he := graph_harris (fun G => Y G+X G) (fun G => Y G-X G)
    (fun G H h => by unfold X Y;linarith [(abs_le.mp (hf G H h)).1])
    (fun G H h => by unfold X Y;linarith [(abs_le.mp (hf G H h)).2])
  have hx : ∑ G, X G = 0 := by
    unfold X average
    rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity),sub_self]
  have hy : ∑ G, Y G = 0 := by
    unfold Y
    rw [← mul_sum,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mean_count,sub_self,mul_zero]
  have hu (G) : (Y G+X G)*(Y G-X G) = L^2*((count b G:ℝ)-expected n b)^2-X G^2 := by
    unfold Y
    ring
  simp only [hu,sum_add_distrib,sum_sub_distrib,← mul_sum,hx,hy,zero_add,zero_mul] at he
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right he (by positivity))
end Menu
#print axioms Menu.shrink

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Menu
open Tilt
variable {n b : ℕ} {K : ℝ}

theorem insert_log (h : Bracket n b K) (i : Label n b) (A : Finset (Label n b)) (hi : i ∉ A) :
    Palm.inc (value (weight K)) i A ≤ log (1+ceiling n b) := by
  let _ : DecidableEq (Label n b) := fun _ _ => Classical.propDecidable _
  have hp := pack n b K
  have hu : (∑ T ∈ A.powerset, weight K (insert i T)) ≤ ceiling n b * partition (weight K) A := by
    rw [as_sum,mul_sum]
    apply sum_le_sum
    intro T hT
    by_cases hw : weight K (insert i T) = 0
    · rw [hw]
      exact mul_nonneg (ceiling_nn n b) (valid _ _)
    obtain ⟨ha,hf⟩ := feasible hw
    have hh := ha.sub (subset_insert i T)
    have ht := card_insert_of_notMem (show i ∉ T from fun he => hi (mem_powerset.mp hT he))
    rw [weight,ite_eq_left ⟨ha,hf⟩,ht]
    rw [ht] at hf
    rw [weight,ite_eq_left ⟨hh,fits_before hf⟩]
    exact upper h hf
  rw [Palm.inc,← exp_le_exp,hp.ratio,exp_log (by have := ceiling_nn n b;positivity),
    div_le_iff₀ (hp.positive _),add_term _ hi]
  linarith

theorem path {I : Type} [DecidableEq I] (f : Finset I → ℝ) (L : ℝ)
    (h : ∀ i A, i ∉ A → f (insert i A)-f A ≤ L)
    {A B : Finset I} (hh : A ⊆ B) : f B-f A ≤ L*((B.card:ℝ)-A.card) := by
  induction B using Finset.strongInductionOn
  · rename_i B ih
    by_cases he : A = B
    · simp [he]
    obtain ⟨i,hi,ha⟩ := Finset.exists_of_ssubset (show A ⊂ B from lt_of_le_of_ne hh he)
    have ht := ih (B.erase i) (erase_ssubset hi) (subset_erase.mpr ⟨hh,ha⟩)
    have hu := h i (B.erase i) (notMem_erase _ _)
    rw [insert_erase hi] at hu
    have hc : ((B.erase i).card:ℝ)+1 = B.card := by exact_mod_cast card_erase_add_one hi
    linarith [congrArg (fun z => L*z) hc]

theorem monotone (K : ℝ) (b : ℕ) {G H : Graph n} (hg : G.val ⊆ H.val) :
    Tilt.F b K H ≤ Tilt.F b K G :=
  (pack n b K).increasing (show seen H b ⊆ seen G b from fun _ hi =>
    mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.mono_left hg⟩)

theorem fluctuation (h : Bracket n b K) :
    ∑ G : Graph n, (Tilt.F b K G-average (n := n) (Tilt.F b K))^2 ≤
      log (1+ceiling n b)^2 * ∑ G : Graph n, ((count b G:ℝ)-expected n b)^2 := by
  refine shrink _ _ ?_
  intro G H hg
  rw [abs_of_nonneg (sub_nonneg.mpr (monotone K b hg))]
  let _ : DecidableEq (Label n b) := fun _ _ => Classical.propDecidable _
  exact path (value (weight K)) (log (1+ceiling n b)) (insert_log h)
    (show seen H b ⊆ seen G b from fun _ hi =>
      mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.mono_left hg⟩)
end Menu
#print axioms Menu.fluctuation

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Menu
variable {n b : ℕ}

theorem variance_bound (g : Cover.Good n b) (he : expected n (b+1) ≤ expected n b)
    (hs : Cover.subtotal n b 2 0 ≤ 1) :
    ∑ G : Graph n, ((count b G:ℝ)-expected n b)^2 ≤
      Fintype.card (Graph n) * (2*expected n b) := by
  let D := (2:ℝ)^(b.choose 2)
  have hd : 0 < D := by unfold D;positivity
  have hh (s : Label n b) : ∑ t : Label n b, overlap s t ≤ D + D := by
    have hu (t : Label n b) :
        overlap s t ≤ (if s = t then D else 0) +
          (if t ∈ Hazard.near s then D * Hazard.plain s t else 0) := by
      by_cases h : s = t
      · subst t
        have hne : s ∉ Hazard.near s := by simp [Hazard.near]
        rw [ite_eq_left rfl,ite_eq_right hne,overlap,inter_self,(mem_powersetCard.mp s.property).2]
        unfold D
        linarith
      rw [ite_eq_right h,zero_add,overlap]
      split
      · rw [Hazard.plain]
        unfold D
        rw [mul_div_cancel₀ _ (by positivity)]
        linarith
      rename_i hn
      have ht : (s.val ∩ t.val).card < 2 := by
        by_contra! h'
        exact hn (mem_filter.mpr ⟨mem_univ _,Ne.symm h,h'⟩)
      simp [Nat.choose_eq_zero_of_lt ht]
    refine le_trans (sum_le_sum (fun t _ => hu t)) ?_
    rw [sum_add_distrib,← sum_filter,← sum_filter,← mul_sum]
    have hi : univ.filter (fun t => t ∈ Hazard.near s) = Hazard.near s := by
      ext t
      simp only [mem_filter,mem_univ,true_and]
    rw [hi]
    have h' := mul_le_mul_of_nonneg_left ((Hazard.plain_sum g he s).trans hs) hd.le
    rw [mul_one] at h'
    have hj : univ.filter (fun t => s = t) = {s} := by
      ext t
      simp only [mem_filter,mem_univ,true_and,mem_singleton,eq_comm]
    rw [hj,sum_singleton]
    exact add_le_add le_rfl h'
  have hv := variance n b
  simp only [mul_pow,← mul_sum] at hv
  apply le_of_mul_le_mul_left _ (pow_pos hd 2)
  refine le_trans hv.le (le_trans (mul_le_mul_of_nonneg_left
    (sum_le_sum fun s _ => hh s) (by positivity)) ?_)
  rw [sum_const,card_univ,Zigzag.size,nsmul_eq_mul,expected]
  unfold D
  exact le_of_eq (by field_simp;ring)

set_option maxRecDepth 4096 in
theorem variance_eventually {u b : ℕ → ℕ} {a : ℝ} (h : Peak u b a) (ha : a < 2) :
    ∀ᶠ i in atTop, ∑ G : Graph (u i), ((count (b i) G:ℝ)-expected (u i) (b i))^2 ≤
      Fintype.card (Graph (u i)) * (2*expected (u i) (b i)) := by
  have he := Cover.subtotal_rate h (by decide : 2 ≤ 3) (le_refl 0)
  have hh := he.smaller (OrderAt.fixed h.large zero_lt_one) h.large
    (max_lt (by push_cast;linarith) (by norm_num))
  filter_upwards [Cover.starts h,Cover.falling h,hh] with i hi hi' hs
  exact variance_bound hi hi' hs.le
end Menu
#print axioms Menu.variance_eventually

namespace Menu
variable {n a b : ℕ} {K : ℝ}

def score (a b : ℕ) (e z K : ℝ) (G : Graph n) := Tilt.F a K G + e*count b G + z

def center (n a b : ℕ) (e z K : ℝ) :=
  average (n := n) (Tilt.F a K) + e*expected n b + z

def far (n a b : ℕ) (e z K w : ℝ) :=
  univ.filter (fun G : Graph n => w ≤ |score a b e z K G - center n a b e z K|)

theorem upper (h : Tilt.Bracket n a K)
    (ha : ∑ G : Graph n, ((count a G:ℝ)-expected n a)^2 ≤
      Fintype.card (Graph n) * (2*expected n a))
    (hb : ∑ G : Graph n, ((count b G:ℝ)-expected n b)^2 ≤
      Fintype.card (Graph n) * (2*expected n b))
    (e z : ℝ) {L w : ℝ} (hL : log (1+ceiling n a) ≤ L) (hw : 0 < w) :
    fraction (far n a b e z K w) ≤
      4*(L^2*expected n a+e^2*expected n b)/w^2 := by
  let f (G : Graph n) := Tilt.F a K G - average (n := n) (Tilt.F a K)
  let g (G : Graph n) := (count b G:ℝ)-expected n b
  let R := far n a b e z K w
  have hh (G) (hg : G ∈ R) : w^2 ≤ 2*(f G)^2+2*e^2*(g G)^2 := by
    have hu := pow_le_pow_left₀ hw.le (mem_filter.mp hg).2 2
    rw [sq_abs,score,center] at hu
    have he : Tilt.F a K G + e*(count b G:ℝ) + z -
        (average (n := n) (Tilt.F a K) + e*expected n b+z) = f G + e*g G := by unfold f g;ring
    rw [he] at hu
    nlinarith [sq_nonneg (f G-e*g G)]
  have he := (fluctuation h).trans (mul_le_mul (pow_le_pow_left₀
    (Real.log_nonneg (le_add_of_nonneg_right (ceiling_nn n a))) hL 2)
      ha (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
  rw [fraction,div_le_div_iff₀ (by positivity) (by positivity),← nsmul_eq_mul,← sum_const]
  refine le_trans (sum_le_sum hh) (le_trans (sum_le_sum_of_subset_of_nonneg
    (subset_univ R) (fun _ _ _ => by positivity)) ?_)
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  unfold f g
  linarith [mul_le_mul_of_nonneg_left hb (sq_nonneg e)]
end Menu

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Menu
open Residue
variable {u a b : ℕ → ℕ} {p q : ℝ} {e z K w : ℕ → ℝ}

theorem concentrates (ha : Peak u a p) (hb : Peak u b (1+p)) (hp : p < 1)
    (he : OrderAt u e (-p)) (hk : ∀ᶠ i in atTop, Tilt.Bracket (u i) (a i) (K i))
    (hw : OrderAt u w q) (hq : zig p < q) (z : ℕ → ℝ) :
    rare (u := u) fun i => far (u i) (a i) (b i) (e i) (z i) (K i) (w i) := by
  let δ := (q-zig p)/2
  have hd : 0 < δ := by unfold δ;linarith
  have hL := Sampling.power_exp ha.large δ
  have hm := (((hL.nat 2).mul ha.amount).add ((he.nat 2).mul hb.amount) ha.large)
  have hc := (OrderAt.fixed ha.large (by norm_num : (0:ℝ) < 4)).mul hm
  have hh := (hc.div (hw.nat 2)).zero ha.large (by
    push_cast
    rw [sub_neg,zero_add,max_lt_iff]
    unfold δ zig at *
    constructor <;> linarith [le_max_left p (1-p),le_max_right p (1-p)])
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
  · exact Eventually.of_forall fun _ => fraction_nonneg _
  filter_upwards [variance_eventually ha (by linarith),variance_eventually hb (by linarith),
    Sampling.ceiling_log ha hd,hk,hw.pos] with i hi hi' hl hb' hw'
  exact upper hb' hi hi' _ _ hl hw'

theorem grows {n a b : ℕ} {e : ℝ} (he : 0 ≤ e) (z K : ℝ) {G H : Graph n}
    (hg : G.val ⊆ H.val) : score a b e z K H ≤ score a b e z K G := by
  have hh : count b H ≤ count b G := card_le_card (show seen H b ⊆ seen G b from fun _ hi =>
    mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.mono_left hg⟩)
  exact add_le_add (add_le_add (monotone K a hg)
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hh) he)) le_rfl

theorem count_spread (hb : Peak u b (1+p)) (hp : p ≤ 1/2)
    (a : ℕ → ℕ) {e z K w : ℕ → ℝ} (he : ∀ᶠ i in atTop, 0 < e i)
    (hw : ∀ᶠ i in atTop, 0 ≤ w i)
    (hl : Tendsto (fun i => (w i/e i+1)^2/expected (u i) (b i)) atTop (𝓝 0)) (y : ℕ → ℝ) :
    rare (u := u) fun i => hits (score (n := u i) (a i) (b i) (e i) (z i) (K i)) univ (y i) (w i) := by
  let X (i : ℕ) (G : Graph (u i)) := score (a i) (b i) (e i) (z i) (K i) G / e i
  have hh := hb.count_anti (by linarith) X (fun i => y i/e i) (fun i => w i/e i)
    ((hw.and he).mono fun _ h => div_nonneg h.1 h.2.le) hl
    (by
      filter_upwards [he] with i hi
      exact fun _ _ => div_le_div_of_nonneg_right (grows hi.le _ _ sdiff_subset) hi.le)
    (by
      filter_upwards [he] with i hi
      intro G j hj
      unfold X score
      have hh : (count (b i) G:ℝ) + 1 ≤ count (b i) (plant G j) := by
        exact_mod_cast planted G j hj
      have hm := monotone (K i) (a i) (G := plant G j) (H := G) sdiff_subset
      rw [div_add_one hi.ne',div_le_div_iff_of_pos_right hi]
      linarith [mul_le_mul_of_nonneg_left hh hi.le])
  refine rare.sub hh ?_
  filter_upwards [he] with i hi
  intro G hg
  obtain ⟨hu,hl,hr⟩ := mem_filter.mp hg
  exact mem_filter.mpr ⟨hu,div_le_div_of_nonneg_right hl hi.le,
    (div_le_div_of_nonneg_right hr hi.le).trans_eq (add_div _ _ _)⟩
end Menu
#print axioms Menu.concentrates
#print axioms Menu.count_spread

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Menu
variable {n a b : ℕ} {e z y w K : ℝ} {G : Graph n}

def small (n a : ℕ) := univ.filter (fun G : Graph n => 20*(count a G+1)*a^2 ≤ n)

theorem fresh_bound (hn : 0 < n) (ha : 1 ≤ a) (hg : G ∈ small n a) :
    (n.choose a:ℝ)/2 ≤ (fresh (used (seen G a)) a).card := by
  let m := (used (seen G a)).card
  have hh : m ≤ count a G*a := by
    refine le_trans card_biUnion_le ?_
    have he (s : Label n a) (_ : s ∈ seen G a) : s.val.card = a :=
      (mem_powersetCard.mp s.property).2
    rw [sum_congr rfl he,sum_const,smul_eq_mul]
    exact le_rfl
  have he : 20*(count a G+1)*a^2 ≤ n := (mem_filter.mp hg).2
  have hv : 20*(m+a)*a ≤ n := by
    nlinarith [Nat.mul_le_mul_right a hh]
  have hl : m+a ≤ n := le_trans (Nat.le_mul_of_pos_right _ ha)
    (by rw [mul_assoc] at hv;omega)
  have hc := choose_lower hn (by omega : a ≤ n-m) (by omega)
  have ht := one_add_mul_le_pow (show (-2:ℝ) ≤ -((m:ℝ)+a)/n by
    rw [le_div_iff₀ (by positivity)]
    have := (show (m:ℝ)+a ≤ n by exact_mod_cast hl)
    linarith) a
  rw [show (1:ℝ)+-((m:ℝ)+a)/n = ((n-m-a:ℕ):ℝ)/n by
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
    field_simp
    ring] at ht
  have hu : (1:ℝ)/2 ≤ ((n-m).choose a:ℝ)/n.choose a := by
    refine le_trans ?_ (ht.trans hc)
    have h' : (20:ℝ)*(m+a)*a ≤ n := by exact_mod_cast hv
    field_simp
    linarith
  rw [le_div_iff₀ (by exact_mod_cast Nat.choose_pos (by omega : a ≤ n))] at hu
  rw [num_fresh]
  unfold m at hu
  linarith

theorem jump (ha : 1 ≤ a) (hk : Tilt.Bracket n a K)
    (hp : 1 ≤ Tilt.price n a) (hg : G ∈ small n a) {s : Label n a}
    (hs : s ∈ fresh (used (seen G a)) a) :
    (1:ℝ) ≤ 2*min 1 (Tilt.F a K (plant G s)-Tilt.F a K G) := by
  have hd := (mem_filter.mp hs).2
  have hn : s ∉ seen G a := by
    intro h
    obtain ⟨x,hx⟩ := card_pos.mp ((mem_powersetCard.mp s.property).2.symm ▸ ha : 0 < s.val.card)
    exact disjoint_left.mp hd hx (mem_biUnion.mpr ⟨s,h,hx⟩)
  have hw (T) (ht : T ∈ (seen G a).powerset) (_ : True) :
      1*Tilt.weight K T ≤ Tilt.weight K (insert s T) := by
    by_cases hz : Tilt.weight K T = 0
    · rw [hz,mul_zero]
      exact Tilt.valid _ _
    have hl := mem_powerset.mp ht
    have hc : T.card ≤ count a G := card_le_card hl
    have hh : Tilt.fits n a (T.card+1) := by
      have hh := (mem_filter.mp hg).2
      unfold Tilt.fits
      exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left 20 (Nat.succ_le_succ hc))
        (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) _)) hh
    exact le_trans (mul_le_mul_of_nonneg_right hp (Tilt.valid K T))
      (Tilt.insertion hk hz hh (fun h => hn (hl h)) (hd.mono_right (biUnion_subset_biUnion_of_subset_left _ hl)))
  have he := (Tilt.pack n a K).increment (B := seen (plant G s) a) hn
    (by have h' := seen_plant G s; simp only [insert_subset_iff] at h' ⊢; exact h')
    zero_le_one le_rfl (fun _ => True) (by
      intro T hT h
      refine le_trans (hw T hT h) (le_of_eq ?_)
      congr 1
      ext
      simp)
  simp only [ite_true,one_mul,← as_sum] at he
  apply le_of_mul_le_mul_left _ ((Tilt.pack n a K).positive (seen G a))
  rw [mul_one,mul_left_comm,← mul_assoc]
  exact he
end Menu

namespace Menu
variable {n a b : ℕ} {e z y w K : ℝ} {G : Graph n}

theorem menu_anti (hn : 0 < n) (ha : 1 ≤ a) (ha' : a ≤ n) (hk : Tilt.Bracket n a K)
    (hp : 1 ≤ Tilt.price n a) (he : 0 ≤ e) (hw : 0 ≤ w)
    (hh : (∑ s : Label n a, ∑ t, overlap s t) ≤
      (n.choose a:ℝ) * (2 * (2:ℝ)^(a.choose 2))) :
    fraction (hits (score a b e z K) (small n a) y w)^2 ≤
      32*(w+1)^2/expected n a := by
  let X := score (n := n) a b e z K
  have hm (G : Graph n) (i : Label n a) : X G ≤ X (plant G i) :=
    grows he z K sdiff_subset
  have hg (G) (hG : G ∈ small n a) :
      (n.choose a:ℝ)/4 ≤ ∑ i : Label n a, min 1 (X (plant G i)-X G) := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (fresh (used (seen G a)) a))
      (fun i _ _ => le_min zero_le_one (sub_nonneg.mpr (hm G i))))
    refine le_trans (b := ∑ _ ∈ fresh (used (seen G a)) a, (1:ℝ)/2) ?_ ?_
    · rw [sum_const,nsmul_eq_mul]
      linarith [fresh_bound hn ha hG]
    apply sum_le_sum
    intro i hi
    have hh := jump ha hk hp hG hi
    refine le_trans (b := min 1 (Tilt.F a K (plant G i)-Tilt.F a K G)) (by linarith) ?_
    refine min_le_min le_rfl ?_
    unfold X score
    linarith [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (counted G i b)) he]
  have hc := (interval (z := y) X _ hw (by positivity) hm hg).trans
    (mul_le_mul_of_nonneg_left hh (sq_nonneg _))
  have hN := Nat.choose_pos ha'
  unfold fraction expected
  field_simp
  apply le_of_mul_le_mul_right _ (show (0:ℝ)<n.choose a by positivity)
  unfold X at hc
  linarith only [hc]
end Menu

namespace Menu
open Residue
variable {u a b : ℕ → ℕ} {p q : ℝ} {e z K w : ℕ → ℝ}

theorem menu_spread (ha : Peak u a p) (hp : p < 1)
    (b : ℕ → ℕ) {e z K w : ℕ → ℝ} (he : ∀ᶠ i in atTop, 0 ≤ e i)
    (hk : ∀ᶠ i in atTop, Tilt.Bracket (u i) (a i) (K i))
    (hw : ∀ᶠ i in atTop, 0 ≤ w i)
    (hl : Tendsto (fun i => (w i+1)^2/expected (u i) (a i)) atTop (𝓝 0)) (y : ℕ → ℝ) :
    rare (u := u) fun i => hits (score (n := u i) (a i) (b i) (e i) (z i) (K i)) univ (y i) (w i) := by
  let X i := score (n := u i) (a i) (b i) (e i) (z i) (K i)
  let A (i : ℕ) := small (u i) (a i)
  let U (i : ℕ) := hits (X i) (A i) (y i) (w i)
  have hc := OrderAt.fixed ha.large zero_lt_one
  have hh := hc.smaller (Tilt.price_rate ha) ha.large (by linarith)
  have ht : rare U := by
    have hu := hl.const_mul 32
    simp only [mul_zero,← mul_div_assoc] at hu
    have hv := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (Eventually.of_forall fun i => sq_nonneg (fraction (U i)))
      (by
        filter_upwards [ha.large.eventually (eventually_gt_atTop 0),
          ha.big.eventually (eventually_ge_atTop 1),ha.lt,hk,hh,he,hw,ha.sharp_pairs (by linarith)]
          with i hi hb hn hk hp he hw hs
        exact menu_anti hi (by exact_mod_cast hb) hn.le hk hp.le he hw hs)
    have hx := hv.sqrt
    simp only [Real.sqrt_sq_eq_abs,Real.sqrt_zero] at hx
    exact squeeze_zero_norm (fun i => (Real.norm_eq_abs _).le) hx
  let d := (max p 0 + 1)/2
  have hd : max p 0 < 1 := max_lt hp zero_lt_one
  have hr := (OrderAt.base ha.large).power d
  rw [mul_one] at hr
  have hy := ((OrderAt.fixed ha.large (by norm_num : (0:ℝ) < 20)).mul (hr.add hc ha.large)).mul
    (ha.small.nat 2)
  have hs := hy.smaller (OrderAt.base ha.large) ha.large (by
    unfold d
    push_cast
    rw [zero_add,mul_zero,add_zero,max_lt_iff]
    exact ⟨by linarith,zero_lt_one⟩)
  refine rare.sub (ht.add (count_tail ha hr (by unfold d;linarith [le_max_left p 0]))) ?_
  filter_upwards [hs] with i hi
  intro G hg
  by_cases hh : (count (a i) G:ℝ) ≤ (u i:ℝ)^d
  · have he : G ∈ A i := by
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      exact_mod_cast (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (add_le_add hh le_rfl) (by norm_num : (0:ℝ) ≤ 20)) (by positivity)).trans hi.le
    exact mem_union_left _ (mem_filter.mpr ⟨he,(mem_filter.mp hg).2⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,not_le.mp hh⟩)
end Menu
#print axioms Menu.menu_spread

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Menu
open Residue
variable {u a b : ℕ → ℕ} {p q : ℝ} {e z K w : ℕ → ℝ}

def span (n a b : ℕ) (e : ℝ) :=
  max (High.root n a) (e * High.root n b)

theorem span_rate (ha : Peak u a p) (hb : Peak u b (1+p)) (he : OrderAt u e (-p)) :
    OrderAt u (fun i => span (u i) (a i) (b i) (e i)) (zig p) := by
  have hx := High.root_rate ha
  have hy := he.mul (High.root_rate hb)
  have hh := hx.add hy ha.large
  have hc := (OrderAt.fixed ha.large (by norm_num : (0:ℝ)<1/2)).mul hh
  rw [zero_add] at hc
  rw [show zig p = max (p/2) (-p + (1+p)/2) by
    unfold zig
    rcases le_total p (1-p) with hh'|hh'
    · rw [max_eq_right hh',max_eq_right (by linarith : p/2 ≤ -p+(1+p)/2)]
      ring
    rw [max_eq_left hh',max_eq_left (by linarith : p/2 ≥ -p+(1+p)/2)]]
  refine Root.sandwich_order hc hh ha.large ?_
  filter_upwards [hx.pos,hy.pos] with i hi hi'
  unfold span
  generalize High.root (u i) (a i) = x at *
  generalize e i * High.root (u i) (b i) = y at *
  exact ⟨by linarith [le_max_left x y,le_max_right x y],max_le (by linarith) (by linarith)⟩

theorem limit_root (h : Peak u a p) (hp : 0 < p) (hw : Tendsto w atTop (𝓝 0)) :
    Tendsto (fun i => (w i*High.root (u i) (a i)+1)^2/expected (u i) (a i)) atTop (𝓝 0) := by
  have he := ((OrderAt.fixed h.large zero_lt_one).div (High.root_rate h)).zero h.large (by linarith)
  have hh := (hw.add he).pow 2
  rw [zero_add,zero_pow (by decide : 2 ≠ 0)] at hh
  apply hh.congr'
  filter_upwards [(High.root_rate h).pos,h.amount.pos] with i hi hp
  have hx : High.root (u i) (a i)^2 = expected (u i) (a i) := Real.sq_sqrt hp.le
  rw [← hx]
  field_simp

theorem spread (ha : Peak u a p) (hb : Peak u b (1+p)) (hp : 0 < p) (hp' : p < 1)
    (he : OrderAt u e (-p)) (hk : ∀ᶠ i in atTop, Tilt.Bracket (u i) (a i) (K i))
    (hw : ∀ᶠ i in atTop, 0 ≤ w i)
    (hl : Tendsto (fun i => w i/span (u i) (a i) (b i) (e i)) atTop (𝓝 0))
    (z y : ℕ → ℝ) :
    rare (u := u) fun i => hits (score (n := u i) (a i) (b i) (e i) (z i) (K i)) univ (y i) (w i) := by
  let L i := span (u i) (a i) (b i) (e i)
  let t i := w i/L i
  have hs := span_rate ha hb he
  have ht : ∀ᶠ i in atTop, 0 ≤ t i := (hw.and hs.pos).mono fun _ h => div_nonneg h.1 h.2.le
  let A (i) := High.root (u i) (a i)
  let B (i) := High.root (u i) (b i)
  have hh := menu_spread (z := z) ha hp' b (he.pos.mono fun _ h => h.le) hk
    (w := fun i => t i*A i) (ht.mono fun _ h => mul_nonneg h (Real.sqrt_nonneg _))
    (limit_root ha hp hl) y
  by_cases h : p ≤ 1/2
  · have hh' := count_spread (z := z) (K := K) hb h a he.pos
      (w := fun i => t i*B i*e i)
      ((ht.and he.pos).mono fun _ h => mul_nonneg (mul_nonneg h.1 (Real.sqrt_nonneg _)) h.2.le)
      (by
        refine (limit_root hb (by linarith) hl).congr' ?_
        filter_upwards [he.pos] with i hi
        rw [mul_div_cancel_right₀ _ hi.ne']) y
    refine rare.sub (hh.add hh') ?_
    filter_upwards [hs.pos] with i hi
    have hu : w i = t i * L i := (div_mul_cancel₀ _ hi.ne').symm
    intro G hg
    unfold hits at *
    rcases le_total (A i) (e i*B i) with h'|h'
    · apply mem_union_right
      rw [show t i * B i * e i = w i by rw [hu]; unfold L span; rw [max_eq_right h'];unfold B;ring]
      exact hg
    apply mem_union_left
    rw [show t i * A i = w i by rw [hu];unfold L span;rw [max_eq_left h']]
    exact hg
  refine rare.sub hh ?_
  have hu := (he.mul (High.root_rate hb)).smaller (High.root_rate ha) ha.large (by linarith)
  filter_upwards [hs.pos,hu] with i hi hx
  have hl : L i = A i := max_eq_left hx.le
  have ht' : t i*A i = w i := by rw [← hl]; exact div_mul_cancel₀ _ hi.ne'
  rw [ht']
end Menu
#print axioms Menu.spread

end Response.Zigzag.Replica
end
