module

public import Response.Zigzag.Center
public import Mathlib.Data.Fintype.Perm
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Sampling
variable {k : ℕ}

def draw (s : Finset A) (e : Fin k ≃ s) (i : Fin k) := (e i).val

omit [Fintype A] in
theorem inject (s : Finset A) (e : Fin k ≃ s) : Function.Injective (draw s e) :=
  Subtype.val_injective.comp e.injective

omit [Fintype A] in
theorem image_eq (s : Finset A) (e : Fin k ≃ s) : univ.image (draw s e) = s := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact (e i).property
  intro hx
  refine mem_image.mpr ⟨e.symm ⟨x,hx⟩,mem_univ _,?_⟩
  simp [draw]

theorem layer (f : Finset A → ℝ) (g : (Fin k → A) → ℝ) (hg : ∀ x, 0 ≤ g x)
    (he : ∀ x, Function.Injective x → f (univ.image x) = g x) :
    (k.factorial:ℝ) * (∑ s ∈ powersetCard k (univ : Finset A), f s) ≤ ∑ x, g x := by
  let S := powersetCard k (univ : Finset A)
  have hh (s : Finset A) (hs : s ∈ S) :
      k.factorial * f s ≤ ∑ x ∈ univ.filter (fun x : Fin k → A => univ.image x = s), g x := by
    have hc : Fintype.card (Fin k ≃ s) = k.factorial := by
      have ha := Fintype.equivOfCardEq (α := Fin k) (β := s)
        (by rw [Fintype.card_fin,Fintype.card_coe,(mem_powersetCard.mp hs).2])
      rw [Fintype.card_equiv ha,Fintype.card_fin]
    rw [← hc,← card_univ,← nsmul_eq_mul,← sum_const]
    have hi : Function.Injective (draw s (k := k)) := by
      intro e e' hh
      ext i
      exact congrFun hh i
    apply le_trans (b := ∑ x ∈ univ.image (draw s (k := k)), g x)
    · rw [sum_image hi.injOn]
      apply le_of_eq
      apply sum_congr rfl
      intro e _
      simpa only [image_eq] using he _ (inject s e)
    apply sum_le_sum_of_subset_of_nonneg _ (fun x _ _ => hg x)
    intro x hx
    obtain ⟨e,_,rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨mem_univ _,image_eq _ _⟩
  rw [mul_sum]
  apply (sum_le_sum hh).trans
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  simp
  split;exact le_rfl;exact hg x
end Sampling

namespace Sampling
variable {k m : ℕ}

theorem distinct (hm : 0 < m) (hk : 2*(k:ℝ)^2 ≤ m) :
    (m:ℝ)^k ≤ 2*((k.factorial:ℝ) * m.choose k) := by
  have hh : k ≤ m := by
    have hu : (k:ℝ) ≤ k^2 := by exact_mod_cast (show k ≤ k^2 by nlinarith)
    exact_mod_cast (show (k:ℝ) ≤ m by linarith [sq_nonneg (k:ℝ)])
  have he : -2 ≤ -((k:ℝ)/m) := by
    have := (div_le_one (by positivity : 0 < (m:ℝ))).mpr (Nat.cast_le.mpr hh)
    linarith
  have ht := one_add_mul_le_pow he k
  have hz : (1:ℝ)/2 ≤ 1+k*(-((k:ℝ)/m)) := by field_simp;linarith
  have ha := hz.trans ht
  rw [show 1 + -((k:ℝ)/m) = ((m-k:ℕ):ℝ)/m by rw [Nat.cast_sub hh];field_simp;ring,
    div_pow,le_div_iff₀ (by positivity)] at ha
  have hh' : (m-k)^k ≤ k.factorial * m.choose k := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact (Nat.pow_le_pow_left (by omega : m-k ≤ m+1-k) _).trans (Nat.pow_sub_le_descFactorial _ _)
  have he' : ((m-k:ℕ):ℝ)^k ≤ (k.factorial:ℝ) * m.choose k := by exact_mod_cast hh'
  linarith
end Sampling

namespace Sampling
variable {k : ℕ} [Nonempty A]

theorem coupled (f : Finset A → ℝ) (g : (Fin k → A) → ℝ) (hg : ∀ x, 0 ≤ g x)
    (he : ∀ x, Function.Injective x → f (univ.image x) = g x)
    (hk : 2*(k:ℝ)^2 ≤ Fintype.card A) {r : ℝ} (hr : 0 ≤ r) (ha : Tensor.av g ≤ r) :
    (∑ s ∈ powersetCard k (univ : Finset A), f s) ≤ (Fintype.card A).choose k * (2*r) := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (Nat.factorial_pos k) : 0 < (k.factorial:ℝ))
  apply (layer f g hg he).trans
  rw [Tensor.av,div_le_iff₀ (by positivity),Fintype.card_fun,Fintype.card_fin,Nat.cast_pow] at ha
  exact ha.trans ((mul_le_mul_of_nonneg_left (distinct Fintype.card_pos hk) hr).trans_eq (by ring))
end Sampling

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Sampling
variable {Ω : Type} [Fintype Ω] {P : Palm A Ω} {r : ℝ}

omit [Fintype A] in
theorem moment (hp : ∀ i, P.p i = r) (s : Finset A) (a : ℝ) :
    P.iid s (fun t => ((t.card:ℝ)-a)^2) =
      ((s.card:ℝ)*r-a)^2 + s.card*r*(1-r) := by
  induction s using Finset.induction_on generalizing a with
  | empty => simp [Palm.iid]
  | @insert i s hi ih =>
    rw [P.iid_step hi, hp, ih, card_insert_of_notMem hi]
    have he : P.iid s (fun t => (((insert i t).card:ℝ)-a)^2) =
        P.iid s (fun t => ((t.card:ℝ)-(a-1))^2) := by
      unfold Palm.iid
      refine sum_congr rfl fun t ht => ?_
      dsimp only
      rw [card_insert_of_notMem (fun hh => hi (mem_powerset.mp ht hh)), Nat.cast_succ]
      ring
    rw [he,ih]
    push_cast;ring

omit [Fintype A] in
theorem constant (P : Palm A Ω) (s : Finset A) (B : ℝ) : P.iid s (fun _ => B) = B := by
  induction s using Finset.induction_on with
  | empty => simp [Palm.iid]
  | @insert i s hi ih =>
    rw [P.iid_step hi,ih]
    ring

theorem mix (hp : ∀ i, P.p i = r) (f : Finset A → ℝ) (g : ℕ → ℝ)
    (hh : ∀ k, (∑ s ∈ powersetCard k (univ : Finset A), f s) ≤
      (Fintype.card A).choose k * g k) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    P.iid univ f ≤ P.iid univ (fun t => g t.card) := by
  rw [Palm.iid,Palm.iid,sum_powerset,sum_powerset]
  apply sum_le_sum
  intro k _
  let m := Fintype.card A
  let z := r^k*(1-r)^(m-k)
  have he (t : Finset A) (ht : t ∈ powersetCard k univ) :
      ((∏ j ∈ t, P.p j) * ∏ j ∈ univ \ t, (1-P.p j)) = z := by
    simp only [hp,prod_const,card_sdiff_of_subset (subset_univ _),card_univ,(mem_powersetCard.mp ht).2]
    rfl
  have ha (u : Finset A → ℝ) :
      (∑ t ∈ powersetCard k univ, ((∏ j ∈ t, P.p j) * ∏ j ∈ univ \ t, (1-P.p j)) * u t) =
       z * ∑ t ∈ powersetCard k univ, u t := by
    rw [mul_sum]
    exact sum_congr rfl fun t ht => by rw [he t ht]
  rw [ha,ha (fun t => g t.card),sum_powersetCard,nsmul_eq_mul,card_univ]
  exact mul_le_mul_of_nonneg_left (hh k) (by unfold z; have := sub_nonneg.mpr hr'; positivity)
end Sampling

namespace Sampling
variable {Ω : Type} [Fintype Ω] {P : Palm A Ω} {r μ B : ℝ}

theorem flatten (hp : ∀ i, P.p i = r) (hμ : 0 < μ) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hu : Fintype.card A * r = μ) (hb : 0 ≤ B)
    (f : Finset A → ℝ)
    (hh : ∀ k, (∑ s ∈ powersetCard k (univ : Finset A), f s) ≤
      (Fintype.card A).choose k * (4*(B * (1+((k:ℝ)-μ)^2/μ)))) :
    P.iid univ f ≤ 8*B := by
  apply (mix hp f (fun k => 4*(B * (1+((k:ℝ)-μ)^2/μ))) hh hr hr').trans
  have he : P.iid univ (fun t => 4*(B * (1+((t.card:ℝ)-μ)^2/μ))) =
      P.iid univ (fun _ => 4*B) +
      (4*B/μ) * P.iid univ (fun t => ((t.card:ℝ)-μ)^2) := by
    unfold Palm.iid
    rw [mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro t _
    ring
  rw [he,constant,moment hp,card_univ,hu,sub_self,zero_pow (by decide : 2 ≠ 0),zero_add]
  field_simp
  nlinarith
end Sampling

namespace Sampling
variable {n b k : ℕ}

theorem image_value (K : ℝ) (x : Fin k → Label n b) (hx : Function.Injective x) :
    value (Tilt.weight K) (univ.image x) =
    (Indexed.model (Fin k) n b (raw_nn n b K) (raw_pos n b K)).F x := by
  rw [value,as_sum,powerset_image,sum_image (image_injective hx).injOn,
    show (univ : Finset (Fin k)).powerset = univ by ext; simp, System.F, System.Z]
  congr 1
  apply sum_congr rfl
  intro T _
  have he : apart (T.image x) ↔ Indexed.together x T := by
    constructor
    · intro h i hi j hj hn
      exact h _ (mem_image_of_mem x hi) _ (mem_image_of_mem x hj) (hx.ne hn)
    intro h i hi j hj hn
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
    exact h a ha b hb (fun he => hn (congrArg x he))
  simp only [Tilt.weight,Indexed.model,he,card_image_of_injective _ hx,raw]
  split_ifs <;> tauto
end Sampling

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Sampling
open Indexed

structure Settings (n b : ℕ) (μ W B : ℝ) : Prop where
  size : b ≤ n
  many : 1 ≤ μ
  positive : 0 < W
  small : 4 ≤ B*μ
  sparse : 8*μ^2 ≤ n.choose b
  drift : 4*μ*(change n b μ)^2 ≤ B*W^2
  local_cost : ∀ k : ℕ, μ/2 ≤ k → (k:ℝ) ≤ 2*μ → ∃ L R g,
    Outer n b k L R g ∧ log (1+ceiling n b) ≤ exp g ∧ 2*block L R g 220 ≤ B*W^2

variable {n b k : ℕ} {K μ W B : ℝ}

theorem conditioned (H : Settings n b μ W B) (h : Tilt.Bracket n b K) (k : ℕ) :
    (∑ s ∈ powersetCard k (univ : Finset (Label n b)),
        Test.value (origin n b K μ) W (value (Tilt.weight K) s)) ≤
      (Fintype.card (Label n b)).choose k * (4*allowance B μ k) := by
  by_cases hk : μ/2 ≤ (k:ℝ) ∧ (k:ℝ) ≤ 2*μ
  · have hs : 2*(k:ℝ)^2 ≤ Fintype.card (Label n b) := by
      rw [size]
      nlinarith [H.sparse,hk.2,Nat.cast_nonneg (α := ℝ) k,H.many]
    let _ : Nonempty (Label n b) := Fintype.card_pos_iff.mp (by rw [size]; exact Nat.choose_pos H.size)
    obtain ⟨L,R,g,ho,hl,hv⟩ := H.local_cost k hk.1 hk.2
    have hm : 0 < μ := by linarith [H.many]
    have hb : 0 ≤ B := nonneg_of_mul_nonneg_left (by linarith [H.small]) hm
    rw [show 4*allowance B μ k = 2*(2*allowance B μ k) by ring]
    apply coupled _ (fun x => Test.value (origin n b K μ) W (array n b K k x))
      (fun x => Test.nn _ _ _) _ hs (by unfold allowance;positivity)
      (test_array h H.many H.positive hk.1 ho hl hv H.drift)
    intro x hx
    apply congrArg (Test.value _ _)
    convert image_value K x hx using 1
    · congr! 5
    · rfl
  have hh := tails H.many H.small hk
  apply le_trans (sum_le_sum (fun s _ => (Test.one (origin n b K μ) W (value (Tilt.weight K) s)).trans
    (by linarith : 1 ≤ 4*allowance B μ k)))
  rw [sum_const,nsmul_eq_mul,card_powersetCard,card_univ]
end Sampling

namespace Sampling
open Indexed
variable {n b : ℕ} {K W B : ℝ}

theorem iid_bound (H : Settings n b (expected n b) W B) (h : Tilt.Bracket n b K) :
    (cand n b).iid univ (Test.value (origin n b K (expected n b)) W ∘ value (Tilt.weight K)) ≤ 8*B := by
  let r := ((2:ℝ)^(b.choose 2))⁻¹
  have hp (s : Label n b) : (cand n b).p s = r := by
    rw [cand,labels_p,(mem_powersetCard.mp s.property).2]
  have hm : 0 < expected n b := by linarith [H.many]
  have hb : 0 ≤ B := nonneg_of_mul_nonneg_left (by linarith [H.small]) hm
  have he : Fintype.card (Label n b)*r = expected n b := by
    rw [size,expected,div_eq_mul_inv]
  have hr : r ≤ 1 := by unfold r; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  exact flatten hp hm (by unfold r;positivity) hr he hb _ (conditioned H h)

theorem graph_bound (H : Settings n b (expected n b) W B) (h : Tilt.Bracket n b K)
    (hd : ∀ D : ℝ, 0 ≤ D → (cand n b).price univ (fun _ _ => D) ≤
      Fintype.card (Graph n) * total n b * D / 2) :
    fraction (Test.outside n b K (origin n b K (expected n b)) W) ≤
      16*B + total n b * (ceiling n b)^2 * (2/W+6/W^2) := by
  apply (Test.graph h H.positive _ hd).trans
  apply add_le_add _ le_rfl
  exact (mul_le_mul_of_nonneg_left (iid_bound H h) (by norm_num : 0 ≤ (2:ℝ))).trans_eq (by ring)
end Sampling

namespace Sampling
open Indexed

variable {n b : ℕ} {μ W B L g : ℝ}

theorem settings (hn : 0 < n) (hb : b ≤ n) (hm : 1 ≤ μ) (hw : 0 < W)
    (hs : 4 ≤ B*μ) (ht : 8*μ^2 ≤ n.choose b)
    (he : exp L = n) (hg : 1000 ≤ g)
    (hlo : exp (L+1000*g) ≤ μ/2) (hhi : 2*μ ≤ exp (7*L/5))
    (hscale : 1000*L ≤ exp g) (hsize : (b:ℝ) ≤ exp g) (hdense : 5*L ≤ 2*b)
    (hl : log (1+ceiling n b) ≤ exp g)
    (hc : 64*exp (220*g)*(n:ℝ)^2/μ ≤ B*W^2) :
    Settings n b μ W B := by
  have hm' : 0 < μ := by linarith
  refine ⟨hb,hm,hw,hs,ht,?_,?_⟩
  · apply le_trans _ hc
    have hz : (1+log (1+ceiling n b))^2 ≤ 4*exp (220*g) := by
      have ha := log_nonneg (show 1 ≤ 1+ceiling n b by linarith [ceiling_nn n b])
      have hu := add_one_le_exp g
      apply (pow_le_pow_left₀ (by linarith : 0 ≤ 1+log (1+ceiling n b))
        (by linarith : 1+log (1+ceiling n b) ≤ 2*exp g) 2).trans
      rw [mul_pow,← exp_natCast_mul]
      push_cast
      exact mul_le_mul (by norm_num) (exp_le_exp.mpr (by linarith)) (by positivity) (by positivity)
    unfold change
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hz (sq_nonneg (n:ℝ))]
  intro k hk hk'
  have hk0 : 0 < (k:ℝ) := by linarith
  have hh := log_le_log (exp_pos _) (hlo.trans hk)
  have hh' := log_le_log hk0 (hk'.trans hhi)
  rw [log_exp] at hh hh'
  refine ⟨L,log k-L,g,⟨hn,hb,hg,by linarith,by linarith,he,?_,hscale,hsize,hdense⟩,hl,?_⟩
  · rw [add_sub_cancel,exp_log hk0]
  apply le_trans _ hc
  rw [block,show L-(log k-L)+220*g = 220*g+2*L-log k by ring,exp_sub,exp_add,
    two_mul L,exp_add,he,exp_log hk0]
  field_simp
  nlinarith
end Sampling

namespace Sampling
variable {u b : ℕ → ℕ} {a : ℝ} (h : Peak u b a)

theorem power_exp (hu : Tendsto u atTop atTop) (r : ℝ) :
    OrderAt u (fun i => exp (r*log (u i))) r := by
  refine ⟨Eventually.of_forall fun _ => exp_pos _,tendsto_const_nhds.congr' ?_⟩
  filter_upwards [(large_log.comp hu).eventually (eventually_gt_atTop 0)] with i hi
  change 0 < log (u i) at hi
  rw [log_exp,mul_div_cancel_right₀ _ hi.ne']

include h
theorem sparse (ha : a ≤ 4/3) : ∀ᶠ i in atTop,
    8*(expected (u i) (b i))^2 ≤ (u i).choose (b i) := by
  have hh := (OrderAt.fixed h.large (by norm_num : (0:ℝ)<8)).mul h.amount
  filter_upwards [hh.smaller h.dyadic h.large (by linarith),h.amount.pos,
    h.big.eventually (eventually_ge_atTop 3)] with i hi hp hb
  have hc : (b i) ≤ (b i).choose 2 := by
    have hu : (b i:ℝ) ≤ ((b i).choose 2:ℝ) := by
      rw [Nat.cast_choose_two]
      nlinarith
    exact_mod_cast hu
  have he := hi.le.trans (pow_le_pow_right₀ (by norm_num) hc)
  rw [pow_two,← mul_assoc]
  apply (mul_le_mul_of_nonneg_right he hp.le).trans_eq
  rw [expected,mul_div_cancel₀ _ (by positivity)]

theorem dense : ∀ᶠ i in atTop, 5*log (u i) ≤ 2*b i := by
  have hh : 5/2 < (2:ℝ)/log 2 := by
    rw [lt_div_iff₀ base_pos];linarith [Real.log_two_lt_d9]
  filter_upwards [h.size.eventually (lt_mem_nhds hh),
    (large_log.comp h.large).eventually (eventually_gt_atTop 0)] with i hi hl
  have he := (lt_div_iff₀ (show 0 < log (u i) from hl)).mp hi
  linarith

theorem ceiling_log {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ i in atTop, log (1+ceiling (u i) (b i)) ≤ exp (δ*log (u i)) := by
  have hf := (OrderAt.fixed h.large zero_lt_one).add (ceiling_rate h) h.large
  have hl : OrderAt u (fun i => log (u i)) 0 :=
    ⟨(large_log.comp h.large).eventually (eventually_gt_atTop 0),log_ratio.comp (large_log.comp h.large)⟩
  let c := max 0 (1-a+tax)+1
  have hc : 0 < c := by unfold c;positivity
  have hh := ((OrderAt.fixed h.large hc).mul hl).smaller (power_exp h.large δ) h.large (by linarith)
  filter_upwards [hf.rate.eventually (gt_mem_nhds (show max 0 (1-a+tax)<c by unfold c;linarith)),
    hl.pos,hh] with i hi hp he
  exact ((div_lt_iff₀ hp).mp hi).le.trans he.le
end Sampling

namespace Sampling
variable {u b : ℕ → ℕ} {a q δ : ℝ} {w : ℕ → ℝ} (h : Peak u b a)
include h

theorem parameters (ha : a ≤ 4/3) (hd : 0 < δ) (hg : 1+1000*δ < a)
    (hq : 2+221*δ-a < 2*q) (hw : OrderAt u w q) :
    ∀ᶠ i in atTop, Settings (u i) (b i) (expected (u i) (b i)) (w i) (exp (-δ*log (u i))) := by
  have hn := OrderAt.base h.large
  have he := power_exp h.large δ
  have ht := power_exp h.large (-δ)
  have hl : OrderAt u (fun i => log (u i)) 0 :=
    ⟨(large_log.comp h.large).eventually (eventually_gt_atTop 0),log_ratio.comp (large_log.comp h.large)⟩
  have h2 := OrderAt.fixed h.large (by norm_num : (0:ℝ) < 2)
  have h1 := (OrderAt.fixed h.large zero_lt_one).smaller h.amount h.large (by linarith)
  have h4 := (OrderAt.fixed h.large (by norm_num : (0:ℝ)<4)).smaller (ht.mul h.amount) h.large (by linarith)
  have h3 := (power_exp h.large (1+1000*δ)).smaller (h.amount.div h2) h.large (by linarith)
  have h5 := (h2.mul h.amount).smaller (power_exp h.large (7/5)) h.large (by linarith)
  have h6 := ((OrderAt.fixed h.large (by norm_num : (0:ℝ)<1000)).mul hl).smaller he h.large (by linarith)
  have h7 := ((((OrderAt.fixed h.large (by norm_num : (0:ℝ)<64)).mul
    (power_exp h.large (220*δ))).mul (hn.nat 2)).div h.amount).smaller (ht.mul (hw.nat 2))
      h.large (by push_cast;linarith)
  filter_upwards [h.lt,hw.pos,h1,h4,sparse h ha,h3,h5,h6,h.small.smaller he h.large hd,
    dense h,ceiling_log h hd,h7,
    (large_log.comp h.large).eventually (eventually_ge_atTop (1000/δ))]
    with i hi hp hμ hb hs hlo hhi ht' hsize hx hh hc hL
  have hu : 0 < u i := by omega
  apply settings (L := log (u i)) (g := δ*log (u i)) hu hi.le hμ.le hp hb.le hs
    (exp_log (by positivity)) _ _ _ ht'.le hsize.le hx hh
  · rw [← mul_assoc (220:ℝ)];exact hc.le
  · rw [mul_comm δ]
    exact (div_le_iff₀ hd).mp hL
  · rw [show log (u i)+1000*(δ*log (u i)) = (1+1000*δ)*log (u i) by ring]
    exact hlo.le
  rw [show 7*log (u i)/5 = (7/5)*log (u i) by ring]
  exact hhi.le
end Sampling

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Sampling
variable {u b : ℕ → ℕ} {a q : ℝ} {w K : ℕ → ℝ} (h : Peak u b a)

def location (n b : ℕ) (K : ℝ) := Indexed.origin n b K (expected n b)

include h
theorem window (ha : 1 < a) (ha' : a ≤ 4/3) (hq : 1-a/2 < q) (hw : OrderAt u w q)
    (hk : ∀ᶠ i in atTop, Tilt.Bracket (u i) (b i) (K i)) :
    Tendsto (fun i => fraction (Test.outside (u i) (b i) (K i)
      (location (u i) (b i) (K i)) (w i))) atTop (𝓝 0) := by
  let δ := min ((a-1)/2000) ((2*q-2+a)/442)
  have hd : 0 < δ := lt_min (by linarith) (by linarith)
  have hg : 1+1000*δ < a := by linarith [min_le_left ((a-1)/2000) ((2*q-2+a)/442)]
  have he : 2+221*δ-a < 2*q := by linarith [min_le_right ((a-1)/2000) ((2*q-2+a)/442)]
  have hh := parameters h ha' hd hg he hw
  have hm := ((OrderAt.fixed h.large (by norm_num : (0:ℝ)<16)).mul
    (power_exp h.large (-δ))).zero h.large (by linarith)
  have hp := ((error_rate h ha.le).mul (((OrderAt.fixed h.large (by norm_num : (0:ℝ)<2)).div hw).add
    ((OrderAt.fixed h.large (by norm_num : (0:ℝ)<6)).div (hw.nat 2)) h.large)).zero h.large (by
      push_cast;rw [← lt_sub_iff_add_lt',max_lt_iff];constructor <;> linarith [tax_small])
  have hz := hm.add hp
  rw [zero_add] at hz
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
  · filter_upwards with i
    unfold fraction
    positivity
  filter_upwards [hh,hk,eventual_charge h] with i hi hb ht
  exact graph_bound hi hb ht

end Sampling

end Response.Zigzag.Replica
end
#print axioms Response.Zigzag.Replica.Sampling.window
