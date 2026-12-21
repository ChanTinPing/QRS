module

public import Response.Zigzag.Below
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Indexed
open Tensor

theorem from_tail [Nonempty A] {f : A → ℝ} {a B : ℝ} (hb : 1 ≤ B)
    (ht : freq (fun x => f x ≤ a) ≤ 1/2)
    (hv : av (fun x => (f x-av f)^2) ≤ B) : a ≤ av f + 2*B := by
  by_contra! h
  have he (x : A) : (4*B^2) * (1-(if f x ≤ a then (1:ℝ) else 0)) ≤ (f x-av f)^2 := by
    split
    · simp [sq_nonneg]
    · rename_i hx
      have hh := lt_of_not_ge hx
      simp only [sub_zero,mul_one]
      nlinarith
  have hi := Tensor.mono he
  rw [Tensor.mul,Tensor.sub,Tensor.const] at hi
  unfold freq at ht
  have hh : (4*B^2) * (1-(1/2:ℝ)) ≤ B := le_trans
    (mul_le_mul_of_nonneg_left (sub_le_sub_left ht 1) (by positivity)) (hi.trans hv)
  nlinarith

variable {n b N p : ℕ} {L R g : ℝ} {w : ℕ → ℝ}

theorem Outer.floor_bound (H : Outer n b (Fintype.card I) L R g)
    (P : Params n b (Fintype.card I) p L R g)
    (hd : mass (Fintype.card I) n b (p+1) ≤ exp (-20*L))
    {c : ℝ} (h : ∀ s, 0 ≤ w s) (hw : 0 < w 0) (hc : 0 ≤ c)
    (hs : ∀ s, w (s+1) ≤ c*w s) (hl : log (1+c) ≤ exp g)
    (hu : ∀ s, w s ≠ 0 → s ≤ n) {k : ℕ} (hk : k ≤ p) :
    w k * mass (Fintype.card I) n b k ≤
      exp (av (model I n b h hw).F + 3*block L R g 220) := by
  have : Nonempty (Label n b) := Fintype.card_pos_iff.mp
    (by rw [Zigzag.size]; exact Nat.choose_pos H.hb)
  obtain ⟨s,h₁,h₂,h₃,h₄⟩ := P.optimum hd h hw hc hs hl
  have hr : 2*(s*b+b) ≤ n :=
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right b h₁) _)).trans P.width
  have ht := left_tail I P.hb P.hn hr h hw hc hs hu (exp_pos _).le (P.time_ok hl)
    (P.floor_pos h₁) h₂ (floor_mean _ _ _ _) (block L R g 110)
  have he := le_of_mul_le_mul_left (ht.trans (P.tail_rate hc hl le_rfl h₁ h₃))
    (pow_pos (P.floor_pos h₁) 2)
  have hv := Replica.second (model I n b h hw).F (H.finite h hw hc hs hl hu)
  have hx : exp (-30*L) ≤ 1/2 := by
    rw [show -30*L = -(30*L) by ring,exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [P.lg,add_one_le_exp (30*L)])
  have hu' := from_tail (by linarith [P.spare (a := 220) (by norm_num),P.lg]) (he.trans hx) hv
  refine ((div_le_iff₀ (exp_pos _)).mp (h₄ k hk)).trans ?_
  rw [← exp_add,exp_le_exp]
  linarith [P.scaleGap (a := 150) (c := 220) (by norm_num),
    P.spare (a := 150) (by norm_num),P.lg]

end Indexed

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Indexed
variable {n b N p k : ℕ} {L R g : ℝ} {w : ℕ → ℝ}

theorem fresh_enough (hn : 0 < n) (hb : 1000*b ≤ n)
    (hk : 1000*(k*b) ≤ 43*n) (hr : 0.024*(b:ℝ) ≤ R) :
    exp (2*(-R)) ≤ share n b k := by
  have ht : k*b+b ≤ n := by omega
  have hh := choose_lower hn (m := n-k*b) (by omega) (by omega : b ≤ n)
  rw [Nat.sub_sub,Nat.cast_sub ht] at hh
  rw [share,Fintype.card_coe,card_powersetCard,card_univ,Fintype.card_fin]
  refine le_trans ?_ hh
  have he : exp (-0.048) ≤ ((n:ℝ) - (k*b+b:ℕ))/n := by
    have hn' : 0 < (n:ℝ) := by positivity
    rw [exp_neg,inv_eq_one_div,div_le_div_iff₀ (exp_pos _) hn']
    have hv : 1000*((k*b+b:ℕ):ℝ) ≤ 44*n := by exact_mod_cast (show 1000*(k*b+b) ≤ 44*n by omega)
    have hz : (0:ℝ) ≤ n-((k*b+b:ℕ):ℝ) := sub_nonneg.mpr (by exact_mod_cast ht)
    linarith [mul_le_mul_of_nonneg_left (add_one_le_exp 0.048) hz]
  refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le he b)
  rw [← exp_natCast_mul,exp_le_exp]
  linarith

theorem Params.reach (P : Params n b N p L R g)
    (hd : mass N n b (p+1) ≤ exp (-20*L)) (hb : 1000*b ≤ n)
    (hb' : 1 ≤ b) (hk : 1000*(k*b) ≤ 43*n) (hr : 0.024*(b:ℝ) ≤ R) : k ≤ p := by
  by_contra! h
  have hj : 1000*((p+1)*b) ≤ 43*n := by
    have := Nat.mul_le_mul_right b (show p+1 ≤ k from h)
    omega
  have hu : p+1 ≤ n := by
    have := P.width
    nlinarith
  have he : ((p+1:ℕ):ℝ)*exp R ≤ N := by
    rw [← P.slots,exp_add,P.actual]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hu) (exp_pos _).le
  have hi := mass_low P.hb (hu.trans P.many) he (fresh_enough P.hn hb hj hr)
  have := exp_le_exp.mp (hi.trans hd)
  rw [add_neg_cancel,mul_zero] at this
  linarith [P.lg]

end Indexed

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Indexed
variable {n b N k : ℕ}

theorem graph_step (hb : b ≤ n) (k : ℕ) :
    (k+1:ℝ) * annealed n b (k+1) ≤ annealed n b k * (expected n b * share n b k) := by
  have hh := Nat.choose_pos hb
  have he := Nat.cast_le (α := ℝ) |>.mpr (mats_step n b k)
  push_cast at he
  rw [annealed,annealed,expected,share,Fintype.card_coe,card_powersetCard,card_univ,
    Fintype.card_fin,pow_succ]
  field_simp
  linarith

theorem iid_step (N k : ℕ) (n b : ℕ) :
    (k+1:ℝ) * mass N n b (k+1) = mass N n b k * (((N-k:ℕ):ℝ) * share n b k) := by
  have hh := Nat.choose_succ_right_eq N k
  have he : (N.choose (k+1):ℝ)*(k+1) = N.choose k * ((N-k:ℕ):ℝ) := by
    exact_mod_cast hh
  rw [mass,mass,show chance n b (k+1) = chance n b k * share n b k by
      unfold chance;rw [prod_range_succ]]
  linear_combination chance n b k * share n b k * he

theorem compare_mass (hb : b ≤ n) (hm : expected n b ≤ N) (hn : 2*n ≤ N)
    (hk : k ≤ n) :
    annealed n b k ≤ exp (k*(2*n:ℝ)/N) * mass N n b k := by
  induction k with
  | zero =>
    have he : mats n b 0 = {∅} := by
      ext T; simp only [mem_mats,card_eq_zero,mem_singleton]
      exact and_iff_left_of_imp (by rintro rfl;simp [apart])
    simp [annealed,he,mass,chance]
  | succ k ih =>
    have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hg : expected n b ≤ exp (2*n/N) * ((N-k:ℕ):ℝ) := by
      refine hm.trans ?_
      rw [Nat.cast_sub (by omega)]
      have hh : (2*(n:ℝ)/N + 1)*(N-k) ≥ N := by
        have h1 : (2:ℝ)*n ≤ N := by exact_mod_cast hn
        have h2 : (k:ℝ) ≤ n := by exact_mod_cast (show k ≤ n by omega)
        field_simp
        nlinarith
      exact hh.trans (mul_le_mul_of_nonneg_right (add_one_le_exp _)
        (sub_nonneg.mpr (by exact_mod_cast (show k ≤ N by omega))))
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<k+1 by positivity)
    apply (graph_step hb k).trans
    apply (mul_le_mul (ih (by omega)) (mul_le_mul_of_nonneg_right hg (share_nn _ _ _))
      (mul_nonneg (by unfold expected;positivity) (share_nn _ _ _))
      (mul_nonneg (exp_pos _).le (nonneg_mass _ _ _ _))).trans
    rw [Nat.cast_succ,show ((k:ℝ)+1)*(2*n)/N = k*(2*n)/N + 2*n/N by ring,exp_add,
      ← mul_assoc ((k:ℝ)+1),mul_right_comm _ _ (mass N n b (k+1)),iid_step]
    exact le_of_eq (by ring)
end Indexed

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Sampling
open Indexed Tilt
variable {n b k : ℕ} {K W B : ℝ}

theorem anchor (H : Settings n b (expected n b) W B) (h : Tilt.Bracket n b K)
    (hb : 1000*b ≤ n) (hm : 2*(n:ℝ) ≤ expected n b)
    (hr : 0.024*(b:ℝ) ≤ log (expected n b) - log n) (hk : 1000*(k*b) ≤ 43*n) :
    annealed n b k * termWeight n b K k ≤
      exp (location n b K + (2*(n:ℝ)^2/expected n b + 2*B*W^2)) := by
  let μ := expected n b
  let N := ⌈μ⌉₊
  have he : 1 ≤ μ := H.many
  have hp : 0 < μ := by linarith
  have hn : μ ≤ (N:ℝ) := Nat.le_ceil _
  have hn' : (N:ℝ) ≤ 2*μ := by linarith [show (N:ℝ) < μ + 1 from Nat.ceil_lt_add_one hp.le]
  obtain ⟨L,R,g,ho,hl,hv⟩ := H.local_cost N (by linarith) hn'
  have hu : 0.024*(b:ℝ) ≤ R := by
    have hc := log_le_log hp hn
    rw [← ho.slots,log_exp] at hc
    rw [← ho.actual,log_exp] at hr
    change 0.024*(b:ℝ) ≤ log μ - L at hr
    linarith
  have hi : Outer n b (Fintype.card (Fin N)) L R g := by simpa using ho
  obtain ⟨p,P,hd⟩ := hi.select
  have hsize := h.size
  have ht := hi.floor_bound P hd (raw_nn n b K) (raw_pos n b K) (ceiling_nn n b)
    (raw_bound h) hl (raw_support h) (P.reach hd hb (by omega) hk hu)
  have hf : fits n b k := by unfold fits; rw [mul_assoc]; omega
  have hx : Tensor.av (model (Fin N) n b (raw_nn n b K) (raw_pos n b K)).F = location n b K := rfl
  rw [Fintype.card_fin,raw,ite_eq_left hf] at ht
  have ht' : termWeight n b K k * mass N n b k ≤
      exp (location n b K + 3*block L R g 220) := by
    rw [← hx]
    unfold Tensor.av at *
    convert ht using 1
    congr! 10
  have hk' : k ≤ n := by nlinarith
  have hm' : 2*n ≤ N := by exact_mod_cast (show 2*(n:ℝ) ≤ N from hm.trans hn)
  have hu' := compare_mass H.size hn hm' hk'
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_left hu' (by exact (exp_pos _).le)).trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left ht' (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  have hc : (k:ℝ)*(2*n)/N ≤ 2*(n:ℝ)^2/μ := by
    refine le_trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N))
      (div_le_div_of_nonneg_left (by positivity) hp hn)
    nlinarith [show (k:ℝ) ≤ n by exact_mod_cast hk']
  change _ ≤ _ + (2*(n:ℝ)^2/μ + _)
  linarith [show 0 < block L R g 220 from exp_pos _]

end Sampling
namespace Sampling
variable {u b : ℕ → ℕ} {a : ℝ} (h : Peak u b a)
include h

theorem anchor_terms (ha : 1.07 < a) :
    ∀ᶠ i in atTop, 1000*b i ≤ u i ∧ 2*(u i:ℝ) ≤ expected (u i) (b i) ∧
      0.024*(b i:ℝ) ≤ log (expected (u i) (b i)) - log (u i) := by
  have hh := (OrderAt.fixed h.large (by norm_num : (0:ℝ) < 1000)).mul h.small
  have he := (OrderAt.fixed h.large (by norm_num : (0:ℝ) < 2)).mul (OrderAt.base h.large)
  have hl := (h.size.const_mul (0.024:ℝ)).eventually_lt
    (h.amount.div (OrderAt.base h.large)).rate (by
      rw [← mul_div_assoc,div_lt_iff₀ base_pos]
      nlinarith [Real.log_two_gt_d9])
  filter_upwards [hh.smaller (OrderAt.base h.large) h.large (by norm_num),
    he.smaller h.amount h.large (by linarith),hl,h.amount.pos,
    (OrderAt.base h.large).pos,(large_log.comp h.large).eventually (eventually_gt_atTop 0)]
    with i hb hm hr hp hn ht
  rw [← mul_div_assoc,log_div hp.ne' hn.ne'] at hr
  exact ⟨by exact_mod_cast hb.le,hm.le,((div_lt_div_iff_of_pos_right ht).mp hr).le⟩

end Sampling
namespace Sampling
variable {u b : ℕ → ℕ} {a : ℝ} (h : Peak u b a)
include h

theorem anchors (ha : 1.07 < a) (ha' : a ≤ 4/3) :
    ∀ᶠ i in atTop, ∀ K, Tilt.Bracket (u i) (b i) K →
      ∀ k, 1000*(k*b i) ≤ 43*u i →
      annealed (u i) (b i) k * Tilt.termWeight (u i) (b i) K k ≤
        exp (location (u i) (b i) K + (u i:ℝ)^(0.99:ℝ)) := by
  have hn := OrderAt.base h.large
  have hw := hn.power 0.49
  have hh := parameters h ha' (by norm_num : (0:ℝ) < 0.00001) (by linarith) (by linarith) hw
  have h2 := OrderAt.fixed h.large (by norm_num : (0:ℝ) < 2)
  have he := ((h2.mul (hn.nat 2)).div h.amount).add
    ((h2.mul (power_exp h.large (-0.00001))).mul (hw.nat 2)) h.large
  filter_upwards [hh,anchor_terms h ha,he.smaller (hn.power 0.99) h.large
      (by push_cast;rw [max_lt_iff];constructor <;> linarith)] with i hi ht hq K hk k hj
  exact (anchor hi hk ht.1 ht.2.1 ht.2.2 hj).trans
    (exp_le_exp.mpr (add_le_add le_rfl hq.le))

end Sampling
namespace Sampling
variable {u b : ℕ → ℕ} {a : ℝ} {K : ℕ → ℝ} (h : Peak u b a)

def failure (n b : ℕ) (K : ℝ) :=
  univ.filter (fun G : Graph n => ∃ k, 1000*(k*b) ≤ 43*n ∧
    exp (Tilt.F b K G + 2*(n:ℝ)^(0.99:ℝ)) < annealed n b k * Tilt.termWeight n b K k)

include h
theorem actual (ha : 1.07 < a) (ha' : a ≤ 4/3)
    (hk : ∀ᶠ i in atTop, Tilt.Bracket (u i) (b i) (K i)) :
    Residue.rare (u := u) fun i => failure (u i) (b i) (K i) := by
  have he := window h (by linarith) ha' (by linarith) ((OrderAt.base h.large).power 0.99) hk
  refine Residue.rare.sub he ?_
  filter_upwards [anchors h ha ha',hk] with i hi hi'
  intro G hG
  obtain ⟨hu,k,hk',hf⟩ := mem_filter.mp hG
  have hh := exp_lt_exp.mp (hf.trans_le (hi _ hi' k hk'))
  exact mem_filter.mpr ⟨hu,le_trans (by linarith) (neg_le_abs _)⟩

end Sampling
#print axioms Sampling.anchors
#print axioms Sampling.actual

end Response.Zigzag.Replica
end
