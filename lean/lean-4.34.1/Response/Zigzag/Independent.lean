module

public import Response.Zigzag.Chord
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Indexed
variable {n b : ℕ} {w : ℕ → ℝ}
variable {j u v s p N : ℕ}

def extras (N n b s : ℕ) := ⌈2*N*share n b s⌉₊

def floorMass (N n b s : ℕ) := mass N n b s / 4

theorem floor_mean (N n b s : ℕ) :
    (extras N n b s+1:ℝ)*(2*floorMass N n b s) ≤ N.choose s *
      ((extras N n b s+1:ℝ)-((N-s:ℕ):ℝ)*share n b s) * chance n b s := by
  have he : 2*N*share n b s ≤ extras N n b s := Nat.le_ceil _
  have hx : (((N-s:ℕ):ℝ)*share n b s) ≤ N*share n b s :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le N s) (share_nn _ _ _)
  have ht := mul_le_mul_of_nonneg_right
    (show (extras N n b s+1:ℝ)/2 ≤ (extras N n b s+1:ℝ)-((N-s:ℕ):ℝ)*share n b s by
      linarith) (nonneg_mass N n b s)
  unfold floorMass mass at *
  linarith

namespace Params
variable {L R g : ℝ} (P : Params n b N p L R g)
include P


theorem floor_pos (hs : s ≤ p) : 0 < floorMass N n b s := by
  have hh : 0 < N.choose s := Nat.choose_pos (hs.trans (P.zone.trans P.many))
  have ht := chance_pos P.hb s (by
    have := P.width
    have := Nat.mul_le_mul_right b hs
    omega)
  unfold floorMass mass
  positivity

theorem extras_cap (hz : share n b s ≤ exp (40*g-2*R)) :
    extras N n b s * L ≤ block L R g 80 := by
  have hr : 2*N*share n b s ≤ 2*block L R g 40 := by
    have hh := mul_le_mul_of_nonneg_left hz (show 0 ≤ (N:ℝ) by positivity)
    rw [← P.slots,← exp_add,show L+R+(40*g-2*R)=L-R+40*g by ring] at hh
    rw [P.slots] at hh
    unfold block
    linarith
  have ht : (extras N n b s:ℝ) < 2*N*share n b s+1 :=
    Nat.ceil_lt_add_one (mul_nonneg (by positivity) (share_nn _ _ _))
  have hh : 1 ≤ block L R g 40 := by linarith [P.spare (a := 40) (by norm_num),P.lg]
  have h1 := (P.tiny (by norm_num : (0:ℝ) ≤ 3) (by norm_num)).mul
    (Rate.exponential (L-R+40*g))
  have h2 := P.early (y := L) (by linarith [P.lg]) (by linarith [P.lg])
  apply le_trans (mul_le_mul_of_nonneg_right (show (extras N n b s:ℝ) ≤
    3*block L R g 40 by linarith) h2.nn)
  exact ((h1.mul h2).weak (show _ ≤ L-R+80*g by linarith [P.high])).cap

end Params
end Indexed
namespace Indexed
variable {n b : ℕ} {w : ℕ → ℝ}
variable {j u v s p N : ℕ}
namespace Params
variable {L R g : ℝ} (P : Params n b N p L R g)
include P

theorem compare_grain {a c : ℝ} (h : a+2 ≤ c) :
    100000 * grain L R g a ≤ grain L R g c := by
  have hh : 100000 ≤ exp g := by linarith [P.scale,P.lg]
  apply (mul_le_mul_of_nonneg_right hh (show 0 ≤ grain L R g a from (exp_pos _).le)).trans
  unfold grain
  rw [← exp_add,exp_le_exp]
  nlinarith [P.high]

theorem spare_grain {a : ℝ} (h : 0 ≤ a) : 1000*L ≤ grain L R g a := by
  apply P.scale.trans
  rw [grain,exp_le_exp]
  nlinarith [P.high,P.small,P.gap]

theorem energy_rate {c : ℝ} (hc : 0 ≤ c) (hl : log (1+c) ≤ exp g)
    {k : ℕ} (hk : k ≤ n) :
    4*exp (100*g-R)^2*((1+log (1+c))^2*k) ≤ grain L R g 205 := by
  have hh : Rate (1+log (1+c)) (2*g) := by
    refine ⟨by linarith [log_nonneg (by linarith : 1 ≤ 1+c)],?_⟩
    rw [two_mul,exp_add]
    nlinarith [P.high,add_one_le_exp g]
  have ht : Rate (k:ℝ) L := ⟨by positivity,by rw [P.actual];exact_mod_cast hk⟩
  have hp := ((P.tiny (by norm_num : (0:ℝ) ≤ 4) (by norm_num)).mul
    ((Rate.exponential (100*g-R)).pow 2)).mul ((hh.pow 2).mul ht)
  exact (hp.weak (show _ ≤ L-2*R+205*g by push_cast;linarith)).cap

omit P in
theorem time_product :
    exp (100*g-R)*block L R g 110 = grain L R g 210 := by
  unfold block grain
  rw [← exp_add];congr 1;ring

theorem tail_rate {c : ℝ} (hc : 0 ≤ c) (hl : log (1+c) ≤ exp g)
    {k : ℕ} (hk : k ≤ n) (hs : s ≤ p) (hu : block L R g 80 ≤ (p:ℝ)-s) :
    N.choose s * chance n b s ^ 2 * row n b N (extras N n b s) s *
      exp (4*exp (100*g-R)^2*((1+log (1+c))^2*k) -
        exp (100*g-R)*block L R g 110) ≤ floorMass N n b s^2*exp (-30*L) := by
  have hh : Rate ((s:ℝ)+1) (2*L) := by
    refine ⟨by positivity,?_⟩
    have hr : (s:ℝ) ≤ n := by exact_mod_cast hs.trans P.zone
    rw [← P.actual] at hr
    rw [two_mul,exp_add]
    nlinarith [P.lg,add_one_le_exp L]
  have he := P.energy_rate hc hl hk
  have h1 := P.compare_grain (a := 25) (c := 205) (by norm_num)
  have h2 := P.compare_grain (a := 205) (c := 210) (by norm_num)
  have h3 := P.spare_grain (a := 25) (by norm_num)
  have hf := (P.tiny (by norm_num : (0:ℝ) ≤ 16) (by norm_num)).mul hh
  have hd := (hf.mul (Rate.exponential (grain L R g 25))).mul (Rate.exponential
    (4*exp (100*g-R)^2*((1+log (1+c))^2*k)-exp (100*g-R)*block L R g 110))
  have hg := (hd.weak (show _ ≤ -30*L by
    rw [time_product];linarith [P.lg,P.high,P.gap,P.small])).cap
  have hv := P.row_upper hs hu (fun hz => P.extras_cap hz)
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv (by positivity :
    0 ≤ (N.choose s:ℝ)*chance n b s^2)) (exp_pos _).le).trans
  have ha := mul_le_mul_of_nonneg_left hg (sq_nonneg (floorMass N n b s))
  unfold floorMass mass at *
  convert ha using 1;ring

end Params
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
variable {j u v s p N : ℕ}

theorem share_one (n b j : ℕ) : share n b j ≤ 1 := by
  rw [share,Fintype.card_coe,card_powersetCard,card_univ,Fintype.card_fin]
  by_cases hb : b ≤ n
  · have hh := Nat.choose_pos hb
    exact (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.choose_mono _ (Nat.sub_le _ _))
  simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge hb)]

namespace Params
variable {L R g : ℝ} (P : Params n b N p L R g)
include P


theorem inner (hd : mass N n b (p+1) ≤ exp (-20*L)) :
    ⌈block L R g 80⌉₊ ≤ p := by
  by_contra! h
  have hp := Nat.lt_ceil.mp h
  have hu : (p:ℝ) ≤ exp (L-5*g) :=
    hp.le.trans (exp_le_exp.mpr (by linarith [P.high,P.small]))
  have hq : exp (-1) ≤ share n b p := by
    apply le_trans _ (P.fresh_exp le_rfl hu)
    rw [exp_le_exp]
    have hh : exp (-2*g) ≤ 1/2 := by
      rw [neg_mul,exp_neg,inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [P.high,add_one_le_exp (2*g)])
    linarith [P.qrate hu]
  have hz : exp (-1)^(p+1) ≤ chance n b (p+1) := by
    unfold chance
    apply le_trans _ (prod_le_prod₀ (s := range (p+1)) (f := fun _ => exp (-1))
      (g := share n b) (fun _ _ => (exp_pos _).le) (fun i hi =>
        hq.trans (decreasing b n (Nat.le_of_lt_succ (mem_range.mp hi)))))
    rw [prod_const,card_range]
  have h₁ : p < n := by
    have hh : (p:ℝ) < n := hp.trans_le (by
      rw [← P.actual,block,exp_le_exp]; linarith [P.high,P.small])
    exact_mod_cast hh
  have ht := choose_low ((Nat.succ_le_of_lt h₁).trans P.many)
    (show ((p+1:ℕ):ℝ)*exp R ≤ N by
      rw [← P.slots,exp_add,P.actual]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h₁) (exp_pos _).le)
  have he := (mul_le_mul ht hz (pow_nonneg (exp_pos _).le _) (by positivity)).trans hd
  rw [← exp_natCast_mul,← exp_add,exp_le_exp] at he
  push_cast at he
  nlinarith [P.high,P.small,P.lg]

end Params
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
variable {j u v s p N : ℕ}
namespace Params
variable {L R g : ℝ} (P : Params n b N p L R g)
include P

theorem moving {c : ℝ} (h : ∀ s, 0 ≤ w s) (hc : 0 ≤ c)
    (hs : ∀ s, w (s+1) ≤ c*w s) (hl : log (1+c) ≤ exp g) (j : ℕ) :
    w (j+1)*mass N n b (j+1) ≤ exp (2*exp g)*(w j*mass N n b j) := by
  have ha : c ≤ exp (exp g) := by
    exact (le_add_of_nonneg_left zero_le_one).trans ((log_le_iff_le_exp (by positivity)).mp hl)
  have he : mass N n b (j+1) ≤ exp (exp g)*mass N n b j := by
    apply le_trans (le_mul_of_one_le_right (nonneg_mass N n b (j+1))
      (show 1 ≤ (j:ℝ)+1 by simp))
    rw [recurrence]
    apply (mul_le_of_le_one_right (mul_nonneg (nonneg_mass _ _ _ _) (by positivity))
      (share_one _ _ _)).trans
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ (nonneg_mass _ _ _ _)
    apply le_trans (b := (N:ℝ)) (by exact_mod_cast Nat.sub_le N j)
    rw [← P.slots,exp_le_exp]
    linarith [P.scale,P.gap,P.lg]
  have hw := (hs j).trans (mul_le_mul_of_nonneg_right ha (h j))
  apply (mul_le_mul hw he (nonneg_mass _ _ _ _) (mul_nonneg (exp_pos _).le (h j))).trans
  rw [two_mul,exp_add,mul_mul_mul_comm]

theorem climb {c : ℝ} (h : ∀ s, 0 ≤ w s) (hc : 0 ≤ c)
    (hs : ∀ s, w (s+1) ≤ c*w s) (hl : log (1+c) ≤ exp g) (j d : ℕ) :
    w (j+d)*mass N n b (j+d) ≤ exp (d*(2*exp g))*(w j*mass N n b j) := by
  induction d with
  | zero => simp
  | succ d ih =>
    apply (P.moving h hc hs hl (j+d)).trans
    apply (mul_le_mul_of_nonneg_left ih (exp_pos _).le).trans
    rw [← mul_assoc,← exp_add]
    push_cast
    exact le_of_eq (by ring_nf)

end Params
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
variable {j u v s p N : ℕ}
namespace Params
variable {L R g : ℝ} (P : Params n b N p L R g)
include P

theorem inset : (⌈block L R g 80⌉₊:ℝ)*(2*exp g) ≤ block L R g 85 := by
  have hh : (⌈block L R g 80⌉₊:ℝ) ≤ 2*block L R g 80 := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ block L R g 80 from (exp_pos _).le),
      P.spare (a := 80) (by norm_num),P.lg]
  have ha := P.tiny (by norm_num : (0:ℝ) ≤ 2) (by norm_num)
  apply (mul_le_mul_of_nonneg_right hh (by positivity)).trans
  exact (((ha.mul (Rate.exponential (L-R+80*g))).mul (ha.mul (Rate.exponential g))).weak
    (show _ ≤ L-R+85*g by linarith [P.high])).cap

theorem optimum {c : ℝ} (hd : mass N n b (p+1) ≤ exp (-20*L))
    (h : ∀ s, 0 ≤ w s) (hw : 0 < w 0) (hc : 0 ≤ c)
    (hs : ∀ s, w (s+1) ≤ c*w s) (hl : log (1+c) ≤ exp g) :
    ∃ s ≤ p, 0 < w s ∧ block L R g 80 ≤ (p:ℝ)-s ∧
      ∀ t ≤ p, w t * mass N n b t /
        exp (log (w s*floorMass N n b s)-block L R g 110) ≤ exp (block L R g 150) := by
  let k := ⌈block L R g 80⌉₊
  let U := range (p-k+1)
  have he : 0 ∈ U := mem_range.mpr (by omega)
  obtain ⟨s,h₁,h₂⟩ := exists_max_image U (fun j => w j*mass N n b j) ⟨0,he⟩
  have hj : k ≤ p := P.inner hd
  have hu : s ≤ p-k := Nat.le_of_lt_succ (mem_range.mp h₁)
  have hz : s ≤ p := by omega
  have hp : 0 < w s := by
    by_contra! h'
    have hh := h₂ 0 he
    have hg : mass N n b 0 = 1 := by simp [mass,chance]
    rw [hg] at hh
    linarith [mul_nonpos_of_nonpos_of_nonneg h' (nonneg_mass N n b s)]
  refine ⟨s,hz,hp,?_,?_⟩
  · rw [← Nat.cast_sub hz]
    exact (Nat.le_ceil _).trans (by exact_mod_cast (show k ≤ p-s by omega))
  intro t ht
  let i := min t (p-k)
  have hi : i ∈ U := mem_range.mpr (by unfold i;omega)
  have hh := P.climb h hc hs hl i (t-i)
  rw [Nat.add_sub_of_le (min_le_left _ _)] at hh
  have hd' : ((t-i:ℕ):ℝ)*(2*exp g) ≤ block L R g 85 :=
    (mul_le_mul_of_nonneg_right
      (show ((t-i:ℕ):ℝ) ≤ (k:ℝ) by exact_mod_cast (show t-i ≤ k by unfold i;omega))
      (by positivity)).trans P.inset
  have ha := hh.trans (mul_le_mul (exp_le_exp.mpr hd') (h₂ i hi)
    (mul_nonneg (h i) (nonneg_mass _ _ _ _)) (exp_pos _).le)
  apply (div_le_div_of_nonneg_right ha (exp_pos _).le).trans
  have hm := P.floor_pos hz
  have hx : w s*mass N n b s = 4*(w s*floorMass N n b s) := by unfold floorMass;ring
  rw [hx,exp_sub,exp_log (mul_pos hp hm)]
  have he' : exp (block L R g 85)*4*exp (block L R g 110) ≤ exp (block L R g 150) := by
    exact ((((Rate.exponential (block L R g 85)).mul
      (P.tiny (by norm_num : (0:ℝ) ≤ 4) (by norm_num))).mul (Rate.exponential (block L R g 110))).weak
      (by linarith [P.scaleGap (a := 85) (c := 110) (by norm_num),
        P.scaleGap (a := 110) (c := 150) (by norm_num),P.high,P.small,P.gap,
        P.spare (a := 85) (by norm_num)])).cap
  apply le_trans _ he'
  exact le_of_eq (by field_simp)

end Params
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
variable {j u v s p N : ℕ}

def tailCount (L g : ℝ) := ⌈exp (L+200*g)⌉₊
def overlapCount (L R g : ℝ) := ⌈block L R g 170⌉₊
def spreadSize (L R g : ℝ) := ⌈block L R g 210⌉₊

namespace Params
variable {L R g : ℝ} (P : Params n b N p L R g)
include P


theorem big_ceil {x : ℝ} (hx : 0 ≤ x) : Rate (⌈exp x⌉₊:ℝ) (x+g) := by
  refine ⟨by positivity,?_⟩
  rw [exp_add]
  have ht := Nat.ceil_lt_add_one (exp_pos x).le
  nlinarith [P.high,one_le_exp_iff.mpr hx,add_one_le_exp g]

theorem tail_ceil : Rate (tailCount L g:ℝ) (L+201*g) :=
  (P.big_ceil (x := L+200*g) (by linarith [P.high,P.lg])).weak (by linarith)

theorem tail_space : 2*tailCount L g ≤ N := by
  have hh := (P.tiny (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).mul P.tail_ceil
  have he := (hh.weak (show _ ≤ L+R by linarith [P.small,P.high])).cap.trans P.slots.le
  exact_mod_cast he

theorem last_space {k : ℕ} (hk : k ≤ n) : 2*tailCount L g*k ≤ spreadSize L R g*N := by
  have ht : Rate (k:ℝ) L := ⟨by positivity,by rw [P.actual];exact_mod_cast hk⟩
  have hh := ((P.tiny (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).mul P.tail_ceil).mul ht
  have he := (hh.weak (show _ ≤ L-R+210*g+(L+R) by linarith [P.high])).cap
  rw [exp_add _ (L+R),P.slots] at he
  have hs : block L R g 210 ≤ spreadSize L R g := Nat.le_ceil _
  exact_mod_cast he.trans (mul_le_mul_of_nonneg_right hs (by positivity))

theorem time_ok {c : ℝ} (h : log (1+c) ≤ exp g) :
    exp (100*g-R)*log (1+c) ≤ 1 := by
  apply (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans
  rw [← exp_add,exp_le_one_iff]
  linarith [P.high,P.small]

end Params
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
variable {j u v s p N : ℕ}
namespace Params
variable {L R g : ℝ} (P : Params n b N p L R g)
include P

theorem price_total (hd : mass N n b (p+1) ≤ exp (-20*L)) :
    (overlapCount L R g:ℝ)+N*((p+1:ℝ)^4*exp (-block L R g 160)+
      2*(N.choose (p+1)*chance n b (p+1)+exp (-30*L))) ≤ spreadSize L R g := by
  have ht := P.lg
  have hh : Rate ((p:ℝ)+1) (2*L) := by
    refine ⟨by positivity,?_⟩
    have hr : (p:ℝ) ≤ n := by exact_mod_cast P.zone
    rw [← P.actual] at hr
    rw [two_mul,exp_add]
    nlinarith [P.lg,add_one_le_exp L]
  have h1 : N * ((p+1:ℝ)^4 * exp (-block L R g 160)) ≤ 1 :=
    (P.logN.mul ((hh.pow 4).mul (Rate.exponential _))).cap.trans
      (exp_le_one_iff.mpr (by push_cast;linarith [P.gap,P.spare (a := 160) (by norm_num)]))
  have h2 : N * mass N n b (p+1) ≤ 1 :=
    (P.logN.mul ⟨nonneg_mass _ _ _ _,hd⟩).cap.trans
      (exp_le_one_iff.mpr (by linarith [P.gap]))
  have h3 : N * exp (-30*L) ≤ 1 :=
    (P.logN.mul (Rate.exponential _)).cap.trans (exp_le_one_iff.mpr (by linarith [P.gap]))
  have h4 : (overlapCount L R g:ℝ) ≤ block L R g 170+1 := (Nat.ceil_lt_add_one
    (show 0 ≤ block L R g 170 from (exp_pos _).le)).le
  have hs : block L R g 210 ≤ spreadSize L R g := Nat.le_ceil _
  unfold mass at h2
  linarith [P.scaleGap (a := 170) (c := 210) (by norm_num),
    P.spare (a := 170) (by norm_num)]

theorem validated {c : ℝ} {k : ℕ} (hd : mass N n b (p+1) ≤ exp (-20*L))
    (h : ∀ s, 0 ≤ w s) (hw : 0 < w 0) (hc : 0 ≤ c)
    (hs : ∀ s, w (s+1) ≤ c*w s) (hl : log (1+c) ≤ exp g)
    (hk : k ≤ n) (hu : ∀ s, w s ≠ 0 → s ≤ k) :
    ∃ B : Budget N n b w, B.c = c ∧ B.R = spreadSize L R g := by
  obtain ⟨s,h₁,h₂,h₃,h₄⟩ := P.optimum hd h hw hc hs hl
  let B : Budget N n b w := {
    hn := P.hn
    hb := P.hb
    nn := h
    pos := hw
    c := c
    cost := hc
    ratio := hs
    cut := k
    support := hu
    s := s
    a := extras N n b s
    p := p
    r := overlapCount L R g
    R := spreadSize L R g
    k := tailCount L g
    hk := Nat.ceil_pos.mpr (exp_pos _)
    hk' := P.tail_space
    last := P.last_space hk
    width := P.width
    usable := h₁
    active := h₂
    t := exp (100*g-R)
    tilt := (exp_pos _).le
    small := P.time_ok hl
    m := floorMass N n b s
    d := block L R g 110
    enough := P.floor_pos h₁
    mean := floor_mean N n b s
    D := exp (-30*L)
    tail := P.tail_rate hc hl hk h₁ h₃
    C := exp (-block L R g 160)
    price := (exp_pos _).le
    cover := by
      intro l hh
      refine P.envelope_ok (by omega) ?_ (Nat.le_ceil _) h (exp_pos _) h₄
      rw [← P.actual,← exp_add]
      exact (Nat.le_ceil _).trans (by exact_mod_cast
        (show tailCount L g ≤ N-l by omega))
    sum := P.price_total hd }
  exact ⟨B,rfl,rfl⟩

end Params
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
variable {j u v s p N : ℕ}

theorem chance_high (hn : 0 < n) (hb : 0 < b) (hbn : b ≤ n) (s : ℕ) :
    chance n b s ≤ exp (-((b:ℝ)^2*s*(s-1:ℝ)/(2*n))) := by
  induction s with
  | zero => simp [chance]
  | succ s ih =>
    have hh := choose_drop hn (s*b) b hb
    have hh' : share n b s ≤ exp (-((s*b:ℕ)* (b:ℝ) / n)) := by
      have := Nat.choose_pos hbn
      rw [share,Fintype.card_coe,card_powersetCard,card_univ,Fintype.card_fin,
        div_le_iff₀ (by positivity),mul_comm (exp _)]
      exact hh
    rw [show chance n b (s+1) = chance n b s * share n b s by
      unfold chance;rw [prod_range_succ]]
    apply (mul_le_mul ih hh' (share_nn _ _ _) (exp_pos _).le).trans
    rw [← exp_add]
    push_cast
    exact le_of_eq (congrArg exp (by ring))

structure Outer (n b N : ℕ) (L R g : ℝ) : Prop where
  hn : 0 < n
  hb : b ≤ n
  high : 1000 ≤ g
  small : 1000*g ≤ R
  gap : 5*R ≤ 2*L
  actual : exp L = n
  slots : exp (L+R) = N
  scale : 1000*L ≤ exp g
  size : (b:ℝ) ≤ exp g
  dense : 5*L ≤ 2*b

def barrier (n b : ℕ) := 2*n/(5*b)

namespace Outer
variable {L R g : ℝ} (H : Outer n b N L R g)
include H

theorem lg : 1000000 ≤ L := by linarith [H.gap,H.high,H.small]
theorem positive : 0 < b := by exact_mod_cast (show 0 < (b:ℝ) by linarith [H.dense,H.lg])

theorem negligible : 10000*b ≤ n := by
  have hh : 10000 ≤ exp g := by linarith [H.lg,H.scale]
  have hs := mul_le_mul hh H.size (Nat.cast_nonneg _) (exp_pos _).le
  rw [← exp_add] at hs
  have ht := hs.trans (exp_le_exp.mpr (show g+g ≤ L by linarith [H.high,H.small,H.gap]))
  rw [H.actual] at ht
  exact_mod_cast ht

theorem width : 2*(barrier n b*b+b) ≤ n := by
  have hh := Nat.div_mul_le_self (2*n) (5*b)
  unfold barrier
  nlinarith [H.negligible]

theorem zone : barrier n b ≤ n := by
  have ht := Nat.le_mul_of_pos_right (barrier n b) H.positive
  linarith [H.width]

theorem enough : 39*n ≤ 100*(barrier n b*b) := by
  have he := Nat.lt_mul_div_succ (2*n) (show 0 < 5*b by have := H.positive;positivity)
  unfold barrier
  nlinarith [H.negligible]

end Outer
end Indexed
namespace Indexed
variable {n b : ℕ} {w : ℕ → ℝ}
variable {j u v s p N : ℕ}
namespace Outer
variable {L R g : ℝ} (H : Outer n b N L R g)
include H

theorem finish :
    mass N n b (barrier n b+1) ≤ exp (-20*L) := by
  let k := barrier n b
  have hn : 0 < (n:ℝ) := by exact_mod_cast H.hn
  have hu : 39*(n:ℝ) ≤ 100*(k*b:ℝ) := by exact_mod_cast H.enough
  have hb : 0 < (b:ℝ) := by exact_mod_cast H.positive
  have hk : 1000 ≤ (k:ℝ) := by
    have hh : 10000*(b:ℝ) ≤ n := by exact_mod_cast H.negligible
    by_contra! h
    linarith [mul_lt_mul_of_pos_right h hb]
  have hc : N*exp (-(R+3*g)) ≤ (k:ℝ) := by
    rw [← H.slots,← exp_add,show L+R+ -(R+3*g)=L-3*g by ring,exp_sub,H.actual,
      div_le_iff₀ (exp_pos _)]
    have hh : 3*(b:ℝ) ≤ exp (3*g) := by
      have h₁ : 3 ≤ exp (2*g) := by linarith [add_one_le_exp (2*g),H.high]
      have h₂ := mul_le_mul h₁ H.size hb.le (exp_pos _).le
      rwa [← exp_add,show 2*g+g=3*g by ring] at h₂
    nlinarith
  have hd : 48*L*(k+1:ℝ)/100 ≤ (b:ℝ)^2*(k+1:ℝ)*k/(2*n) := by
    rw [le_div_iff₀ (by positivity)]
    have h₁ := mul_le_mul_of_nonneg_left hu hb.le
    have h₂ := mul_le_mul_of_nonneg_right H.dense hn.le
    have h₃ : 48*L*n/50 ≤ (b:ℝ)^2*k := by linarith [mul_pos (by linarith [H.lg] : 0 < L) hn]
    linarith [mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ (k:ℝ)+1)]
  have he := mul_le_mul (choose_top N (k+1) (R+3*g)) (chance_high H.hn H.positive H.hb (k+1))
    (chance_nn _ _ _) (exp_pos _).le
  apply he.trans
  rw [← exp_add,exp_le_exp]
  push_cast
  rw [add_sub_cancel_right]
  have hv : R+3*g+1 ≤ 41*L/100 := by linarith [H.lg,H.small,H.gap]
  linarith [mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ (k:ℝ)+1),
    mul_le_mul_of_nonneg_left hk (show 0 ≤ L by linarith [H.lg]),H.lg]

theorem select :
    ∃ p, Params n b N p L R g ∧ mass N n b (p+1) ≤ exp (-20*L) := by
  have he : ∃ p, mass N n b (p+1) ≤ exp (-20*L) := ⟨_,H.finish⟩
  let p := Nat.find he
  have hh : p ≤ barrier n b := Nat.find_min' he H.finish
  refine ⟨p,⟨H.hn,H.hb,H.high,H.small,H.gap,H.actual,H.slots,H.scale,H.size,hh.trans H.zone,
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ hh) _)).trans H.width,
    ?_⟩,Nat.find_spec he⟩
  by_cases hp : p = 0
  · rw [hp,show mass N n b 0 = 1 by simp [mass,chance]]
    exact exp_le_one_iff.mpr (by linarith [H.lg])
  have ht := Nat.find_min he (show p-1 < p by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ p)] at ht
  exact (lt_of_not_ge ht).le

end Outer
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
variable {j u v s p N : ℕ}
namespace Outer
variable {L R g : ℝ} (H : Outer n b N L R g)
include H

theorem price {c : ℝ} (hc : 0 ≤ c) (hl : log (1+c) ≤ exp g) :
    2*(1+log (1+c))^2*(spreadSize L R g * (2+log (N:ℝ))) ≤ block L R g 220 := by
  obtain ⟨p,P,_⟩ := H.select
  have hh : Rate (1+log (1+c)) (2*g) := by
    refine ⟨by linarith [log_nonneg (by linarith : 1 ≤ 1+c)],?_⟩
    rw [two_mul,exp_add]
    nlinarith [H.high,add_one_le_exp g]
  have h₁ := (P.tiny (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).mul (hh.pow 2)
  have h₂ : Rate (2+log (N:ℝ)) g := by
    rw [← H.slots,log_exp]
    apply P.early <;> linarith [H.gap,H.lg,H.small,H.high]
  have h₃ : Rate (spreadSize L R g:ℝ) (L-R+210*g+g) :=
    P.big_ceil (by linarith [H.gap,H.lg,H.high])
  exact ((h₁.mul (h₃.mul h₂)).weak (show _ ≤ L-R+220*g by push_cast;linarith [H.high])).cap

omit H in
theorem finite {I : Type} [Fintype I] (H : Outer n b (Fintype.card I) L R g)
    {c : ℝ} (h : ∀ s, 0 ≤ w s) (hw : 0 < w 0) (hc : 0 ≤ c)
    (hs : ∀ s, w (s+1) ≤ c*w s) (hl : log (1+c) ≤ exp g)
    (hu : ∀ s, w s ≠ 0 → s ≤ n) :
    let W := model I n b h hw
    ∑ z : Pair I (Label n b), (W.F z.1-W.F z.2)^2 ≤
      block L R g 220 * (Fintype.card (I → Label n b):ℝ)^2 := by
  obtain ⟨p,P,hd⟩ := H.select
  obtain ⟨B,hc',hr⟩ := P.validated hd h hw hc hs hl le_rfl hu
  have he := B.variance
  dsimp only at he
  rw [hc',hr,mul_right_comm _ ((Fintype.card (I → Label n b):ℝ)^2)] at he
  exact he.trans (mul_le_mul_of_nonneg_right (H.price hc hl) (sq_nonneg _))

end Outer
end Indexed

end Response.Zigzag.Replica
end
