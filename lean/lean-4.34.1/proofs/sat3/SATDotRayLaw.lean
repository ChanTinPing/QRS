module

public import SATDotRayMarkov
public import SATDotRayConvDigits
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Basic
@[expose] public section

noncomputable section
namespace Response.SATSign.Middle.NorthFinite.Atom.Markov
open Finset
set_option maxHeartbeats 600000

def mass (x : ℕ → ℝ) (n : ℕ) := ∑ j ∈ range n, x j

structure Prob (x : ℕ → ℝ) : Prop where
  nonneg : ∀ n, 0 ≤ x n
  sub : ∀ n, mass x n ≤ 1

theorem mass_step (x : ℕ → ℝ) (n : ℕ) : mass x (n+1) = mass x n + x n :=
  sum_range_succ _ _

theorem conv_mass (x y : ℕ → ℝ) (n : ℕ) :
    mass (conv x y) n = ∑ i ∈ range n, x i * mass y (n-i) := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    rw [mass_step,ih,sum_range_succ,conv,sum_range_succ]
    rw [←add_assoc (∑ i ∈ range n, x i * mass y (n-i)),
        ←sum_add_distrib]
    congr 1
    · apply sum_congr rfl
      intro i hi
      have hi' := mem_range.mp hi
      rw [show n+1-i=n-i+1 by omega,mass_step,mul_add]
    · simp [mass]

theorem conv_le (x y : ℕ → ℝ) (n : ℕ)
    (hx : ∀ i, i < n → 0 ≤ x i) (hy : ∀ j, j < n → 0 ≤ y j) :
    mass (conv x y) n ≤ mass x n * mass y n := by
  rw [conv_mass]
  unfold mass
  rw [sum_mul]
  apply sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_left _ (hx i (mem_range.mp hi))
  exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le _ _))
    (fun j hj _ => hy j (mem_range.mp hj))

theorem mass_nn {x : ℕ → ℝ} (hx : Prob x) (n : ℕ) : 0 ≤ mass x n :=
  sum_nonneg (fun i _ => hx.nonneg i)

theorem prob_conv {x y : ℕ → ℝ} (hx : Prob x) (hy : Prob y) : Prob (conv x y) where
  nonneg := fun _ => sum_nonneg (fun i _ => mul_nonneg (hx.nonneg i) (hy.nonneg _))
  sub := fun n => (conv_le x y n (fun i _ => hx.nonneg i) (fun j _ => hy.nonneg j)).trans
    ((mul_le_of_le_one_right (mass_nn hx n) (hy.sub n)).trans (hx.sub n))

theorem prob_coin {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) : Prob (coin p) where
  nonneg n := by
    match n with
    | 0 => exact hp.1
    | 1 => exact sub_nonneg.mpr hp.2
    | _+2 => exact le_rfl
  sub n := by
    match n with
    | 0 => simp [mass]
    | 1 => simpa [mass,coin] using hp.2
    | n+2 =>
      have hh : mass (coin p) (n+2)=1 := by
        induction n with
        | zero => rw [mass_step,mass_step]; simp [mass,coin]
        | succ n ih => rw [mass_step,ih,coin,add_zero]
      exact hh.le

theorem mass_geom (v : ℝ) (n : ℕ) : mass (geom v) n = 1-v^n := by
  induction n with
  | zero => simp [mass]
  | succ n ih => rw [mass_step,ih,geom,pow_succ]; ring

theorem prob_geom {v : ℝ} (hv : 0 ≤ v ∧ v < 1) : Prob (geom v) where
  nonneg := fun _ => mul_nonneg (sub_nonneg.mpr hv.2.le) (pow_nonneg hv.1 _)
  sub n := (mass_geom v n).le.trans (sub_le_self _ (pow_nonneg hv.1 _))

theorem prob_kernel {u v : ℝ} (hu : 0 ≤ u ∧ u < 1) (hv : 0 ≤ v ∧ v < 1) :
    Prob (kernel u v) where
  nonneg n := by
    cases n with
    | zero => exact hu.1
    | succ n =>
      rw [kernel,mul_assoc]
      exact mul_nonneg (sub_nonneg.mpr hu.2.le) ((prob_geom hv).nonneg _)
  sub n := by
    cases n with
    | zero => simp [mass]
    | succ n =>
      have he : mass (kernel u v) (n+1) = (1-u)*mass (geom v) n + u := by
        rw [mass,sum_range_succ',mass,mul_sum,kernel]
        congr 1
        apply sum_congr rfl
        intro i _
        rw [kernel,geom,mul_assoc]
      rw [he]
      linarith only [mul_le_mul_of_nonneg_left ((prob_geom hv).sub n) (sub_nonneg.mpr hu.2.le)]

theorem prob_A (x : Arms.Idx) (s : ℕ) : Prob (actA x (s+1)) := by
  induction s with
  | zero =>
    rw [show actA x 1 = coin (Arms.left x.1) by funext j; exact actA_init _ _]
    exact prob_coin (Arms.left_unit _)
  | succ s ih =>
    rw [show actA x (s+1+1) = conv (actA x (s+1)) (kernel (Arms.u x) (Arms.v x)) by funext j; exact actA_next x (s+1) j]
    exact prob_conv ih (prob_kernel (Arms.u_mem x) (Arms.v_mem x))

theorem prob_B (x : Arms.Idx) (t : ℕ) : Prob (actB x t) := by
  induction t with
  | zero =>
    rw [show actB x 0 = geom (Arms.v x) by funext j; exact actB_init _ _]
    exact prob_geom (Arms.v_mem _)
  | succ t ih =>
    rw [show actB x (t+1) = conv (actB x t) (kernel (Arms.u x) (Arms.v x)) by funext j; exact actB_next x t j]
    exact prob_conv ih (prob_kernel (Arms.u_mem x) (Arms.v_mem x))

#print axioms prob_A
#print axioms prob_B
theorem sum_coin (p : ℝ) : HasSum (coin p) 1 := by
  rw [←hasSum_nat_add_iff' 2]
  simp [coin,Finset.sum_range_succ]

theorem sum_geom {v : ℝ} (hv : 0 ≤ v ∧ v < 1) : HasSum (geom v) 1 := by
  have hh := (hasSum_geometric_of_lt_one hv.1 hv.2).mul_left (1-v)
  rw [mul_inv_cancel₀ (sub_ne_zero.mpr hv.2.ne')] at hh
  exact hh

theorem sum_kernel (u : ℝ) {v : ℝ} (hv : 0 ≤ v ∧ v < 1) :
    HasSum (kernel u v) 1 := by
  rw [←hasSum_nat_add_iff' 1]
  simpa [kernel,geom,mul_assoc] using (sum_geom hv).mul_left (1-u)

theorem sum_conv {x y : ℕ → ℝ} (hx : HasSum x 1) (hy : HasSum y 1) :
    HasSum (conv x y) 1 := by
  have h := hasSum_sum_range_mul_of_summable_norm hx.summable.norm hy.summable.norm
  rw [hx.tsum_eq,hy.tsum_eq,one_mul] at h
  exact h

theorem sum_A (x : Arms.Idx) (s : ℕ) : HasSum (actA x (s+1)) 1 := by
  induction s with
  | zero =>
    rw [show actA x 1 = coin (Arms.left x.1) by funext j; exact actA_init _ _]
    exact sum_coin _
  | succ s ih =>
    rw [show actA x (s+1+1) = conv (actA x (s+1)) (kernel (Arms.u x) (Arms.v x))
          by funext j; exact actA_next x (s+1) j]
    exact sum_conv ih (sum_kernel _ (Arms.v_mem x))

theorem sum_B (x : Arms.Idx) (t : ℕ) : HasSum (actB x t) 1 := by
  induction t with
  | zero =>
    rw [show actB x 0 = geom (Arms.v x) by funext j; exact actB_init _ _]
    exact sum_geom (Arms.v_mem _)
  | succ t ih =>
    rw [show actB x (t+1) = conv (actB x t) (kernel (Arms.u x) (Arms.v x))
          by funext j; exact actB_next x t j]
    exact sum_conv ih (sum_kernel _ (Arms.v_mem x))

theorem left_tail (x : Arms.Idx) (s : ℕ) : HasSum (fun r => actA x (s+1) (r+98))
    (1 - mass (actA x (s+1)) 98) :=
  (hasSum_nat_add_iff' 98).mpr (sum_A x s)

theorem right_tail (x : Arms.Idx) (t : ℕ) : HasSum (fun l => actB x t (l+26))
    (1 - mass (actB x t) 26) :=
  (hasSum_nat_add_iff' 26).mpr (sum_B x t)

#print axioms left_tail
#print axioms right_tail
structure Under (x a : ℕ → ℝ) (m : ℕ) (e : ℝ) : Prop where
  exactProb : Prob x
  nn : ∀ i < m, 0 ≤ a i
  below : ∀ i < m, a i ≤ x i
  loss : mass x m - mass a m ≤ e

variable {x a y b : ℕ → ℝ} {m : ℕ} {e d : ℝ}

theorem Under.sub (h : Under x a m e) : mass a m ≤ 1 :=
  (sum_le_sum (fun i hi => h.below i (mem_range.mp hi))).trans (h.exactProb.sub m)

theorem Under.conv (h : Under x a m e) (g : Under y b m d) :
    Under (conv x y) (conv a b) m (e+d) := by
  refine ⟨prob_conv h.exactProb g.exactProb,?_,?_,?_⟩
  · intro i hi
    apply sum_nonneg
    intro j hj
    exact mul_nonneg (h.nn j ((mem_range.mp hj).trans_le hi)) (g.nn _ (by omega))
  · intro i hi
    apply sum_le_sum
    intro j hj
    have hl := mem_range.mp hj
    exact mul_le_mul (h.below _ (by omega)) (g.below _ (by omega))
      (g.nn _ (by omega)) (h.exactProb.nonneg _)
  · have he : mass (Markov.conv x y) m - mass (Markov.conv a b) m =
          mass (Markov.conv (fun j => x j-a j) y) m + mass (Markov.conv a (fun j => y j-b j)) m := by
      unfold mass Markov.conv
      rw [←sum_sub_distrib,←sum_add_distrib]
      apply sum_congr rfl
      intro i _
      rw [←sum_sub_distrib,←sum_add_distrib]
      apply sum_congr rfl
      intro j _
      ring
    rw [he]
    have hnn : ∀ i < m, 0 ≤ x i - a i := fun i hi => sub_nonneg.mpr (h.below i hi)
    have gnn : ∀ i < m, 0 ≤ y i - b i := fun i hi => sub_nonneg.mpr (g.below i hi)
    apply add_le_add
    · apply (conv_le _ _ m hnn (fun i _ => g.exactProb.nonneg i)).trans
      apply (mul_le_of_le_one_right (sum_nonneg (fun i hi => hnn _ (mem_range.mp hi)))
        (g.exactProb.sub m)).trans
      simpa only [mass,sum_sub_distrib] using h.loss
    · apply (conv_le _ _ m h.nn gnn).trans
      apply (mul_le_of_le_one_left (sum_nonneg (fun i hi => gnn _ (mem_range.mp hi)))
        h.sub).trans
      simpa only [mass,sum_sub_distrib] using g.loss

theorem Under.truncate (h : Under x a m e) {z : ℕ → ℝ} (hz : ∀ i < m, 0 ≤ z i)
    (hz' : ∀ i < m, z i ≤ a i) (hh : ∀ i < m, a i - z i ≤ d) :
    Under x z m (e+m*d) := by
  refine ⟨h.exactProb,hz,fun i hi => (hz' i hi).trans (h.below i hi),?_⟩
  have hs : mass a m-mass z m ≤ m*d := by
    unfold mass
    rw [←sum_sub_distrib]
    simpa only [sum_const,card_range,nsmul_eq_mul] using
      (sum_le_sum (s:=range m) (fun i hi => hh i (mem_range.mp hi)))
  linarith only [h.loss,hs]

#print axioms Under.conv
#print axioms Under.truncate
end Response.SATSign.Middle.NorthFinite.Atom.Markov
noncomputable section
namespace Response.SATSign.Middle.NorthFinite.Atom.Markov
open Finset Pack
set_option maxHeartbeats 700000
set_option exponentiation.threshold 2000

def dec (p i : ℕ) := (digit M144 p i : ℝ) / K58

theorem K_pos : (0:ℝ) < K58 := by exact_mod_cast (show 0 < K58 by decide +kernel)

theorem dec_nn (p i : ℕ) : 0 ≤ dec p i := by unfold dec; positivity

variable {x y : ℕ → ℝ} {a b m : ℕ} {e d : ℝ}

theorem Under.word_sum (h : Under x (dec a) m e) :
    ∑ j ∈ range m, digit M144 a j ≤ K58 := by
  have hh := h.sub
  unfold mass dec at hh
  rw [←sum_div,div_le_one K_pos] at hh
  exact_mod_cast hh

theorem Under.word_bound (h : Under x (dec a) m e) :
    ∀ j < m, digit M144 a j ≤ K58 := by
  intro j hj
  exact (single_le_sum (f:=fun i => digit M144 a i) (fun _ _ => Nat.zero_le _)
    (mem_range.mpr hj)).trans h.word_sum

theorem norm_floor (z : ℕ) : ((z/K58:ℕ):ℝ)/K58 ≤ (z:ℝ)/K58^2 ∧
    (z:ℝ)/K58^2-((z/K58:ℕ):ℝ)/K58 ≤ 1/K58 := by
  have he : ((z/K58:ℕ):ℝ)*K58 ≤ (z:ℝ) := by exact_mod_cast Nat.div_mul_le_self z K58
  have hu : (z:ℝ) < ((z/K58:ℕ):ℝ)*K58+K58 := by
    exact_mod_cast (show z < z/K58*K58+K58 by
      have h := Nat.mod_add_div z K58
      have hm := Nat.mod_lt z (show 0<K58 by decide +kernel)
      rw [mul_comm K58] at h
      omega)
  have hp := K_pos
  constructor <;> field_simp <;> linarith only [he,hu]

theorem Under.step (hx : Under x (dec a) m e) (hy : Under y (dec b) m d)
    (hm : m ≤ 98) :
    Under (Markov.conv x y) (dec (roundPacket (a*b) m)) m (e+d+m*(1/K58)) := by
  have he (i : ℕ) (hi : i < m) :
      dec (roundPacket (a*b) m) i ≤ Markov.conv (dec a) (dec b) i ∧
      Markov.conv (dec a) (dec b) i - dec (roundPacket (a*b) m) i ≤ 1/K58 := by
    have h : Markov.conv (dec a) (dec b) i =
        ((∑ j ∈ range (i+1), digit M144 a j * digit M144 b (i-j) : ℕ):ℝ)/K58^2 := by
      rw [Nat.cast_sum,sum_div]
      apply sum_congr rfl
      intro j _
      rw [dec,dec,Nat.cast_mul,div_mul_div_comm,sq]
    rw [h,dec,digit_update hm hi hx.word_bound hy.word_bound hx.word_sum]
    exact norm_floor _
  exact (hx.conv hy).truncate (fun i _ => dec_nn _ _) (fun i hi => (he i hi).1)
    (fun i hi => (he i hi).2)

#print axioms Under.step
end Response.SATSign.Middle.NorthFinite.Atom.Markov

