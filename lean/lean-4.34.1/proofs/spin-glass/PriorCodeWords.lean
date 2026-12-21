module

public import SpinChain
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
@[expose] public section

/-!
# A deterministic code with free signs on a short initial segment

A greedy construction uses the exponential moment of independent signs
to keep every pair of distinct words well separated, even modulo reversal.
-/

namespace PriorCode
open SpinChain Real
noncomputable section

variable {L m : ℕ}

def raw (x y : Spin L) : ℝ := ∑ i : Fin L, site (x,y) i

theorem raw_eq (x y : Spin L) :
    raw x y = ∑ i ∈ Finset.range L, site (x,y) i :=
  Fin.sum_univ_eq_sum_range (site (x,y)) L

theorem overlap_eq (x y : Spin L) : overlap (x,y) = raw x y / (L:ℝ) := by
  simp [overlap,ChainOrder.meanOn,raw_eq]

private theorem raw_symm (x y : Spin L) : raw x y = raw y x := by
  unfold raw
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

def signB (b : Bool) : ℝ := if b then 1 else -1

theorem at_fin (x : Spin L) (i : Fin L) : SpinChain.sign x i = signB (x i) := by
  rw [SpinChain.sign,dite_eq_left i.isLt]
  rfl

private theorem mgf_entry (b : Bool) (t : ℝ) :
    (∑ a : Bool, exp (t * (signB a * signB b))) ≤ 2 * exp (t^2/2) := by
  have h := cosh_le_exp_half_sq t
  rw [cosh_eq] at h
  cases b <;> simp [signB] <;> linarith

theorem mgf (x : Spin L) (t : ℝ) :
    ∑ y : Spin L, exp (t * raw y x) ≤ (2:ℝ)^L * exp (L * (t^2/2)) := by
  let F := fun (i : Fin L) b => exp (t * (signB b * signB (x i)))
  have he (y : Spin L) : exp (t * raw y x) = ∏ i, F i (y i) := by
    unfold raw F
    rw [Finset.mul_sum, exp_sum]
    exact Finset.prod_congr rfl fun i _ => by simp only [site, at_fin]
  simp_rw [he]
  rw [← Fintype.prod_sum F]
  refine (Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => (exp_pos _).le)
    (fun i _ => mgf_entry (x i) t)).trans ?_
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_pow,exp_natCast_mul]

def cost (x y : Spin L) : ℝ :=
  exp ((1/4)*raw y x) + exp ((-1/4)*raw y x)

theorem cost_sum (x : Spin L) :
    (∑ y : Spin L, cost x y) ≤ 2 * (2:ℝ)^L * exp (L/32) := by
  unfold cost
  rw [Finset.sum_add_distrib]
  have h := mgf x (1/4)
  have h' := mgf x (-1/4)
  rw [show L * ((1/4:ℝ)^2/2) = (L:ℝ)/32 by ring] at h
  rw [show L * ((-1/4:ℝ)^2/2) = (L:ℝ)/32 by ring] at h'
  linarith

private theorem extend (hL : 128 ≤ L) (hm : 128*m ≤ L) (S : Finset (Spin m))
    (c : Spin m → Spin L) :
    ∃ y : Spin L, ∀ j ∈ S, |raw y (c j)| < (L:ℝ)/4 := by
  classical
  have h₁ : (S.card:ℝ) * 2 < exp (L/32) := by
    have hc : (S.card:ℝ) ≤ (2:ℝ)^m := by
      exact_mod_cast (show S.card ≤ 2^m by simpa [Spin] using S.card_le_univ)
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hc (by norm_num : (0:ℝ) ≤ 2)) ?_
    rw [← pow_succ]
    have hu : (m:ℝ)+1 < L/32 := by
      have hmh : (128:ℝ) * m ≤ L := by exact_mod_cast hm
      have hh : (128:ℝ) ≤ L := by exact_mod_cast hL
      linarith
    refine lt_of_le_of_lt (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (show 2 ≤ exp 1 by linarith [add_one_le_exp 1]) (m+1)) ?_
    rw [← exp_natCast_mul,exp_lt_exp]
    push_cast
    linarith
  by_contra! h
  have hb (y : Spin L) : exp (L/16) ≤ ∑ j ∈ S, cost (c j) y := by
    obtain ⟨j,hj,hbad⟩ := h y
    refine le_trans ?_ (Finset.single_le_sum (f := fun j => cost (c j) y)
      (fun _ _ => by unfold cost; positivity) hj)
    unfold cost
    rcases le_total 0 (raw y (c j)) with h'|h'
    · rw [abs_of_nonneg h'] at hbad
      exact (exp_le_exp.mpr (by linarith : L/16 ≤ (1/4:ℝ)*raw y (c j))).trans
        (le_add_of_nonneg_right (exp_pos _).le)
    · rw [abs_of_nonpos h'] at hbad
      exact (exp_le_exp.mpr (by linarith : L/16 ≤ (-1/4:ℝ)*raw y (c j))).trans
        (le_add_of_nonneg_left (exp_pos _).le)
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun y _ => hb y)
  rw [Finset.sum_comm] at hh
  have hu := hh.trans (Finset.sum_le_sum fun i _ => cost_sum (c i))
  simp only [Finset.sum_const,Finset.card_univ, nsmul_eq_mul,
    show Fintype.card (Spin L) = 2^L by simp [Spin], Nat.cast_pow,Nat.cast_ofNat] at hu
  have hlt := mul_lt_mul_of_pos_right h₁
    (show 0 < (2:ℝ)^L * exp (L/32) by positivity)
  rw [show (L:ℝ)/16 = L/32 + L/32 by ring,exp_add] at hu
  linarith

theorem code (hL : 128 ≤ L) (hm : 128*m ≤ L) :
    ∃ c : Spin m → Spin L, ∀ i j, i ≠ j → |raw (c i) (c j)| < (L:ℝ)/4 := by
  classical
  have hh (S : Finset (Spin m)) :
      ∃ c : Spin m → Spin L, ∀ i ∈ S, ∀ j ∈ S, i ≠ j → |raw (c i) (c j)| < (L:ℝ)/4 := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ _ => false,by simp⟩
    | @insert a S ha ih =>
      obtain ⟨c,hc⟩ := ih
      obtain ⟨y,hy⟩ := extend hL hm S c
      refine ⟨Function.update c a y,?_⟩
      intro i hi j hj hij
      rcases Finset.mem_insert.mp hi with rfl|hiS
      · rw [Function.update_self,Function.update_of_ne hij.symm]
        exact hy _ ((Finset.mem_insert.mp hj).resolve_left hij.symm)
      have hia : i ≠ a := by rintro rfl; contradiction
      rw [Function.update_of_ne hia]
      rcases Finset.mem_insert.mp hj with rfl|hj
      · rw [Function.update_self,raw_symm]
        exact hy _ hiS
      have hja : j ≠ a := by rintro rfl; contradiction
      rw [Function.update_of_ne hja]
      exact hc _ hiS _ hj hij
  obtain ⟨c,hc⟩ := hh Finset.univ
  exact ⟨c,fun i j => hc i (Finset.mem_univ _) j (Finset.mem_univ _)⟩



def plant (c : Spin m → Spin L) (x : Spin m) (i : Fin L) : Bool :=
  if h : i.val / 2 < m then
    if i.val % 2 = 0 then true else x ⟨i.val / 2,h⟩
  else c x i

def edge (h : 2*m ≤ L) (i : Fin m) : Edge L :=
  (⟨2*i.val,by omega⟩,⟨2*i.val+1,by omega⟩)

theorem edge_inj (h : 2*m ≤ L) : Function.Injective (edge h) := by
  intro i j he
  have ht : 2*i.val = 2*j.val := congrArg (fun p => p.1.val) he
  exact Fin.ext (by omega)

theorem assigned (c : Spin m → Spin L) (h : 2*m ≤ L) (i : Fin m) (x : Spin m) :
    bond (plant c x) (edge h i) = signB (x i) := by
  rw [bond,at_fin,at_fin]
  have h₀ : plant c x (edge h i).1 = true := by
    simp [plant,edge,i.isLt]
  have h₁ : plant c x (edge h i).2 = x i := by
    have ha : (2*i.val+1)/2 = i.val := by omega
    simp [plant,edge,ha,i.isLt]
  rw [h₀,h₁,show signB true = 1 from rfl,one_mul]

theorem nearest (h : 2*m ≤ L) (i : Fin m) (periodic : Bool) (σ : ℝ) :
    amplitude periodic 1 σ (edge h i) = 1 := by
  have h₀ : (edge h i).1 < (edge h i).2 := show 2*i.val < 2*i.val+1 by omega
  have hd : dist periodic (edge h i) = 1 := by
    unfold SpinChain.dist edge
    dsimp only
    split <;> omega
  rw [amplitude,ite_eq_left h₀,hd,Nat.cast_one,one_rpow,one_mul]

theorem separated (hL : 128 ≤ L) (hm : 128*m ≤ L) {c : Spin m → Spin L}
    (hc : ∀ i j, i ≠ j → |raw (c i) (c j)| < (L:ℝ)/4)
    (x y : Spin m) (hxy : x ≠ y) :
    |overlap (plant c x,plant c y)| < 1/2 := by
  have hs : |raw (plant c x) (plant c y) - raw (c x) (c y)| ≤ (2*m:ℕ)* (2:ℝ) := by
    rw [raw_eq,raw_eq,← Finset.sum_sub_distrib]
    let f := fun i => site (plant c x,plant c y) i - site (c x,c y) i
    have he : (∑ i ∈ Finset.range L, f i) = ∑ i ∈ Finset.range (2*m), f i := by
      symm
      apply Finset.sum_subset (Finset.range_mono (by omega : 2*m ≤ L))
      intro i hi hi'
      have h := Finset.mem_range.mp hi
      have hn : ¬i / 2 < m := by have := mt Finset.mem_range.mpr hi'; omega
      simp [f,site,SpinChain.sign,h,plant,hn]
    change |∑ i ∈ Finset.range L, f i| ≤ _
    rw [he]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hu (i : ℕ) : |f i| ≤ 2 := by
      exact (abs_sub _ _).trans (by rw [abs_site,abs_site];norm_num)
    exact (Finset.sum_le_sum (fun i _ => hu i)).trans (by simp)
  have hh := (abs_sub_abs_le_abs_sub (raw (plant c x) (plant c y)) (raw (c x) (c y))).trans hs
  have hl : (0:ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hmh : (128:ℝ)*m ≤ L := by exact_mod_cast hm
  rw [overlap_eq,abs_div,abs_of_pos hl,div_lt_iff₀ hl]
  push_cast at hh
  linarith [hc x y hxy]

end
end PriorCode
