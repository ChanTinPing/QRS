module

public import RegularPruneProfile
@[expose] public section

/-! Regularity of a single empirical tape controls all the vertex
averages needed for the mixed cut and all the hit counts for isolation. -/
open Finset Filter Real Equiv Response.ER Response.ER.Profile Response.ER.Warning
open scoped Classical Topology
noncomputable section
namespace Response.Regular.PairingLimit.Planted.RegularTape

open Twin Residual
variable {V E C : Type} [Fintype C] [LinearOrder C] [Fintype V] [Fintype E]
    {n k j : ℕ} {p η t δ : ℝ}

section General
variable {g : FixedInput C n p} {x : StarTape V C (n+1)} (P : RegularTape g η x)

include P in
theorem empirical_compare
    {f : StarWord C (n+1) → ℝ} (hf : ∀ y, 0 ≤ f y) :
    (∑ v, f (x v))/(Fintype.card V:ℝ) ∈ Set.Icc
      (exp (-η) * Probe.avg g.law f) (exp η * Probe.avg g.law f) := by
  have N := P.pos
  rw [empirical_sum _ x (Low.sample_type x P.pos), mul_div_cancel_left₀ _ (by positivity)]
  simp only [Probe.avg,mul_sum,← mul_assoc,Set.mem_Icc]
  constructor
  · refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_right ?_ (hf y)
    rw [exp_neg,inv_mul_le_iff₀ (exp_pos η)]
    exact (P.rel y).1
  · exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (P.rel y).2 (hf y)

include P in
theorem empirical_share  (i : C) :
    |((Fintype.card C:ℝ)/Fintype.card V) * (∑ v, share i (x v))-1| ≤ exp η-1 := by
  have b := empirical_compare P (f:=share i) (by intro y; unfold share; positivity)
  have nn := Nat.cast_nonneg (α:=ℝ) (Fintype.card C)
  have l := mul_le_mul_of_nonneg_left b.1 nn
  have u := mul_le_mul_of_nonneg_left b.2 nn
  have e : (Fintype.card C:ℝ) * Probe.avg g.law (share i) = 1 := share_uniform g.star_pos i
  rw [mul_left_comm,e,mul_one] at l
  rw [mul_left_comm _ (exp η),e,mul_one] at u
  rw [div_mul_eq_mul_div,mul_div_assoc]
  apply abs_le.mpr
  constructor
  · linarith only [l,add_one_le_exp η,add_one_le_exp (-η)]
  · linarith only [u]

include P in
theorem empirical_centre  (a : Option C) :
    let k := Fintype.card C
    let m := (k:ℝ) * plantedLetter C (centreHard k (n+1) p) a
    lineMass k (centreTape x) a ∈ Set.Icc (exp (-η)*m) (exp η*m) := by
  intro k m
  let f := fun y : StarWord C (n+1) => if signal y = a then (1:ℝ) else 0
  have b := empirical_compare P (f:=f) (by intro y; unfold f; positivity)
  have e : Probe.avg g.law f = plantedLetter C (centreHard k (n+1) p) a :=
    (good_sum p f).symm.trans (signal_weight g.star_pos a)
  have z : (histogram (centreTape x) a:ℝ) = ∑ v, f (x v) := by
    simp only [hist_sum,centreTape,f,Nat.cast_sum]
    refine sum_congr rfl fun v _ => ?_
    split <;> simp_all only [↓reduceIte,Nat.cast_zero,Nat.cast_one]
  have u := Nat.cast_nonneg (α:=ℝ) k
  unfold lineMass m
  rw [z,mul_left_comm (exp (-η)),mul_left_comm (exp η),← e]
  exact ⟨mul_le_mul_of_nonneg_left b.1 u,mul_le_mul_of_nonneg_left b.2 u⟩

include P in
theorem hits_cap  (c : C) :
    ((Residual.hits x c).card:ℝ) ≤ Fintype.card V * A (Fintype.card C) n p η := by
  have N := P.pos
  let f (i : Fin (n+1)) (y : StarWord C (n+1)) := if use i c y then (1:ℝ) else 0
  have t (i) := (empirical_compare P (f:=f i) (by intro y; unfold f; positivity)).2
  have u (i) : Probe.avg g.law (f i) ≤ (Fintype.card C:ℝ) *
      ((1-Fintype.card C*p)*(1-2*p)^n) / Z p (Fintype.card C) (n+1) := by
    refine le_trans (le_of_eq ?_) (use_bound g i c)
    unfold Probe.avg
    refine sum_congr rfl fun y _ => ?_
    simp only [f,mul_ite,mul_one,mul_zero]
    rfl
  have e := sum_le_sum (s:=univ) (fun i _ =>
    (t i).trans (mul_le_mul_of_nonneg_left (u i) (exp_pos η).le))
  rw [← sum_div,sum_comm,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,
    div_le_iff₀ (by positivity),mul_comm _ (Fintype.card V:ℝ)] at e
  have m : (Residual.hits x c).card = ∑ v, ∑ i, if use i c (x v) then (1:ℕ) else 0 := by
    unfold Residual.hits wilds
    rw [filter_filter,card_filter,Fintype.sum_prod_type]
    exact sum_congr rfl fun v _ => sum_congr rfl fun i _ => if_congr Iff.rfl rfl rfl
  rw [m,Nat.cast_sum]
  push_cast at e
  refine le_trans (le_of_eq ?_) e
  refine sum_congr rfl fun v _ => ?_
  simp only [Nat.cast_sum,f,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

include P in
theorem wild_floor  (φ : E × Bool ≃ V × Fin (n+1)) :
    Fintype.card V * B (Fintype.card C) n p η ≤ ((wilds x).card:ℝ) := by
  have t := P.port_type φ (none,none)
  have e : histogram (tapePort x ∘ φ) (none,none) = (wilds x).card := by
    simp only [hist_sum,Function.comp_apply]
    rw [Equiv.sum_comp φ (fun i => if tapePort x i = (none,none) then (1:ℕ) else 0)]
    rw [wilds,card_filter]
  rw [e,Fintype.card_congr φ,Fintype.card_prod,Fintype.card_fin] at t
  have w := (P.close (none,none)).1
  rw [g.induced,ite_eq_left (by trivial : Response.Regular.allowed (none : Option C) none),
    plantedLetter,← inv_mul_le_iff₀ (exp_pos η),← exp_neg] at w
  rw [t,B,← mul_assoc]
  push_cast
  exact mul_le_mul_of_nonneg_left w (by positivity)
end General

variable {g : FixedInput (Fin k) n p} {x : StarTape V (Fin k) (n+1)} (P : RegularTape g η x)

include P in
theorem centre_bounds
    (win : Limits k n p δ) (hd : δ ≤ 0.001) (small : exp η-1 ≤ δ/2) :
    hardFrequency k δ (centreTape x) ∧ upperHard k δ (centreTape x) ∧
    0.49 ≤ lineMass k (centreTape x) none := by
  have kk := g.many
  rw [Fintype.card_fin] at kk
  have pos : 0 < (k:ℝ) := by positivity
  have y := win.2
  have yp : 0 < Y p k (n+1)/Z p k (n+1) :=
    pos_of_mul_pos_right (by linarith only [y] : 0 < k*(Y p k (n+1)/Z p k (n+1))) pos.le
  have s : 1-δ/2 ≤ exp (-η) := by linarith only [add_one_le_exp η,add_one_le_exp (-η),small]
  have z (i : Fin k) := empirical_centre P (some i)
  have w := empirical_centre P none
  simp only [plantedLetter,Fintype.card_fin,centreHard,mul_div_cancel₀ _ pos.ne',
    sub_sub_cancel,Set.mem_Icc] at z w
  refine ⟨fun i => ?_,fun i => ?_,?_⟩
  · have u := sub_le_sub_left win.1 1
    exact le_trans (by nlinarith only [sq_nonneg δ] : 1-δ ≤ (1-δ/2)*(1-δ/2))
      ((mul_le_mul s u (by linarith) (exp_pos _).le).trans (z i).1)
  · exact (z i).2.trans ((mul_le_of_le_one_right (exp_pos _).le
      (sub_le_self _ yp.le)).trans (by linarith only [small,win.1,yp]))
  · have l : 0.999 ≤ exp (-η) := by linarith only [s,hd]
    exact le_trans (by norm_num : (0.49:ℝ) ≤ 0.999*0.495)
      ((mul_le_mul l y (by norm_num) (exp_pos _).le).trans w.1)

theorem frequency {j : ℕ}  {G : Net (V × Fin (n+1)) V}
    (src : G.src = Prod.fst) {m : V × Fin (n+1) → Option (Fin k)} {a : V → Fin k}
    (P : RegularTape g η (inTape G m))
    (sm : exp η-1 + ((k:ℝ)/Fintype.card V)*t ≤ min δ (1/((j:ℝ)+1)))
    (f : a ∈ Twin.colours G colourTest t m) : closeFrequency k j δ a := by
  intro i
  let w := (k:ℝ)/Fintype.card V
  have nn : 0 ≤ w := by unfold w; positivity
  let y := ∑ v, share i (inTape G m v)
  have u : |w*y-1| ≤ exp η-1 := by
    simpa only [Fintype.card_fin] using empirical_share P i
  have e : |(histogram a i:ℝ)-y| ≤ t := by
    have b := tested f i
    simp only [mean_share G src,sum_sub_distrib] at b
    rw [Profile.hist_sum]
    simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    exact b
  have l := mul_le_mul_of_nonneg_left e nn
  rw [← abs_of_nonneg nn,← abs_mul,abs_of_nonneg nn] at l
  rw [show lineMass k a i = w*(histogram a i:ℝ) by unfold lineMass w; ring]
  have z := abs_add_le (w*y-1) (w*((histogram a i:ℝ)-y))
  rw [show w*y-1 + w*((histogram a i:ℝ)-y) = w*(histogram a i:ℝ)-1 by ring] at z
  exact z.trans ((add_le_add u l).trans sm)

end Response.Regular.PairingLimit.Planted.RegularTape
