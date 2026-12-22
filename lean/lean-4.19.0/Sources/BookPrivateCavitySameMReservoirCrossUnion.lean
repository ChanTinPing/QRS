module

public import BookPrivateCavitySameMReservoirCrossMask
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.Reservoir
open scoped BigOperators
open Classical
variable {V : Type*} [Fintype V] [DecidableEq V] [Fintype (Sym2 V)]

noncomputable def cutMaskBad (A : V→V→Bool) (q : ℝ) (S : Finset V) (b : Sym2 V→Bool) : Prop :=
   (maskCard (cutMaskSites A S) b:ℝ)<q*S.card*(Fintype.card V-S.card)/10

theorem cutMask_any_bad (A : V→V→Bool) (d q : ℝ) (hq : 0≤q) (hq₁ : q≤1)
    (hd : 0≤d) (hSym : ∀ x y,A x y=A y x) (hD : ∀ x,degreeReal A x≤d)
    (hscale : d^2≤(3/5:ℝ)*Fintype.card V) :
    (∑ b : Sym2 V→Bool, if ∃ S : Finset V, 0<S.card ∧ S.card≤Fintype.card V/2 ∧
        cutMaskBad A q S b then maskWeight q b else 0) ≤
      ∑ k∈(Finset.range (Fintype.card V/2 +1)).erase 0,
        ((Fintype.card V:ℝ)*Real.exp (-q*Fintype.card V/80))^k := by
  classical
  let I := (Finset.range (Fintype.card V/2 +1)).erase 0
  let F (k : ℕ) := (Finset.univ : Finset V).powersetCard k
  let g (S : Finset V) (b : Sym2 V→Bool) := if cutMaskBad A q S b then maskWeight q b else 0
  have hgn (S : Finset V) (b : Sym2 V→Bool) : 0≤g S b := by
    dsimp [g]
    split
    · exact maskWeight_nonneg q hq hq₁ b
    · rfl
  calc
    _ ≤ ∑ b : Sym2 V→Bool,∑ k∈I,∑ S∈F k,g S b := by
      apply Finset.sum_le_sum
      intro b _
      split
      · rename_i hh
        obtain ⟨S,hp,hk,hS⟩ := hh
        have hI : S.card∈I := by simp [I,Nat.ne_of_gt hp]; omega
        have hF : S∈F S.card := by simp [F]
        have hEq : g S b = maskWeight q b := ite_eq_left hS
        rw [←hEq]
        exact (Finset.single_le_sum (fun T _ => hgn T b) hF).trans
          (Finset.single_le_sum (fun k _ => Finset.sum_nonneg (fun T _ => hgn T b)) hI)
      · exact Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun T _ => hgn T b
    _ = ∑ k∈I,∑ S∈F k,∑ b : Sym2 V→Bool,g S b := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact Finset.sum_comm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro k hk
      have hkN : k≤Fintype.card V/2 := by
        have hh := Finset.mem_range.mp (Finset.mem_erase.mp hk).2
        omega
      have hkR : (k:ℝ)≤(Fintype.card V:ℝ)/2 := by
        have hh : k*2≤Fintype.card V := by omega
        have hh' : (k:ℝ)*2≤Fintype.card V := by exact_mod_cast hh
        linarith
      calc
        _ ≤ ∑ S∈F k,Real.exp (-q*Fintype.card V*k/80) := by
          apply Finset.sum_le_sum
          intro S hS
          have he : S.card=k := (Finset.mem_powersetCard.mp hS).2
          have bound := actual_cut_mask_lower_tail A S d q hq hq₁ hd hSym hD hscale (by simpa [he] using hkR)
          change (∑ b, g S b) ≤ _
          refine bound.trans (Real.exp_le_exp.mpr ?_)
          rw [he]
          have hh := mul_nonneg (mul_nonneg hq (show (0:ℝ)≤k by positivity))
            (sub_nonneg.mpr hkR)
          linarith only [hh, show -(q*(k:ℝ)*((Fintype.card V:ℝ)-k))/40 -
            (-q*(Fintype.card V:ℝ)*k/80) = -(q*k*((Fintype.card V:ℝ)/2-k))/40 by ring]
        _ ≤ _ := by
          simp only [Finset.sum_const,nsmul_eq_mul,F,Finset.card_powersetCard,Finset.card_univ]
          rw [mul_pow,← Real.exp_natCast_mul]
          have he : (k:ℝ)*(-q*(Fintype.card V:ℝ)/80) = -q*Fintype.card V*k/80 := by ring
          rw [he]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow (Fintype.card V) k)
            (Real.exp_pos _).le

theorem positive_range_geom_le (m : ℕ) (x : ℝ) (hx : 0≤x) (hhalf : x≤1/2) :
    (∑ k∈(Finset.range (m+1)).erase 0,x^k)≤2*x := by
  have h (k : ℕ) : (∑ i∈Finset.range k,x^(i+1))≤2*x := by
    induction k with
    | zero => simpa using mul_nonneg (show (0:ℝ)≤2 by norm_num) hx
    | succ k ih =>
      rw [Finset.sum_range_succ']
      simp only [zero_add,pow_one]
      have hh (i : ℕ) : x^(i+1+1)=x*x^(i+1) := by rw [pow_succ,mul_comm]
      simp_rw [hh,←Finset.mul_sum]
      have hi := mul_le_mul_of_nonneg_left ih hx
      nlinarith [mul_nonneg hx (sub_nonneg.mpr hhalf)]
  have he :
      (∑ k∈(Finset.range (m+1)).erase 0,x^k) = ∑ i∈Finset.range m,x^(i+1) := by
    apply Finset.sum_bij (fun k _ => k-1)
    · intro k hk
      simp only [Finset.mem_erase,Finset.mem_range] at hk ⊢
      omega
    · intro k hk l hl he
      simp only [Finset.mem_erase,Finset.mem_range] at hk hl
      omega
    · intro i hi
      simp only [Finset.mem_range] at hi
      exact ⟨i+1,by simp [Finset.mem_range]; omega,by omega⟩
    · intro k hk
      simp only [Finset.mem_erase,Finset.mem_range] at hk
      congr 1
      omega
  rw [he]
  exact h m

theorem cutMask_any_bad_small (A : V→V→Bool) (d q : ℝ) (hq : 0≤q) (hq₁ : q≤1)
    (hd : 0≤d) (hSym : ∀ x y,A x y=A y x) (hD : ∀ x,degreeReal A x≤d)
    (hscale : d^2≤(3/5:ℝ)*Fintype.card V)
    (hsmall : (Fintype.card V:ℝ)*Real.exp (-q*Fintype.card V/80)≤1/2) :
    (∑ b : Sym2 V→Bool, if ∃ S : Finset V, 0<S.card ∧ S.card≤Fintype.card V/2 ∧
        cutMaskBad A q S b then maskWeight q b else 0) ≤
      2*((Fintype.card V:ℝ)*Real.exp (-q*Fintype.card V/80)) :=
  (cutMask_any_bad A d q hq hq₁ hd hSym hD hscale).trans
    (positive_range_geom_le _ _ (by positivity) hsmall)

end JSP960.BookPrivateCavity.SameM.Reservoir

