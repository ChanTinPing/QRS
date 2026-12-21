module

public import Response.Regular.Signal
public import Response.Regular.Reversal
@[expose] public section

noncomputable section
namespace Response.Regular
variable {C : Type*} [DecidableEq C] [Fintype C] {d : ℕ}

def starLaw (p : ℝ) (x : Fin d → Option C) :=
  (if 1 ≤ (absent (hardSet C) x).card then wordMass (plantedLetter C p) x else 0) /
    Z p (Fintype.card C) d

theorem star_total {p : ℝ} (hz : 0 < Z p (Fintype.card C) d) :
    (∑ x : Fin d → Option C, starLaw p x) = 1 := by
  have h := iid_Z (plantedLetter C p) (letter_unit p) (hardSet C) (hard_equal p) d
  rw [hard_card] at h
  unfold tailMass at h
  simp only [starLaw,div_eq_mul_inv,← Finset.sum_mul,h,mul_inv_cancel₀ hz.ne']

def portPair (x : Fin (d+1) → Option C) (i : Fin (d+1)) :=
  (signal (without x i),x i)

theorem selected_site (p : ℝ) (i : Fin (d+1)) (a b : Option C) :
    (∑ x : Fin (d+1) → Option C, if portPair x i = (a,b) then starLaw p x else 0) =
      headTable p d a b := by
  let e := Fin.insertNthEquiv (fun _ : Fin (d+1) => Option C) i
  rw [← Equiv.sum_comp e,Fintype.sum_prod_type]
  have point (u : Option C) (x : Fin d → Option C) :
      (if portPair (e (u,x)) i = (a,b) then starLaw p (e (u,x)) else 0) =
      if u=b then
        (if gives x a ∧
          1 ≤ (absent (hardSet C) (Fin.cons u x : Fin (d+1) → Option C)).card
          then wordMass (plantedLetter C p) (Fin.cons u x : Fin (d+1) → Option C) else 0) /
          Z p (Fintype.card C) (d+1)
        else 0 := by
    have z : e (u,x) i = u := by simp [e,Fin.insertNthEquiv_apply]
    have t : without (e (u,x)) i = x := by
      ext j
      simp [without,e,Fin.insertNthEquiv_apply]
    have m : absent (hardSet C) (e (u,x)) =
        absent (hardSet C) (Fin.cons u x : Fin (d+1) → Option C) := by
      rw [unmarked _ i,z,t,absent_head]
      ext c
      simp only [absent,Finset.mem_sdiff,Finset.mem_erase]
      tauto
    have w : wordMass (plantedLetter C p) (e (u,x)) =
        wordMass (plantedLetter C p) (Fin.cons u x : Fin (d+1) → Option C) := by
      rw [word_head]
      unfold wordMass
      rw [Fin.prod_univ_succAbove _ i,z]
      simp [e,Fin.insertNthEquiv_apply]
    by_cases r : u = b
    · by_cases v : 1 ≤ (absent (hardSet C) (e (u,x))).card
      · have g := valid_without _ i v
        rw [t] at g
        subst b
        have v' := v
        rw [m] at v'
        by_cases q : signal x = a
        · have u' := (signal_spec x g a).mp q
          simp only [portPair,starLaw,t,z,q,v,v',u',w,↓reduceIte,true_and]
        · have u' := mt (signal_spec x g a).mpr q
          simp [portPair,t,z,q,u']
      · rw [starLaw,ite_eq_right v]
        rw [m] at v
        simp [v]
    · simp [portPair,z,r]
  simp_rw [point]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte,div_eq_mul_inv,← Finset.sum_mul]
  unfold headTable
  rw [iid_Z _ (letter_unit p) _ (hard_equal p),hard_card,div_eq_mul_inv]

theorem selected_mean (p : ℝ) (i : Fin (d+1)) (g : Option C → Option C → ℝ) :
    (∑ x, starLaw p x * g (portPair x i).1 (portPair x i).2) =
      ∑ a, ∑ b, headTable p d a b * g a b := by
  have e := integrate_fiber (fun x => portPair x i) (starLaw p)
    (fun ab => g ab.1 ab.2)
  rw [Fintype.sum_prod_type] at e
  refine e.trans ?_
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  exact congrArg (fun x => x * g a b) (selected_site p i a b)

theorem star_ports (p : ℝ) : PortLaw (starLaw p) (portPair (d:=d)) (headTable (C:=C) p d) := by
  intro g
  conv_lhs => arg 2; ext x; rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [selected_mean p _ g]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

end Response.Regular
