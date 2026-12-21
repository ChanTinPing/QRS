module

public import Response.Regular.CoupledEstimate
@[expose] public section

open Real
noncomputable section
namespace Response.Regular
variable {Ω B : Type*} [Fintype Ω] [Fintype B] [DecidableEq B] {d : ℕ}
  {π ν : Ω → ℝ} {ports : Ω → Fin d → B × B} {H R : B → B → ℝ}

def siteCount (ports : Ω → Fin d → B × B) (a b : B) (x : Ω) :=
  ∑ i, if ports x i = (a,b) then (1:ℝ) else 0

omit [Fintype Ω] [Fintype B] in
theorem site_count_nonneg (a b : B) (x : Ω) : 0 ≤ siteCount ports a b x := by
  unfold siteCount
  exact Finset.sum_nonneg fun i _ => by split <;> norm_num

theorem table_entry (law : PortLaw ν ports H) (a b : B) :
    (∑ x, ν x * siteCount ports a b x) = d * H a b := by
  have h := law (fun i j => if i=a then if j=b then 1 else 0 else 0)
  have e (i : B) : (∑ j, H i j * (if i=a then if j=b then 1 else 0 else 0)) =
      if i=a then H i b else 0 := by
    by_cases g : i=a <;> simp [g]
  simp only [e, Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte] at h
  refine Eq.trans ?_ h
  apply Finset.sum_congr rfl
  intro x _
  unfold siteCount
  apply congrArg (fun t => ν x*t)
  apply Finset.sum_congr rfl
  intro i _
  rcases l : ports x i with ⟨u,v⟩
  simp only [Prod.mk.injEq]
  split_ifs <;> tauto

theorem table_support (law : PortLaw ν ports H) (ref : PortLaw π ports R)
    (pos : ∀ x, 0 < π x) (hd : 0 < (d:ℝ)) {a b : B} (z : R a b = 0) : H a b = 0 := by
  have g := table_entry ref a b
  rw [z,mul_zero] at g
  have each (x : Ω) : siteCount ports a b x = 0 := by
    have h := Finset.single_le_sum (f:=fun y => π y * siteCount ports a b y)
      (fun y _ => mul_nonneg (pos y).le (site_count_nonneg _ _ _)) (Finset.mem_univ x)
    rw [g] at h
    nlinarith only [h,site_count_nonneg (ports:=ports) a b x,pos x]
  have e := table_entry law a b
  simp only [each,mul_zero,Finset.sum_const_zero] at e
  exact (mul_eq_zero.mp e.symm).resolve_left hd.ne'

omit [DecidableEq B] in
theorem table_unit (law : PortLaw ν ports H) (hd : 0 < (d:ℝ)) (n : ∑ x, ν x = 1) :
    ∑ a, ∑ b, H a b = 1 := by
  have h := law (fun _ _ => 1)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
    ← Finset.sum_mul,n,one_mul] at h
  exact mul_left_cancel₀ hd.ne' (h.symm.trans (mul_one _).symm)

theorem table_pos (law : PortLaw ν ports H) (hd : 0 < (d:ℝ)) (n : ∀ x, 0 ≤ ν x)
    (a b : B) : 0 ≤ H a b := by
  apply nonneg_of_mul_nonneg_right _ hd
  rw [← table_entry law]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (n x) (site_count_nonneg _ _ _)

theorem table_le_one (law : PortLaw ν ports H) (hd : 0 < (d:ℝ)) (n : ∀ x, 0 ≤ ν x)
    (sum : ∑ x, ν x = 1) (a b : B) : H a b ≤ 1 := by
  have e := table_pos law hd n
  rw [← table_unit law hd sum]
  exact (Finset.single_le_sum (f:=H a) (fun j _ => e a j) (Finset.mem_univ b)).trans
    (Finset.single_le_sum (f:=fun i => ∑ j, H i j)
      (fun i _ => Finset.sum_nonneg fun j _ => e i j) (Finset.mem_univ a))

end Response.Regular
