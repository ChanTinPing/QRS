module

public import Response.ER.Histogram
@[expose] public section
open Finset Real Response.Regular
noncomputable section
namespace Response.ER.Profile
open Probe
variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq A] [DecidableEq I]

def box (I A : Type) [Fintype I] [Fintype A] [DecidableEq A] :=
  Fintype.piFinset (fun _ : A => range (Fintype.card I + 1))

omit [DecidableEq I] in
theorem mem_box (h : A → ℕ) : h ∈ box I A ↔ ∀ x, h x ≤ Fintype.card I := by
  simp [box,Fintype.mem_piFinset]

omit [DecidableEq I] in
theorem box_sum (I A : Type) [Fintype I] [Fintype A] [DecidableEq A] :
    (box I A).card = (Fintype.card I + 1)^Fintype.card A := by simp [box]

variable (p : Probe.Law A)
theorem mass_one : ∑ h ∈ box I A, mass I p h = 1 := by
  have hm (w : I → A) : histogram w ∈ box I A := by
    apply (mem_box _).mpr
    intro a
    exact (single_le_sum (f := histogram w) (fun _ _ => Nat.zero_le _) (mem_univ a)).trans_eq
      (total w)
  simp only [mass,← avg_sum,sum_ite_eq,hm,ite_true,avg_const]

theorem positive {h : A → ℕ} (hp : 0 < mass I p h) : ∃ w : I → A, histogram w = h := by
  by_contra! hn
  simp [mass,hn] at hp

omit [DecidableEq A] in
theorem overshoot {u v : A → ℕ} (hc : ∑ a, u a = ∑ a, v a)
    (hne : u ≠ v) : ∃ a, v a < u a := by
  by_contra! h
  have hs : ∃ a, u a < v a := by
    by_contra! h'
    exact hne (funext fun a => le_antisymm (h a) (h' a))
  obtain ⟨a,ha⟩ := hs
  exact hc.not_lt (sum_lt_sum (fun i _ => h i) ⟨a,mem_univ _,ha⟩)

theorem mode (t : A → ℕ) (ht : ∀ a, (t a:ℝ) = Fintype.card I * p.w a) :
    1 ≤ ((Fintype.card I:ℝ)+1)^Fintype.card A * mass I p t := by
  have ht' : ∑ a, t a = Fintype.card I := by
    have h : ∑ a, (t a:ℝ) = Fintype.card I := by simp only [ht,← mul_sum,p.total,mul_one]
    exact_mod_cast h
  have hbox : t ∈ box I A :=
    (mem_box _).mpr fun a => (single_le_sum (f := t) (fun _ _ => Nat.zero_le _) (mem_univ a)).trans_eq ht'
  obtain ⟨h,hh,hm⟩ := (box I A).exists_max_image (mass I p) ⟨t,hbox⟩
  have hl : 1 ≤ ((Fintype.card I:ℝ)+1)^Fintype.card A * mass I p h := by
    have hl' := sum_le_sum hm
    rw [mass_one,sum_const,nsmul_eq_mul,box_sum] at hl'
    push_cast at hl'
    exact hl'
  have hp : 0 < mass I p h := pos_of_mul_pos_right (zero_lt_one.trans_le hl) (by positivity)
  suffices he : h = t by rwa [← he]
  obtain ⟨w,hw⟩ := positive p hp
  have hc : ∑ a, h a = ∑ a, t a := by rw [← hw,total w,ht']
  by_contra hne
  obtain ⟨x,hx⟩ := overshoot hc hne
  obtain ⟨y,hy⟩ := overshoot hc.symm (Ne.symm hne)
  have hxy : x ≠ y := by rintro rfl; omega
  let g (a : A) := if a = x then h a - 1 else if a = y then h a + 1 else h a
  have hg : g ∈ box I A := by
    apply (mem_box _).mpr
    intro a
    have hh' := (mem_box _).mp hh a
    have hy' := (mem_box _).mp hbox y
    unfold g
    split_ifs <;> grind
  have he : mass I p h * h x * p.w y = mass I p g * g y * p.w x :=
    tilt p (by intro a; unfold g; split_ifs <;> grind)
  have hy' : g y ≤ t y := by simp [g,hxy.symm]; omega
  have hz : 0 < p.w y := by
    have hy0 : 0 < (t y:ℝ) := by exact_mod_cast (by omega : 0 < t y)
    rw [ht] at hy0
    exact pos_of_mul_pos_right hy0 (by positivity)
  have hgt : (t x:ℝ) < h x := by exact_mod_cast hx
  have hy'' : (g y:ℝ) ≤ t y := by exact_mod_cast hy'
  have hv := calc
    mass I p h * h x * p.w y = mass I p g * g y * p.w x := he
    _ ≤ mass I p h * t y * p.w x :=
      mul_le_mul_of_nonneg_right (mul_le_mul (hm g hg) hy'' (by positivity) hp.le) (p.nonneg _)
    _ = mass I p h * t x * p.w y := by rw [ht,ht]; ring
    _ < mass I p h * h x * p.w y :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hgt hp) hz
  exact (lt_irrefl _ hv)
end Response.ER.Profile
