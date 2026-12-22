module

public import CriticalQueryTrueResidualForestCyclicInducedWeight
public import CriticalQueryTrueResidualForestNativeRingMedium
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem forest_chord_mass_from_return_cap (G : SimpleGraph V) (P : V→V→ℝ) (b D : ℝ)
    (hb : 0≤b) (hP : ∀ x y,0≤P x y)
    (hD : ∀ x : V,(∑ y:V,if G.Adj x y then (1:ℝ) else 0)≤D)
    (hCap : ∀ x y : V,x≠y→∀ j≥2,forestKernelIterate univ P (forestPointAtom y) j x≤b)
    (n : ℕ) [NeZero n] (i j : Fin n) (hij : forestTapeNonadjacent i j) :
    forestCyclicChordMass G P i j≤(Fintype.card V:ℝ)*D*b^2 := by
  classical
  rw [forest_cyclic_chord_rotation]
  let t := j-i
  change forestCyclicChordMass G P 0 t≤_
  obtain ⟨hn0,hn1,hn2⟩ := hij
  have htAdd : t+i=j := sub_add_cancel _ _
  have ht0 : t≠0 := by
    intro h
    rw [h,zero_add] at htAdd
    exact hn0 htAdd
  have ht1 : t≠1 := by
    intro h
    rw [h,add_comm] at htAdd
    exact hn1 htAdd
  have ht2 : t+1≠0 := by
    intro h
    have hh : (t+1)+i=j+1 := by rw [add_right_comm,htAdd]
    rw [h,zero_add] at hh
    exact hn2 hh.symm
  have hta : 2≤t.val := by
    by_contra h
    have h0 : t.val≠0 := fun hz=>ht0 (Fin.ext (by simpa using hz))
    have hOne : t.val≠1 := by
      intro hz
      apply ht1
      apply Fin.ext
      rw [Fin.val_one',Nat.mod_eq_of_lt (by have := t.isLt; omega),hz]
    omega
  have hLt := t.isLt
  generalize ha : t.val=a at hta hLt
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hLt.le
  have hk2 : 2≤k := by
    by_contra h
    have hkOne : k=1 := by omega
    apply ht2
    apply Fin.ext
    rw [Fin.val_add,Fin.val_one',Nat.add_mod_mod,ha,Fin.val_zero]
    rw [show a+1=n by omega,Nat.mod_self]
  have : NeZero a := ⟨by omega⟩
  have : NeZero k := ⟨by omega⟩
  subst n
  have he : t=Fin.natAdd a (0 : Fin k) := by apply Fin.ext; simpa using ha
  rw [he]
  cases a with
  | zero => omega
  | succ a =>
    cases k with
    | zero => omega
    | succ k =>
      let F := fun x y : V=>if G.Adj x y then (1:ℝ) else 0
      have he' :
          forestCyclicChordMass G P 0 (Fin.natAdd (a+1) (0 : Fin (k+1)))=
            ∑ g : (Fin ((a+1)+(k+1))→V),F (g 0) (g (Fin.natAdd (a+1) (0 : Fin (k+1))))*
              forestCyclicTapeWeight P g := by
        unfold forestCyclicChordMass
        apply sum_congr rfl
        intro g _
        unfold F
        split <;> simp
      rw [he',forest_cyclic_weighted_chord_exact P F a k]
      unfold F
      refine (sum_le_sum (g:=fun (_ : V)=>D*b^2) (fun x _=>?_)).trans_eq (by rw [sum_const,nsmul_eq_mul,card_univ,mul_assoc])
      calc
        _ ≤ ∑ y,(if G.Adj x y then (1:ℝ) else 0)*b^2 := by
          apply sum_le_sum
          intro y _
          by_cases h : G.Adj x y
          · rw [ite_eq_left h,one_mul,one_mul,pow_two]
            exact mul_le_mul (hCap x y (G.ne_of_adj h) _ hta)
              (hCap y x (G.ne_of_adj h).symm _ hk2)
              (forest_kernel_atom_iterate_nonneg _ _ (fun x _ y _=>hP x y) x _ y (mem_univ _)) hb
          · simp [h]
        _ ≤ D*b^2 := by rw [←sum_mul]; exact mul_le_mul_of_nonneg_right (hD x) (sq_nonneg _)

#print axioms forest_chord_mass_from_return_cap
end
end JSP960.CriticalQuery.FixedSample
