module

public import CriticalQueryActualLateNativeReferenceForestPinsDirected
public import CriticalQueryActualLateNativeReferenceForestTailSum
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset SimpleGraph Predictable Poissonization Reference
open scoped Classical
noncomputable section

theorem reference_exterior_choose_gap (r k : ℕ) (hk : k≤r) :
    r.choose 2-k.choose 2≤r*(r-k) := by
  induction r generalizing k with
  | zero => simp
  | succ r ih =>
    by_cases he : k=r+1
    · rw [he,Nat.sub_self,Nat.sub_self,mul_zero]
    · have hk' : k≤r := by omega
      have hd := Nat.choose_le_choose 2 hk'
      have hdiff : (r+1)-k=(r-k)+1 := by omega
      rw [Nat.choose_succ_succ (n:=r) (k:=1),Nat.choose_one_right]
      change (r+r.choose 2)-k.choose 2≤(r+1)*((r+1)-k)
      calc
        _=(r.choose 2-k.choose 2)+r := by rw [Nat.add_sub_assoc hd,Nat.add_comm]
        _≤r*(r-k)+r := Nat.add_le_add_right (ih _ hk') _
        _=r*((r+1)-k) := by rw [hdiff,Nat.mul_succ]
        _≤(r+1)*((r+1)-k) := Nat.mul_le_mul_right _ (Nat.le_succ _)

theorem reference_exterior_zeroes_exp (r k F : ℕ) (hk : k≤r)
    (q : ℝ) (hq : 0≤q) (h1 : q<1) :
    let s := r-k
    let c := (r:ℝ)*q
    Real.exp (-c*(s:ℝ)-c*(s:ℝ)*q/(1-q))≤(1-q)^(r.choose 2-k.choose 2-F) := by
  intro s c
  let N := r.choose 2-k.choose 2-F
  have hN : N≤r*s := (Nat.sub_le _ _).trans (reference_exterior_choose_gap r k hk)
  have hN' : (N:ℝ)≤(r:ℝ)*(s:ℝ) := by exact_mod_cast hN
  have hq0 : 0<1-q := sub_pos.mpr h1
  have ha : Real.exp (-(q/(1-q)))≤1-q := by
    rw [Real.exp_neg,inv_eq_one_div]
    have h := Real.add_one_le_exp (q/(1-q))
    have he : q/(1-q)+1=1/(1-q) := by field_simp [hq0.ne']; ring
    rw [he] at h
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    simpa [mul_comm] using (div_le_iff₀ hq0).mp h
  have hA := pow_le_pow_left₀ (Real.exp_pos _).le ha N
  rw [←Real.exp_natCast_mul] at hA
  refine (Real.exp_le_exp.mpr ?_).trans hA
  have hB := mul_le_mul_of_nonneg_right hN' (div_nonneg hq hq0.le)
  have hEq : -c*(s:ℝ)-c*(s:ℝ)*q/(1-q)=-(r:ℝ)*(s:ℝ)*(q/(1-q)) := by
    unfold c
    field_simp [hq0.ne']
    ring
  rw [hEq]
  linarith only [hB]

theorem native_reference_cycle_key_pin_exp_lower (r : ℕ) (K : Finset ℕ)
    (x : Finset (Fin r)→Bool) (q : ℝ) (hq : 0≤q) (h1 : q<1) :
    let C := nativeLabelledCycleKey r K (nativeReferenceCycleBitsRead r x)
    let c := (r:ℝ)*q
    let s := (C.1.card:ℝ)
    let F := C.2.card/2
    q^F*Real.exp (-c*s-c*s*q/(1-q))≤
      eventProb (bitField (E:={e : Finset (Fin r) // e∉nativeCoreHoleEdges univ C.1}) q hq h1.le)
        (native_reference_closed_pins univ C.1 x) := by
  intro C c s F
  let U := (univ : Finset (Fin r))\C.1
  rw [native_reference_closed_cycle_key_pin_mass r K x q hq h1.le]
  have hU : U.card≤r := by simpa [Fintype.card_fin] using card_le_univ U
  have hK : r-U.card=C.1.card := by
    have h := card_sdiff_of_subset (subset_univ C.1)
    rw [card_univ,Fintype.card_fin] at h
    change U.card=r-C.1.card at h
    have hh : C.1.card≤r := by simpa [Fintype.card_fin] using card_le_univ C.1
    omega
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hq _)
  have h := reference_exterior_zeroes_exp r U.card F hU q hq h1
  dsimp only at h
  rw [hK] at h
  exact h

#print axioms native_reference_cycle_key_pin_exp_lower
end
end JSP960.CriticalQuery.FixedSample
