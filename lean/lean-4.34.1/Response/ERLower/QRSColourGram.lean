module

public import Response.ERLower.QRSColourSeries
public import Mathlib.Algebra.BigOperators.Ring.Finset
@[expose] public section

/-! The collision edge of actual colouring, with a separately reported
(different at different roots) hard-colour probability. The signed
difference of two experiments must balance conditionally on that prior. -/
open scoped Classical BigOperators
open Finset Real
noncomputable section
namespace Response.ERLower.QRSColour

variable {I A : Type} [Fintype I] [Fintype A]

def dot (P Q : A → ℝ) := ∑ a,P a*Q a
def base (K p q : ℝ) := 1-K*p*q
def kernel (K p q : ℝ) (P Q : A → ℝ) :=
  entropyMass ((1-dot P Q)/base K p q)

structure Balanced (c p : I → ℝ) (P : I → A → ℝ) : Prop where
  mass : ∀ f : ℝ → ℝ, ∑ i,c i*f (p i)=0
  colour : ∀ (f : ℝ → ℝ) (a : A), ∑ i,c i*f (p i)*P i a=0

def edgeEnergy (K : ℝ) (c p : I → ℝ) (P : I → A → ℝ) :=
  ∑ i,∑ j,c i*c j*kernel K (p i) (p j) (P i) (P j)

def tensorMoment (c p : I → ℝ) (P : I → A → ℝ) (t : ℕ) {m : ℕ} (w : Fin m → A) :=
  ∑ i,c i*(p i)^t*∏ l, P i (w l)

def squareLayer (K : ℝ) (c p : I → ℝ) (P : I → A → ℝ) (m t : ℕ) :=
  K^t*∑ w : Fin m → A,(tensorMoment c p P t w)^2

def powerCharge (K : ℝ) (c p : I → ℝ) (P : I → A → ℝ) (m : ℕ) :=
  ∑ i,∑ j,c i*c j*(dot (P i) (P j))^m/base K (p i) (p j)

def seriesCharge (K : ℝ) (c p : I → ℝ) (P : I → A → ℝ) (j : ℕ) :=
  powerCharge K c p P (j+2)/(((j:ℝ)+1)*((j:ℝ)+2))

theorem tensor_power_identity (K : ℝ) (c p : I → ℝ) (P : I → A → ℝ) (m t : ℕ) :
    (∑ i,∑ j,c i*c j*(dot (P i) (P j))^m*(K*p i*p j)^t) =
      squareLayer K c p P m t := by
  let T (i : I) (w : Fin m → A) := c i*(p i)^t*∏ l,P i (w l)
  have h (i j : I) :
      c i*c j*(dot (P i) (P j))^m*(K*p i*p j)^t =
        ∑ w : Fin m → A,K^t*T i w*T j w := by
    rw [dot,Fintype.sum_pow,Finset.mul_sum,Finset.sum_mul]
    apply sum_congr rfl
    intro w _
    rw [Finset.prod_mul_distrib,mul_pow,mul_pow]
    dsimp [T]
    ring
  simp_rw [h]
  have hm (i : I) :
      (∑ j,∑ w : Fin m → A,K^t*T i w*T j w) =
      ∑ w : Fin m → A,∑ j,K^t*T i w*T j w := sum_comm
  simp_rw [hm]
  rw [sum_comm]
  unfold squareLayer tensorMoment
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro w _
  simp only [← Finset.mul_sum,← Finset.sum_mul]
  rw [pow_two]
  change K^t*(∑ i,T i w)*(∑ i,T i w) = K^t*((∑ i,T i w)*(∑ i,T i w))
  ring

theorem reciprocal_gram (K : ℝ) (c p : I → ℝ) (P : I → A → ℝ)
    (hbase : ∀ i j, 0≤K*p i*p j ∧ K*p i*p j<1) (m : ℕ) :
    HasSum (squareLayer K c p P m) (powerCharge K c p P m) := by
  have H (i j : I) :
      HasSum (fun t : ℕ => c i*c j*(dot (P i) (P j))^m*(K*p i*p j)^t)
        (c i*c j*(dot (P i) (P j))^m/base K (p i) (p j)) := by
    have g := hasSum_geometric_of_abs_lt_one
      (show |K*p i*p j|<1 by rw [abs_of_nonneg (hbase i j).1]; exact (hbase i j).2)
    simpa only [base,div_eq_mul_inv] using g.mul_left (c i*c j*(dot (P i) (P j))^m)
  have T : HasSum (fun t : ℕ => ∑ i,∑ j,c i*c j*(dot (P i) (P j))^m*(K*p i*p j)^t)
        (∑ i,∑ j,c i*c j*(dot (P i) (P j))^m/base K (p i) (p j)) :=
    hasSum_sum (fun i _ => hasSum_sum (fun j _ => H i j))
  simpa only [powerCharge,tensor_power_identity] using T

theorem dot_unit {P Q : A → ℝ} (hP : ∀ a,0≤P a) (hQ : ∀ a,0≤Q a)
    (hPs : ∑ a,P a≤1) (hQs : ∑ a,Q a≤1) :
    0≤dot P Q ∧ dot P Q≤1 := by
  unfold dot
  constructor
  · exact sum_nonneg (fun a _ => mul_nonneg (hP a) (hQ a))
  · refine (sum_le_sum (fun a _ => ?_)).trans hPs
    have ha : Q a≤1 := (single_le_sum (f:=Q) (fun b _ => hQ b) (mem_univ a)).trans hQs
    simpa using mul_le_mul_of_nonneg_left ha (hP a)

private theorem ratio_decomp {B z : ℝ} (hb : B≠0) :
    entropyMass ((1-z)/B) =
      (entropyMass (1-z)+z)/B + -(log B/B) + z*((log B-1)/B) := by
  by_cases hz : 1-z=0
  · have he : z=1 := by linarith
    subst z
    simp only [sub_self,zero_div,entropyMass,zero_mul,zero_add,one_mul]
    simp only [div_eq_mul_inv]
    ring
  · unfold entropyMass
    rw [log_div hz hb]
    simp only [div_eq_mul_inv]
    ring

omit [Fintype A] in
private theorem constant_vanish (c p : I → ℝ) (P : I → A → ℝ) (hb : Balanced c p P)
    (f : ℝ → ℝ → ℝ) : (∑ i,∑ j,c i*c j*f (p i) (p j))=0 := by
  have h (i : I) : (∑ j,c i*c j*f (p i) (p j))=0 := by
    simp_rw [mul_assoc,← Finset.mul_sum,hb.mass (f (p i)),mul_zero]
  simp_rw [h,sum_const_zero]

private theorem linear_vanish (c p : I → ℝ) (P : I → A → ℝ) (hb : Balanced c p P)
    (f : ℝ → ℝ → ℝ) : (∑ i,∑ j,c i*c j*dot (P i) (P j)*f (p i) (p j))=0 := by
  have h (i : I) : (∑ j,c i*c j*dot (P i) (P j)*f (p i) (p j))=0 := by
    unfold dot
    simp_rw [Finset.mul_sum,Finset.sum_mul]
    rw [sum_comm]
    apply sum_eq_zero
    intro a _
    have he (j : I) :
      c i*c j*(P i a*P j a)*f (p i) (p j) = (c i*P i a)*(c j*f (p i) (p j)*P j a) := by ring
    simp_rw [he,← Finset.mul_sum,hb.colour (f (p i)) a,mul_zero]
  simp_rw [h,sum_const_zero]

theorem edge_gram_series (K : ℝ) (c p : I → ℝ) (P : I → A → ℝ)
    (hbase : ∀ i j, 0≤K*p i*p j ∧ K*p i*p j<1)
    (hP : ∀ i a,0≤P i a) (hPs : ∀ i, ∑ a,P i a≤1) (hb : Balanced c p P) :
    HasSum (seriesCharge K c p P) (edgeEnergy K c p P) := by
  have H (i j : I) :
     HasSum (fun r : ℕ => c i*c j*entropyMonomial r (dot (P i) (P j))/base K (p i) (p j))
       (c i*c j*(entropyMass (1-dot (P i) (P j))+dot (P i) (P j))/base K (p i) (p j)) := by
    have dz := dot_unit (hP i) (hP j) (hPs i) (hPs j)
    exact ((entropy_series dz.1 dz.2).mul_left (c i*c j)).div_const _
  have T := hasSum_sum (s:=(univ : Finset I)) (fun i _ =>
    hasSum_sum (s:=(univ : Finset I)) (fun j _ => H i j))
  have hr (r : ℕ) :
      (∑ i,∑ j,c i*c j*entropyMonomial r (dot (P i) (P j))/base K (p i) (p j)) =
        seriesCharge K c p P r := by
    unfold seriesCharge powerCharge
    simp only [div_eq_mul_inv,Finset.sum_mul,entropyMonomial]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  have he : edgeEnergy K c p P =
      ∑ i,∑ j,c i*c j*(entropyMass (1-dot (P i) (P j))+dot (P i) (P j))/base K (p i) (p j) := by
    have he (i j : I) :
      c i*c j*kernel K (p i) (p j) (P i) (P j) =
      c i*c j*(entropyMass (1-dot (P i) (P j))+dot (P i) (P j))/base K (p i) (p j) +
      c i*c j*(-(log (base K (p i) (p j))/base K (p i) (p j))) +
      c i*c j*dot (P i) (P j)*((log (base K (p i) (p j))-1)/base K (p i) (p j)) := by
      unfold kernel
      rw [ratio_decomp (by unfold base; linarith [(hbase i j).2])]
      simp only [div_eq_mul_inv]
      ring
    unfold edgeEnergy
    simp_rw [he,sum_add_distrib]
    rw [constant_vanish c p P hb (fun u v => -(log (base K u v)/base K u v)),
      linear_vanish c p P hb (fun u v => (log (base K u v)-1)/base K u v)]
    simp
  rw [he]
  simpa only [hr] using T

private theorem squareLayer_nonneg {K : ℝ} (hK : 0≤K)
    (c p : I → ℝ) (P : I → A → ℝ) (m t : ℕ) :
    0≤squareLayer K c p P m t := by
  unfold squareLayer
  exact mul_nonneg (pow_nonneg hK _) (sum_nonneg (fun _ _ => sq_nonneg _))

theorem edge_energy_controls (K : ℝ) (c p : I → ℝ) (P : I → A → ℝ)
    (hK : 0≤K) (hbase : ∀ i j, 0≤K*p i*p j ∧ K*p i*p j<1)
    (hP : ∀ i a,0≤P i a) (hPs : ∀ i, ∑ a,P i a≤1) (hb : Balanced c p P) (j t : ℕ) :
    squareLayer K c p P (j+2) t/(((j:ℝ)+1)*((j:ℝ)+2)) ≤ edgeEnergy K c p P := by
  have HH (m : ℕ) := reciprocal_gram K c p P hbase m
  have HH' := edge_gram_series K c p P hbase hP hPs hb
  have hp : ∀ m, 0≤powerCharge K c p P m :=
    fun m => (HH m).nonneg (squareLayer_nonneg hK c p P m)
  have hs : ∀ r, 0≤seriesCharge K c p P r := by
    intro r
    unfold seriesCharge
    exact div_nonneg (hp _) (by positivity)
  apply le_trans _ (show seriesCharge K c p P j ≤ edgeEnergy K c p P by
    rw [← HH'.tsum_eq]
    exact HH'.summable.le_tsum j (fun r _ => hs r))
  unfold seriesCharge
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← (HH (j+2)).tsum_eq]
  exact (HH (j+2)).summable.le_tsum t (fun r _ => squareLayer_nonneg hK c p P _ r)

theorem edge_energy_nonneg (K : ℝ) (c p : I → ℝ) (P : I → A → ℝ)
    (hK : 0≤K) (hbase : ∀ i j, 0≤K*p i*p j ∧ K*p i*p j<1)
    (hP : ∀ i a,0≤P i a) (hPs : ∀ i, ∑ a,P i a≤1) (hb : Balanced c p P) :
    0≤edgeEnergy K c p P := by
  have h : 0 ≤ squareLayer K c p P (0+2) 0/(((0:ℝ)+1)*((0:ℝ)+2)) :=
    div_nonneg (squareLayer_nonneg hK c p P _ _) (by positivity)
  apply h.trans
  simpa only [Nat.cast_zero] using edge_energy_controls K c p P hK hbase hP hPs hb 0 0

theorem edge_energy_pos_of_moment (K : ℝ) (c p : I → ℝ) (P : I → A → ℝ)
    (hK : 0<K) (hbase : ∀ i j, 0≤K*p i*p j ∧ K*p i*p j<1)
    (hP : ∀ i a,0≤P i a) (hPs : ∀ i, ∑ a,P i a≤1) (hb : Balanced c p P)
    {j t : ℕ} {w : Fin (j+2) → A} (hm : tensorMoment c p P t w≠0) :
    0<edgeEnergy K c p P := by
  have hsq : 0<(tensorMoment c p P t w)^2 := sq_pos_of_ne_zero hm
  have hh : (tensorMoment c p P t w)^2 ≤ ∑ z : Fin (j+2) → A,(tensorMoment c p P t z)^2 :=
    single_le_sum (fun z _ => sq_nonneg _) (mem_univ w)
  refine lt_of_lt_of_le ?_ (edge_energy_controls K c p P hK.le hbase hP hPs hb j t)
  unfold squareLayer
  exact div_pos (mul_pos (pow_pos hK _) (hsq.trans_le hh)) (by positivity)

end Response.ERLower.QRSColour

#print axioms Response.ERLower.QRSColour.edge_gram_series
#print axioms Response.ERLower.QRSColour.edge_energy_nonneg
#print axioms Response.ERLower.QRSColour.edge_energy_pos_of_moment