module

public import BookPrivateCavitySameMReservoirCircle
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.Reservoir
open scoped BigOperators
variable {E K : Type*} [DecidableEq E] [DecidableEq K]

omit [DecidableEq K] in
theorem primitive_finite_extraction (ζ : ℂ) (q t k : ℕ) (hq : IsPrimitiveRoot ζ q)
    (ht : t<q) (hk : k<q) :
    (∑ i∈Finset.range q,(ζ^i)^(q-t)*(ζ^i)^k) = if k=t then (q:ℂ) else 0 := by
  let r := q-t+k
  have hp (i : ℕ) : (ζ^i)^(q-t)*(ζ^i)^k=(ζ^r)^i := by
    rw [←pow_add,←pow_mul,←pow_mul]; congr 1; exact Nat.mul_comm _ _
  simp_rw [hp]
  by_cases h : k=t
  · subst k
    have he : r=q := by dsimp [r]; omega
    rw [he,hq.pow_eq_one]
    simp
  · rw [if_neg h]
    have hne : ζ^r≠1 := by
      intro he
      apply h
      apply hq.pow_inj hk ht
      calc
        ζ^k = ζ^(q+k) := by rw [pow_add,hq.pow_eq_one,one_mul]
        _ = ζ^r*ζ^t := by rw [←pow_add]; congr 1; dsimp [r]; omega
        _ = ζ^t := by rw [he,one_mul]
    rw [geom_sum_eq hne,←pow_mul,Nat.mul_comm r q,pow_mul,hq.pow_eq_one,one_pow,sub_self,zero_div]

noncomputable def exactSizeSigned (L : Finset E) (A : Finset K) (C : K→Finset E)
    (S : Finset E) (a : ℝ) (t : ℕ) : ℂ :=
  ∑ I∈L.powerset, if Compatible A C I ∧ I.card=t then
    ∏ e∈I,signedActivitySet S (a:ℂ) e else 0

omit [DecidableEq K] in
theorem exactSizeSigned_fourier_circle (L : Finset E) (A : Finset K) (C : K→Finset E)
    (S : Finset E) (a : ℝ) (t q : ℕ) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ q) (hql : L.card<q) (ht : t<q) :
    (∑ i∈Finset.range q,(ζ^i)^(q-t)*partition L A C (signedActivitySet S ((a:ℂ)*ζ^i)))/(q:ℂ) =
      exactSizeSigned L A C S a t := by
  have hq₀ : 0<q := lt_of_le_of_lt (Nat.zero_le _) hql
  have hq' : (q:ℂ)≠0 := by exact_mod_cast hq₀.ne'
  apply (div_eq_iff hq').mpr
  unfold partition exactSizeSigned
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm,Finset.sum_mul]
  refine Finset.sum_congr rfl fun I hI => ?_
  have hI' : I.card<q := (Finset.card_le_card (Finset.mem_powerset.mp hI)).trans_lt hql
  by_cases hC : Compatible A C I
  · simp only [hC,true_and,if_true]
    let W := ∏ e∈I,signedActivitySet S (a:ℂ) e
    have hpt (i : ℕ) :
      ((ζ^i)^(q-t))*(∏ e∈I,signedActivitySet S ((a:ℂ)*ζ^i) e) =
         W*((ζ^i)^(q-t)*(ζ^i)^I.card) := by
      have h (e : E) : signedActivitySet S ((a:ℂ)*ζ^i) e =
          signedActivitySet S (a:ℂ) e*ζ^i := by
        by_cases hS : e∈S <;> simp [signedActivitySet,hS]
      simp_rw [h,Finset.prod_mul_distrib,Finset.prod_const]
      unfold W
      ring
    simp_rw [hpt,←Finset.mul_sum,primitive_finite_extraction ζ q t I.card hζ ht hI']
    by_cases hi : I.card=t <;> simp [hi,W]
  · simp [hC]

theorem reservoir_exactSize_signed_bound
    (Δ : ℕ) (L : Finset E) (A : Finset K) (C : K→Finset E)
    (S : Finset E) (hS : S⊆L) (a : ℝ) (ha : 0≤a) (hA : Admissible Δ L A C)
    (hsmall : a*(1+(Δ:ℝ))≤1/256) (hF : ∀ v∈L,Compatible A C {v})
    (t q : ℕ) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ q) (hζn : ‖ζ‖=1)
    (hql : L.card<q) (ht : t<q) :
    ‖exactSizeSigned L A C S a t/partition L A C (fun _ => (a:ℂ))‖≤
      (1-a/8)^(min S.card (L\S).card) := by
  let Z := partition L A C (fun _ => (a:ℂ))
  let f (i : ℕ) := (ζ^i)^(q-t)*partition L A C (signedActivitySet S ((a:ℂ)*ζ^i))
  rw [←exactSizeSigned_fourier_circle L A C S a t q ζ hζ hql ht]
  change ‖((∑ i∈Finset.range q,f i)/(q:ℂ))/Z‖≤_
  have he : ((∑ i∈Finset.range q,f i)/(q:ℂ))/Z = (∑ i∈Finset.range q,f i/Z)/(q:ℂ) := by
    conv_rhs => rw [←Finset.sum_div]
    rw [div_div,div_div,mul_comm (q:ℂ)]
  rw [he,norm_div]
  have hq : (0:ℝ)<q := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) hql)
  have hqZ : ‖(q:ℂ)‖=(q:ℝ) := by exact RCLike.norm_natCast q
  rw [hqZ]
  apply (div_le_iff₀ hq).mpr
  calc
    _ ≤ ∑ i∈Finset.range q,‖f i/Z‖ := norm_sum_le _ _
    _ ≤ ∑ _∈Finset.range q,(1-a/8)^(min S.card (L\S).card) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have htN : ‖(a:ℂ)*ζ^i‖=a := by simp [norm_mul,norm_pow,hζn,Complex.norm_real,abs_of_nonneg ha]
      unfold f
      rw [mul_div_assoc,norm_mul,norm_pow,norm_pow,hζn,one_pow,one_pow,one_mul]
      exact reservoir_signed_circle_decay Δ L A C a ha hA hsmall _ htN S hS hF
    _ = _ := by simp [nsmul_eq_mul,mul_comm]

end JSP960.BookPrivateCavity.SameM.Reservoir
