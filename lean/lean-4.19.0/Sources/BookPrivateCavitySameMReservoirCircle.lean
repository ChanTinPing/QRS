module

public import BookPrivateCavitySameMReservoirMultiContraction
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.Reservoir
open scoped BigOperators
variable {E K : Type*} [DecidableEq E] [DecidableEq K]

def signedActivitySet (S : Finset E) (t : ℂ) (v : E) : ℂ := if v∈S then -t else t

omit [DecidableEq K] in
theorem signedActivitySet_norm (S : Finset E) (t : ℂ) (v : E) :
    ‖signedActivitySet S t v‖=‖t‖ := by by_cases hv : v∈S <;> simp [signedActivitySet,hv]

theorem reservoir_signed_near_positive (Δ : ℕ) (L : Finset E) (A : Finset K) (C : K→Finset E)
    (a : ℝ) (ha : 0≤a) (hA : Admissible Δ L A C)
    (hsmall : a*(1+(Δ:ℝ))≤1/256) (t : ℂ) (ht : ‖t‖=a) (htR : a/2≤t.re)
    (S : Finset E) (hS : S⊆L) (hF : ∀ v∈L,Compatible A C {v}) :
    ‖partition L A C (signedActivitySet S t)/partition L A C (fun _ => (a:ℂ))‖≤(1-a/8)^S.card := by
  have ha' : a≤1/16 := by nlinarith [mul_nonneg ha (show (0:ℝ)≤Δ by positivity)]
  let Zt := partition L A C (fun _ => t)
  let Za := partition L A C (fun _ => (a:ℂ))
  have hZt : Zt≠0 := (reservoir_complex_zero_free Δ L A C (fun _ => t) a ha hA
    (by linarith) (fun _ => ht.le)).1
  have hZa : Za≠0 := (reservoir_complex_zero_free Δ L A C (fun _ => (a:ℂ)) a ha hA
    (by linarith) (fun _ => by simp [Complex.norm_real,abs_of_nonneg ha])).1
  have hR := reservoir_replaceOn_contract Δ L A C (fun _ => t) (fun _ => -t) a ha hA hsmall
    (fun _ => ht.le) (fun _ => by simpa using ht.le) S hS (fun v hv => hF v (hS hv))
    (fun _ _ => independent_factor_bound _ _ a ha ha' ht (by simp [ht]) (by simp; linarith))
  change ‖partition L A C (signedActivitySet S t)/Zt‖≤_ at hR
  have hnormZ : ‖Zt‖/‖Za‖≤1 := by
    apply (div_le_iff₀ (norm_pos_iff.mpr hZa)).mpr
    simpa using partition_norm_le_real_activity L A C (fun _ => t) a ha (fun _ _ => ht)
  let Q := partition L A C (signedActivitySet S t)
  have hh : Q/Za = (Q/Zt)*(Zt/Za) := by field_simp [hZa,hZt]
  have hRp : 0≤(1-a/8)^S.card := pow_nonneg (by linarith) _
  change ‖Q/Za‖≤_
  rw [hh,norm_mul,norm_div Zt Za]
  simpa using mul_le_mul hR hnormZ (div_nonneg (norm_nonneg _) (norm_nonneg _)) hRp

theorem reservoir_signed_near_negative (Δ : ℕ) (L : Finset E) (A : Finset K) (C : K→Finset E)
    (a : ℝ) (ha : 0≤a) (hA : Admissible Δ L A C)
    (hsmall : a*(1+(Δ:ℝ))≤1/256) (t : ℂ) (ht : ‖t‖=a) (htR : t.re≤ -a/2)
    (S : Finset E) (hF : ∀ v∈L,Compatible A C {v}) :
    ‖partition L A C (signedActivitySet S t)/partition L A C (fun _ => (a:ℂ))‖≤(1-a/8)^(L\S).card := by
  have hT : L\S⊆L := Finset.sdiff_subset
  have h := reservoir_signed_near_positive Δ L A C a ha hA hsmall (-t)
    (by simpa using ht) (by simp; linarith) (L\S) hT hF
  have hsame : partition L A C (signedActivitySet S t) =
      partition L A C (signedActivitySet (L\S) (-t)) := by
    apply partition_congr_activity
    intro x hL
    by_cases hs : x∈S <;> simp [signedActivitySet,hL,hs]
  rwa [←hsame] at h

theorem reservoir_signed_middle (Δ : ℕ) (L : Finset E) (A : Finset K) (C : K→Finset E)
    (a : ℝ) (ha : 0≤a) (hA : Admissible Δ L A C)
    (hsmall : a*(1+(Δ:ℝ))≤1/256) (t : ℂ) (ht : ‖t‖=a) (htR : |t.re|≤a/2)
    (S : Finset E) (hF : ∀ v∈L,Compatible A C {v}) :
    ‖partition L A C (signedActivitySet S t)/partition L A C (fun _ => (a:ℂ))‖≤(1-a/8)^L.card := by
  have ha' : a≤1/16 := by nlinarith [mul_nonneg ha (show (0:ℝ)≤Δ by positivity)]
  let z : E→ℂ := fun _ => (a:ℂ)
  let w := signedActivitySet S t
  have hw (x : E) : ‖w x‖=a := (signedActivitySet_norm S t x).trans ht
  have hz (x : E) : ‖z x‖=a := by simp [z,Complex.norm_real,abs_of_nonneg ha]
  have hint (x : E) : ‖1+w x‖≤(1-a/4)*‖1+z x‖ := by
    apply independent_factor_bound _ _ a ha ha' (hz x) (hw x)
    have hR := abs_le.mp htR
    by_cases hs : x∈S <;> simp [w,signedActivitySet,hs,z] <;> linarith
  have h := reservoir_replaceOn_contract Δ L A C z w a ha hA hsmall
    (fun x => (hz x).le) (fun x => (hw x).le) L (Finset.Subset.refl _) hF (fun x _ => hint x)
  have he : partition L A C (replaceOn z w L)=partition L A C w := by
    apply partition_congr_activity
    intro x hx
    simp [replaceOn,hx]
  rwa [he] at h

theorem reservoir_signed_circle_decay (Δ : ℕ) (L : Finset E) (A : Finset K) (C : K→Finset E)
    (a : ℝ) (ha : 0≤a) (hA : Admissible Δ L A C)
    (hsmall : a*(1+(Δ:ℝ))≤1/256) (t : ℂ) (ht : ‖t‖=a)
    (S : Finset E) (hS : S⊆L) (hF : ∀ v∈L,Compatible A C {v}) :
    ‖partition L A C (signedActivitySet S t)/partition L A C (fun _ => (a:ℂ))‖ ≤
      (1-a/8)^(min S.card (L\S).card) := by
  have ha' : a≤1/256 := by nlinarith [mul_nonneg ha (show (0:ℝ)≤Δ by positivity)]
  have h₀ : 0≤1-a/8 := by linarith
  have h₁ : 1-a/8≤1 := by linarith
  by_cases hp : a/2≤t.re
  · exact (reservoir_signed_near_positive Δ L A C a ha hA hsmall t ht hp S hS hF).trans
      (pow_le_pow_of_le_one h₀ h₁ (min_le_left _ _))
  · by_cases hm : t.re≤ -a/2
    · exact (reservoir_signed_near_negative Δ L A C a ha hA hsmall t ht hm S hF).trans
        (pow_le_pow_of_le_one h₀ h₁ (min_le_right _ _))
    · have hb : |t.re|≤a/2 := by rw [abs_le]; constructor <;> linarith
      exact (reservoir_signed_middle Δ L A C a ha hA hsmall t ht hb S hF).trans
        (pow_le_pow_of_le_one h₀ h₁ ((min_le_left _ _).trans (Finset.card_le_card hS)))

end JSP960.BookPrivateCavity.SameM.Reservoir
