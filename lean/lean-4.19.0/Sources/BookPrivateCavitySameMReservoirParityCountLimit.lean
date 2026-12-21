module

public import BookPrivateCavitySameMReservoirPositivePins
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM.Reservoir
open Classical Filter
open scoped Topology BigOperators
variable {E K V : Type*} [DecidableEq E] [DecidableEq V] [Fintype V]

theorem paritySizePartition_count_eq (L : Finset E) (A : Finset K) (C : K→Finset E)
    (t : ℕ) (endpoint : E→Finset V) (p : Finset V) (a : ℝ) :
    paritySizePartition L A C t (incidenceBoundary endpoint) p (fun _=>a) =
      ((exactParityRoster L A C t endpoint p).card:ℝ)*a^t := by
  have he : (L.powerset.filter (fun S => Compatible A C S ∧ S.card=t ∧ incidenceBoundary endpoint S=p)) =
      exactParityRoster L A C t endpoint p := by
    ext S
    simp only [Finset.mem_filter,Finset.mem_powerset,exactParityRoster,exactRoster_mem]
    tauto
  rw [paritySizePartition,he]
  calc
    _ = ∑ _∈exactParityRoster L A C t endpoint p,a^t := by
      refine Finset.sum_congr rfl fun S hS => ?_
      have hT := ((exactRoster_mem _ _ _ _ _).mp (Finset.mem_filter.mp hS).1).2.2
      rw [Finset.prod_const,hT]
    _ = _ := by simp [nsmul_eq_mul]

omit [DecidableEq V] [Fintype V] in
theorem exactSizeSigned_count_eq (L : Finset E) (A : Finset K) (C : K→Finset E)
    (a : ℝ) (t : ℕ) :
    exactSizeSigned L A C ∅ a t=((exactRoster L A C t).card:ℂ)*(a:ℂ)^t := by
  unfold exactSizeSigned
  rw [←Finset.sum_filter]
  have he : (L.powerset.filter (fun S => Compatible A C S ∧ S.card=t))=exactRoster L A C t := by
    ext S
    simp only [Finset.mem_filter,Finset.mem_powerset,exactRoster_mem]
  rw [he]
  calc
    _ = ∑ _∈exactRoster L A C t,(a:ℂ)^t := by
      refine Finset.sum_congr rfl fun S hS => ?_
      simp [signedActivitySet,((exactRoster_mem _ _ _ _ _).mp hS).2.2]
    _ = _ := by simp [nsmul_eq_mul]

theorem physical_count_ratio_cast (L : Finset E) (A : Finset K) (C : K→Finset E)
    (t : ℕ) (endpoint : E→Finset V) (p : Finset V) (a : ℝ) (ha : a≠0) :
    ((Fintype.card (V→Bool):ℂ) *
       (paritySizePartition L A C t (incidenceBoundary endpoint) p (fun _=>a):ℝ))/
         exactSizeSigned L A C ∅ a t =
      (((Fintype.card (V→Bool):ℝ)*((exactParityRoster L A C t endpoint p).card:ℝ)/
        ((exactRoster L A C t).card:ℝ)):ℝ) := by
  rw [paritySizePartition_count_eq,exactSizeSigned_count_eq]
  push_cast
  rw [←mul_assoc,mul_div_mul_right _ _ (pow_ne_zero _ (by exact_mod_cast ha))]

theorem exactParity_count_bounds_from_limit
    {E K V : ℕ→Type*} [∀n,DecidableEq (E n)] [∀n,DecidableEq (V n)] [∀n,Fintype (V n)]
    (L : ∀n, Finset (E n)) (A : ∀n,Finset (K n)) (C : ∀n,K n→Finset (E n))
    (t : ℕ→ℕ) (endp : ∀n,E n→Finset (V n)) (p : ∀n,Finset (V n)) (a : ℕ→ℝ)
    (ha : ∀ᶠ n in atTop,a n≠0)
    (hLim : Tendsto (fun n => ((Fintype.card (V n→Bool):ℂ) *
      (paritySizePartition (L n) (A n) (C n) (t n) (incidenceBoundary (endp n)) (p n) (fun _=>a n):ℝ))/
         exactSizeSigned (L n) (A n) (C n) ∅ (a n) (t n)) atTop (𝓝 2)) :
    ∀ᶠ n in atTop,
      let c := (3/2:ℝ)/(Fintype.card (V n→Bool))
      let T := ((exactRoster (L n) (A n) (C n) (t n)).card:ℝ)
      let P := ((exactParityRoster (L n) (A n) (C n) (t n) (endp n) (p n)).card:ℝ)
      c*T≤P ∧ P≤2*c*T := by
  let f (n : ℕ) := (Fintype.card (V n→Bool):ℝ)*
      ((exactParityRoster (L n) (A n) (C n) (t n) (endp n) (p n)).card:ℝ)/
      ((exactRoster (L n) (A n) (C n) (t n)).card:ℝ)
  have hF : Tendsto f atTop (𝓝 2) := by
    have ht := Complex.continuous_re.continuousAt.tendsto.comp hLim
    apply ht.congr'
    filter_upwards [ha] with n hn
    simp only [Function.comp_apply,physical_count_ratio_cast _ _ _ _ _ _ _ hn,Complex.ofReal_re]
    rfl
  filter_upwards [hF.eventually_const_le (by norm_num : (3/2:ℝ)<2),
    hF.eventually_le_const (by norm_num : (2:ℝ)<3)] with n hLo hHi
  dsimp only
  let T := ((exactRoster (L n) (A n) (C n) (t n)).card:ℝ)
  let P := ((exactParityRoster (L n) (A n) (C n) (t n) (endp n) (p n)).card:ℝ)
  let N := (Fintype.card (V n→Bool):ℝ)
  have hN : 0<N := by
    have hh : 0<Fintype.card (V n→Bool) := Fintype.card_pos_iff.mpr ⟨fun _ => false⟩
    change (0:ℝ)<(Fintype.card (V n→Bool):ℝ)
    exact_mod_cast hh
  have hT : 0<T := by
    apply lt_of_not_ge
    intro h
    have he : T=0 := le_antisymm h (by positivity)
    change (3/2:ℝ)≤N*P/T at hLo
    rw [he,div_zero] at hLo
    norm_num at hLo
  change (3/2:ℝ)≤N*P/T at hLo
  change N*P/T≤3 at hHi
  have h₁ := (le_div_iff₀ hT).mp hLo
  have h₂ := (div_le_iff₀ hT).mp hHi
  change (3/2:ℝ)/N*T≤P ∧ P≤2*((3/2:ℝ)/N)*T
  constructor
  · apply (mul_le_mul_right hN).mp
    rw [show (3/2:ℝ)/N*T*N=(3/2:ℝ)*T by field_simp; ring]
    nlinarith only [h₁]
  · apply (mul_le_mul_right hN).mp
    rw [show 2*((3/2:ℝ)/N)*T*N=3*T by field_simp; ring]
    nlinarith

end JSP960.BookPrivateCavity.SameM.Reservoir

