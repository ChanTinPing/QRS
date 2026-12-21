module

public import Response.ERLower.PosteriorRead
public import Response.ERLower.RareWitness
@[expose] public section

/-! To bound the good-prior part of a tilted update, destroy the
denominators only where both input validity prices have their certified
lower bounds. The rare-posterior part retains its own multiplicative
probability budget. -/
open Finset Real Response.ER Response.ER.Probe
open scoped Classical BigOperators
noncomputable section
namespace Response.ERLower
open Response.ER.Channel

variable {X : Type} [Fintype X] {k : ℕ}

theorem low_good_prior (μ : Probe.Law X) (p q : X → List (Letter k)) (G : X → Prop)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hq : ∀ x, G x → v ≤ Channel.Z (q x)) :
    avg μ (fun x => if G x then tiltedSquare (p x) (q x) else 0) ≤
      (avg μ (fun x => if G x then ∑ a,(numerator (p x) (q x) a)^2 else 0))/(u*v) +
        (2/v)*probOf μ (fun x => Channel.Z (p x)<u) := by
  have h (x : X) : (if G x then tiltedSquare (p x) (q x) else 0) ≤
      (if G x then ∑ a,(numerator (p x) (q x) a)^2 else 0)/(u*v)+
      (2/v)*(if Channel.Z (p x)<u then 1 else 0) := by
    by_cases hg : G x
    · rw [ite_eq_left hg,ite_eq_left hg]
      by_cases hb : Channel.Z (p x)<u
      · rw [ite_eq_left hb,mul_one]
        have qor := hq x hg
        have h' := (tilted_all_le (p x) (q x) (hv.trans_le qor)).trans
          (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) hv qor)
        exact h'.trans (le_add_of_nonneg_left (div_nonneg (sum_nonneg (fun _ _ => sq_nonneg _))
          (mul_nonneg hu.le hv.le)))
      · rw [ite_eq_right hb,mul_zero,add_zero]
        exact tilted_sector_le (p x) (q x) hu hv (le_of_not_gt hb) (hq x hg)
    · rw [ite_eq_right hg,ite_eq_right hg,zero_div,zero_add]
      exact mul_nonneg (div_nonneg (by norm_num) hv.le) (by split <;> norm_num)
  apply (Probe.mono _ h).trans_eq
  simp only [Probe.add,div_eq_mul_inv,scale_right,Probe.scale,probOf]

/-- An arbitrary prior law needs only positive validity. This looser
charge is used for rare bare-prior failures, not as the main good-window
bound. -/
theorem global_tilted_defect (ps qs : List (Letter k)) (hq : 0 < Channel.Z qs) :
    tiltedSquare ps qs ≤
      8*(∑ a,|rawLetter ps a-rawLetter qs a|)^2/(Channel.Z qs)^2 := by
  let z := Channel.Z ps
  let z₀ := Channel.Z qs
  let D : ℝ := ∑ a,|rawLetter ps a-rawLetter qs a|
  have hD : 0 ≤ D := sum_nonneg (fun _ _ => abs_nonneg _)
  have hz : 0 ≤ z := (channel_z_mem _).1
  have h₀ : 0 < z₀ := hq
  have hZ : |z-z₀| ≤ D := by
    unfold z z₀ D
    rw [← raw_letter_sum ps,← raw_letter_sum qs,← sum_sub_distrib]
    exact abs_sum_le_sum_abs _ _
  have hSum : (∑ a,|numerator ps qs a|) ≤ 2*D := by
    calc
      _ ≤ ∑ a,(|rawLetter ps a-rawLetter qs a|+normalizedLetter qs a*|z-z₀|) := by
        apply sum_le_sum
        intro a _
        have hp : rawLetter qs a=normalizedLetter qs a*z₀ := by
          unfold normalizedLetter z₀
          rw [div_mul_cancel₀ _ hq.ne']
        have e : numerator ps qs a =
            (rawLetter ps a-rawLetter qs a)-normalizedLetter qs a*(z-z₀) := by
          unfold numerator
          change rawLetter ps a-normalizedLetter qs a*z=_
          rw [hp]
          ring
        rw [e]
        refine (abs_sub _ _).trans_eq ?_
        rw [abs_mul,abs_of_nonneg (normalized_letter_nn qs a)]
      _ ≤ _ := by
        rw [sum_add_distrib,← sum_mul]
        change D+(∑ a,normalizedLetter qs a)*|z-z₀| ≤ 2*D
        have h := mul_le_mul (normalized_sum_le qs) hZ (abs_nonneg _) zero_le_one
        linarith
  have hn : (∑ a,(numerator ps qs a)^2) ≤ 4*D^2 := by
    have h := sum_sq_le_sq_sum_nonneg univ (fun a => |numerator ps qs a|) (fun _ _ => abs_nonneg _)
    simp only [sq_abs] at h
    exact h.trans ((pow_le_pow_left₀ (sum_nonneg (fun _ _ => abs_nonneg _)) hSum 2).trans_eq (by ring))
  by_cases h : z₀/2 ≤ z
  · change tiltedSquare ps qs ≤ 8*D^2/z₀^2
    have hp : 0 < z := by linarith
    rw [tilted_numerator ps qs hq]
    change (∑ a,(numerator ps qs a)^2)/(z*z₀) ≤ _
    refine (div_le_div_of_nonneg_right hn (mul_nonneg hp.le h₀.le)).trans ?_
    have hh : z₀^2/2 ≤ z*z₀ := by nlinarith only [mul_le_mul_of_nonneg_right h h₀.le]
    calc
      _ ≤ 4*D^2/(z₀^2/2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hh
      _ = _ := by field_simp; ring
  · have he : z₀/2 ≤ D := by
      have hh := (abs_le.mp hZ).1
      linarith only [hh,lt_of_not_ge h]
    have hh := pow_le_pow_left₀ (show 0 ≤ z₀/2 by positivity) he 2
    unfold tiltedSquare
    change z/z₀ * (∑ a,(normalizedLetter ps a-normalizedLetter qs a)^2) ≤ 8*D^2/z₀^2
    calc
      _ ≤ z/z₀*2 := mul_le_mul_of_nonneg_left (normalized_distance_le ps qs) (div_nonneg hz h₀.le)
      _ ≤ 1 := by
        have h' : z/z₀ ≤ 1/2 := (div_le_iff₀ h₀).mpr (by linarith [lt_of_not_ge h])
        linarith
      _ ≤ _ := by rw [le_div_iff₀ (by positivity : 0<z₀^2)]; nlinarith only [hh]

end Response.ERLower

#print axioms Response.ERLower.low_good_prior
#print axioms Response.ERLower.global_tilted_defect
