module

public import Response.ERLower.SectorEnergy
public import Response.ERLower.LowTailWindow
@[expose] public section

/-! Real weighted good-prior cavity sector at fixed list length. The
posterior-validity error is proportional to the same input defect. -/
open Finset Real Response.ER Response.ER.Probe
open scoped Classical BigOperators
noncomputable section
namespace Response.ERLower
open Response.ER.Channel
variable {D X : Type} [Fintype D] [Fintype X] {k n : ℕ}

theorem avg_disintegration (u : Probe.Law D) (v : D → Probe.Law X) (f : D → X → ℝ) :
    avg (disintegration u v) (fun z => f z.1 z.2) =
      avg u (fun d => avg (v d) (f d)) := by
  unfold avg
  rw [Fintype.sum_prod_type]
  simp only [mul_sum]
  congr 1
  funext d
  congr 1
  funext x
  change u.w d * (v d).w x * f d x = u.w d * ((v d).w x * f d x)
  ring

theorem iid_disintegration (u : Probe.Law D) (v : D → Probe.Law X)
    (f : (Fin n → D) → (Fin n → X) → ℝ) :
    avg (iid (disintegration u v) (Fin n)) (fun x => f (Prod.fst ∘ x) (Prod.snd ∘ x)) =
      avg (iid u (Fin n)) (fun d => avg (tensor (fun i => v (d i))) (f d)) := by
  simp only [iid_as_tensor]
  rw [conditional_tensor]
  rfl

theorem disintegration_marginal (u : Probe.Law D) (v : D → Probe.Law X) (f : X → ℝ) :
    avg (disintegration u v) (fun z => f z.2) = avg (mixedLaw u v) f := by
  exact (avg_disintegration u v (fun _ x => f x)).trans (avg_mixed u v f).symm

theorem good_sector_update (u : Probe.Law D) (v : D → Probe.Law X)
    (q : D → Letter k) (p : X → Letter k) (hq : ∀ d, meanLetter (v d) p = q d)
    (good : (Fin (n+1) → D) → Prop) {B t w z₀ : ℝ} (hB : 0≤B) (hw : 0≤w) (hz₀ : 0<z₀)
    (hgood : ∀ d,good d → (∑ a,(normalizedLetter (word q d) a)^2) ≤ B)
    (hz : ∀ d,good d → z₀ ≤ Channel.Z (word q d))
    (ht : ∀ a, avg (iid (mixedLaw u v) (Fin n)) (fun x => (Channel.A (word p x) a)^2) ≤ t)
    (hs : ∀ a b,a≠b → avg (iid (mixedLaw u v) (Fin n)) (fun x => (Both (word p x) a b)^2) ≤ w)
    (hk : 2≤k) (hL : 10000≤log k)
    (hn : (n:ℝ)+1 ≤ 2.001*(k:ℝ)*log k)
    (hp : ∀ a, avg (mixedLaw u v) (fun x => (p x).p a) ≤ 1/(k:ℝ))
    (hσ : ∀ a, avg (mixedLaw u v) (fun x => ((p x).p a)^2) ≤ 0.0001/(k:ℝ))
    (hQ : ∀ d a,(q d).p a ≤ 1/(k:ℝ)) :
    avg (iid (disintegration u v) (Fin (n+1))) (fun z => if good (Prod.fst ∘ z) then
        tiltedSquare (word p (Prod.snd ∘ z)) (word q (Prod.fst ∘ z)) else 0) ≤
      (((n:ℝ)+1)*headPrice B t w k / (exp (-1.05*log k)*z₀) +
        (2/z₀)*((n:ℝ)+1)*(k:ℝ)^4*exp (-exp (0.9*log k))) * inputDefect u v q p := by
  let A := iid (disintegration u v) (Fin (n+1))
  let P := fun z : D × X => p z.2
  let Q := fun z : D × X => q z.1
  have hex : 0 < exp (-1.05*log k) := exp_pos _
  have hbase := low_good_prior A (fun z => word p (Prod.snd ∘ z)) (fun z => word q (Prod.fst ∘ z))
    (fun z => good (Prod.fst ∘ z)) hex hz₀ (fun z => hz (Prod.fst ∘ z))
  have htail := low_validity_numeric (n:=n+1) (disintegration u v) P Q hk hL (by omega)
    (by simpa only [Nat.cast_succ] using hn)
    (fun a => by unfold P; rw [disintegration_marginal u v (fun x => (p x).p a)]; exact hp a)
    (fun a => by unfold P; rw [disintegration_marginal u v (fun x => ((p x).p a)^2)]; exact hσ a)
    (fun z a => hQ z.1 a)
  have hnum := sector_numerator u v q p hq good hB hw hgood ht hs
  let dfx := inputDefect u v q p
  have htail' : probOf A (fun x => Channel.Z (word p (Prod.snd ∘ x)) < exp (-1.05*log k))
      ≤ ((n:ℝ)+1)*(k:ℝ)^4*dfx*exp (-exp (0.9*log k)) := by
    unfold P Q at htail
    have e : avg (disintegration u v) (fun z => normChange (p z.2) (q z.1)) = dfx :=
      avg_disintegration u v (fun d x => normChange (p x) (q d))
    rw [e] at htail
    simpa only [Nat.cast_succ,A,word,Function.comp_def] using htail
  have hav :
      avg A (fun z => if good (Prod.fst ∘ z) then ∑ a,(numerator
          (word p (Prod.snd ∘ z)) (word q (Prod.fst ∘ z)) a)^2 else 0) ≤
        ((n:ℝ)+1)*headPrice B t w k * dfx := by
    unfold A
    have s := iid_disintegration u v
      (fun d x => if good d then numeratorEnergy (word p x) (word q d) else 0)
    unfold numeratorEnergy at s
    rw [s]
    apply (Probe.mono _ _).trans hnum
    intro r
    by_cases h : good r
    · simp [h,numeratorEnergy]
    · simp [h]
  refine hbase.trans ?_
  have h₁ := div_le_div_of_nonneg_right hav (mul_nonneg hex.le hz₀.le)
  have h₂ := mul_le_mul_of_nonneg_left htail' (show (0:ℝ)≤2/z₀ by positivity)
  have S := add_le_add h₁ h₂
  refine S.trans_eq ?_
  unfold dfx
  ring

end Response.ERLower

#print axioms Response.ERLower.good_sector_update
