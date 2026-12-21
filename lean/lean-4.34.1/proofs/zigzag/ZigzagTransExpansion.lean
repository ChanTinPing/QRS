module

public import ZigzagTransBaseline
@[expose] public section

/-! Centered field expansion relative to the observed fibre. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue
variable {n b k : ℕ} {Y : Finset (Label n b)} {E F : ER.Edges n}
  {X : Graph n} {w : Graph n → ℝ}


variable {G : Graph n} {t : EdgeField n}

theorem mass_expansion (ok : G ∉ tiltExceptional n b) (sub : E ⊆ ER.pairs n)
    (nn : ∀ e, 0 ≤ t e) (lim : ∀ e, t e ≤ (n:ℝ)^(-(0.95:ℝ)))
    (small : ∀ e, t e ≤ 1) :
    let Z := seen G b
    |log (unforcedMass Z E t) - log ((fibre Z).card:ℝ) - exponent Z E t| ≤ fieldError Z E t := by
  intro Z
  let H := Zigzag.holes Z
  let R := E ∪ H
  have hs : R ⊆ ER.pairs n := union_subset sub (holes_pairs Z)
  have p : (0:ℝ) < Fintype.card (Graph n) := by positivity
  have err := centeredFieldMass_expansion R t hs (fun e _ => by
    rw [abs_of_nonneg (nn e)]; exact small _)
  have tiltErr : |log (avoid Z ∅ t)-log (avoid Z ∅ (blank n))-
      (∑ e ∈ ER.pairs n, t e)*Uniform.intensity n b/2| ≤ (n:ℝ)^(-(0.2:ℝ)) := by
    exact le_of_not_gt fun e => ok (mem_filter.mpr ⟨mem_univ _,t,nn,lim,e⟩)
  have card : (R.card:ℝ) = (E \ H).card + (H.card:ℝ) := by
    exact_mod_cast (show R.card = (E \ H).card + H.card by
      have a := card_union_add_card_inter E H
      have z := card_sdiff_add_card_inter E H
      unfold R
      omega)
  have sqs := sum_sdiff (f := fun e => (t e)^2/8) hs
  have posQ : 0 ≤ ∑ e ∈ R, (t e)^2/8 := sum_nonneg fun _ _ => by positivity
  rw [← unforced_eq Z,unforcedMass,unforcedMass,empty_union,
    log_mul (mul_pos p (centered_pos _ _)).ne' (avoid_pos G b t).ne',
    log_mul (mul_pos p (centered_pos _ _)).ne' (avoid_pos G b (blank n)).ne',
    log_mul p.ne' (centered_pos _ _).ne',log_mul p.ne' (centered_pos _ _).ne',
    centered_blank _ (holes_pairs Z)]
  unfold exponent fieldError
  rw [card] at err
  rw [← sqs]
  obtain ⟨a₁,a₂⟩ := abs_le.mp err
  obtain ⟨b₁,b₂⟩ := abs_le.mp tiltErr
  dsimp only [R,H] at *
  exact abs_le.mpr ⟨by linarith only [a₁,b₁], by linarith only [a₂,b₂,posQ]⟩
#print axioms mass_expansion

end Response.Zigzag.Replica.FibreRepair.Transition
end
