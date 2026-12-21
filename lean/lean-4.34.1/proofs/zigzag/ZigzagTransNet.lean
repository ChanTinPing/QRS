module

public import ZigzagTransRelative
@[expose] public section

/-! Explicit cancellation of the single-term extension and forcing
costs. All graph-dependent quantities left over are local errors,
and the mixed edge correction is kept at its exact value. -/
open Finset Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue
variable {n b k : ℕ} {Y : Finset (Label n b)} {E F : ER.Edges n}
  {X : Graph n} {w : Graph n → ℝ}


variable {G : Graph n} {t u : EdgeField n} {c : ℕ} {U V W : Finset (Block n)}
  {Z : Finset (Label n (c+1))} {r ξ ε : ℝ}

def anchor (Y : Finset (Label n b)) (E : ER.Edges n) (t : EdgeField n) (ξ : ℝ) :=
  exponent Y E t - (E \ Zigzag.holes Y).card * Uniform.intensity n b - ξ

def deficit (Z : Finset (Label n (c+1))) (U : Finset (Block n))
    (E : ER.Edges n) (t : EdgeField n) (r ξ : ℝ) :=
  anchor Z E t ξ - lowerExponent Z U E t r

def excess (Z : Finset (Label n (c+1))) (U : Finset (Block n))
    (E : ER.Edges n) (t : EdgeField n) (r ξ : ℝ) :=
  upperExponent Z U E t r - anchor Z E t ξ

theorem centered_cross (Y : Finset (Label n b)) (E F : ER.Edges n) (t u : EdgeField n) (x y : ℝ) :
    anchor Y (E ∪ F) (fun e => t e + u e) (x+y) - anchor Y E t x - anchor Y F u y =
      (commonFree Y E F).card*(log 2+Uniform.intensity n b) + correction Y E F t u := by
  unfold anchor
  rw [common_count]
  linarith only [cross_identity Y E F t u]

structure Valid (Z : Finset (Label n (c+1))) (E : ER.Edges n)
    (t : EdgeField n) (r : ℝ) (U : Finset (Block n)) : Prop where
  sub : E ⊆ ER.pairs n
  small : Small t r
  pack : Pack U (E \ Zigzag.holes Z) c
  extra : extraCost Z U (E \ Zigzag.holes Z) < 1

theorem Valid.lower (h : Valid (seen G (c+1)) E t r U) (ok : G ∉ tiltExceptional n (c+1)) :
    Below (seen G (c+1)) E (drift t) (lowerExponent (seen G (c+1)) U E t r) :=
  likelihood_lower ok h.sub h.small h.pack h.extra

theorem Valid.positive (h : Valid (seen G (c+1)) E t r U) (ok : G ∉ tiltExceptional n (c+1)) :
    0 < norm (seen G (c+1)) E (drift t) := (h.lower ok).positive (fibre_pos _ _)

theorem short_graph (ok : G ∉ tiltExceptional n (c+1)) (hn : c+1 ≤ n)
    (a : Valid (seen G (c+1)) E t r U) (d : Valid (seen G (c+1)) F u r V)
    (sm : Small (fun e => t e + u e) r)
    (p : Pack W ((E ∪ F) \ Zigzag.holes (seen G (c+1))) c) (x y : ℝ) :
    let Y := seen G (c+1)
    (fibre Y).card * ratio Y E F (drift t) (drift u) ≤ (2:ℝ)^(commonFree Y E F).card *
      exp (correction Y E F t u + (commonFree Y E F).card*Uniform.intensity n (c+1) +
        deficit Y U E t r x + deficit Y V F u r y +
        excess Y W (E ∪ F) (fun e => t e + u e) r (x+y)) := by
  intro Y
  have hh : Above Y (E ∪ F) (fun X => drift t X * drift u X)
      (upperExponent Y W (E ∪ F) (fun e => t e + u e) r) := by
    simp only [drift_mul]
    exact likelihood_upper ok hn (union_subset a.sub d.sub) sm p
  refine (relative_short (fibre_pos _ _) (a.lower ok) (d.lower ok) hh).trans_eq ?_
  have e (k : ℕ) : (2:ℝ)^k = exp (k*log 2) := by rw [exp_natCast_mul,exp_log (by norm_num : (0:ℝ) < 2)]
  rw [e,← exp_add]
  unfold deficit excess
  congr 1
  linarith only [centered_cross Y E F t u x y]

theorem tail_graph (ok : G ∉ tiltExceptional n (c+1)) (hn : c+1 ≤ n)
    (a : Valid (seen G (c+1)) E t r U) (sm : Small (fun e => t e + t e) r)
    (x L : ℝ) :
    let Y := seen G (c+1)
    tailCost Y E (drift t) (exp L) ≤
      exp (exponent Y E (fun e => t e + t e) - exponent Y E t +
       deficit Y U E t r x + excess Y U E (fun e => t e + t e) r x - L) := by
  intro Y
  have hh : Above Y E (fun X => (drift t X)^2)
      (upperExponent Y U E (fun e => t e + t e) r) := by
    simp only [sq,drift_mul]
    exact likelihood_upper ok hn a.sub sm a.pack
  refine (relative_cutoff (fibre_pos _ _) (a.lower ok) hh).trans_eq ?_
  unfold deficit excess anchor
  congr 1
  ring
#print axioms short_graph
#print axioms tail_graph

end Response.Zigzag.Replica.FibreRepair.Transition
end
