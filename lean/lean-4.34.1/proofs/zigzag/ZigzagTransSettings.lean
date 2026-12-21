module

public import ZigzagTransUniform
public import ZigzagTransShortInterface
@[expose] public section

open Finset Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue
variable {n b k : ℕ} {Y : Finset (Label n b)} {E F : ER.Edges n}
  {X : Graph n} {w : Graph n → ℝ}


open Hazard Slots
variable {V S D : Block n} {P : Finset (Block n)} {H : ER.Edges n}
  {τ σ : Equiv.Perm V} {m : ℕ}

variable {c j x f L : ℕ} {Z : Finset (Label n (c+1))} {Q : Finset (Block n)}
  {W : Block n} {η : ℝ}


variable {ε : ℝ}

structure Settings (n b : ℕ) (η ε : ℝ) : Prop where
  wide : Wide n
  half : 3*tolerance n ≤ 1/2
  scale : exp (-η) ≤ 1-3*tolerance n
  small : 2*tolerance n ≤ η
  overhead : Transition.overhead n b ≤ η
  cutoff : 8*(b:ℝ)/n ≤ (n:ℝ)^(-0.95:ℝ)
  uniform : UniformShort n b η
  positive : 0 < η
  budget : exp (6*η) + 4*η ≤ 1+ε
  score : ∀ (V U : Block n) (P : Finset (Block n)) (H : ER.Edges n) (k : ℕ),
    Placement V P H b k → ∀ T : ℝ, 0 ≤ T → T ≤ (n:ℝ)^(-0.95:ℝ) →
      weighted V P H (fun σ => exp (T * (((internal P).card:ℝ) * (inside (U∩V)).card /
        (inside V).card - (inside U ∩ internal (rename σ.symm P)).card))) ≤
        V.card.factorial * exp (mean V P H + 2*tolerance n)

theorem Settings.paid (h : Settings n (c+1) η ε)
    (r : ShortTest n x c j η) (p : Placement V P (sector Z V) (c+1) k)
    (s : Supports Z V P) (hp : OnResidue P V x c j f) (W : Block n) :
    PaidScore Z V W P x f η := by
  refine paid_score s h.scale h.half h.small hp.size hp.edges
    (h.score V W P _ k p _ (localT_nonneg _ _) ?_)
  have hx := r.room
  have hc := r.size
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr h.wide.large
  have xp : (0:ℝ) < x := Nat.cast_pos.mpr (by omega)
  have hv := p.wide
  rw [hp.size] at hv
  refine (localT_le (by omega) hp.edge_le).trans (le_trans ?_ h.cutoff)
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ xp hn).mpr
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_left (show (n:ℝ) ≤ 2*x by linarith)
    (Nat.cast_nonneg c),xp]

open Filter
theorem settings {u a : ℕ → ℕ} (h : Peak u a (4/3)) (ep : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ ε ∧ ∀ᶠ i in atTop, Settings (u i) (a i) η ε := by
  let η := min (log (1+ε/2)/6) (ε/8)
  have pos : 0 < η := lt_min (div_pos (log_pos (by linarith)) (by norm_num)) (by positivity)
  have he := min_le_right (log (1+ε/2)/6) (ε/8)
  change η ≤ ε/8 at he
  have pay : exp (6*η) + 4*η ≤ 1+ε := by
    have x := min_le_left (log (1+ε/2)/6) (ε/8)
    change η ≤ log (1+ε/2)/6 at x
    have e := (le_log_iff_exp_le (by positivity : 0 < 1+ε/2)).mp (show 6*η ≤ _ by linarith)
    linarith
  refine ⟨η,pos,by linarith,?_⟩
  let X := OrderAt.base h.large
  let z := (X.power (-0.01)).zero h.large (by norm_num)
  have ov := (overhead_rate h).zero h.large (by norm_num)
  have a := (OrderAt.fixed h.large (by norm_num : (0:ℝ)<8)).mul h.small
  have cap := (a.div X).smaller (X.power (-0.95)) h.large (by norm_num)
  have w : 0 < (1-exp (-η))/3 :=
    div_pos (sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))) (by norm_num)
  filter_upwards [wide h,z.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/6)),
    z.eventually (gt_mem_nhds w),z.eventually (gt_mem_nhds (half_pos pos)),
    ov.eventually (gt_mem_nhds pos),cap,uniform_short h pos,weighted_score h]
    with i h1 h2 h3 h4 h5 h6 h7 h8
  refine ⟨h1,?_,?_,?_,h5.le,h6.le,h7,pos,pay,h8⟩ <;> unfold tolerance <;>
    linarith only [h2,h3,h4]
#print axioms settings

end Response.Zigzag.Replica.FibreRepair.Transition
end
