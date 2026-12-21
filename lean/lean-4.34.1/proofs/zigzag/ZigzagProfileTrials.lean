module

public import ZigzagProfileBudget
public import ZigzagProfileEdges
public import ZigzagPosMomSparse
@[expose] public section

/-! Produce the weighted trials on the actual observed fibre. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.Profile
open Tilt Residue FibreRepair
variable {n b k m : ℕ} {G : Graph n} {q : ℕ × ℕ} {w : ℝ} {f : ℕ → ℕ}

def theta (x b : ℕ) (f : ℕ → ℕ) :=
  lowSingleField x (f (b-1)) (b-1) (edgeNumber b f) 1
def beta (x b : ℕ) (f : ℕ → ℕ) := topTilt x (f (b-1)) (b-1)

theorem theta_nn (x b : ℕ) (hb : 2 ≤ b) (f : ℕ → ℕ) : 0 ≤ theta x b f := by
  have he : (b-1).choose 2 * f (b-1) ≤ edgeNumber b f :=
    single_le_sum (f:=fun i => i.choose 2 * f i) (fun _ _ => Nat.zero_le _)
      (mem_Ico.mpr ⟨by omega,by omega⟩)
  unfold theta lowSingleField
  rw [one_mul,sub_nonneg]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hh : (((b-1).choose 2:ℕ):ℝ) * f (b-1) ≤ edgeNumber b f := by exact_mod_cast he
  linarith only [hh]

theorem beta_nn (x b : ℕ) (f : ℕ → ℕ) : 0 ≤ beta x b f := by
  unfold beta topTilt topPoissonMean
  positivity

structure Row (i : batch G b m q) (f : ℕ → ℕ) (w : ℝ) (a : Trial G b k plenty) : Prop where
  residue : a.V = left i.val.1 i.val.2
  weights : ∀ σ, a.w σ = patchWeight a.V (b-1)
    (theta (sites n b q) b f) (beta (sites n b q) b f)
  shape : Witness.Shape a.P (b-1) (slack b)
  profile : Witness.Profile a.P (b-1) false
  mass : w/2 ≤ log ((batch G b m q).card:ℝ) + log (Witness.expectedPartitions (b-1) a.P)
  hist : ∀ j ∈ Ico 1 b, multiplicity a.P j = f j

theorem trials (hd : Dimensions n b k q) (hm : 10000*m*(b+1) ≤ n)
    (hp : Prepared G b m k q w false) :
    ∃ f : ℕ → ℕ, Shape b (sites n b q) (colors k q) (saddle n b k q) f ∧
      roomy b (colors k q) ∧ ∃ a : batch G b m q → Trial G b k plenty,
      ∀ i, Row i f w (a i) := by
  obtain ⟨f,hf,hr,hh⟩ := hp
  refine ⟨f,hf,hr,?_⟩
  apply Classical.axiomOfChoice
  intro i
  obtain ⟨P,hP,hi,hs,hg,he⟩ := hh i.val i.property
  obtain ⟨hT,hU,_⟩ := mem_menu (mem_batch.mp i.property).1
  have ht : Large.robust G b ⊆ seen G b := filter_subset _ _
  have hc : colors k q + i.val.1.card + i.val.2.card ≤ k := by
    have hw := hd.fit
    change colors k q + (counts i.val).1 + (counts i.val).2 ≤ k
    rw [(mem_batch.mp i.property).2]
    exact hw.le
  let x := sites n b q
  let V := left i.val.1 i.val.2
  let a : Trial G b k plenty :=
    ⟨i.val.1,i.val.2,hT.trans ht,hU,P,colors k q,hP,hc,plenty_of_batch hm i.property,
      fun _ => patchWeight V (b-1) (theta x b f) (beta x b f),
      fun _ X => (sparseWeight_pos _ _ _ _ _ _ X).le,
      fun _ _ _ => sparseWeight_mono _ _ _ _ (theta_nn _ _ (by have := hd.big;omega) f)
        (beta_nn _ _ f)⟩
  exact ⟨a,rfl,fun _ => rfl,hs,hg,he,hi⟩

#print axioms trials
end Response.Zigzag.Replica.Profile
