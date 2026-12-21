module

public import Response.QRS.Gram.Reachable
@[expose] public section

/-!
# The observable Gram tests require geometry only on reachable outputs

Pair is the two-record log test, Four is the common four-column
calibration test on the pullback. OutputFour uses the actual transformed
prior, posterior and relative conditional weights.
-/
noncomputable section
namespace Response.QRS.Gram.Probe
open Matrix Real Finset Filter Topology Scale

variable {I J ι : Type} [Fintype I] [Fintype J] [Fintype ι]
variable {A P : Matrix I I ℝ} {C : Matrix J J ℝ} {M : Matrix J I ℝ}
variable {x : I → ℝ} {p : ι → I → ℝ} {K : ℝ}

def OutputFour (C : Matrix J J ℝ) (M : Matrix J I ℝ) (x : I → ℝ) : Prop :=
  ∀ (p : Fin 4 → I → ℝ) (a b : Fin 4 → ℝ),
    experiment x p a → experiment x p b →
    0 ≤ price C (update M x) (update M ∘ p) (weights M x p (a-b))

theorem survives (mm : ∀ j i, 0 ≤ M j i) (px : 0 < q (Mᵀ*C*M) x)
    (y : I → ℝ) (hy : ∀ i, 0 < y i) : 0 < retained M y := by
  have hh : 0 ≤ retained M y :=
    sum_nonneg fun j _ => sum_nonneg fun k _ => mul_nonneg (mm j k) (hy k).le
  rcases hh.eq_or_lt with he|he
  · have hz := killed mm (fun k => (hy k).le) he.symm
    have hm : M = 0 := by
      ext j i
      have heq : (∑ k, M j k * y k) = 0 := congrFun hz j
      have ht := (sum_eq_zero_iff_of_nonneg
        (fun k _ => mul_nonneg (mm j k) (hy k).le)).mp heq i (mem_univ _)
      exact (mul_eq_zero.mp ht).resolve_right (hy i).ne'
    simp [hm,q] at px
  · exact he

theorem output_four_iff (mm : ∀ j i, 0 ≤ M j i) (px : 0 < q (Mᵀ*C*M) x)
    (xp : law x) : OutputFour C M x ↔ Four (Mᵀ*C*M) x := by
  unfold OutputFour Four
  refine forall_congr' fun p => forall_congr' fun a => forall_congr' fun b =>
    forall_congr' fun h => forall_congr' fun k => ?_
  rw [insertion_price (h.balance k) C (prior_alive mm xp px)
    (fun i => survives mm px _ (h.1 i).1)]

theorem output_pair_iff (k : C.IsHermitian) (mm : ∀ j i, 0 ≤ M j i) (px : 0 < q (Mᵀ*C*M) x)
    (xp : law x) (hp : ∀ y, law y → 0 ≤ q (Mᵀ*C*M) y) :
    Pair (Mᵀ*C*M) x ↔ OutputFour C M x :=
  (pair_iff_four (congr_pull k M) px xp hp).trans (output_four_iff mm px xp).symm

theorem OutputFour.guard (k : C.IsHermitian) (mm : ∀ j i, 0 ≤ M j i)
    (px : 0 < q (Mᵀ*C*M) x) (xp : law x) (h : OutputFour C M x) :
    Guard (Mᵀ*C*M) (normal (Mᵀ*C*M) x) :=
  ((output_four_iff mm px xp).mp h).guard (congr_pull k M) px xp

theorem trials_pull [DecidableEq I] (mm : ∀ j i, 0 ≤ M j i) (px : 0 < q (Mᵀ*C*M) x)
    (xp : law x) : Trials A C M x K ↔ Trials A (Mᵀ*C*M) 1 x K := by
  unfold Trials
  refine forall_congr' fun ι => forall_congr' fun _ => forall_congr' fun p =>
    forall_congr' fun a => forall_congr' fun b => forall_congr' fun h =>
    forall_congr' fun k => ?_
  have hx (y : I → ℝ) (hy : law y) : 0 < retained (1 : Matrix I I ℝ) y := by
    simp [retained,hy.2]
  rw [insertion_price (k.balance h) C (prior_alive mm xp px)
    (fun i => survives mm px _ (h.1 i).1),
    insertion_price (k.balance h) (Mᵀ*C*M) (hx _ xp) (fun i => hx _ (h.1 i)),
    transpose_one,one_mul,mul_one]

theorem step_pull [DecidableEq I] {r : ℝ} :
    Step A (Mᵀ*C*M) 1 r ↔ Step A C M r := by
  exact ⟨fun h => ⟨h.pos,by simpa using h.order⟩,fun h => ⟨h.pos,by simpa using h.order⟩⟩

theorem OutputFour.iff_step (a : A.IsHermitian) (k : C.IsHermitian) (mm : ∀ j i, 0 ≤ M j i)
    (hx : 0 < q A x) (px : 0 < q (Mᵀ*C*M) x) (pn : ∃ z, q (Mᵀ*C*M) z < 0)
    (xp : law x) (ha : ∀ y, law y → 0 ≤ q A y) (h : OutputFour C M x) :
    (∃ K, Trials A C M x K) ↔ ∃ r, Step A C M r := by
  classical
  have g := h.guard k mm px xp
  have p₁ : 0 < q ((1 : Matrix I I ℝ)ᵀ*(Mᵀ*C*M)*1) x := by simpa using px
  have p₂ : ∃ z, q ((1 : Matrix I I ℝ)ᵀ*(Mᵀ*C*M)*1) z < 0 := by simpa using pn
  have m : ∀ i j, 0 ≤ (1 : Matrix I I ℝ) i j := by
    intro i j
    rw [Matrix.one_apply]
    split <;> norm_num
  exact (exists_congr fun _ => trials_pull mm px xp).trans
    ((trials_iff_step a (congr_pull k M) g m hx p₁ p₂ xp ha).trans
      (exists_congr fun _ => step_pull))

/-- A single four-column positivity test scheme at x and any finite
comparison at x imply a comparison with factor one at every other
strictly positive prior. Only the input diagonal test at y remains. -/
theorem OutputFour.contracts (a : A.IsHermitian) (k : C.IsHermitian) (mm : ∀ j i, 0 ≤ M j i)
    (hx : 0 < q A x) (px : 0 < q (Mᵀ*C*M) x) (pn : ∃ z, q (Mᵀ*C*M) z < 0)
    (xp : law x) (ha : ∀ y, law y → 0 ≤ q A y)
    (h : OutputFour C M x) (t : Trials A C M x K)
    {y : I → ℝ} (yp : law y) (hy : 0 < q A y) : Trials A C M y 1 := by
  classical
  have g := h.guard k mm px xp
  obtain ⟨r,h₀⟩ := (h.iff_step a k mm hx px pn xp ha).mp ⟨K,t⟩
  have hr := step_pull.mpr h₀
  have m : ∀ i j, 0 ≤ (1 : Matrix I I ℝ) i j := by
    intro i j
    rw [Matrix.one_apply]
    split <;> norm_num
  have hp := h₀.order.dotProduct_mulVec_nonneg y
  rw [star_trivial,sub_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,
    smul_eq_mul,sub_nonneg] at hp
  have py : 0 < q (Mᵀ*C*M) y := (mul_pos hr.pos hy).trans_le hp
  exact (trials_pull mm py yp).mpr (from_step hr g m hy yp ha)

/-- Positive columns. The output orientation now uses the actual
transformed anchor Mx instead of any ambient guard vector. -/
def RawAt (A : Matrix I I ℝ) (C : Matrix J J ℝ) (M : Matrix J I ℝ) (x : I → ℝ)
    (K : ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (p : ι → I → ℝ) (c : ι → ℝ), (∑ i, c i) = 0 →
    (∀ i j, 0 < p i j) → (∀ i, 0 < form A (p i) (p i)) →
    (∀ i, 0 < form C (M *ᵥ p i) (M *ᵥ x)) →
    energy (logCost (form C)) c (fun i => M *ᵥ p i) ≤ K * energy (logCost (form A)) c p

theorem raw_pull [DecidableEq I] (px : 0 < q (Mᵀ*C*M) x) :
    RawAt A C M x K ↔ Raw A (Mᵀ*C*M) 1 (normal (Mᵀ*C*M) x) K := by
  have hp (p z : I → ℝ) : form C (M *ᵥ p) (M *ᵥ z) = form (Mᵀ*C*M) p z := by
    rw [pull_form (B:=Mᵀ*C*M) (r:=1) (by rw [one_smul]),one_mul]
  have h₀ (p : I → ℝ) : 0 < p ⬝ᵥ normal (Mᵀ*C*M) x ↔ 0 < form (Mᵀ*C*M) p x := by
    rw [normal,mulVec_smul,dotProduct_smul,smul_eq_mul,
      mul_pos_iff_of_pos_left (inv_pos.mpr (sqrt_pos.mpr px))]
    rfl
  simp only [RawAt,Raw,one_mulVec,h₀,energy,cross,logCost,hp]

theorem Pair.iff_step (a : A.IsHermitian) (k : C.IsHermitian) (hx : 0 < q A x)
    (px : 0 < q (Mᵀ*C*M) x) (pn : ∃ z, q (Mᵀ*C*M) z < 0)
    (xp : ∀ i, 0 < x i) (h : Pair (Mᵀ*C*M) x) :
    (∃ K, RawAt A C M x K) ↔ ∃ r, Step A C M r := by
  classical
  have g := normal_of_pair (congr_pull k M) px xp h
  have p₁ : 0 < q ((1 : Matrix I I ℝ)ᵀ*(Mᵀ*C*M)*1) x := by simpa using px
  have p₂ : ∃ z, q ((1 : Matrix I I ℝ)ᵀ*(Mᵀ*C*M)*1) z < 0 := by simpa using pn
  have hs : 0 < ((1 : Matrix I I ℝ) *ᵥ x) ⬝ᵥ normal (Mᵀ*C*M) x := by
    rw [one_mulVec,normal,mulVec_smul,dotProduct_smul,smul_eq_mul]
    exact mul_pos (inv_pos.mpr (sqrt_pos.mpr px)) px
  exact (exists_congr fun _ => raw_pull px).trans
    ((raw_iff_step a (congr_pull k M) g hx p₁ p₂ hs xp).trans (exists_congr fun _ => step_pull))

end Response.QRS.Gram.Probe
#print axioms Response.QRS.Gram.Probe.output_pair_iff
#print axioms Response.QRS.Gram.Probe.Pair.iff_step
#print axioms Response.QRS.Gram.Probe.OutputFour.iff_step
#print axioms Response.QRS.Gram.Probe.OutputFour.contracts
