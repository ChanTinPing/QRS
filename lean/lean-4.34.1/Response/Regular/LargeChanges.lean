module

public import Response.Regular.ChangesCertificate
@[expose] public section

open Finset Real Response.ER.Warning
open scoped Classical
noncomputable section
namespace Response.Regular
variable {Ω S V C : Type} {d : ℕ} [LinearOrder C] [Fintype C] [Fintype V] [DecidableEq V]

def eventWeight (t : Finset Ω) (μ : Ω → ℝ) (P : Ω → Prop) :=
  ∑ ω ∈ t, if P ω then μ ω else 0

theorem event_cover {I : Type} {t : Finset Ω} {μ : Ω → ℝ} {P : Ω → Prop}
    (nn : ∀ ω ∈ t, 0 ≤ μ ω) (s : Finset I) (Q : I → Ω → Prop)
    (h : ∀ ω ∈ t, P ω → ∃ i ∈ s, Q i ω) {f : I → ℝ}
    (cost : ∀ i ∈ s, eventWeight t μ (Q i) ≤ f i) :
    eventWeight t μ P ≤ ∑ i ∈ s, f i := by
  refine le_trans ?_ (sum_le_sum cost)
  unfold eventWeight
  rw [sum_comm (s:=s)]
  refine sum_le_sum fun ω hw => ?_
  have l (i : I) : 0 ≤ if Q i ω then μ ω else 0 := by split <;> first | exact nn ω hw | exact le_rfl
  split
  next p =>
    obtain ⟨i,hi,qi⟩ := h ω hw p
    exact (ite_eq_left qi).symm.trans_le (single_le_sum (f:=fun j => if Q j ω then μ ω else 0)
      (fun i _ => l i) hi)
  next => exact sum_nonneg fun i _ => l i

def recordsEvent (G : Ω → Net S V) (T : Ω → V × Fin d ≃ S)
    (m : Ω → S → Option C) (h : Ω → V → Option C) (U : Finset V) (a b : ↥U → C)
    (F : Finset (Proposal (↥U) d)) (ω : Ω) :=
  SupportData (G ω) (m ω) (h ω) Subtype.val (localSlots (T ω) U) a b ∧
    recorded (G ω) (m ω) (localSlots (T ω) U) a b = F

theorem large_changes {G : Ω → Net S V} {m : Ω → S → Option C} {h : Ω → V → Option C}
    (T : Ω → V × Fin d ≃ S) {t : Finset Ω} {μ : Ω → ℝ}
    (nn : ∀ ω ∈ t, 0 ≤ μ ω)
    (ht : ∀ ω ∈ t, ∀ p, (G ω).src (T ω p) = p.1)
    (valid : ∀ ω ∈ t, (G ω).Valid (m ω) (h ω))
    {A B w δ J : ℝ} (ha : 0 < A) (hn : 0 < (Fintype.card V:ℝ))
    (hb : 0 ≤ B) (hw : 0 < w) (hj : 0 ≤ J)
    (hk : 1 ≤ (Fintype.card C:ℝ)) (hv : 6 * δ * A ≤ 1/2)
    (site : B*(Fintype.card C:ℝ)^3 ≤ A)
    (edge : 2 * w * d^2 * Fintype.card V ≤ A * Fintype.card C * log (Fintype.card C))
    (large : 32*exp 2*A^2 ≤ log (Fintype.card C))
    (cost : ∀ (U : Finset V) (a b : ↥U → C) (F : Finset (Proposal (↥U) d)),
      eventWeight t μ (recordsEvent G T m h U a b F) ≤ J * (B^U.card * w^F.card))
    (r : ℕ) :
    eventWeight t μ (fun ω => ¬ NoLargeChanges (G ω) (m ω) (h ω) (Fintype.card C) δ r)
      ≤ J * ((1/2:ℝ)^r * 2) := by
  have tail := support_tail (univ : Finset V) C r d ha hb hw (zero_lt_one.trans_le hk)
    site (by simpa only [card_univ] using edge) large
  rw [card_univ] at tail
  refine le_trans ?_ (mul_le_mul_of_nonneg_left tail hj)
  let L := log (Fintype.card C)/2
  let R := recordsEvent G T m h
  let P := fun U : Finset V => fun ω => ∃ a ∈ lightCentres (↥U) C d w L,
    ∃ b, ∃ F ∈ coveredProposals a b d, R U a b F ω
  rw [mul_sum]
  refine event_cover nn _ (fun s ω => ∃ U ∈ univ.powersetCard (r+s), P U ω) ?_ ?_
  · intro ω hω bad
    obtain ⟨s,hs,U,hU,a,ha',b,D,hF⟩ :=
      changes_certificate (T ω) (ht ω hω) (valid ω hω) ha hn hk hv edge bad
    exact ⟨s,hs,U,hU,a,ha',b,_,hF,D,rfl⟩
  intro s _
  rw [mul_sum]
  refine event_cover nn _ P (fun _ _ e => e) ?_
  intro U _
  unfold supportWeight
  rw [Fintype.card_coe,mul_sum,mul_sum]
  refine event_cover nn _ (fun a ω => ∃ b, ∃ F ∈ coveredProposals a b d, R U a b F ω)
    (fun _ _ e => e) ?_
  intro a _
  rw [mul_sum,mul_sum]
  refine event_cover nn _ (fun b ω => ∃ F ∈ coveredProposals a b d, R U a b F ω) ?_ ?_
  · rintro ω _ ⟨b,e⟩
    exact ⟨b,mem_univ _,e⟩
  intro b _
  rw [mul_sum,mul_sum]
  exact event_cover nn _ (R U a b) (fun _ _ e => e) (fun F _ => cost U a b F)

end Response.Regular
