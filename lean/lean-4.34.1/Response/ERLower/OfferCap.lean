module

public import Response.ERLower.PaidDrift
public import Response.ERLower.SingleWindow
public import Response.ERLower.PairingRatio
@[expose] public section

/-! For a bounded block, the likelihood of actual ordered hole
coordinates is bounded using positive supply, never graph cardinality. -/
open Real Finset Equiv Fintype Response.ER Response.ER.Probe Response.ER.Pins
open scoped Classical
noncomputable section
namespace Response.ERLower
open Response.SATGraph Pairing

variable {W A I S U : Type} [Fintype W] [Fintype A] [Fintype I] [Nonempty I] [Fintype S] [Fintype U]
variable {rev : A → A} {w : S → A} {k L : ℕ}

theorem attachment_lower_count (P : Pairing rev w) (v : Fin k → A)
    (h : ∀ a,L+k≤P.stock a) :
    L^k≤card (Attachment P v) := by
  have hsum := PairingOrbit.total_labels (rev ∘ v)
  change (∑ a,demand rev v a)=card (Fin k) at hsum
  rw [Fintype.card_fin] at hsum
  have hpow : L^k=∏ a,L^(demand rev v a) := by rw [Finset.prod_pow_eq_pow_sum,hsum]
  rw [Pairing.card_attachment,hpow]
  apply Finset.prod_le_prod
  intro a _
  have ha : demand rev v a≤k := by
    unfold demand Requests
    exact (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin k)
  refine (Nat.pow_le_pow_left (show L≤P.stock a+1-demand rev v a from by have := h a; omega) _).trans ?_
  exact Nat.pow_sub_le_descFactorial _ _

private theorem injective_uniform_mass {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X]
    (f : X → Y) (hf : Function.Injective f) (y : Y) :
    (push (uniform X) f).w y≤(card X:ℝ)⁻¹ := by
  change (∑ x : X,(card X:ℝ)⁻¹*(if f x=y then 1 else 0))≤_
  simp only [← mul_sum,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have h : (univ.filter fun x : X => f x=y).card≤1 := Finset.card_le_one.mpr (fun x hx z hz =>
    hf ((mem_filter.mp hx).2.trans (mem_filter.mp hz).2.symm))
  exact (mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by positivity)).trans_eq (mul_one _)

omit [Fintype W] in
theorem real_offer_bound (T : Tables A I S) (words : W → S → A) (z : W)
    (P : Pairing rev (words z)) (hT : T.Exact P) (v : Fin k → A)
    (hl : 0<L) (h : ∀ a,L+k≤P.stock a) (y : Fin k → I) :
    (T.kernel words (rev ∘ v) z).w y≤(uniform (Fin k → I)).w y*((card I:ℝ)/L)^k := by
  let E := T.realise P hT v
  have hh := attachment_lower_count (L:=L) P v h
  have hNN : Nonempty {u // T.accepted (rev ∘ v) (words z) u} := by
    apply Fintype.card_pos_iff.mp
    rw [Fintype.card_congr E]
    exact (Nat.pow_pos hl).trans_le hh
  have hK : T.kernel words (rev ∘ v) z =
      push (uniform {u // T.accepted (rev ∘ v) (words z) u}) Subtype.val := by
    unfold Tables.kernel
    apply law_ext
    intro f
    rw [avg_push]
    exact after_event _ _ (T.offer_value words z (rev ∘ v)) f
  rw [hK]
  refine (injective_uniform_mass Subtype.val Subtype.val_injective y).trans ?_
  rw [Fintype.card_congr E]
  have hL : (0:ℝ)<L := by exact_mod_cast hl
  have hI : (0:ℝ)<card I := by exact_mod_cast (Fintype.card_pos (α:=I))
  have hN : (L:ℝ)^k≤card (Attachment P v) := by exact_mod_cast hh
  refine (inv_anti₀ (pow_pos hL _) hN).trans_eq ?_
  simp only [Probe.uniform,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,div_pow]
  field_simp

variable (T : Tables A I S) (words : W → S → A) (P : ∀ z,Pairing rev (words z))
    (hT : ∀ z,T.Exact (P z)) (r : Probe.Law U) (v : U → Fin k → A)
    (hl : 0<L) (h : ∀ z a,L+k≤(P z).stock a)

def actualOffer (z : W) : Probe.Law (Fin k → I) :=
  mix r (fun u => T.kernel words (rev ∘ v u) z)

include P hT hl h in
theorem actual_offer_cap (y : Fin k → I) (z : W) :
    (actualOffer (rev:=rev) T words r v z).w y≤
      (uniform (Fin k → I)).w y*((card I:ℝ)/L)^k := by
  change avg r (fun u => (T.kernel words (rev ∘ v u) z).w y)≤_
  exact (Probe.mono r (fun u => real_offer_bound T words z (P z) (hT z) (v u) hl (h z) y)).trans_eq
    (avg_const _ _)

variable {D : ℝ} {G J : Type} [Fintype G] [Fintype J] {pinLaw : Probe.Law J}
  {μ : Probe.Law G} {x : G → Query W} {p : J → Query W}

theorem drift_actual_offer (hcover : Covers pinLaw p μ x D) (q : Probe.Law W) (N : ℕ) {ε : ℝ} (he : 0≤ε) :
    let ν := uniform (Fin k → I)
    let C := ((card I:ℝ)/L)^k
    let hC : 0<C := by
      have hL : (0:ℝ)<L := by exact_mod_cast hl
      exact pow_pos (div_pos (by exact_mod_cast (Fintype.card_pos (α:=I))) hL) _
    let hν : ∀ y,0<ν.w y := fun _ => by unfold ν Probe.uniform; positivity
    4*ε^3*scan pinLaw p (fun q' =>
      reportDrift (actualOffer (rev:=rev) T words r v) ν hC hν
        (actual_offer_cap T words P hT r v hl h) q' μ x) N q ≤
      C*(D+3*N*ε^4) :=
  report_drift_after_pins _ _ _ _ _ hcover q N he

end Response.ERLower

#print axioms Response.ERLower.real_offer_bound
#print axioms Response.ERLower.drift_actual_offer
