module

public import Response.ERLower.QRSColourGram
public import Mathlib.Analysis.Calculus.Deriv.Mul
@[expose] public section

/-! An exact marked-input identity for real colouring stars. This is
the finite (possibly nonuniform) conditional law, not a replacement
of the physical incoming distribution by its unconditioned prior. -/
open scoped Classical BigOperators
open Finset Real
noncomputable section
namespace Response.ERLower.QRSColour

variable {I J A : Type} [Fintype I] [Fintype J] [Fintype A]

def edgeRatio (K p q : ℝ) (P Q : A → ℝ) :=
  (1-dot P Q)/base K p q

def mixedEnergy (K : ℝ) (c p : I → ℝ) (P : I → A → ℝ)
    (w q : J → ℝ) (Q : J → A → ℝ) :=
  ∑ i,∑ j,c i*w j*kernel K (p i) (q j) (P i) (Q j)

theorem entropy_product (x y : ℝ) :
    entropyMass (x*y) = x*entropyMass y+y*entropyMass x := by
  by_cases hx : x=0
  · simp [hx,entropyMass]
  by_cases hy : y=0
  · simp [hy,entropyMass]
  · unfold entropyMass
    rw [log_mul hx hy]
    ring

theorem ratio_annihilates (K q : ℝ) (c p : I → ℝ) (P : I → A → ℝ) (Q : A → ℝ)
    (hc : Balanced c p P) : (∑ i,c i*edgeRatio K (p i) q (P i) Q)=0 := by
  have h (i : I) : c i*edgeRatio K (p i) q (P i) Q =
      c i*(base K (p i) q)⁻¹ -
        ∑ a,Q a*(c i*(base K (p i) q)⁻¹*P i a) := by
    unfold edgeRatio dot
    rw [div_eq_mul_inv,sub_mul,one_mul,mul_sub,Finset.sum_mul,Finset.mul_sum]
    apply congrArg (fun r => c i*(base K (p i) q)⁻¹-r)
    apply sum_congr rfl
    intro a _
    ring
  simp_rw [h,sum_sub_distrib]
  rw [sum_comm]
  simp_rw [←Finset.mul_sum,hc.mass (fun u => (base K u q)⁻¹),
    hc.colour (fun u => (base K u q)⁻¹),mul_zero,sum_const_zero,sub_zero]

theorem marked_insertion (K : ℝ) (c p : I → ℝ) (P : I → A → ℝ)
    (w q L : J → ℝ) (Q : J → A → ℝ) (hb : Balanced c p P) :
    (∑ i,∑ j,c i*w j*entropyMass (L j*edgeRatio K (p i) (q j) (P i) (Q j))) =
      mixedEnergy K c p P (fun j => w j*L j) q Q := by
  unfold mixedEnergy
  simp_rw [entropy_product,mul_add,sum_add_distrib]
  have h₁ (i : I) (j : J) :
      c i*w j*(L j*entropyMass (edgeRatio K (p i) (q j) (P i) (Q j))) =
        c i*(w j*L j)*kernel K (p i) (q j) (P i) (Q j) := by
    unfold kernel edgeRatio
    ring
  have h₂ (i : I) (j : J) :
      c i*w j*(edgeRatio K (p i) (q j) (P i) (Q j)*entropyMass (L j)) =
        w j*entropyMass (L j)*(c i*edgeRatio K (p i) (q j) (P i) (Q j)) := by ring
  simp_rw [h₁,h₂]
  rw [add_eq_left,sum_comm]
  simp_rw [←Finset.mul_sum,ratio_annihilates K _ c p P _ hb,mul_zero,sum_const_zero]

/-! Physical interpretation of a marked input. The old random word is
read only through its actual set of missing colours; an incoming
wildcard does not fill any colour. -/
def afterLetter (M : Finset A) : Option A → Finset A
  | none => M
  | some a => M.erase a

def compatibility (M : Finset A) : ℝ := if M.Nonempty then 1 else 0

def uniqueMissing (M : Finset A) (a : A) : ℝ := if M={a} then 1 else 0

omit [Fintype A] in
theorem finite_missing_port (M : Finset A) (a : A) :
    compatibility (afterLetter M (some a)) = compatibility M-uniqueMissing M a := by
  by_cases hm : M={a}
  · subst M
    simp [afterLetter,compatibility,uniqueMissing]
  · by_cases h : M.Nonempty
    · have hn : (M.erase a).Nonempty := by
        by_contra h0
        obtain ⟨x,hx⟩ := h
        have all (y : A) (hy : y∈M) : y=a := by
          by_contra hne
          exact h0 ⟨y,mem_erase.mpr ⟨hne,hy⟩⟩
        have ha : a∈M := all x hx ▸ hx
        apply hm
        ext y
        simp only [mem_singleton]
        exact ⟨all y,fun hy => hy ▸ ha⟩
      simp [afterLetter,compatibility,uniqueMissing,hm,h,hn]
    · have he : M=∅ := not_nonempty_iff_eq_empty.mp h
      subst M
      simp [afterLetter,compatibility,uniqueMissing]

def starMass (w : J → ℝ) (M : J → Finset A) :=
  ∑ j,w j*compatibility (M j)

def singleMass (w : J → ℝ) (M : J → Finset A) (a : A) :=
  ∑ j,w j*uniqueMissing (M j) a

def outgoing (w : J → ℝ) (M : J → Finset A) (a : A) :=
  singleMass w M a/starMass w M

def expandedStar (w : J → ℝ) (M : J → Finset A) (P : A → ℝ) :=
  ∑ j,w j*((1-∑ a,P a)*compatibility (afterLetter (M j) none) +
    ∑ a,P a*compatibility (afterLetter (M j) (some a)))

omit [Fintype A] in
theorem singleton_mass_le (w : J → ℝ) (M : J → Finset A) (hw : ∀ j,0≤w j) (a : A) :
    0≤singleMass w M a ∧ singleMass w M a≤starMass w M := by
  unfold singleMass starMass
  constructor
  · refine sum_nonneg fun j _ => mul_nonneg (hw j) ?_
    unfold uniqueMissing
    split <;> norm_num
  · refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hw j)
    by_cases h : M j={a}
    · simp [uniqueMissing,compatibility,h]
    · simp only [uniqueMissing,h,ite_false,compatibility]
      split <;> norm_num

theorem physical_star_factor (w : J → ℝ) (M : J → Finset A) (hw : ∀ j,0≤w j)
    (P : A → ℝ) : expandedStar w M P = starMass w M*(1-dot P (outgoing w M)) := by
  have he (j : J) :
      (1-∑ a,P a)*compatibility (afterLetter (M j) none) +
        (∑ a,P a*compatibility (afterLetter (M j) (some a))) =
      compatibility (M j)-∑ a,P a*uniqueMissing (M j) a := by
    rw [show afterLetter (M j) none = M j from rfl]
    simp_rw [finite_missing_port,mul_sub,sum_sub_distrib,←Finset.sum_mul,sub_mul,one_mul]
    ring
  have H : expandedStar w M P = starMass w M - ∑ a,P a*singleMass w M a := by
    unfold expandedStar starMass singleMass
    simp_rw [he,mul_sub,sum_sub_distrib,Finset.mul_sum]
    apply congrArg (fun r => (∑ j,w j*compatibility (M j))-r)
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro j _
    ring
  rw [H]
  by_cases hz : starMass w M=0
  · have hz' (a : A) : singleMass w M a=0 := by
      have ha := singleton_mass_le w M hw a
      exact le_antisymm (ha.2.trans hz.le) ha.1
    simp [hz,hz']
  · unfold dot outgoing
    rw [mul_sub,mul_one,Finset.mul_sum]
    apply congrArg (fun r => starMass w M-r)
    apply sum_congr rfl
    intro a _
    field_simp

/-! Independent ordered finite input sites: mark a single site after
differentiating. No differentiability of the readout K is required. -/
theorem finite_iid_mark_derivative {S : Type} [Fintype S] (v h : I → ℝ)
    (K : (S → I) → ℝ) :
    HasDerivAt (fun t : ℝ => ∑ x : S → I,(∏ s : S,(v (x s)+t*h (x s)))*K x)
      (∑ x : S → I, (∑ s : S,(∏ u∈(univ : Finset S).erase s,v (x u))*h (x s))*K x) 0 := by
  apply HasDerivAt.fun_sum
  intro x _
  apply HasDerivAt.mul_const
  have hadd (s : S) : HasDerivAt (fun t : ℝ => v (x s)+t*h (x s)) (h (x s)) 0 := by
    simpa only [id_eq,one_mul] using (((hasDerivAt_id (0:ℝ)).mul_const (h (x s))).const_add (v (x s)))
  simpa only [zero_mul,add_zero,smul_eq_mul] using
    HasDerivAt.fun_finsetProd (u:=(univ : Finset S)) (fun s _ => hadd s)

end Response.ERLower.QRSColour

#print axioms Response.ERLower.QRSColour.marked_insertion
#print axioms Response.ERLower.QRSColour.physical_star_factor
#print axioms Response.ERLower.QRSColour.finite_iid_mark_derivative