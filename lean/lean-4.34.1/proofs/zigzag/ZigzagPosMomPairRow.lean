module

public import ZigzagPosMomLong
@[expose] public section

/-! Row-by-row second moment, including the near-diagonal region.
The cut and the screen are shared by all placements. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue

namespace CountGate
open Slots

def sparseTotal (x b : ℕ) (r ε : ℝ) := (tail x b r+2*ε)*(exp ε*(1+ε))

def Short {x : ℕ} (b k f : ℕ) (P Q : Finset (Block x)) (r ε : ℝ) : Prop :=
  ∀ Ω : Finset (Perm x),
    (∀ σ ∈ Ω, 4*b*(b*(topMatches univ (topBlocks P b) (topBlocks Q b) σ).card) ≤ x) →
    (∀ σ ∈ Ω, cellOccupancy ((remainingCells univ P Q b σ).filter
      (fun c => 4*b < 5*(cellVertices c).card)) ≤ x/(4*b)) →
    (∑ σ ∈ Ω, cutPair b k P (rename σ.symm Q) (rawTilt x f) r /
      (highGraphSingleBenchmark x k b f)^2)/(x.factorial:ℝ) ≤ sparseTotal x b r ε

variable {n x b k f g m : ℕ} {P Q : Finset (Block x)} {D r z κ ε : ℝ}

set_option maxHeartbeats 1600000 in
theorem pair_row {V : Block n} {h : V.card = x} {upper : Bool}
    (p : Witness.Shape P b g) (q : Witness.Shape Q b g) (qf : (internal Q).card = f)
    (pr : Witness.Profile P b upper) (sz : Witness.points P = x)
    (eq : ∀ i, (Witness.classes P i).card = (Witness.classes Q i).card)
    (w : Witness.SlotScale b m D) (wide : Witness.Wide b x)
    (room : 4*(b:ℝ)*(2*D^5*b+1) ≤ x/2)
    (a : Absent h b k f P ε) (cheap : Short b k f P Q r ε)
    (heavy : excess x b k f z κ ε * Witness.largeBound P b 0 D 0 ≤ ε) :
    (∑ σ : Perm x, innerCost b k f g m D z κ r P (rename σ.symm Q))/(x.factorial:ℝ) ≤
      sparseTotal x b r ε+ε := by
  have hb : 0 < b := by have := w.short; have := w.mpos;omega
  have bp := a.positive
  let R (σ : Perm x) := rename σ.symm Q
  let W (σ : Perm x) := innerCost b k f g m D z κ r P (R σ)
  let sep (σ : Perm x) := Witness.Separated P (R σ) m D
  let low (σ : Perm x) := 16*(b:ℝ)*(Witness.shared P (R σ)).card < x
  let T := (univ : Finset (Perm x)).filter sep
  let U := T.filter low
  let L := T.filter (fun σ => ¬low σ)
  have split : (∑ σ, W σ) = (∑ σ ∈ U, W σ)+(∑ σ ∈ L, W σ) := by
    rw [show (∑ σ ∈ U, W σ)+(∑ σ ∈ L, W σ) = ∑ σ ∈ T, W σ from
      sum_filter_add_sum_filter_not T low W]
    symm
    refine sum_subset (filter_subset _ _) ?_
    intro σ hσ hn
    have ns : ¬sep σ := fun e => hn (mem_filter.mpr ⟨hσ,e⟩)
    exact incompatible hb bp p (q.moved σ.symm) w.mpos ns z κ r
  have one (σ : Perm x) (hs : σ ∈ U) := sparse_tests p q σ
    (mem_filter.mp (mem_filter.mp hs).1).2 (by have := w.short;omega) hb room (mem_filter.mp hs).2.le
  have short : (∑ σ ∈ U, W σ)/(x.factorial:ℝ) ≤ sparseTotal x b r ε := by
    refine le_trans ?_ (cheap U (fun σ hs => (one σ hs).1) (fun σ hs => (one σ hs).2))
    exact div_le_div_of_nonneg_right (sum_le_sum fun σ _ => sparse_bound hb bp g m D z κ r P (R σ))
      (by positivity)
  have long : (∑ σ ∈ L, W σ)/(x.factorial:ℝ) ≤ ε := by
    have full : (univ : Block x).card = Witness.points P := by rw [sz,card_univ,Fintype.card_fin]
    have t := Witness.large_sum (U:=(univ : Block x)) (V:=(univ : Block x)) (H:=0)
      p q w pr (by rw [sz];exact wide) (fun _ _ => subset_univ _) (fun _ _ => subset_univ _)
      full full eq L (fun _ hs => (mem_filter.mp (mem_filter.mp hs).1).2)
      (fun _ hs => by rw [sz];exact le_of_not_gt (mem_filter.mp hs).2)
      (fun _ => 1) (fun _ _ => by simp [Witness.surcharge])
    simp only [one_mul,sdiff_self,show (⊥ : Block x) = ∅ by rfl,card_empty,Nat.cast_zero,card_univ,Fintype.card_fin] at t
    have nn : 0 ≤ excess x b k f z κ ε := by unfold excess cutoff; positivity
    refine le_trans ?_ heavy
    apply (div_le_iff₀ (by positivity)).mpr
    refine le_trans (sum_le_sum (fun σ _ => long_bound a hb
      ((internal_rename_card _ σ.symm q.dis).trans qf) g m D z κ r)) ?_
    rw [← mul_sum,mul_assoc,mul_comm (Witness.largeBound ..)]
    exact mul_le_mul_of_nonneg_left t nn
  change (∑ σ, W σ)/(x.factorial:ℝ) ≤ _
  rw [split,add_div]
  exact add_le_add short long

#print axioms pair_row
end CountGate

end Response.Zigzag.Replica.FibreRepair
