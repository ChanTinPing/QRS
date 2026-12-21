module

public import ZigzagProfileExact
public import ZigzagPosMomSide
@[expose] public section

open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.Profile
open Tilt Residue FibreRepair
variable {n b k : ℕ} {V : Block n} {P : Finset (Block n)} {f : ℕ → ℕ}

def edgeNumber (b : ℕ) (f : ℕ → ℕ) := ∑ i ∈ Ico 1 b, i.choose 2 * f i

theorem residue_data (hb : 2 ≤ b) (hp : P ∈ parts V b k)
    (hm : ∀ i ∈ Ico 1 b, multiplicity P i = f i) :
    OnResidue P V V.card (b-1) (f (b-1)) (edgeNumber b f) := by
  obtain ⟨hs,_,hv,hd⟩ := mem_filter.mp hp
  have hi (D : Block n) (h : D ∈ P) : D.card ∈ Ico 1 b :=
    (mem_filter.mp (mem_powerset.mp hs h)).2
  refine ⟨rfl,?_,(fun D hD U hU => hd D hD U hU),?_,hm _ (mem_Ico.mpr ⟨by omega,by omega⟩),?_⟩
  · rw [← hv]
    exact fun D hD => subset_biUnion_of_mem id hD
  · intro D hD
    have := (mem_Ico.mp (hi D hD)).2
    omega
  rw [internal_card hp,edgeNumber]
  cases b with
  | zero => omega
  | succ c =>
    exact_mod_cast histogram_sum hi hm (fun i => (i.choose 2:ℝ))

theorem same_counts {Q : Finset (Block n)} {U : Block n}
    (hp : P ∈ parts V b k) (hq : Q ∈ parts U b k)
    (hm : ∀ i ∈ Ico 1 b, multiplicity P i = f i)
    (hm' : ∀ i ∈ Ico 1 b, multiplicity Q i = f i) (i : ℕ) :
    (Witness.classes P i).card = (Witness.classes Q i).card := by
  by_cases hi : i ∈ Ico 1 b
  · exact (hm _ hi).trans (hm' _ hi).symm
  have hz {S : Finset (Block n)} {A : Block n} (h : S ∈ parts A b k) : Witness.classes S i = ∅ := by
    rw [Witness.classes,filter_eq_empty_iff]
    intro D hD he
    apply hi
    rw [← he]
    exact (mem_filter.mp (mem_powerset.mp (mem_filter.mp h).1 hD)).2
  rw [hz hp,hz hq]

#print axioms residue_data
end Response.Zigzag.Replica.Profile
