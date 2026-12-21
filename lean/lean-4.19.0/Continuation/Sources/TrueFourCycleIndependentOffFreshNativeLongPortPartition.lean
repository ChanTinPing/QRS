module

public import TrueFourCycleIndependentOffFreshPortTrunkRelativeMerge
public import TrueFourCycleIndependentOffFreshNativeLongFamily
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Set
open scoped Classical BigOperators
noncomputable section

/-- Canonical code/port classification of an original marked object
gives disjoint finite fibres. Thus signed summation over the cells
uses exactly the original object once. -/
theorem off_fresh_exact_native_trunk_port_partition {J P Z : Type*}
    (roster : Finset Z) (trunks : Finset J) (ports : J→Finset P) (tag : Z→J×P)
    (hTag : ∀ z∈roster,(tag z).1∈trunks ∧ (tag z).2∈ports (tag z).1) :
    let cells (j : J) (p : P) := roster.filter (fun z=>tag z=(j,p))
    (roster.card:ℝ)=∑ j∈trunks,∑ p∈ports j,((cells j p).card:ℝ) := by
  intro cells
  let unionPort (j : J) := (ports j).biUnion (cells j)
  have hUnion : trunks.biUnion unionPort=roster := by
    ext z
    constructor
    · intro hz
      obtain ⟨j,_,hz⟩ := Finset.mem_biUnion.mp hz
      obtain ⟨p,_,hz⟩ := Finset.mem_biUnion.mp hz
      exact (Finset.mem_filter.mp hz).1
    · intro hz
      obtain ⟨hj,hp⟩ := hTag z hz
      exact Finset.mem_biUnion.mpr ⟨(tag z).1,hj,Finset.mem_biUnion.mpr
        ⟨(tag z).2,hp,Finset.mem_filter.mpr ⟨hz,Prod.eta _ |>.symm⟩⟩⟩
  have hDisTrunk : (↑trunks : Set J).PairwiseDisjoint unionPort := by
    intro i hi j hj hne
    apply Finset.disjoint_left.mpr
    intro z hz hq
    obtain ⟨p,_,hp⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨q,_,hq⟩ := Finset.mem_biUnion.mp hq
    exact hne (congrArg Prod.fst ((Finset.mem_filter.mp hp).2.symm.trans (Finset.mem_filter.mp hq).2))
  have hDisPort (j : J) : (↑(ports j) : Set P).PairwiseDisjoint (cells j) := by
    intro p hp q hq hne
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    exact hne (congrArg Prod.snd ((Finset.mem_filter.mp hz).2.symm.trans (Finset.mem_filter.mp hz').2))
  have hC (j : J) : (unionPort j).card=∑ p∈ports j,(cells j p).card :=
    Finset.card_biUnion (hDisPort j)
  have hNat : roster.card=∑ j∈trunks,∑ p∈ports j,(cells j p).card := by
    rw [←hUnion,Finset.card_biUnion hDisTrunk]
    simp only [hC]
  exact_mod_cast hNat

/-- The nonempty native long fork cell groups 4 same-focus and 2
ordered different-focus real ports. This supplies the exact
relative host-count input to the negative-clock family sum. -/
theorem off_fresh_nonempty_native_long_count_from_ports {J P Z : Type*}
    (roster : Finset Z) (trunks : Finset J) (ports : J→Finset P) (tag : Z→J×P)
    (hTag : ∀ z∈roster,(tag z).1∈trunks ∧ (tag z).2∈ports (tag z).1)
    (j m : ℕ) (h p α β : ℝ) (hh : 0<h) (hp : 0≤p) (hα : 0≤α) (hβ : 0≤β)
    (hTrunk : |(trunks.card:ℝ)-(2:ℝ)^j*h^(j+1)|≤α*((2:ℝ)^j*h^(j+1)))
    (hPorts : ∀ b∈trunks,(ports b).card=6)
    (hPort : ∀ b∈trunks,∀ l∈ports b,
      |((roster.filter (fun z=>tag z=(b,l))).card:ℝ)-p*h^m|≤β*(p*h^m)) :
    |(roster.card:ℝ)-(6*p)*(2:ℝ)^j*h^(j+1+m)|≤
      (α+β+α*β)*((6*p)*(2:ℝ)^j*h^(j+1+m)) := by
  have hN := off_fresh_merge_port_and_trunk_counts trunks ports
    (fun j p=>roster.filter (fun z=>tag z=(j,p))) roster 6
    ((2:ℝ)^j*h^(j+1)) (p*h^m) α β (by positivity) (by positivity) hα hβ hTrunk hPorts hPort
    (off_fresh_exact_native_trunk_port_partition roster trunks ports tag hTag)
  have hEq : (6:ℝ)*((2:ℝ)^j*h^(j+1))*(p*h^m)=(6*p)*(2:ℝ)^j*h^(j+1+m) := by
    rw [pow_add]
    ring
  norm_num only [Nat.cast_ofNat] at hN
  rwa [hEq] at hN

#print axioms off_fresh_exact_native_trunk_port_partition
#print axioms off_fresh_nonempty_native_long_count_from_ports
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
