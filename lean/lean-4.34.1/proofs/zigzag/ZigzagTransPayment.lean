module

public import ZigzagTransTop
@[expose] public section

/-! The entire local defect of a single placement is paid by
two types of small-set occupancy. No uniform bound on the mass
of all dirty labels through an adaptive forcing is required. -/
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

variable {c : ℕ} {Z : Finset (Label n (c+1))}


def payOne (Y : Finset (Label n b)) (s : Label n b) := row Y s + 2*dirty Y s

def trigger (P : Finset (Block n)) (s : Label n b) := 1 ≤ (internal P ∩ inside s.val).card

def difficult (P : Finset (Block n)) (s : Label n b) :=
  2 ≤ (internal P ∩ inside s.val).card ∧ light s.val P b

def localFactor (P : Finset (Block n)) (H : ER.Edges n) (s : Label n b) :=
  (2:ℝ)^((internal P ∩ inside s.val) \ H).card

def chargeOne (P : Finset (Block n)) (H : ER.Edges n) (s : Label n b) :=
  if trigger P s then localFactor P H s else 0

def chargeTwo (P : Finset (Block n)) (H : ER.Edges n) (s : Label n b) :=
  if difficult P s then localFactor P H s else 0

theorem triggered {s : Label n b} (hs : s ∈ activeList Y (internal P \ Zigzag.holes Y)) :
    trigger P s := by
  obtain ⟨e,he,hh⟩ := not_disjoint_iff.mp (mem_filter.mp hs).2
  exact card_pos.mpr ⟨e,mem_inter.mpr ⟨(mem_sdiff.mp hh).1,he⟩⟩

theorem hard (hp : P ∈ parts V (c+1) k) {s : Label n (c+1)}
    (hs : s ∈ extra Z (topFamily P c (Zigzag.holes Z)) (internal P \ Zigzag.holes Z))
    (hd : Disjoint (inside s.val) (Zigzag.holes Z)) :
    difficult P s := by
  obtain ⟨ha,h⟩ := mem_sdiff.mp hs
  refine ⟨?_,Classical.byContradiction fun hl => h (mem_union_right _ (cap_present hp hd hl))⟩
  have et : inside s.val ∩ (internal P \ Zigzag.holes Z) = internal P ∩ inside s.val := by
    ext e
    rw [mem_inter,mem_inter,mem_sdiff]
    exact ⟨fun a => ⟨a.2.1,a.1⟩,fun a => ⟨a.2,a.1,disjoint_left.mp hd a.2⟩⟩
  have a : 1 ≤ (internal P ∩ inside s.val).card := triggered ha
  by_contra! bad
  exact h (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hd,by rw [et]; omega⟩))

theorem local_payment (Y : Finset (Label n b)) (P : Finset (Block n)) (s : Label n b) :
    singlePay ((internal P \ Zigzag.holes Y) ∪ Zigzag.holes Y) s =
      Hazard.prob Y s * localFactor P (Zigzag.holes Y) s := by
  let H := Zigzag.holes Y
  have h : req ((internal P \ H) ∪ H) s = Hazard.free Y s \ internal P := by
    ext; simp only [req,Hazard.free,H,mem_sdiff,mem_union]; tauto
  have e : (internal P ∩ inside s.val) \ H = Hazard.free Y s ∩ internal P := by
    ext; simp only [Hazard.free,H,mem_sdiff,mem_inter]; tauto
  unfold singlePay Hazard.prob localFactor
  rw [h,e,← card_sdiff_add_card_inter (Hazard.free Y s) (internal P),pow_add]
  field_simp

#print axioms local_payment

end Response.Zigzag.Replica.FibreRepair.Transition
end
