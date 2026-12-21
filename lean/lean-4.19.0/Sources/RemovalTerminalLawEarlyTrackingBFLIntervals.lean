module

public import RemovalTerminalLawEarlyTrackingBFLSpan
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants

/-- To check all rooted subextension densities, it is enough to be able
to enlarge every proper subextension by a nonempty batch whose incremental
density is at least the full density. This is the maximal-counterexample
step of the BFL interval proof, without division or conditioning. -/
theorem rooted_balance_of_batch_additions {V : Type*} [DecidableEq V]
    (U : Finset V) (edges : Finset V→ℕ)
    (hex : ∀ C⊆U, C≠U → ∃ D, C⊆D ∧ D⊆U ∧ C.card<D.card ∧
       U.card*edges D+edges U*C.card ≥ U.card*edges C+edges U*D.card) :
    ∀ C⊆U,U.card*edges C≤edges U*C.card := by
  classical
  let bad := U.powerset.filter (fun C => edges U*C.card < U.card*edges C)
  intro C hC
  by_contra h'
  have HC : C∈bad := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hC,lt_of_not_ge h'⟩
  obtain ⟨s,hs,hmax⟩ := Finset.exists_max_image bad (fun x => x.card) ⟨C,HC⟩
  obtain ⟨hsU,hsbad⟩ := Finset.mem_filter.mp hs
  have hsu : s⊆U := Finset.mem_powerset.mp hsU
  have hs' : s≠U := by
    intro hh
    subst s
    exact Nat.lt_irrefl _ (by simpa only [Nat.mul_comm] using hsbad)
  obtain ⟨D,_,hD,hcard,hgain⟩ := hex s hsu hs'
  have hbad : edges U*D.card<U.card*edges D := by omega
  have HD : D∈bad := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hD,hbad⟩
  exact (Nat.not_lt_of_ge (hmax _ HD)) hcard

/-- For the zero-escape outer backward state there are 3M−3 unrooted
labels and the full excess is three edges. A short batch can pay one
excess; any batch can pay three. -/
theorem bfl_noescape_batch_arithmetic (M r loss : ℕ) (hM : 3≤M)
    (hr : r≤3*M-3)
    (hl : (r≤M-1 ∧ 2*r+1≤loss) ∨ 2*r+3≤loss) :
    (2*(3*M-3)+3)*r ≤ (3*M-3)*loss := by
  let m := 3*M-3
  change (2*m+3)*r≤m*loss
  have hm : m=3*(M-1) := by dsimp [m]; omega
  rcases hl with ⟨hsmall,hl⟩|hl
  · have h3 : 3*r≤m := by omega
    have he : (2*m+3)*r=2*m*r+3*r := by ring
    have he' : m*(2*r+1)=2*m*r+m := by ring
    rw [he]
    refine (Nat.add_le_add_left h3 _).trans ?_
    rw [←he']
    exact Nat.mul_le_mul_left _ hl
  · have h3 : 3*r≤3*m := Nat.mul_le_mul_left _ hr
    have he : (2*m+3)*r=2*m*r+3*r := by ring
    have he' : m*(2*r+3)=2*m*r+3*m := by ring
    rw [he]
    refine (Nat.add_le_add_left h3 _).trans ?_
    rw [←he']
    exact Nat.mul_le_mul_left _ hl


/-- If every new label brings two distinct tested incoming edges, and
there are separately some edges into selected labels with a newly added
tail, the gains are completely disjoint by their larger endpoint. -/
theorem bfl_gap_incoming_gain (E : Finset Edge) (C F : Finset ℕ)
    (par : ℕ→ℕ) (bonus : Finset Edge) (hdis : Disjoint C F)
    (hpar : ∀ v∈F, par v≠v-1)
    (hChain : ∀ v∈F, (v-1,v)∈E ∧ v-1∈C∪F)
    (hOld : ∀ v∈F, (par v,v)∈E ∧ par v∈C∪F)
    (hBonus : ∀ e∈bonus, e∈E ∧ e.1∈F ∧ e.2∈C) :
    (selectedInside C E).card+2*F.card+bonus.card ≤ (selectedInside (C∪F) E).card := by
  classical
  let A := F.image (fun v => (v-1,v))
  let B := F.image (fun v => (par v,v))
  let Old := selectedInside C E
  let New := selectedInside (C∪F) E
  have hA : A.card=F.card :=
    Finset.card_image_of_injective _ fun _ _ he => congrArg Prod.snd he
  have hB : B.card=F.card :=
    Finset.card_image_of_injective _ fun _ _ he => congrArg Prod.snd he
  have htA (e : Edge) (he : e∈A) : e.2∈F := by
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp he
    exact hv
  have htB (e : Edge) (he : e∈B) : e.2∈F := by
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp he
    exact hv
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro e ha hb
    obtain ⟨x,hx,he⟩ := Finset.mem_image.mp ha
    obtain ⟨y,hy,he'⟩ := Finset.mem_image.mp hb
    have h := Prod.mk.inj (he.trans he'.symm)
    obtain ⟨h1,h2⟩ := h
    subst y
    exact hpar x hx h1.symm
  have hAin : A⊆New := by
    intro e he
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_filter.mpr ⟨(hChain v hv).1,(hChain v hv).2,Finset.mem_union_right _ hv⟩
  have hBin : B⊆New := by
    intro e he
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_filter.mpr ⟨(hOld v hv).1,(hOld v hv).2,Finset.mem_union_right _ hv⟩
  have hOin : Old⊆New := by
    intro e he
    have hh := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨hh.1,Finset.mem_union_left _ hh.2.1,Finset.mem_union_left _ hh.2.2⟩
  have hEx : bonus⊆New := by
    intro e he
    have hh := hBonus e he
    exact Finset.mem_filter.mpr ⟨hh.1,Finset.mem_union_right _ hh.2.1,Finset.mem_union_left _ hh.2.2⟩
  have hd := Finset.disjoint_left.mp hdis
  have hO : Disjoint Old (A∪B) := by
    rw [Finset.disjoint_left]
    intro e ho he
    have hc : e.2∈C := (Finset.mem_filter.mp ho).2.2
    rcases Finset.mem_union.mp he with ha|hb
    · exact hd hc (htA e ha)
    · exact hd hc (htB e hb)
  have hExD : Disjoint (Old∪(A∪B)) bonus := by
    rw [Finset.disjoint_left]
    intro e ho he
    have hp := (hBonus e he).2
    rcases Finset.mem_union.mp ho with h₁|h₂
    · exact hd (Finset.mem_filter.mp h₁).2.1 hp.1
    rcases Finset.mem_union.mp h₂ with h₂|h₂
    · exact hd hp.2 (htA e h₂)
    · exact hd hp.2 (htB e h₂)
  have hb : (Old∪(A∪B)∪bonus)⊆New :=
    Finset.union_subset (Finset.union_subset hOin (Finset.union_subset hAin hBin)) hEx
  have H := Finset.card_le_card hb
  rw [Finset.card_union_of_disjoint hExD,Finset.card_union_of_disjoint hO,
    Finset.card_union_of_disjoint hAB,hA,hB] at H
  change Old.card+2*F.card+bonus.card≤New.card
  omega

end JSP960.RemovalTerminalLaw
