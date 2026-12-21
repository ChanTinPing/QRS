module

public import CriticalQueryReferenceAugmentedMarks
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset Predictable
noncomputable section
variable {V : Type*} [DecidableEq V]

def referenceStencil (A B : Finset V) : Finset (Finset V) :=
  (A ×ˢ B).image (fun ab => {ab.1,ab.2})

variable [Fintype V]
def referenceStencilEquiv (A B : Finset V) (hAB : Disjoint A B) :
    (↥A×↥B)≃{e // e∉((univ : Finset (Finset V))\referenceStencil A B)} := by
  classical
  let f (z : ↥A×↥B) : {e // e∉((univ : Finset (Finset V))\referenceStencil A B)} :=
    ⟨{z.1.val,z.2.val},fun h => (mem_sdiff.mp h).2
      (mem_image.mpr ⟨(z.1.val,z.2.val),mem_product.mpr ⟨z.1.prop,z.2.prop⟩,rfl⟩)⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · rintro ⟨a,b⟩ ⟨c,d⟩ h
    have he : ({a.val,b.val}:Finset V)={c.val,d.val} := congrArg Subtype.val h
    have hca : a.val∈({c.val,d.val}:Finset V) := he ▸ (by simp)
    have hdb : b.val∈({c.val,d.val}:Finset V) := he ▸ (by simp)
    have hac : a.val=c.val := by
      rcases mem_insert.mp hca with h|h
      · exact h
      · exact (disjoint_left.mp hAB (mem_singleton.mp h ▸ a.prop) d.prop).elim
    have hbd : b.val=d.val := by
      rcases mem_insert.mp hdb with h|h
      · exact (disjoint_left.mp hAB c.prop (h ▸ b.prop)).elim
      · exact mem_singleton.mp h
    exact Prod.ext (Subtype.ext hac) (Subtype.ext hbd)
  · intro e
    have he : e.val∈referenceStencil A B := by
      by_cases h : e.val∈referenceStencil A B
      · exact h
      · exfalso
        exact e.prop (mem_sdiff.mpr ⟨mem_univ _,h⟩)
    obtain ⟨⟨u,v⟩,huv,heq⟩ := mem_image.mp he
    exact ⟨(⟨u,(mem_product.mp huv).1⟩,⟨v,(mem_product.mp huv).2⟩),Subtype.ext heq⟩


/-- The next concrete ER parent-plus-active stencil is a fully independent
rectangular array indexed by *actual* candidate and endpoint labels,
even conditional on all earlier supplemental exact marks. -/
theorem reference_fifo_deferred_mark_stencil
    (R : Finset V) (roots : List V) (cap n : ℕ)
    (q : ℝ) (hp : 0<q) (hq : q<1) (x : Finset V→Bool)
    (L : Finset (Finset V)) (A B : Finset V) :
    let F := referenceFIFO R roots cap
    let t := F.run x n refFIFOStart
    let p := bitField (E:=Finset V) q hp.le hq.le
    let Z (y : Finset V→Bool) := F.readTrace y n refFIFOStart=F.readTrace x n refFIFOStart ∧
      ∀ e∈L,y e=x e
    t.scan=none → (∀ e∈L,e⊆t.found) → Disjoint A t.found → B⊆t.found →
    Disjoint A t.processed → Disjoint B t.processed →
    ∀ J : ((↥A×↥B)→Bool)→Prop,
      eventProb p (fun y => Z y∧J (fun ab : ↥A×↥B => y {ab.1.val,ab.2.val})) /
        eventProb p Z=eventProb (bitField (E:=↥A×↥B) q hp.le hq.le) J := by
  dsimp only
  intro hScan hOld hA hB hAP hBP J
  let F := referenceFIFO R roots cap
  let t := F.run x n refFIFOStart
  let U := referenceStencil A B
  let P := (univ : Finset (Finset V))\U
  let f := referenceStencilEquiv A B (disjoint_of_subset_right hB hA)
  have hNew (e : Finset V) (he : e∈U) :
      Disjoint e t.processed ∧ ∃ v∈e,v∉t.found := by
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp he
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    refine ⟨disjoint_left.mpr ?_,⟨a,mem_insert_self ..,fun hx => disjoint_left.mp hA ha hx⟩⟩
    intro z hz hpz
    rcases mem_insert.mp hz with rfl|hz
    · exact disjoint_left.mp hAP ha hpz
    · rw [mem_singleton.mp hz] at hpz
      exact disjoint_left.mp hBP hb hpz
  let J₀ (w : {e // e∉P}→Bool) := J (w∘f)
  have hh := reference_fifo_augmented_fresh_stencil R roots cap n q hp hq x L U
    hScan hOld hNew J₀
  have hEval (y : Finset V→Bool) : J₀ (fun e => y e.val)=J (fun ab : ↥A×↥B => y {ab.1.val,ab.2.val}) := rfl
  simp only [hEval] at hh
  exact hh.trans (reference_bitfield_reindex f q hp.le hq.le J)

/-- Interpretation as iid *site vectors*: grouping the rectangular
stencil by candidate does not introduce another approximation. -/
theorem reference_bitfield_rectangular_product {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (q : ℝ) (hp : 0≤q) (hq : q≤1)
    (J : (A→B→Bool)→Prop) :
    eventProb (bitField (E:=A×B) q hp hq) (fun w => J (fun a b => w (a,b))) =
      eventProb (piLaw (fun _ : A => bitField (E:=B) q hp hq)) J := by
  classical
  let f : ((A×B)→Bool)≃(A→B→Bool) :=
    ⟨fun w a b => w (a,b),fun w ab => w ab.1 ab.2,by intro x; funext ab; cases ab; rfl,by intro x; rfl⟩
  unfold eventProb
  apply Fintype.sum_equiv f
  intro w
  have hMass : (bitField (E:=A×B) q hp hq).mass w =
      (piLaw (fun _ : A => bitField (E:=B) q hp hq)).mass (f w) :=
    Fintype.prod_prod_type (fun ab : A×B => bernWeight q (w ab))
  change (if J (f w) then _ else _)=(if J (f w) then _ else _)
  rw [hMass]

end
end JSP960.CriticalQuery.Reference
