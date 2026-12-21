module

public import CriticalQueryReferenceMarkedStencilProduct
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset Predictable Poissonization
noncomputable section
variable {V : Type*} [DecidableEq V]

def referenceParentOldEquiv (v : V) (L : Finset V) (hv : v∉L) :
    Option (↥L) ≃ ↥(insert v L) := by
  let f : Option (↥L)→↥(insert v L) :=
    fun z => match z with
      | none => ⟨v,mem_insert_self ..⟩
      | some u => ⟨u.val,mem_insert_of_mem u.prop⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a b h
    have he := congrArg Subtype.val h
    cases a <;> cases b
    · rfl
    · rename_i u
      change v=u.val at he
      exact (hv (he.symm ▸ u.prop)).elim
    · rename_i u
      change u.val=v at he
      exact (hv (he ▸ u.prop)).elim
    · congr 1
      exact Subtype.ext he
  · intro u
    rcases mem_insert.mp u.prop with h|h
    · exact ⟨none,Subtype.ext h.symm⟩
    · exact ⟨some ⟨u.val,h⟩,rfl⟩

def referenceMarkEndpoint (v : V) (L : Finset V) : Option (↥L)→V
  | none => v
  | some u => u.val

theorem referenceParentOldEquiv_val (v : V) (L : Finset V) (hv : v∉L) (z : Option (↥L)) :
    (referenceParentOldEquiv v L hv z).val=referenceMarkEndpoint v L z := by
  cases z <;> rfl

variable [Fintype V]

/-- Physical marked row law: with the actual parent as coordinate none
and old active endpoints at some, their concrete graph coordinates at
each unseen candidate form independent site vectors. This conditions on
both the original row read tape and all previously recorded marks. -/
theorem reference_fifo_physical_marked_row_product
    (R : Finset V) (roots : List V) (cap n : ℕ)
    (q : ℝ) (hp : 0<q) (hq : q<1) (x : Finset V→Bool)
    (M : Finset (Finset V)) (A D : Finset V) (v : V) (hv : v∉D) :
    let F := referenceFIFO R roots cap
    let t := F.run x n refFIFOStart
    let p := bitField (E:=Finset V) q hp.le hq.le
    let Z (y : Finset V→Bool) := F.readTrace y n refFIFOStart=F.readTrace x n refFIFOStart ∧
      ∀ e∈M,y e=x e
    t.scan=none → (∀ e∈M,e⊆t.found) → Disjoint A t.found → insert v D⊆t.found →
    Disjoint A t.processed → Disjoint (insert v D) t.processed →
    ∀ J : (↥A→Option (↥D)→Bool)→Prop,
      eventProb p (fun y => Z y∧J (fun a z => y {a.val,referenceMarkEndpoint v D z})) /
        eventProb p Z=eventProb (piLaw (fun _ : ↥A => bitField (E:=Option (↥D)) q hp.le hq.le)) J := by
  dsimp only
  intro hScan hM hA hD hAP hDP J
  let e := referenceParentOldEquiv v D hv
  let f : (↥A×Option (↥D)) ≃ (↥A×↥(insert v D)) := Equiv.prodCongr (Equiv.refl _) e
  let T (w : (↥A×Option (↥D))→Bool) := J (fun a z => w (a,z))
  let T₀ (w : (↥A×↥(insert v D))→Bool) := T (w∘f)
  have H := reference_fifo_deferred_mark_stencil R roots cap n q hp hq x M A (insert v D)
      hScan hM hA hD hAP hDP T₀
  have he (y : Finset V→Bool) :
      T₀ (fun ab : ↥A×↥(insert v D) => y {ab.1.val,ab.2.val}) =
        J (fun a z => y {a.val,referenceMarkEndpoint v D z}) := by
    unfold T₀ T Function.comp
    congr 1
    funext a z
    change y {a.val,(e z).val}=_
    rw [referenceParentOldEquiv_val]
  simp only [he] at H
  exact H.trans ((reference_bitfield_reindex f q hp.le hq.le T).trans
    (reference_bitfield_rectangular_product q hp.le hq.le J))

end
end JSP960.CriticalQuery.Reference
