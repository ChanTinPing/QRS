module

public import Response.ERLower.SingleVolume
public import Response.SATGraph.Decode
public import Response.SATGraph.ForgetOrder
@[expose] public section

/-! A genuinely sampled ordered list of compatible requests forgets
to a uniform uncoloured-in-order typed pairing, at its exact stock. -/
open Real Finset Equiv Fintype Response.ER Response.ER.Probe
open scoped Classical
noncomputable section
namespace Response.ERLower
open Response.SATGraph PairingOrbit
variable {S A J : Type} {rev : A → A} {w : S → A} {a : J → A}

abbrev BlankOrder (rev : A → A) (w : S → A) (a : J → A) := (Pairing.blank rev w).Order a

def orderedByRelabel (e : LabelPerm w) : Perm (BlankOrder rev w a) where
  toFun d := {
    old := e.val ∘ d.old
    inj := e.val.injective.comp d.inj
    unused := fun _ _ h => h.elim
    label := by intro j; change w (e.val (d.old j))=rev (Pairing.asks rev a j); rw [e.property,d.label] }
  invFun d := {
    old := e.val.symm ∘ d.old
    inj := e.val.symm.injective.comp d.inj
    unused := fun _ _ h => h.elim
    label := by intro j; change w (e.val.symm (d.old j))=rev (Pairing.asks rev a j); rw [label_symm e (d.old j),d.label] }
  left_inv d := Pairing.Attachment.ext (by intro z; simp)
  right_inv d := Pairing.Attachment.ext (by intro z; simp)

def sewBlank (hr : Function.Involutive rev) (d : BlankOrder rev w a) : Pairing rev w :=
  (Pairing.blank rev w).sew d hr

theorem sewBlank_relabel (hr : Function.Involutive rev) (e : LabelPerm w) (d : BlankOrder rev w a) :
    sewBlank hr (orderedByRelabel e d)=PairingOrbit.move (sewBlank hr d) e := by
  apply Pairing.ext
  intro x y
  change (False ∨ ∃ j b,e.val (d.old (j,b))=x ∧ e.val (d.old (j,!b))=y) ↔
    (False ∨ ∃ j b,d.old (j,b)=e.val.symm x ∧ d.old (j,!b)=e.val.symm y)
  simp only [false_or,← e.val.eq_symm_apply]

variable [Fintype S] [Fintype A] [Fintype J]

def sewBlankPool (hr : Function.Involutive rev) (d₀ d : BlankOrder rev w a) :
    Pairing.Pool rev w (sewBlank hr d₀).stock :=
  ⟨sewBlank hr d, (Pairing.blank rev w).same_inventory d hr d₀⟩

theorem uniform_sewBlank (hr : Function.Involutive rev) [Nonempty (BlankOrder rev w a)]
    (d₀ : BlankOrder rev w a) (f : Pairing.Pool rev w (sewBlank hr d₀).stock → ℝ) :
    avg (uniform (BlankOrder rev w a)) (fun d => f (sewBlankPool hr d₀ d)) =
      avg (uniform (Pairing.Pool rev w (sewBlank hr d₀).stock)) f := by
  apply uniform_quotient (sewBlankPool hr d₀) _ f
  intro p q
  obtain ⟨g,hg,hp⟩ := Pairing.conjugate p.val q.val hr (p.property.trans q.property.symm)
  let e : LabelPerm w := ⟨g,hg⟩
  have he : PairingOrbit.move p.val e=q.val := (PairingOrbit.move_iff _ _ _).mpr hp
  refine ⟨Equiv.subtypeEquiv (orderedByRelabel e) ?_⟩
  intro d
  constructor
  · intro h
    apply Subtype.ext
    change sewBlank hr (orderedByRelabel e d)=q.val
    rw [sewBlank_relabel,show sewBlank hr d=p.val from congrArg Subtype.val h,he]
  · intro h
    apply Subtype.ext
    have h' : PairingOrbit.move (sewBlank hr d) e=q.val := by
      rw [← sewBlank_relabel]
      exact congrArg Subtype.val h
    have H := (PairingOrbit.move_iff _ _ _).mp h'
    apply Pairing.ext
    intro x y
    change (sewBlank hr d).adj x y ↔ p.val.adj x y
    rw [(sewBlank hr d).adj_iff,p.val.adj_iff]
    have hm := g.injective ((H x).trans (hp x).symm)
    rw [hm]

omit [Fintype A] in
theorem blank_hole_count (hr : Function.Involutive rev) (d : BlankOrder rev w a) :
    card {x : S // (sewBlank hr d).Hole x}+card (J × Bool)=card S := by
  let Q := sewBlank hr d
  let P := Pairing.blank rev w
  have he (x : S) : ¬Q.Hole x ↔ ∃ z,d.old z=x := by
    change ¬(P.sew d hr).Hole x ↔ _
    rw [P.sew_hole]
    have hTrue : P.Hole x := by intro y; exact id
    simp only [hTrue,true_and,not_forall,not_not]
  let E : (J × Bool) ≃ {x : S // ¬Q.Hole x} :=
    Equiv.ofBijective (fun z => ⟨d.old z,(he _).mpr ⟨z,rfl⟩⟩)
      ⟨fun _ _ h => d.inj (congrArg Subtype.val h),by
        rintro ⟨x,hx⟩
        obtain ⟨z,rfl⟩ := (he x).mp hx
        exact ⟨z,rfl⟩⟩
  rw [card_congr E]
  have heq := Fintype.card_subtype_compl (fun x => Q.Hole x)
  have hle := Fintype.card_subtype_le (fun x => Q.Hole x)
  change card {x : S // Q.Hole x}+card {x : S // ¬Q.Hole x}=card S
  omega

end Response.ERLower

#print axioms Response.ERLower.uniform_sewBlank
#print axioms Response.ERLower.blank_hole_count
