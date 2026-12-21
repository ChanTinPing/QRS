module

public import Response.ERLower.OrderLens
public import Response.SATGraph.Distinguish
public import Response.SATGraph.Cells
@[expose] public section

/-! Actual unoriented physical edges support uniform markings.  The
public graph determines the set of edge tokens, without needing to
reveal any labels or inspections of compatibility. -/
open scoped Classical
open Real Finset Response.ER Response.ER.Probe Equiv
noncomputable section
namespace Response.ERLower
open Response.SATGraph

variable {S J : Type} [Fintype S]

def physicalOrder (x y : S) : Prop :=
  Fintype.equivFin S x≤Fintype.equivFin S y

def sortPair (e : S×S) : S×S :=
  if physicalOrder e.1 e.2 then e else e.swap

theorem sort_swap (e : S×S) : sortPair e.swap=sortPair e := by
  obtain ⟨x,y⟩ := e
  change sortPair (y,x)=sortPair (x,y)
  unfold sortPair physicalOrder
  simp only [Prod.fst,Prod.snd,Prod.swap]
  split_ifs with h h' h'
  · have e := (Fintype.equivFin S).injective (le_antisymm h h')
    rw [e]
  · rfl
  · rfl
  · exact False.elim (h (le_of_not_ge h'))

theorem sort_cases {a b : S×S} (h : sortPair a=sortPair b) : a=b ∨ a=b.swap := by
  unfold sortPair at h
  split_ifs at h
  · exact .inl h
  · exact .inr h
  · exact .inr (by simpa using congrArg Prod.swap h)
  · exact .inl (by simpa using congrArg Prod.swap h)

def edgeToken (d : (J×Bool) ↪ S) (j : J) := sortPair (d (j,false),d (j,true))

def edgeListing (d : (J×Bool) ↪ S) : J ↪ (S×S) where
  toFun := edgeToken d
  inj' := by
    intro i j h
    rcases sort_cases h with r|r
    · exact congrArg Prod.fst (d.injective (congrArg Prod.fst r))
    · exact congrArg Prod.fst (d.injective (congrArg Prod.fst r))

def physicalGraph (d : (J×Bool) ↪ S) : Graph S :=
  fun x y => ∃ j b,d (j,b)=x ∧ d (j,!b)=y

theorem edge_covered {d e : (J×Bool) ↪ S} (same : physicalGraph d=physicalGraph e) (j : J) :
    ∃ i,edgeListing d i=edgeListing e j := by
  have he : physicalGraph e (e (j,false)) (e (j,true)) := ⟨j,false,rfl,rfl⟩
  rw [← same] at he
  obtain ⟨i,b,hx,hy⟩ := he
  cases b
  · exact ⟨i,congrArg sortPair (Prod.ext hx hy)⟩
  · refine ⟨i,?_⟩
    change sortPair (d (i,false),d (i,true))=sortPair (e (j,false),e (j,true))
    rw [← sort_swap (d (i,false),d (i,true))]
    exact congrArg sortPair (Prod.ext hx hy)

def reorderSlots (d : (J×Bool) ↪ S) (g : Perm J) : (J×Bool) ↪ S :=
  (Equiv.prodCongr g (Equiv.refl Bool)).toEmbedding.trans d

theorem reorder_mean (d : (J×Bool) ↪ S) (g : Perm J) :
    edgeListing (reorderSlots d g)=g.toEmbedding.trans (edgeListing d) := by
  exact Function.Embedding.ext (fun j => rfl)

variable {I Y W : Type} [Fintype J] [Fintype I] [DecidableEq I] [Fintype W] [Fintype Y]
  (q : Probe.Law W) (base : W → Y) (d : W → (J×Bool) ↪ S)

theorem actual_listed
    (seen : ∀ v w,base v=base w → physicalGraph (d v)=physicalGraph (d w))
    (exchange : ∀ g : Perm J, ∀ f : Y → ((J×Bool) ↪ S) → ℝ,
      avg q (fun w => f (base w) (reorderSlots (d w) g)) =
        avg q (fun w => f (base w) (d w))) :
    Listed q base (fun w => edgeListing (d w)) := by
  constructor
  · exact fun v w _ _ h j => edge_covered (seen v w h) j
  · intro g F
    simpa only [reorder_mean] using exchange g (fun y s => F y (edgeListing s))

def displayMark (e : S×S) (b : Bool) : S×S :=
  if b then e.swap else e

def bitsOf (e : S×S) : Bool := decide (¬ physicalOrder e.1 e.2)

theorem recoverPair (e : S×S) : displayMark (sortPair e) (bitsOf e)=e := by
  unfold displayMark sortPair bitsOf
  by_cases h : physicalOrder e.1 e.2 <;> simp [h]

theorem sortDisplay (e : S×S) (b : Bool) :
    sortPair (displayMark e b)=sortPair e := by cases b <;> simp [displayMark,sort_swap]

theorem bitsDisplay {e : S×S} (h : physicalOrder e.1 e.2) (hne : e.1≠e.2) (b : Bool) :
    bitsOf (displayMark e b)=b := by
  cases b
  · simp [bitsOf,displayMark,h]
  · have he : ¬ physicalOrder e.2 e.1 := by
      intro t
      exact hne ((Fintype.equivFin S).injective (le_antisymm h t))
    simp [bitsOf,displayMark,he]

theorem edgeSorted (d : (J×Bool) ↪ S) (j : J) :
    physicalOrder (edgeListing d j).1 (edgeListing d j).2 := by
  change physicalOrder (sortPair _).1 (sortPair _).2
  unfold sortPair
  split
  · assumption
  · apply le_of_not_ge
    assumption

theorem edgeUnequal (d : (J×Bool) ↪ S) (j : J) : (edgeListing d j).1≠(edgeListing d j).2 := by
  have he : d (j,false)≠d (j,true) := by
    intro hn
    have e := congrArg Prod.snd (d.injective hn)
    simp at e
  change (sortPair _).1≠(sortPair _).2
  unfold sortPair
  split
  · exact he
  · exact he.symm

def orientedTicket (e : I ↪ J) (w : W) (b : I → Bool) : Y × (I → S×S) :=
  (base w,fun i => displayMark (edgeListing (d w) (e i)) (b i))

theorem orientation_entropy
    (seen : ∀ v w,base v=base w → physicalGraph (d v)=physicalGraph (d w))
    (exchange : ∀ g : Perm J, ∀ f : Y → ((J×Bool) ↪ S) → ℝ,
      avg q (fun w => f (base w) (reorderSlots (d w) g)) =
        avg q (fun w => f (base w) (d w)))
    (e : I ↪ J) :
    Profile.entropy (mix q (fun w => push (uniform (I→Bool)) (orientedTicket base d e w))) =
      Profile.entropy (push q base)+Real.log (Fintype.card (I ↪ J))+
        (Fintype.card I:ℝ)*Real.log 2 := by
  let P := push q (Listed.ticket base (fun w => edgeListing (d w)) e)
  let φ : (Y × (I ↪ S×S)) × (I→Bool) → Y×(I→S×S) := fun v =>
    (v.1.1,fun i => displayMark (v.1.2 i) (v.2 i))
  let Q := joint P (fun _ => uniform (I→Bool))
  have he : mix q (fun w => push (uniform (I→Bool)) (orientedTicket base d e w)) = push Q φ := by
    apply law_ext
    intro F
    simp only [avg_mix,avg_push,avg_joint,Q,P,φ,orientedTicket,Listed.ticket]
    rfl
  have hi : ∀ x y,0<Q.w x → 0<Q.w y → φ x=φ y → x=y := by
    rintro ⟨⟨y₁,r₁⟩,b₁⟩ ⟨⟨y₂,r₂⟩,b₂⟩ hx hy hh
    have cut (x : Y × (I ↪ S×S)) (b : I→Bool) (h : 0<Q.w (x,b)) : 0<P.w x := by
      change 0<P.w x*(uniform (I→Bool)).w b at h
      by_contra hn
      have hz : P.w x=0 := le_antisymm (le_of_not_gt hn) (P.nonneg _)
      simp [hz] at h
    obtain ⟨w₁,_,h₁⟩ := push_support (cut _ _ hx)
    obtain ⟨w₂,_,h₂⟩ := push_support (cut _ _ hy)
    have hp : y₁=y₂ := congrArg Prod.fst hh
    have hb : ∀ i,displayMark (r₁ i) (b₁ i)=displayMark (r₂ i) (b₂ i) :=
      fun i => congrFun (congrArg Prod.snd hh) i
    have hr : r₁=r₂ := by
      apply Function.Embedding.ext
      intro i
      have hs := congrArg sortPair (hb i)
      rw [sortDisplay,sortDisplay] at hs
      have rr₁ : r₁ i=edgeListing (d w₁) (e i) := (congrArg (fun z => z.2 i) h₁).symm
      have rr₂ : r₂ i=edgeListing (d w₂) (e i) := (congrArg (fun z => z.2 i) h₂).symm
      have hh₁ : sortPair (r₁ i)=r₁ i := by
        rw [rr₁]; exact ite_eq_left (edgeSorted (d w₁) (e i))
      have hh₂ : sortPair (r₂ i)=r₂ i := by
        rw [rr₂]; exact ite_eq_left (edgeSorted (d w₂) (e i))
      rwa [hh₁,hh₂] at hs
    subst r₂
    have hbe : b₁=b₂ := by
      funext i
      have rr : r₁ i=edgeListing (d w₁) (e i) := (congrArg (fun z => z.2 i) h₁).symm
      have hb' := congrArg bitsOf (hb i)
      have hso : physicalOrder (r₁ i).1 (r₁ i).2 := by rw [rr]; exact edgeSorted (d w₁) (e i)
      have hne : (r₁ i).1≠(r₁ i).2 := by rw [rr]; exact edgeUnequal (d w₁) (e i)
      rw [bitsDisplay hso hne (b₁ i),bitsDisplay hso hne (b₂ i)] at hb'
      exact hb'
    exact Prod.ext (Prod.ext hp rfl) hbe
  rw [he,entropy_push_eq Q φ hi,show Profile.entropy Q =
      Profile.entropy P+avg P (fun _ => Profile.entropy (uniform (I→Bool))) from chain _ _,
    avg_const,entropy_uniform,(actual_listed q base d seen exchange).entropy e,Fintype.card_fun,
    Fintype.card_bool,Nat.cast_pow,Real.log_pow]
  norm_num


def physicalTicket (e : I ↪ J) (w : W) : Y × (I → S×S) :=
  (base w,fun i => (d w (e i,false),d w (e i,true)))

def turnMark {I : Type} (b : I → Bool) : Perm (I→Bool) where
  toFun z := fun i => if b i then !z i else z i
  invFun z := fun i => if b i then !z i else z i
  left_inv := by intro z; funext i; cases hb : b i <;> simp [hb]
  right_inv := by intro z; funext i; cases hb : b i <;> simp [hb]

theorem marked_slots_uniform (e : I ↪ J)
    (flipInvariant : ∀ b : I→Bool, ∀ f : Y×(I→S×S) → ℝ,
      avg q (fun w =>
        f ((physicalTicket base d e w).1,fun i => displayMark ((physicalTicket base d e w).2 i) (b i))) =
        avg q (fun w => f (physicalTicket base d e w))) :
    push q (physicalTicket base d e) =
      mix q (fun w => push (uniform (I→Bool)) (orientedTicket base d e w)) := by
  apply law_ext
  intro F
  rw [avg_push,avg_mix]
  simp only [avg_push]
  let G (w : W) (b : I→Bool) :=
    F ((physicalTicket base d e w).1,fun i => displayMark ((physicalTicket base d e w).2 i) (b i))
  have hg (w : W) : avg (uniform (I→Bool)) (G w) =
      avg (uniform (I→Bool)) (fun b => F (orientedTicket base d e w b)) := by
    let b₀ (i : I) := bitsOf ((physicalTicket base d e w).2 i)
    have hh (b : I→Bool) : G w (turnMark b₀ b)=F (orientedTicket base d e w b) := by
      apply congrArg F
      refine Prod.ext rfl ?_
      funext i
      let x := (physicalTicket base d e w).2 i
      have h : displayMark (sortPair x) (b₀ i)=x := recoverPair x
      change displayMark x (if b₀ i then !b i else b i)=displayMark (sortPair x) (b i)
      calc
        _ = displayMark (displayMark (sortPair x) (b₀ i)) (if b₀ i then !b i else b i) :=
          congrArg (fun v => displayMark v (if b₀ i then !b i else b i)) h.symm
        _ = _ := by cases eb : b₀ i <;> cases hb : b i <;> simp [displayMark,eb,hb]
    unfold avg
    rw [← Equiv.sum_comp (turnMark b₀)]
    simp only [uniform,hh]
  have ha := Probe.swap q (uniform (I→Bool)) G
  rw [show avg (uniform (I→Bool)) (fun b => avg q (fun w => G w b))=
    avg q (fun w => F (physicalTicket base d e w)) by
      simp only [G,flipInvariant,avg_const]] at ha
  simp only [hg] at ha
  exact ha.symm

theorem actual_mark_entropy
    (seen : ∀ v w,base v=base w → physicalGraph (d v)=physicalGraph (d w))
    (exchange : ∀ g : Perm J, ∀ f : Y → ((J×Bool) ↪ S) → ℝ,
      avg q (fun w => f (base w) (reorderSlots (d w) g)) =
        avg q (fun w => f (base w) (d w)))
    (e : I ↪ J)
    (flipInvariant : ∀ b : I→Bool, ∀ f : Y×(I→S×S) → ℝ,
      avg q (fun w =>
        f ((physicalTicket base d e w).1,fun i => displayMark ((physicalTicket base d e w).2 i) (b i))) =
        avg q (fun w => f (physicalTicket base d e w))) :
    Profile.entropy (push q (physicalTicket base d e)) =
      Profile.entropy (push q base)+Real.log (Fintype.card (I ↪ J))+
        (Fintype.card I:ℝ)*Real.log 2 := by
  rw [marked_slots_uniform q base d e flipInvariant]
  exact orientation_entropy q base d seen exchange e

end Response.ERLower

#print axioms Response.ERLower.orientation_entropy

#print axioms Response.ERLower.actual_mark_entropy
