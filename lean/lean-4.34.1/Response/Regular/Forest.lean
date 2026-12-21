module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
@[expose] public section

open SimpleGraph
namespace Response.Regular

variable {V C : Type*} {G : SimpleGraph V}

theorem leaf [Finite V] [Nonempty V] (h : G.IsAcyclic) :
    ∃ v, ∀ a b, G.Adj v a → G.Adj v b → a = b := by
  classical
  cases subsingleton_or_nontrivial V with
  | inl hs => exact ⟨Classical.arbitrary V, fun a b _ _ => hs.elim a b⟩
  | inr ht =>
    let := Fintype.ofFinite V
    obtain ⟨T,hGT,_,hT⟩ := connected_top.exists_isTree_le_of_le_of_isAcyclic le_top h
    obtain ⟨v,hv⟩ := hT.exists_vert_degree_one_of_nontrivial
    have unique := degree_eq_one_iff_existsUnique_adj.mp hv
    exact ⟨v,fun a b ha hb => unique.unique (hGT ha) (hGT hb)⟩

theorem forest_lists [Finite V] (h : G.IsAcyclic) (L : V → Set C)
    (two : ∀ v, ∃ a ∈ L v, ∃ b ∈ L v, a ≠ b) :
    ∃ f : V → C, (∀ v, f v ∈ L v) ∧ ∀ v w, G.Adj v w → f v ≠ f w := by
  classical
  let := Fintype.ofFinite V
  suffices aux : ∀ S : Finset V, ∃ f : V → C, (∀ v, f v ∈ L v) ∧
      ∀ v ∈ S, ∀ w ∈ S, G.Adj v w → f v ≠ f w by
    simpa using aux Finset.univ
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs : S.Nonempty
    · let : Nonempty (↥S) := ⟨⟨hs.choose, hs.choose_spec⟩⟩
      obtain ⟨⟨v,hv⟩,hu⟩ := leaf (h.induce (S : Set V))
      obtain ⟨f,hf,hgf⟩ := ih (S.erase v) (Finset.erase_ssubset hv)
      obtain ⟨a,ha,b,hb,hab⟩ := two v
      have choice : ∃ c ∈ L v, ∀ w ∈ S, G.Adj v w → c ≠ f w := by
        by_cases ok : ∀ w ∈ S, G.Adj v w → a ≠ f w
        · exact ⟨a,ha,ok⟩
        push Not at ok
        obtain ⟨w,hw,hvw,hwf⟩ := ok
        refine ⟨b,hb,fun z hz hvz => ?_⟩
        have eq : w = z := congrArg Subtype.val (hu ⟨w,hw⟩ ⟨z,hz⟩ hvw hvz)
        rw [← eq, ← hwf]
        exact hab.symm
      obtain ⟨c,hc,good⟩ := choice
      refine ⟨fun w => if w = v then c else f w, ?_, ?_⟩
      · intro w
        dsimp only
        split
        · subst w; exact hc
        · exact hf w
      · intro x hx y hy hxy
        by_cases ex : x = v
        · subst x; simpa [hxy.ne.symm] using good y hy hxy
        by_cases ey : y = v
        · subst y; simpa [ex] using (good x hx hxy.symm).symm
        simpa [ex,ey] using hgf x (Finset.mem_erase.mpr ⟨ex,hx⟩) y
          (Finset.mem_erase.mpr ⟨ey,hy⟩) hxy
    · have H : ∀ v, ∃ a, a ∈ L v := fun v => (two v).imp fun _ ha => ha.1
      choose f hf using H
      exact ⟨f,hf,fun x hx => (hs ⟨x,hx⟩).elim⟩

/-- A warning is sent exactly for a unique missing colour after removing the
recipient's incoming message. None represents the wildcard. -/
def available (G : SimpleGraph V) (M : V → V → Option C) (v : V) : Set C :=
  {c | ∀ w, G.Adj v w → M w v ≠ some c}

structure Valid (G : SimpleGraph V) (M : V → V → Option C) : Prop where
  live : ∀ v, (available G M v).Nonempty
  update : ∀ v w, G.Adj v w → ∀ c, M v w = some c ↔
    ∀ i, (∀ z, G.Adj v z → z ≠ w → M z v ≠ some i) ↔ i = c

def soft (G : SimpleGraph V) (M : V → V → Option C) (v : V) : Prop :=
  ∃ a ∈ available G M v, ∃ b ∈ available G M v, a ≠ b

def residual (G : SimpleGraph V) (M : V → V → Option C) :
    SimpleGraph {v // soft G M v} where
  Adj v w := G.Adj v.val w.val ∧ ∃ c, c ∈ available G M v.val ∧ c ∈ available G M w.val
  symm := by
    constructor
    rintro v w ⟨h,c,hc,hc'⟩
    exact ⟨h.symm,c,hc',hc⟩
  loopless := by exact ⟨fun v h => h.1.ne rfl⟩

variable {M : V → V → Option C}

theorem shared_soft (h : Valid G M) {v w : V} (e : G.Adj v w) {c : C}
    (hv : c ∈ available G M v) (hw : c ∈ available G M w) : soft G M v := by
  by_contra hard
  apply hw v e.symm
  apply (h.update v w e c).mpr
  intro i
  constructor
  · intro hi
    by_contra ne
    refine hard ⟨i,?_,c,hv,ne⟩
    intro z hz hzi
    by_cases eq : z = w
    · subst z
      exact ne (((h.update w v e.symm i).mp hzi c).mp (fun x hx _ => hw x hx)).symm
    exact hi z hz eq hzi
  · rintro rfl z hz _
    exact hv z hz

/-- Warning I, §4. Every valid assignment with acyclic residual graph
has a list-compatible proper extension. -/
theorem extend [Finite V] (h : Valid G M) (forest : (residual G M).IsAcyclic) :
    ∃ f : V → C, (∀ v, f v ∈ available G M v) ∧ ∀ v w, G.Adj v w → f v ≠ f w := by
  classical
  obtain ⟨g,hg,pg⟩ := forest_lists forest (fun v => available G M v.val) (fun v => v.property)
  let f := fun v => if hv : soft G M v then g ⟨v,hv⟩ else (h.live v).choose
  have hf : ∀ v, f v ∈ available G M v := by
    intro v
    unfold f
    split
    · exact hg ⟨v,by assumption⟩
    · exact (h.live v).choose_spec
  refine ⟨f,hf,fun v w e eq => ?_⟩
  have hw : f v ∈ available G M w := eq.symm ▸ hf w
  have sv := shared_soft h e (hf v) hw
  have sw := shared_soft h e.symm hw (hf v)
  apply pg ⟨v,sv⟩ ⟨w,sw⟩ ⟨e,f v,hf v,hw⟩
  simpa [f,sv,sw] using eq

theorem colorable [Finite V] {k : ℕ} {msg : V → V → Option (Fin k)}
    (h : Valid G msg) (forest : (residual G msg).IsAcyclic) : G.Colorable k := by
  obtain ⟨f,_,hf⟩ := extend h forest
  exact ⟨Coloring.mk f (fun {v w} => hf v w)⟩

end Response.Regular
