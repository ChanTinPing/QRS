module

public import Response.Regular.Forest
@[expose] public section
open SimpleGraph
namespace Response.Regular

variable {V C : Type*} {G : SimpleGraph V}

/-- Every directed edge in R admits a predecessor other than its reversal.
In a finite forest this forces R to be empty. -/
theorem no_support [Finite V] (h : G.IsAcyclic) (R : V → V → Prop)
    (adj : ∀ x y, R x y → G.Adj x y)
    (pred : ∀ x y, R x y → ∃ z, R z x ∧ z ≠ y) : ∀ x y, ¬ R x y := by
  classical
  let _ := Fintype.ofFinite V
  suffices aux : ∀ S : Finset V,
      (∀ x ∈ S, ∀ y ∈ S, R x y → ∃ z ∈ S, R z x ∧ z ≠ y) →
      ∀ x ∈ S, ∀ y ∈ S, ¬ R x y by
    simpa using aux Finset.univ (by simpa using pred)
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro p x hx y hy hxy
    let _ : Nonempty (↥S) := ⟨⟨x,hx⟩⟩
    obtain ⟨⟨v,hv⟩,hu⟩ := leaf (h.induce (S : Set V))
    have sink : ∀ a ∈ S, ¬ R v a := by
      intro a ha hra
      obtain ⟨z,hz,hzv,ne⟩ := p v hv a ha hra
      exact ne (congrArg Subtype.val (hu ⟨z,hz⟩ ⟨a,ha⟩ (adj z v hzv).symm (adj v a hra)))
    have keep : ∀ a ∈ S, ∀ b ∈ S, R a b → a ∈ S.erase v := by
      intro a ha b hb hab
      exact Finset.mem_erase.mpr ⟨fun eq => sink b hb (eq ▸ hab),ha⟩
    have sub := ih (S.erase v) (Finset.erase_ssubset hv) (by
      intro a ha b hb hab
      have ha' := Finset.mem_of_mem_erase ha
      obtain ⟨z,hz,hza,ne⟩ := p a ha' b (Finset.mem_of_mem_erase hb) hab
      exact ⟨z,keep z hz a ha' hza,hza,ne⟩)
    obtain ⟨z,hz,hzx,_⟩ := p x hx y hy hxy
    exact sub z (keep z hz x hx hzx) x (keep x hx y hy hxy) hzx

variable {M N : V → V → Option C} {f : V → C}

theorem sent_colour (h : Valid G N) (hf : ∀ v, f v ∈ available G N v)
    {v w : V} (e : G.Adj v w) {c : C} (hc : N v w = some c) : f v = c :=
  ((h.update v w e c).mp hc (f v)).mp (fun z hz _ => hf v z hz)

theorem alternative {v : V} (hv : soft G M v) (c : C) :
    ∃ i ∈ available G M v, i ≠ c := by
  obtain ⟨a,ha,b,hb,ne⟩ := hv
  by_cases eq : a = c
  · exact ⟨b,hb,eq ▸ ne.symm⟩
  exact ⟨a,ha,eq⟩

/-- No sent colour can appear in a recipient's list from a compatible
forest assignment, even when the sending assignment is not a forest. -/
theorem protected_list [Finite V] (hm : Valid G M) (hn : Valid G N)
    (forest : (residual G M).IsAcyclic)
    (fm : ∀ v, f v ∈ available G M v) (fn' : ∀ v, f v ∈ available G N v) :
    ∀ v, available G M v ⊆ available G N v := by
  classical
  let W := {v // soft G M v}
  let R : W → W → Prop := fun x y =>
    G.Adj x.val y.val ∧ N x.val y.val = some (f x.val) ∧ f x.val ∈ available G M y.val
  have step : ∀ x y, R x y → ∃ z, R z x ∧ z ≠ y := by
    intro x y hxy
    obtain ⟨e,s,_⟩ := hxy
    obtain ⟨i,hi,ne⟩ := alternative x.property (f x.val)
    have miss := mt ((hn.update _ _ e _).mp s i).mp ne
    push Not at miss
    obtain ⟨z,hz,nz,hzi⟩ := miss
    have eq := sent_colour hn fn' hz.symm hzi
    subst i
    have sz := shared_soft hm hz.symm (fm z) hi
    exact ⟨⟨z,sz⟩,⟨hz.symm,hzi,hi⟩,fun he => nz (congrArg Subtype.val he)⟩
  have none := no_support forest R
    (fun x y hxy => ⟨hxy.1,f x.val,fm _,hxy.2.2⟩) step
  intro v c hc w e s
  have eq := sent_colour hn fn' e.symm s
  subst c
  exact none ⟨w,shared_soft hm e.symm (fm w) hc⟩ ⟨v,shared_soft hm e hc (fm w)⟩ ⟨e.symm,s,hc⟩

/-- In particular two forest assignments extending to the same colouring
have *identical lists*, hence identical hard vertices and hard colours. -/
theorem identical_lists [Finite V] (hm : Valid G M) (hn : Valid G N)
    (am : (residual G M).IsAcyclic) (an : (residual G N).IsAcyclic)
    (fm : ∀ v, f v ∈ available G M v) (fn' : ∀ v, f v ∈ available G N v) :
    available G M = available G N :=
  funext fun v => Set.Subset.antisymm (protected_list hm hn am fm fn' v)
    (protected_list hn hm an fn' fm v)

end Response.Regular
