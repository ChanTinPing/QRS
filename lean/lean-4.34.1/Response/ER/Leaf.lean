module

public import Response.ER.Shared
@[expose] public section
open Finset
namespace Response.ER.Warning.Net
variable {S V C : Type} {G : Net S V} {h : V → Option C} {m : S → Option C}

theorem reversed {i : S} (hi : G.residual m i) : G.residual m (G.rev i) := by
  obtain ⟨c,ha,hb⟩ := hi
  exact ⟨c,hb,by simpa⟩

theorem no_loop (hr : ∀ i, G.rev i ≠ i) {i : S} (hi : G.residual m i)
    (he : G.src i = G.dst i) : G.exposed m (G.src i) := by
  refine ⟨fun j => j = i,⟨i,rfl,he.symm⟩,?_⟩
  intro j eq
  change j = i at eq
  subst j
  exact ⟨hi,i,rfl,he.symm,(hr i).symm⟩

def active (G : Net S V) (m : S → Option C) (A : Finset V) (i : S) :=
  G.residual m i ∧ G.src i ∈ A ∧ G.dst i ∈ A

theorem leaf {A : Finset V} (hn : A.Nonempty) (hs : ∀ v ∈ A, ¬G.exposed m v) :
    ∃ v ∈ A, ∀ i j, G.active m A i → G.active m A j →
      G.dst i = v → G.dst j = v → i = j := by
  by_cases hex : ∃ i, G.active m A i
  · by_cases h : ∀ i, G.active m A i → ∃ j, G.active m A j ∧ G.dst j = G.src i ∧ j ≠ G.rev i
    · obtain ⟨i,hi⟩ := hex
      exact (hs _ hi.2.2 ⟨G.active m A,⟨i,hi,rfl⟩,fun j hj => ⟨hj.1,h j hj⟩⟩).elim
    push Not at h
    obtain ⟨i,hi,he⟩ := h
    exact ⟨G.src i,hi.2.1,fun j k hj hk hj' hk' => (he j hj hj').trans (he k hk hk').symm⟩
  obtain ⟨v,hv⟩ := hn
  exact ⟨v,hv,fun i _ hi => (hex ⟨i,hi⟩).elim⟩

theorem removable (H : G.Valid m h) {A : Finset V} (hn : A.Nonempty)
    (hs : ∀ v ∈ A, ¬G.exposed m v) :
    ∃ v ∈ A, ∀ f : V → C, ∃ c, G.allowed m v c ∧
      ∀ i, G.active m A i → G.dst i = v → c ≠ f (G.src i) := by
  obtain ⟨v,hv,hu⟩ := leaf hn hs
  refine ⟨v,hv,?_⟩
  intro f
  by_cases ex : ∃ i, G.active m A i ∧ G.dst i = v
  · obtain ⟨i,hi,rfl⟩ := ex
    obtain ⟨a,h₁,h₂⟩ := hi.1
    obtain ⟨c,hc,hne⟩ := H.alternative (H.shared h₁ h₂).2 (f (G.src i))
    exact ⟨c,hc,fun j hj he => by rw [hu j i hj hi he rfl]; exact hne⟩
  obtain ⟨c,hc⟩ := H.live v
  exact ⟨c,hc,fun i hi hv => (ex ⟨i,hi,hv⟩).elim⟩
theorem extend_on [DecidableEq V] (H : G.Valid m h) (hr : ∀ i, G.rev i ≠ i)
    (A : Finset V) (hs : ∀ v ∈ A, ¬G.exposed m v) :
    ∃ f, G.extendsList m f ∧ ∀ i, G.active m A i → f (G.src i) ≠ f (G.dst i) := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with hh|hn
    · choose f hf using H.live
      exact ⟨f,hf,by simp [active,hh]⟩
    obtain ⟨v,hv,hc⟩ := removable H hn hs
    obtain ⟨f,hf,hq⟩ := ih (A.erase v) (erase_ssubset hv)
      (fun _ h => hs _ (mem_of_mem_erase h))
    obtain ⟨c,hc',havoid⟩ := hc f
    let g := Function.update f v c
    refine ⟨g,?_,?_⟩
    · intro w
      by_cases he : w = v
      · subst w; simpa [g]
      simpa only [g,Function.update_of_ne he] using hf w
    intro i hi
    have hn : G.src i ≠ G.dst i := fun e => hs _ hi.2.1 (no_loop hr hi.1 e)
    by_cases hd : G.dst i = v
    · have hl : G.src i ≠ v := hd ▸ hn
      simpa [g,hd,hl] using (havoid i hi hd).symm
    by_cases ho : G.src i = v
    · have ha : G.active m A (G.rev i) :=
        ⟨reversed hi.1,hi.2.2,by rw [dst_rev]; exact hi.2.1⟩
      have he : G.dst (G.rev i) = v := (G.dst_rev _).trans ho
      simp only [g,ho,Function.update_self,Function.update_of_ne hd]
      exact havoid (G.rev i) ha he
    have ha : G.active m (A.erase v) i :=
      ⟨hi.1,mem_erase.mpr ⟨ho,hi.2.1⟩,mem_erase.mpr ⟨hd,hi.2.2⟩⟩
    simpa only [g,Function.update_of_ne ho,Function.update_of_ne hd] using hq i ha

theorem spread {i : S} (hi : G.residual m i) (hx : G.exposed m (G.src i)) :
    G.exposed m (G.dst i) := by
  obtain ⟨T,⟨j,hj,he⟩,h⟩ := hx
  by_cases hr : j = G.rev i
  · subst j
    obtain ⟨l,hl,ht,_⟩ := (h _ hj).2
    exact ⟨T,⟨l,hl,ht⟩,h⟩
  refine ⟨fun a => a = i ∨ T a,⟨i,Or.inl rfl,rfl⟩,?_⟩
  intro a ha
  rcases ha with rfl|ha
  · exact ⟨hi,j,Or.inr hj,he,hr⟩
  obtain ⟨l,hl,ht,hn⟩ := (h a ha).2
  exact ⟨(h a ha).1,l,Or.inr hl,ht,hn⟩

theorem extend [Fintype V] (H : G.Valid m h) (hr : ∀ i, G.rev i ≠ i) :
    ∃ f, G.extendsList m f ∧ ∀ i, f (G.src i) = f (G.dst i) →
      G.exposed m (G.src i) ∧ G.exposed m (G.dst i) := by
  classical
  let A := univ.filter (fun v => ¬G.exposed m v)
  obtain ⟨f,hf,ho⟩ := extend_on H hr A (fun _ h => (mem_filter.mp h).2)
  refine ⟨f,hf,?_⟩
  intro i he
  have hi : G.residual m i := ⟨_,hf _,he.symm ▸ hf _⟩
  have hl : G.exposed m (G.src i) := by
    by_contra hn
    have hn' : ¬ G.exposed m (G.dst i) := fun hv =>
      hn (by simpa using spread (reversed hi) hv)
    exact ho i ⟨hi,mem_filter.mpr ⟨mem_univ _,hn⟩,mem_filter.mpr ⟨mem_univ _,hn'⟩⟩ he
  exact ⟨hl,spread hi hl⟩
end Response.ER.Warning.Net
