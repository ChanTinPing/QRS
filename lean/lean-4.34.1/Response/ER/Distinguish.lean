module

public import Response.ER.Shared
@[expose] public section
namespace Response.ER.Warning.Net
variable {S V C : Type} {G : Net S V} {h k : V → Option C} {m n : S → Option C} {f : V → C}

theorem changed (H : G.Valid m h) (K : G.Valid n k) (hf : G.extendsList m f)
    (kf : G.extendsList n f) {v : V} (hv : h v = none) (hv' : k v ≠ none) :
    G.exposed m v := by
  let T (i : S) := n i = some (f (G.src i)) ∧ G.allowed m (G.dst i) (f (G.src i))
  have hit (i : S) (a : C) (hi : n i = some a) (ha : G.allowed m (G.dst i) a) : T i := by
    unfold T
    rw [K.sent_at kf hi]
    exact ⟨hi,ha⟩
  refine ⟨T,?_,?_⟩
  · obtain ⟨c,hc⟩ := Option.ne_none_iff_exists'.mp hv'
    obtain ⟨a,ha,hne⟩ := H.alternative hv c
    have hn := mt ((K.centre _ _).mp hc a).mp hne
    unfold allowed at hn
    push Not at hn
    obtain ⟨i,hi,he⟩ := hn
    exact ⟨i,hit i a he (hi.symm ▸ ha),hi⟩
  rintro i ⟨hs,ha⟩
  refine ⟨⟨_,hf _,ha⟩,?_⟩
  have h₀ := H.overlap (i := i) (hf _) ha
  obtain ⟨a,hm,hne⟩ := H.alternative h₀ (f (G.src i))
  have hn := mt ((K.send _ _).mp hs a).mp hne
  unfold other at hn
  push Not at hn
  obtain ⟨j,hj,hne',he⟩ := hn
  exact ⟨j,hit j a he (hj.symm ▸ hm),hj,hne'⟩

theorem unique_centre (H : G.Valid m h) (K : G.Valid n k) (hf : G.extendsList m f)
    (kf : G.extendsList n f) (he : ∀ v, G.exposed m v ↔ G.exposed n v) :
    h = k := by
  funext v
  cases hm : h v with
  | none =>
    by_cases hk : k v = none
    · exact hk.symm
    exact (K.soft_of_exposed ((he v).mp (changed H K hf kf hm hk))).symm
  | some a =>
    cases hn : k v with
    | none =>
      have ht := H.soft_of_exposed ((he v).mpr (changed K H kf hf hn (by simp [hm])))
      rw [hm] at ht
      exact ht
    | some b =>
      have ha := ((H.centre _ _).mp hm _).mp (hf v)
      have hb := ((K.centre _ _).mp hn _).mp (kf v)
      exact congrArg some (ha.symm.trans hb)
end Response.ER.Warning.Net
