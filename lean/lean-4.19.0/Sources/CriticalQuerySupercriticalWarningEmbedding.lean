module

public import CriticalQuerySupercriticalWarningLocal
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {A V : Type*} [Fintype A] [Fintype V] [DecidableEq A] [DecidableEq V]

omit [DecidableEq A] [DecidableEq V] in
theorem native_peel_neighbours_embedded
    (G : SimpleGraph A) (H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (f : A↪V) (hAdj : ∀ a b,G.Adj a b↔H.Adj (f a) (f b))
    (hFull : ∀ a y,H.Adj (f a) y→∃ b,f b=y) (a : A) :
    (nativePeelNeighbours G a).map f=nativePeelNeighbours H (f a) := by
  ext y
  simp only [mem_map,nativePeelNeighbours,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨b,hb,rfl⟩
    exact (hAdj a b).mp hb
  · intro h
    obtain ⟨b,rfl⟩ := hFull a y h
    exact ⟨b,(hAdj a b).mpr h,rfl⟩

theorem native_peel_warning_embedded
    (G : SimpleGraph A) (H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (f : A↪V) (hAdj : ∀ a b,G.Adj a b↔H.Adj (f a) (f b))
    (hFull : ∀ a y,H.Adj (f a) y→∃ b,f b=y) (d t : ℕ) (a b : A) :
    nativePeelWarning G d t a b=nativePeelWarning H d t (f a) (f b) := by
  induction t generalizing a b with
  | zero => rfl
  | succ t ih =>
    have hSets : (((nativePeelNeighbours G a).erase b).filter
        (fun z=>nativePeelWarning G d t z a=true)).map f=
      ((nativePeelNeighbours H (f a)).erase (f b)).filter
        (fun z=>nativePeelWarning H d t z (f a)=true) := by
      ext y
      simp only [mem_map,mem_filter,mem_erase]
      constructor
      · rintro ⟨z,⟨⟨hne,hz⟩,hw⟩,rfl⟩
        exact ⟨⟨fun he=>hne (f.injective he),by rw [←native_peel_neighbours_embedded G H f hAdj hFull a]; exact mem_map.mpr ⟨z,hz,rfl⟩⟩,
          (ih z a).symm.trans hw⟩
      · rintro ⟨⟨hne,hy⟩,hw⟩
        rw [←native_peel_neighbours_embedded G H f hAdj hFull a] at hy
        obtain ⟨z,hz,rfl⟩ := mem_map.mp hy
        exact ⟨z,⟨⟨fun he=>hne (congrArg f he),hz⟩,(ih z a).trans hw⟩,rfl⟩
    have hCard := congrArg Finset.card hSets
    rw [card_map] at hCard
    simp only [nativePeelWarning,hCard]

theorem native_peel_rooted_survival_embedded
    (G : SimpleGraph A) (H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (f : A↪V) (hAdj : ∀ a b,G.Adj a b↔H.Adj (f a) (f b))
    (hFull : ∀ a y,H.Adj (f a) y→∃ b,f b=y) (d t : ℕ) (a : A) :
    a∈nativeParallelPeel G d (t+1)↔f a∈nativeParallelPeel H d (t+1) := by
  rw [←native_warning_survivors_eq_parallel_peeling,←native_warning_survivors_eq_parallel_peeling]
  have hSets : ((nativePeelNeighbours G a).filter (fun z=>nativePeelWarning G d t z a=true)).map f=
      (nativePeelNeighbours H (f a)).filter (fun z=>nativePeelWarning H d t z (f a)=true) := by
    ext y
    simp only [mem_map,mem_filter]
    constructor
    · rintro ⟨z,⟨hz,hw⟩,rfl⟩
      exact ⟨by rw [←native_peel_neighbours_embedded G H f hAdj hFull a]; exact mem_map.mpr ⟨z,hz,rfl⟩,
        (native_peel_warning_embedded G H f hAdj hFull d t z a).symm.trans hw⟩
    · rintro ⟨hy,hw⟩
      rw [←native_peel_neighbours_embedded G H f hAdj hFull a] at hy
      obtain ⟨z,hz,rfl⟩ := mem_map.mp hy
      exact ⟨z,⟨hz,(native_peel_warning_embedded G H f hAdj hFull d t z a).trans hw⟩,rfl⟩
  have hCard := congrArg Finset.card hSets
  rw [card_map] at hCard
  simp only [nativeWarningSurvivors,mem_filter,mem_univ,true_and,hCard]

#print axioms native_peel_rooted_survival_embedded
end
end JSP960.CriticalQuery.FixedSample

