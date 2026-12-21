module

public import Response.ER.Fibre
@[expose] public section

open Finset Response.ER.Warning
noncomputable section
namespace Response.Regular
variable {S V C : Type} [Fintype V] [DecidableEq C]

def lostHard (h j : V → Option C) (σ : Equiv.Perm C) :=
  univ.filter fun v => h v ≠ none ∧ j v ≠ (h v).map σ

def internallySupported (G : Net S V) (m : S → Option C) (h : V → Option C)
    (U : Finset V) :=
  ∀ v ∈ U, ∃ a b, h v = some a ∧ b ≠ a ∧
    ∀ i, G.dst i = v → m i = some b → G.src i ∈ U

theorem lost_support {G : Net S V} {m n : S → Option C} {h j : V → Option C}
    (hm : G.Valid m h) (hn : G.Valid n j) (σ : Equiv.Perm C) :
    internallySupported G m h (lostHard h j σ) := by
  intro v hv
  obtain ⟨_,l,d⟩ := mem_filter.mp hv
  obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp l
  rw [ha,Option.map_some] at d
  obtain ⟨c,hc,ne⟩ : ∃ c, G.allowed n v c ∧ c ≠ σ a := by
    cases e : j v with
    | none => exact hn.alternative e _
    | some c =>
      exact ⟨c,((hn.centre v c).mp e c).mpr rfl,fun q => d (e.trans (congrArg some q))⟩
  refine ⟨a,σ.symm c,ha,fun e => ne (by rw [← e,Equiv.apply_symm_apply]),?_⟩
  intro i hi he
  have e := hm.sent he
  refine mem_filter.mpr ⟨mem_univ _,by rw [e]; simp,?_⟩
  rw [e,Option.map_some,Equiv.apply_symm_apply]
  intro h'
  have r := ((hn.centre (G.src i) c).mp h' c).mpr rfl
  have a := (hn.overlap (i:=i) r (hi.symm ▸ hc))
  rw [h'] at a
  contradiction

end Response.Regular
