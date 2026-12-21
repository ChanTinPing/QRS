module

public import ERPortWalk
public import ERMacroFactory
@[expose] public section

/-! Local star words and their public port ordering. The equality
partition of the public tape is preserved by successful packing. -/
noncomputable section
namespace Response.ERLower.Macro
open Finset Equiv Response.ER Response.ER.Profile
open scoped Classical

variable {d : ℝ} {K : ℕ → ℕ} {i k : ℕ} (z : Draw d K i)

def starNames : PairWord (I d (K i) i × W (K i)) (M d (K i) i) :=
  fun u =>
    let a := (slots d (K i) i).symm u
    (a.1,block (z a.1) a.2)

abbrev Fits (z : Draw d K i) :=
  Nonempty (FactoryPacking (fun j => blocks d (K i) i j (z j)) (word d K i z))

theorem packed_eq {J V : Type} [Fintype V] [Fintype J] {m n b : ℕ} [NeZero n]
    (p : J × Slots b ≃ Slots m) (A : J → PairWord V b)
    (hz : Nonempty (FactoryPacking A (packedFactoryWord (n := n) p A)))
    (u v : Slots m) : packedFactoryWord (n := n) p A u = packedFactoryWord (n := n) p A v ↔
      (p.symm u).1 = (p.symm v).1 ∧
        A (p.symm u).1 (p.symm u).2 = A (p.symm v).1 (p.symm v).2 := by
  have hc : (∑ j, factoryActive (A j)) ≤ n := by
    simpa only [Fintype.card_sigma,Fintype.card_fin,factoryActive] using
      Fintype.card_le_of_injective hz.some.names hz.some.names.injective
  rw [packedFactoryWord,dite_eq_left hc]
  simp only [Function.Embedding.apply_eq_iff_eq]
  suffices ∀ (j j' : J) (r r' : Slots b),
      (⟨j,⟨A j r,pairDegree_pos_at (A j) r⟩⟩ : Σ t, {w : V // 0 < pairDegree (A t) w}) =
        ⟨j',⟨A j' r',pairDegree_pos_at (A j') r'⟩⟩ ↔ j = j' ∧ A j r = A j' r' from
    this (p.symm u).1 (p.symm v).1 (p.symm u).2 (p.symm v).2
  intro j j' r r'
  constructor
  · intro h
    exact ⟨congrArg Sigma.fst h,congrArg (fun x : Σ t, {w // 0 < pairDegree (A t) w} =>
      x.2.val) h⟩
  · rintro ⟨e,h⟩
    change j = j' at e
    subst j'
    apply congrArg (Sigma.mk j)
    exact Subtype.ext h

theorem same_names (hz : Fits z) (u v : Slots (M d (K i) i)) :
    word d K i z u = word d K i z v ↔ starNames z u = starNames z v := by
  rw [starNames,Prod.mk.injEq]
  exact packed_eq (n := host i) (slots d (K i) i) (fun j => block (z j)) hz u v

variable (s : MarkedSample (M d (K i) i) k)
    (j : I d (K i) i) (a : Fin (count (z j)))

def port (b : Fin ((z j).val+1)) :=
  s.1.symm (slots d (K i) i (j,(positions (z j)).symm (a,b)))

theorem port_name (b : Fin ((z j).val+1)) :
    (starNames z ∘ s.1) (port z s j a b) = (j,name (z j) a) := by
  rw [Function.comp_apply,port,apply_symm_apply]
  unfold starNames
  rw [symm_apply_apply]
  simp [block]

theorem port_injective : Function.Injective (port z s j a) := by
  intro b c h
  simpa [port] using h

theorem all_ports (u : Slots (M d (K i) i)) :
    ∃ j a b, port z s j a b = u := by
  obtain ⟨⟨j,t⟩,ht⟩ := (slots d (K i) i).surjective (s.1 u)
  exact ⟨j,(positions (z j) t).1,(positions (z j) t).2,by
    simp only [port,Prod.mk.eta,symm_apply_apply,ht]⟩

theorem same_star (u : Slots (M d (K i) i)) :
    (starNames z ∘ s.1) u = (j,name (z j) a) ↔ ∃ b, port z s j a b = u := by
  obtain ⟨l,c,b,rfl⟩ := all_ports z s u
  rw [port_name]
  constructor
  · rintro h
    have e : l = j := congrArg Prod.fst h
    subst l
    have e : c = a := (name (z j)).injective (congrArg Prod.snd h)
    subst c
    exact ⟨b,rfl⟩
  · rintro ⟨t,h⟩
    rw [← port_name z s l c b,← h,port_name]

def legal {n : ℕ} (g out : Fin n → Option (Fin k)) :=
  (∃ c, ∀ b, g b ≠ some c) ∧
  ∀ b c, out b = some c ↔ (univ.filter fun t => ∀ a, a ≠ b → g a ≠ some t) = {c}

def starOK := ∀ j a, legal (s.2.1 ∘ port z s j a) (s.2.2 ∘ port z s j a)

theorem star_except (b : Fin ((z j).val+1)) :
    missingExcept (starNames z ∘ s.1) s.2.1 (port z s j a b) =
    (univ.filter fun t => ∀ c, c ≠ b → s.2.1 (port z s j a c) ≠ some t) := by
  ext t
  simp only [missingExcept,mem_filter,mem_univ,true_and,port_name,same_star]
  constructor
  · intro h c ne
    exact h _ ⟨c,rfl⟩ ((port_injective z s j a).ne ne)
  · rintro h _ ⟨c,rfl⟩ ne
    exact h c (mt (congrArg _) ne)

theorem valid [NeZero k] (ok : starOK z s) :
    ValidMessages (starNames z ∘ s.1) s.2.1 s.2.2 := by
  constructor
  · intro x
    by_cases h : ∃ u, (starNames z ∘ s.1) u = x
    · obtain ⟨u,rfl⟩ := h
      obtain ⟨l,c,b,rfl⟩ := all_ports z s u
      rw [port_name]
      obtain ⟨t,ht⟩ := (ok l c).1
      refine ⟨t,mem_filter.mpr ⟨mem_univ _,fun v hv => ?_⟩⟩
      obtain ⟨b',rfl⟩ := (same_star _ _ _ _ _).mp hv
      exact ht b'
    exact ⟨0,mem_filter.mpr ⟨mem_univ _,fun u e => (h ⟨u,e⟩).elim⟩⟩
  · intro u t
    obtain ⟨l,c,b,rfl⟩ := all_ports z s u
    rw [star_except]
    exact (ok l c).2 b t

#print axioms same_names
#print axioms valid
end Response.ERLower.Macro
