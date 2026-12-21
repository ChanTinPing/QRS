module

public import TerminalDegreeActualForkChains
public import TerminalDegreeDAGForkChain
@[expose] public section

/-! Clipping a topological three-part first-extra roster preserves the
ordinary parent-chain proof from the true marked tips. The right arm
has its own cutoff, not the cutoff index of the left arm. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset Relation
noncomputable section

theorem degree_triple_parent_restrict
    (pre late : List (ℕ×ℕ×ℕ)) (hN : ((pre++late).map Prod.fst).Nodup)
    (x y : ℕ) (hx : x∈late.map Prod.fst)
    (h : degreeTripleParent (pre++late) x y) : degreeTripleParent late x y := by
  obtain ⟨v,hv,hX,hY⟩:=h
  refine ⟨v,?_,hX,hY⟩
  rw [List.map_append,List.nodup_append] at hN
  rcases List.mem_append.mp hv with hw|hw
  · exact (hN.2.2 (List.mem_map.mpr ⟨v,hw,hX⟩) hx).elim
  · exact hw

theorem degree_chain_on_mono {A : Type*} (p q : A→A→Prop) (l : List A)
    (h : degreeAncestryChain p l) (hM : ∀ x∈l,∀ y∈l,p x y→q x y) :
    degreeAncestryChain q l := by
  induction l with
  | nil => trivial
  | cons x xs ih =>
    cases xs with
    | nil => trivial
    | cons y ys =>
      exact ⟨hM y (List.mem_cons_of_mem _ List.mem_cons_self) x List.mem_cons_self h.1,
        ih h.2 (fun a ha b hb h=>hM a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb) h)⟩

theorem degree_fork_drop_right
    (h a b : List (ℕ×ℕ×ℕ)) (n : ℕ) :
    (h++b).drop (min n h.length+(n-h.length-a.length)) =
      h.drop n++b.drop (n-h.length-a.length) := by
  by_cases hn : n≤h.length
  · have h0 : n-h.length-a.length=0 := by omega
    rw [min_eq_left hn,h0,Nat.add_zero,List.drop_zero,List.drop_append_of_le_length hn]
  · have hh : h.length≤n := by omega
    rw [min_eq_right hh,List.drop_append]
    have h0 : h.drop n=[] := List.drop_eq_nil_iff.mpr hh
    simp [h0]

theorem degree_clipped_fork_parent_reach
    (h a b : List (ℕ×ℕ×ℕ)) (n : ℕ) (z y : ℕ)
    (hN : ((h++a++b).map Prod.fst).Nodup)
    (hA : degreeAncestryChain (degreeTripleParent (h++a++b)) ((h++a).map Prod.fst))
    (hB : degreeAncestryChain (degreeTripleParent (h++a++b)) ((h++b).map Prod.fst))
    (hz : ((h++a).map Prod.fst).getLast?=some z)
    (hy : h++b=[] ∨ ((h++b).map Prod.fst).getLast?=some y) :
    ∀ v∈((h++a++b).drop n).map Prod.fst,
      ∃ u,(u=z∨u=y) ∧ ReflTransGen (degreeTripleParent ((h++a++b).drop n)) u v := by
  classical
  let F := h++a++b
  let T := F.drop n
  let P := F.take n
  let A := (h++a).drop n
  let j := min n h.length+(n-h.length-a.length)
  let B := (h++b).drop j
  have hN' : ((P++T).map Prod.fst).Nodup := by simpa [P,T,F] using hN
  have hT : T=A++b.drop (n-h.length-a.length) := by
    change ((h++a)++b).drop n = _
    rw [List.drop_append_eq_append_drop,List.length_append,Nat.sub_sub]
  have hA' : A=h.drop n++a.drop (n-h.length) := List.drop_append_eq_append_drop
  have hB' : B=h.drop n++b.drop (n-h.length-a.length) := degree_fork_drop_right h a b n
  have hIncA (x) (hx : x∈A.map Prod.fst) : x∈T.map Prod.fst := by
    rw [hT,List.map_append]; exact List.mem_append_left _ hx
  have hIncB (x) (hx : x∈B.map Prod.fst) : x∈T.map Prod.fst := by
    rw [hT,hA',List.map_append,List.map_append]
    rw [hB',List.map_append] at hx
    simpa only [List.mem_append,or_assoc] using
      (show x∈(h.drop n).map Prod.fst ∨
        (x∈(a.drop (n-h.length)).map Prod.fst ∨ x∈(b.drop (n-h.length-a.length)).map Prod.fst) from
        (List.mem_append.mp hx).imp id Or.inr)
  have hCover (x) (hx : x∈T.map Prod.fst) : x∈A.map Prod.fst ∨ x∈B.map Prod.fst := by
    rw [hT,List.map_append] at hx
    rcases List.mem_append.mp hx with hx|hx
    · exact Or.inl hx
    · exact Or.inr (by rw [hB',List.map_append]; exact List.mem_append_right _ hx)
  have hAc : degreeAncestryChain (degreeTripleParent F) (A.map Prod.fst) := by
    simpa [A,F] using degree_chain_drop (degreeTripleParent F) ((h++a).map Prod.fst) n hA
  have hBc : degreeAncestryChain (degreeTripleParent F) (B.map Prod.fst) := by
    simpa [B,F] using degree_chain_drop (degreeTripleParent F) ((h++b).map Prod.fst) j hB
  have hMono (x y) (hx : x∈T.map Prod.fst) (hh : degreeTripleParent F x y) :
      degreeTripleParent T x y := by
    apply degree_triple_parent_restrict P T hN' x y hx
    simpa [P,T] using hh
  have hcA := degree_chain_on_mono _ (degreeTripleParent T) _ hAc (fun x hx y _ h=>hMono x y (hIncA x hx) h)
  have hcB := degree_chain_on_mono _ (degreeTripleParent T) _ hBc (fun x hx y _ h=>hMono x y (hIncB x hx) h)
  intro v hv
  rcases hCover v hv with hv|hv
  · obtain ⟨u,hu,hR⟩:=degree_chain_last_reaches _ _ hcA v hv
    have hu' : ((h++a).map Prod.fst).getLast?=some u := by
      apply degree_chain_drop_last ((h++a).map Prod.fst) n
      simpa [A] using hu
    rw [hz] at hu'
    exact ⟨u,Or.inl (Option.some.inj hu').symm,hR⟩
  · obtain ⟨u,hu,hR⟩:=degree_chain_last_reaches _ _ hcB v hv
    have hu' : ((h++b).map Prod.fst).getLast?=some u := by
      apply degree_chain_drop_last ((h++b).map Prod.fst) j
      simpa [B] using hu
    have hY : ((h++b).map Prod.fst).getLast?=some y := by
      rcases hy with h0|hY
      · simp [h0] at hu'
      · exact hY
    rw [hY] at hu'
    exact ⟨u,Or.inr (Option.some.inj hu').symm,hR⟩

#print axioms degree_clipped_fork_parent_reach
end
end JSP960.TerminalDegreeAdaptive
