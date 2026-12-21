module

public import TerminalDegreeExactDefectSpines
public import TerminalDegreeFrozenSuffixCount
public import BookSingleSurvivalPathLayout
@[expose] public section

/-! The two actual paths are deduplicated by their longest common
**logical** prefix, not by the underlying physical triangle type.
The retained birth labels on the three ordered parts are all distinct. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
open JSP960.BookSingleSurvival Catalog Visits PriorCompetition ScaffoldClosure SeedAndAncestors PathLayout CompetitionCones
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {R : Type*} {g : Graph} {os : List Offer} {L : ℕ}
local instance : DecidableEq (Address R g os L) := Classical.decEq _

theorem degree_ancestry_word_prefix (r : R) (f : Finset (HostEdge g))
    (p : List (OfferType os)) (hCap : p.length≤L+1) (o : Address R g os L)
    (ho : o∈ancestryAddresses (rootCall r f) p) :
    word o <+: p ∧ ∃ (j : ℕ) (hj : j<p.length),
      o=addressAt (rootCall r f) p ⟨j,hj⟩ ∧ (word o).length=j+1 := by
  obtain ⟨j,hj,he⟩:=List.getElem_of_mem ho
  have hn : j<p.length := by simpa only [ancestry_length] using hj
  rw [ancestry_addressAt (rootCall r f) p ⟨j,hn⟩] at he
  have hw := addressAt_word r f p hCap ⟨j,hn⟩
  have hLen := addressAt_word_length r f p hCap ⟨j,hn⟩
  exact ⟨he ▸ (hw ▸ List.take_prefix _ _),j,hn,he.symm,he ▸ hLen⟩

theorem degree_ancestry_word_nodup (r : R) (f : Finset (HostEdge g))
    (p : List (OfferType os)) (hCap : p.length≤L+1) :
    (ancestryAddresses (rootCall (L:=L) r f) p).Nodup := by
  apply List.nodup_iff_injective_get.mpr
  intro i j he
  have hi : i.val<p.length := by simpa only [ancestry_length] using i.2
  have hj : j.val<p.length := by simpa only [ancestry_length] using j.2
  change (ancestryAddresses (rootCall r f) p)[i.val] =
    (ancestryAddresses (rootCall r f) p)[j.val] at he
  rw [ancestry_addressAt (rootCall r f) p ⟨i.val,hi⟩,
    ancestry_addressAt (rootCall r f) p ⟨j.val,hj⟩] at he
  have hh := congrArg (fun a : Address R g os L=>(word a).length) he
  dsimp only at hh
  rw [addressAt_word_length r f p hCap ⟨i.val,hi⟩,
    addressAt_word_length r f p hCap ⟨j.val,hj⟩] at hh
  apply Fin.ext
  change i.val+1=j.val+1 at hh
  exact Nat.add_right_cancel hh

theorem degree_ancestry_suffix_word_longer (r : R) (f : Finset (HostEdge g))
    (s u : List (OfferType os)) (hCap : (s++u).length≤L+1)
    (o : Address R g os L) (ho : o∈ancestryAddresses (follow (rootCall r f) s) u) :
    word o <+: s++u ∧ s.length<(word o).length := by
  let c : Call R g os L := rootCall (L:=L) r f
  have hp : o∈ancestryAddresses c (s++u) := by
    rw [degree_ancestry_append]
    exact List.mem_append_right _ ho
  obtain ⟨hPre,j,hj,he,hLen⟩:=degree_ancestry_word_prefix r f (s++u) hCap o hp
  refine ⟨hPre,?_⟩
  rw [hLen]
  by_contra! hBad
  have hS : j<s.length := by omega
  have hPreWord : o∈ancestryAddresses c s := by
    have hu : o=(ancestryAddresses c (s++u))[j]'(by rw [ancestry_length]; exact hj) :=
      he.trans (ancestry_addressAt c (s++u) ⟨j,hj⟩).symm
    have hJ : j<(ancestryAddresses c s).length := by
      simpa only [ancestry_length] using hS
    simp only [degree_ancestry_append,List.getElem_append_left hJ] at hu
    exact hu ▸ List.getElem_mem hJ
  have hn := degree_ancestry_word_nodup r f (s++u) hCap
  rw [degree_ancestry_append,List.nodup_append] at hn
  exact hn.2.2 hPreWord ho

theorem degree_fork_roster_nodup (r : R) (f : Finset (HostEdge g))
    (s a b : List (OfferType os)) (hA : (s++a).length≤L+1) (hB : (s++b).length≤L+1)
    (hCommon : ∀ p,p <+: s++a → p <+: s++b → p <+: s) :
    (ancestryAddresses (rootCall (L:=L) r f) s ++ ancestryAddresses (follow (rootCall r f) s) a ++
      ancestryAddresses (follow (rootCall r f) s) b).Nodup := by
  let c : Call R g os L := rootCall (L:=L) r f
  have hN1 := degree_ancestry_word_nodup r f (s++a) hA
  have hN2 := degree_ancestry_word_nodup r f (s++b) hB
  rw [degree_ancestry_append] at hN1 hN2
  apply List.nodup_append.mpr
  refine ⟨hN1,(List.nodup_append.mp hN2).2.1,?_⟩
  intro o ho hb
  rcases List.mem_append.mp ho with hh|ha
  · exact (List.nodup_append.mp hN2).2.2 hh hb
  · have h1 := degree_ancestry_suffix_word_longer r f s a hA o ha
    have h2 := degree_ancestry_suffix_word_longer r f s b hB o hb
    have hm := (hCommon (word o) h1.1 h2.1).length_le
    omega

theorem degree_fresh_from_nodup (U : Finset ℕ) (s : List ℕ)
    (hN : s.Nodup) (hU : ∀ v∈s,v∉U) :
    degreeFreshAlong U s := by
  induction s generalizing U with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨hx,hxs⟩:=List.nodup_cons.mp hN
    refine ⟨hU x List.mem_cons_self,ih (insert x U) hxs ?_⟩
    intro z hz hh
    rcases mem_insert.mp hh with rfl|hm
    · exact hx hz
    · exact hU z (List.mem_cons_of_mem _ hz) hm

theorem degree_fork_births_fresh (r : R) (f : Finset (HostEdge g))
    (s a b : List (OfferType os)) (hA : (s++a).length≤L+1) (hB : (s++b).length≤L+1)
    (hCommon : ∀ p,p <+: s++a → p <+: s++b → p <+: s)
    (born : Address R g os L→ℕ) (U : Finset ℕ)
    (hI : Set.InjOn born (↑((DegreeSpineCodes (rootCall (L:=L) r f) (s++a) (s++b)).toFinset) : Set (Address R g os L)))
    (hU : ∀ o∈DegreeSpineCodes (rootCall r f) (s++a) (s++b),born o∉U) :
    degreeFreshAlong U (((ancestryAddresses (rootCall r f) s).map born ++
      (ancestryAddresses (follow (rootCall r f) s) a).map born)++
      (ancestryAddresses (follow (rootCall r f) s) b).map born) := by
  classical
  let c : Call R g os L := rootCall (L:=L) r f
  let pts := ancestryAddresses c s ++ ancestryAddresses (follow c s) a ++ ancestryAddresses (follow c s) b
  have hn : pts.Nodup := degree_fork_roster_nodup r f s a b hA hB hCommon
  have hIn (o : Address R g os L) (ho : o∈pts) :
      o∈DegreeSpineCodes c (s++a) (s++b) := by
    unfold DegreeSpineCodes
    rw [degree_ancestry_append,degree_ancestry_append]
    simp only [pts,List.mem_append] at ho ⊢
    tauto
  have hN : (pts.map born).Nodup :=
    List.Nodup.map_on (fun a ha b hb h=>hI (List.mem_toFinset.mpr (hIn a ha))
      (List.mem_toFinset.mpr (hIn b hb)) h) hn
  have hAway (v : ℕ) (hv : v∈pts.map born) : v∉U := by
    obtain ⟨o,ho,rfl⟩:=List.mem_map.mp hv
    exact hU o (hIn o ho)
  simpa only [pts,List.map_append] using degree_fresh_from_nodup U (pts.map born) hN hAway

#print axioms degree_fork_births_fresh
end
end JSP960.TerminalDegreeAdaptive
