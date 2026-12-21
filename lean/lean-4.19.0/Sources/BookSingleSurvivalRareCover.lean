module

public import BookSingleSurvivalMarkedReplay
public import BookSingleSurvivalPreparedCalibration
@[expose] public section

/-!
# Genuine clock repeats reduce to a short defect or an actual long path

The stopping cut only trims the *witness extraction* transcript.
The private branches used for probability estimates keep their original
remaining fuel; the earlier side-failure events are not shortened.
-/
namespace JSP960.BookSingleSurvival.RareCover
open TerminalInvariants RemovalProcess Catalog Eager Replay Visits VisitUnique TapeSupport
open CanonicalDefect DefectPaths PriorCompetition PreparedWitness
open JSP960.BookJointSurvival
open scoped List
universe u v
noncomputable section

variable {Root : Type u} {V : Type v} [LinearOrder V]
variable {g : Graph} {os : List Offer} {L : Nat}

def stopBefore {A : Type*} (hit : A → Bool) : List A → List A
  | [] => []
  | a::as => if hit a then [] else a :: stopBefore hit as

theorem stopBefore_prefix {A : Type*} (hit : A → Bool) (xs : List A) :
    stopBefore hit xs <+: xs := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    cases hx : hit x
    · obtain ⟨rest,h⟩ := ih
      exact ⟨rest,by simp [stopBefore,hx,h]⟩
    · exact ⟨x::xs,by simp [stopBefore,hx]⟩

theorem stopBefore_safe {A : Type*} (hit : A → Bool) (xs : List A) :
    ∀ x ∈ stopBefore hit xs, hit x = false := by
  induction xs with
  | nil => simp [stopBefore]
  | cons x xs ih =>
    intro y hy
    cases hx : hit x
    · simp [stopBefore,hx] at hy
      rcases hy with rfl | hy
      · exact hx
      · exact ih y hy
    · simp [stopBefore,hx] at hy

theorem stopBefore_eq_of_no_target {A : Type*} (hit : A → Bool) (xs : List A)
    (h : ∀ x ∈ xs, hit x = false) : stopBefore hit xs = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [stopBefore,h x List.mem_cons_self,ite_eq_right (by decide : false ≠ true),
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

def longAt (depth : Nat) : Event (Address Root g os L) → Bool
  | .read _ => false
  | .enter o => decide (depth ≤ o.1.history.back.length + 1)

theorem root_log_contains (tags : List Root) (focus : Root → Finset (HostEdge g)) (t : V)
    (fuel : Nat) (get : Address Root g os L → V) (q : Address Root g os L)
    (hq : q ∈ ((book (fun o => catalog (nextCall o)) fuel
      (rootInput tags focus t)).run get).1) :
    ∃ r ∈ tags,
      q ∈ words (canonicalVisits (rootCall r (focus r)) fuel t get).1 := by
  obtain ⟨root,hroot,hr⟩ := book_trace_cover _ _ _ _ _ hq
  obtain ⟨r,hrt,rfl⟩ := List.mem_map.mp hroot
  refine ⟨r,hrt,?_⟩
  have he : words (canonicalVisits (rootCall r (focus r)) fuel t get).1 =
      ((callScan (rootCall r (focus r)) fuel t).run get).1 :=
    congrArg Prod.fst (canonicalVisits_replays (rootCall r (focus r)) fuel t get)
  exact he.symm ▸ hr

/-- A raw physical-type repeat is already in the real full tape of
one or two retained roots. This lemma does not enlarge to the set of
hypothetical replays at unrelated first-level candidates. -/
theorem book_conflict_root_subset (tags : List Root) (focus : Root → Finset (HostEdge g)) (t : V)
    (fuel : Nat) (get : Address Root g os L → V)
    (hb : ¬NoConflict (fun (o : Address Root g os L) => o.2.1)
      ((book (fun o => catalog (nextCall o)) fuel
        (rootInput tags focus t)).run get).1) :
    ∃ r ∈ tags, ∃ s ∈ tags,
      (r = s ∧ ¬NoConflict (fun (o : Address Root g os L) => o.2.1)
        (words (canonicalVisits (rootCall r (focus r)) fuel t get).1))
      ∨
      (r ≠ s ∧ ¬NoConflict (fun (o : Address Root g os L) => o.2.1)
        (words ((canonicalVisits (rootCall r (focus r)) fuel t get).1 ++
          (canonicalVisits (rootCall s (focus s)) fuel t get).1))) := by
  classical
  unfold NoConflict at hb
  push Not at hb
  obtain ⟨p,hp,q,hq,he,hn⟩ := hb
  obtain ⟨r,hr,hPr⟩ := root_log_contains tags focus t fuel get p hp
  obtain ⟨s,hs,hQs⟩ := root_log_contains tags focus t fuel get q hq
  refine ⟨r,hr,s,hs,?_⟩
  by_cases hrs : r = s
  · subst s
    exact Or.inl ⟨rfl,fun h => hn (h p hPr q hQs he)⟩
  · exact Or.inr ⟨hrs,fun h => hn (h p (by rw [words_append]; exact List.mem_append_left _ hPr)
      q (by rw [words_append]; exact List.mem_append_right _ hQs) he)⟩

theorem rawSupport_prefix {roots : Call Root g os L → Prop} {tr short : List (Event (Address Root g os L))}
    (h0 : RawSupport roots tr) (hp : short <+: tr) : RawSupport roots short := by
  obtain ⟨trail,hTrail⟩ := hp
  intro pre e post hs
  exact h0 pre e (post++trail) (by rw [← hTrail,hs]; simp [List.append_assoc])

/-- The cut is allowed to drop all post-cut events, including eager
reads. No repeat beyond a cut is asserted to be visible before it. -/
theorem short_or_long_defect (hinit : ∀ T ∈ os, Eligible g T)
    (roots : Call Root g os L → Prop)
    (tr : List (Event (Address Root g os L))) (h : ∀ e ∈ tr, Legal e.address)
    (hs : RawSupport roots tr) (hn : tr.Nodup) (depth : Nat)
    (seed : Finset Edge) (known : Finset Nat)
    (hCanon : ∀ e ∈ seed, e.1 < e.2)
    (hKnown : ∀ e ∈ seed, e.1 ∈ known ∧ e.2 ∈ known)
    (hSeed : seed ⊆ g.toFinset) (hTF : ∀ t : Offer, ¬faceEdges t ⊆ seed)
    (owner : Edge → Call Root g os L)
    (hRoot : ∀ c, roots c → ∀ e ∈ (physicalCall c).focus, e ∈ seed ∧ owner e = c)
    (hb : ¬NoConflict (fun o : Address Root g os L => o.2.1) (words tr)) :
    (∃ o : Address Root g os L, .enter o ∈ tr ∧ depth ≤ o.1.history.back.length+1) ∨
    (∃ x ∈ known, ∃ y ∈ known, x ≠ y ∧ edge x y ∈ g.toFinset ∧ edge x y ∉ seed) ∨
    ∃ (pre : List (Event (Op Root g os L))) (o : Op Root g os L)
      (post : List (Event (Op Root g os L))),
      stopBefore (longAt depth) tr = pre.map erase ++ .enter o.1 :: post.map erase ∧
      o.1.1.history.back.length + 1 < depth ∧
      Nonempty (Chronological.ExtraAt (spec hinit roots) pre.reverse o) := by
  classical
  let small := stopBefore (longAt depth) tr
  have hPrefix : small <+: tr := stopBefore_prefix _ _
  have hSmall : ∀ e ∈ small, Legal e.address := fun e he => h e (hPrefix.sublist.subset he)
  rcases canonical_supported_first_defect hinit roots small hSmall
    (rawSupport_prefix hs hPrefix) (hPrefix.sublist.nodup hn)
    seed known hCanon hKnown hSeed hTF owner hRoot with hNo | hInit | ⟨pre,o,post,he,hx⟩
  · left
    by_contra! hNoLong
    have hCut : small = tr := stopBefore_eq_of_no_target _ _ (by
      intro e he
      cases e with
      | read _ => rfl
      | enter q => simp [longAt,not_le.mpr (hNoLong q he)])
    rw [hCut] at hNo
    exact hb hNo
  · exact Or.inr (Or.inl hInit)
  · right
    right
    have ho : .enter o.1 ∈ small := by rw [he]; simp
    have hSafe : longAt depth (.enter o.1) = false := stopBefore_safe _ _ _ ho
    have hShort : o.1.1.history.back.length + 1 < depth := by simpa [longAt] using hSafe
    exact ⟨pre,o,post,he,hShort,hx⟩

theorem pathConditions_prefix
    (get : Address Root g os L → ℝ) (c : Call Root g os L) (fuel : ℕ) (t : ℝ)
    (p q : List (OfferType os)) (h : pathConditions get fuel c t (p++q)) :
    pathConditions get fuel c t p := by
  induction p generalizing fuel c t with
  | nil => cases fuel <;> trivial
  | cons a p ih =>
    cases fuel with
    | zero => exact h
    | succ j => exact ⟨h.1,ih (nextCall (c,a)) j (get (c,a)) h.2⟩

/-- A long selected path can retain precisely the first cutoff-many
births, with all earlier side-tests at their untouched original fuel. -/
theorem actual_long_path_of_deep_entry
    (r : Root) (focus : Finset (HostEdge g))
    (fuel : ℕ) (hCap : fuel ≤ L+1) (t : ℝ) (get : Address Root g os L → ℝ)
    (depth : ℕ) (o : Address Root g os L)
    (ho : .enter o ∈ (canonicalVisits (rootCall r focus) fuel t get).1)
    (hDeep : depth ≤ o.1.history.back.length+1) :
    ∃ p : List (OfferType os), p.length = depth ∧
      pathConditions get fuel (rootCall r focus) t p := by
  obtain ⟨p,hpNZ,hLen,hLast,_,hC⟩ := actual_path_with_competitor_losses
    (rootCall r focus) fuel t get o ho
  have hPos := List.length_pos_iff.mpr hpNZ
  let j : Fin p.length := ⟨p.length-1,by omega⟩
  have he : PathLayout.addressAt (rootCall (L:=L) r focus) p j = o := by
    rw [List.getLast?_eq_getElem?] at hLast
    have hi : (ancestryAddresses (rootCall (L:=L) r focus) p).length - 1 <
        (ancestryAddresses (rootCall (L:=L) r focus) p).length := by
      rw [PathLayout.ancestry_length]
      omega
    rw [List.getElem?_eq_getElem hi] at hLast
    have hj : (ancestryAddresses (rootCall (L:=L) r focus) p).length - 1 = j.1 := by
      rw [PathLayout.ancestry_length]
    have hh : (ancestryAddresses (rootCall (L:=L) r focus) p)[j.1]'(by
      rw [PathLayout.ancestry_length]; exact j.2) = o := by
      have hV := Option.some.inj hLast
      simpa only [hj] using hV
    rwa [PathLayout.ancestry_addressAt] at hh
  have hl : o.1.history.back.length + 1 = p.length := by
    rw [← he]
    change (follow (rootCall r focus) (p.take j.1)).history.back.length + 1 = p.length
    have hCap' : (p.take j.1).length + (rootCall (L:=L) (os:=os) r focus).history.back.length ≤ L := by
      simp [rootCall,History.empty,List.length_take]
      change p.length-1 ≤ L
      omega
    rw [follow_history _ _ hCap']
    simp [rootCall,History.empty,List.length_take,j]
    omega
  have hCut : depth ≤ p.length := hl ▸ hDeep
  refine ⟨p.take depth,by simp [List.length_take,min_eq_left hCut],?_⟩
  exact pathConditions_prefix get _ _ _ (p.take depth) (p.drop depth)
    ((List.take_append_drop depth p).symm ▸ hC)

end
end JSP960.BookSingleSurvival.RareCover
