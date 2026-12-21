module

public import SATEnergyFixedWindowClockTest
public import SATEnergyHardWordCore
public import SATEnergyRedrawRead
@[expose] public section

/-! An exchangeable labelled forest still remembers distinct vertices:
the initial jobs followed by the ordered concatenation of all generated
jobs is exactly the list of visits. No born address is empty and a given
child slot can only occur once for each visit of its parent. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 150000
open scoped Classical ENNReal
open Response.ER Response.SATGraph
namespace Response.SATModel.EnergyBridge.WindowTrace
open CensusReturn Schedule

namespace Schedule.Live
variable {S Z : Type} {K : S → Z → ℝ≥0∞} {C : S → Z → List S}
variable {u : List S} {l : List (S × Z)}

theorem ledger (h : Live K C u l) :
    l.map Prod.fst = u ++ l.flatMap (fun r => C r.1 r.2) := by
  induction h with
  | nil => rfl
  | cons hn _ ih => simp only [List.map_cons,List.flatMap_cons,List.cons_append,ih,List.append_assoc]

theorem positive (h : Live K C u l) : ∀ r ∈ l, K r.1 r.2 ≠ 0 := by
  induction h with
  | nil => simp
  | @cons s z t l hn _ ih =>
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hn
    · exact ih _ hr

end Schedule.Live

namespace Path
variable {S : Type} (name : S → Address) (born : S → List Address)

def Children (a : Address) (p : List Address) : Prop :=
  p.Nodup ∧ ∀ b ∈ p, ∃ j : ℕ, b = j::a

theorem charged (l : List S) (h : ∀ x ∈ l, Children (name x) (born x))
    (a : Address) (j : ℕ) :
    (l.flatMap born).count (j::a) ≤ (l.map name).count a := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    rw [List.flatMap_cons,List.count_append,List.map_cons]
    by_cases e : name x = a
    · rw [e,List.count_cons_self]
      have := List.nodup_iff_count_le_one.mp hx.1 (j::a)
      omega
    · have he : j::a ∉ born x := by
        intro he
        obtain ⟨k,hk⟩ := hx.2 _ he
        exact e (List.cons.inj hk).2.symm
      rw [List.count_cons_of_ne e,List.count_eq_zero_of_not_mem he,zero_add]
      exact ht

theorem rooted (l : List S) (u : List Address) (hu : Children [] u)
    (h : ∀ x ∈ l, Children (name x) (born x))
    (eqn : l.map name = u ++ l.flatMap born) :
    ([] :: l.map name).Nodup := by
  rw [List.nodup_iff_count_le_one]
  intro a
  induction a with
  | nil =>
    have he : [] ∉ u := by
      intro hx
      obtain ⟨_,e⟩ := hu.2 _ hx
      contradiction
    have hf : [] ∉ l.flatMap born := by
      intro hx
      obtain ⟨x,hx,he⟩ := List.mem_flatMap.mp hx
      obtain ⟨_,e⟩ := (h x hx).2 _ he
      contradiction
    rw [List.count_cons_self,eqn,List.count_append,List.count_eq_zero_of_not_mem he,
      List.count_eq_zero_of_not_mem hf]
  | cons j a ih =>
    have hc := charged name born l h a j
    rw [List.count_cons_of_ne (by simp),eqn,List.count_append]
    cases a with
    | nil =>
      rw [List.count_cons_self] at ih
      have := List.nodup_iff_count_le_one.mp hu.1 [j]
      omega
    | cons k a =>
      have he : j::k::a ∉ u := by
        intro hx
        obtain ⟨i,hi⟩ := hu.2 _ hx
        simp at hi
      rw [List.count_eq_zero_of_not_mem he,zero_add]
      exact hc.trans (List.count_le_count_cons.trans ih)

theorem path_slots {A : Type} (a : Address) (b : Bool) (d : ℕ) (p : AtWordPort A) (root : Bool) :
    Children a (((off b d p root).map (nameSlot a)).map Prod.fst) := by
  simp only [off,List.map_map,Function.comp_def,nameSlot]
  constructor
  · apply List.Nodup.map (by intro i j hij; exact Fin.ext (List.cons.inj hij).1)
    exact (List.nodup_finRange _).filter _
  · intro r hr
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    exact ⟨i.val,rfl⟩

end Path

namespace Frame
variable {Y : Type} [Fintype Y] (s : Frame Y)

abbrev Trace (s : Frame Y) := List (Inquiry s.X s.u × SideMark s.X s.u)

omit [Fintype Y] in
theorem jobs_slots (t : Inquiry s.X s.u) (m : SideMark s.X s.u)
    (hs : m.1 = (!t.2.1.1)) : Path.Children t.1 ((s.jobs t m).map Prod.fst) := by
  have hp := (perm_down s.l s.r Prod.fst s.matchCount s.L s.R t m hs).map Prod.fst
  rw [List.map_map] at hp
  change List.Perm ((s.jobs t m).map Prod.fst) _ at hp
  have h : Path.Children t.1 ((frontier (s.visible t) (s.symbol m)).map Prod.fst) := by
    unfold frontier
    split
    · exact ⟨List.nodup_nil,by simp⟩
    · exact Path.path_slots _ _ _ _ _
  exact ⟨hp.nodup_iff.mpr h.1,fun b hb => h.2 b (hp.mem_iff.mp hb)⟩

omit [Fintype Y] in
theorem unique_names (x : s.X) (i : Fin s.u) (d : ℕ) {l : s.Trace}
    (h : Live (fresh s.G) s.jobs (s.rootTasks x i d) l) :
    ([] :: l.map (fun p => p.1.1)).Nodup := by
  apply Path.rooted (fun p => p.1.1) (fun p => (s.jobs p.1 p.2).map Prod.fst) l
    ((s.rootTasks x i d).map Prod.fst)
  · have hr := congrArg (List.map Prod.fst) (s.initial_jobs x i d)
    rw [List.map_map] at hr
    change (s.rootTasks x i d).map Prod.fst = _ at hr
    rw [hr]
    exact Path.path_slots _ _ _ _ _
  · intro p hp
    exact s.jobs_slots p.1 p.2 (fresh_flip s.G _ _ (h.positive p hp))
  · have hr := congrArg (List.map Prod.fst) h.ledger
    rw [List.map_map,List.map_append,List.map_flatMap] at hr
    exact hr

/-- The variable mark is evaluated on the *drawn* whole signed word. -/
def hard (hit : Y → Bool) (x : s.X) (i : Fin (Fintype.card s.V)) : Option Bool :=
  let v := (Fintype.equivFin s.V).symm i
  hardMarkFromWordHits hit ⟨s.deg v, fun j => exposedR s.l s.r s.matchCount s.R x ⟨v,j⟩⟩

omit [Fintype Y] in
theorem read_hard (hit : Y → Bool) (x : s.X) (k : Fin (s.u*3)) :
    s.hard hit x (s.names (finProdFinEquiv.symm k)).1 =
      hardMarkFromWordHits hit (s.symbol (true,x,k)).1 := by
  change s.hard hit x (Fintype.equivFin s.V ((balancedPhysical s.l s.r s.matchCount) k).1) = _
  let W := fun v : s.V => hardMarkFromWordHits hit
    ⟨s.deg v, fun j => exposedR s.l s.r s.matchCount s.R x ⟨v,j⟩⟩
  exact congrArg W ((Fintype.equivFin s.V).symm_apply_apply _)

omit [Fintype Y] in
theorem read_sign (x : s.X) (k : Fin (s.u*3)) :
    let p := s.symbol (true,x,k)
    (p.1.2 p.2).1 = (s.names (finProdFinEquiv.symm k)).2 := by
  let E := rightIndex s.deg s.l s.r s.matchCount
  change (s.R x (E.symm (E k))).1 = (s.r (E k)).1
  exact redraw_right_sign s.deg s.l s.r s.matchCount x (E k).1 (E k).2

omit [Fintype Y] in
theorem child_slot (a : Address) (m : SideMark s.X s.u) (k : ℕ) :
    let t := askChild s.l s.r s.matchCount s.L s.R a (m,k)
    t.1 = (s.symbol m).2.val :: a := rfl

omit [Fintype Y] in
theorem enter_slot (x : s.X) (k : Fin (s.u*3)) :
    (s.symbol (false,x,k)).2.val = (finProdFinEquiv.symm k).2.val := rfl

#print axioms unique_names
#print axioms read_sign
#print axioms read_hard
end Frame
end Response.SATModel.EnergyBridge.WindowTrace
end
