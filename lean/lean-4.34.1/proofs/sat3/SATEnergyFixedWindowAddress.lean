module

public import SATEnergyFixedWindowIndex
public import SATEnergyFixedWindowGeneral
public import SATEnergyFixedWindowSchedule
public import SATEnergyFiniteGardenTable
public import SATEnergyWordPortDisintegrate
@[expose] public section

/-! Ordered labels for the disordered physical queue. A child is named
by its slot in the *original* word (including the hole left by its
parent), not by its visit number or colour. Its numerical position in
the scan queue therefore has no semantic significance. -/
noncomputable section
open scoped Classical
open Response.ER Response.SATGraph
namespace Response.SATModel.EnergyBridge.WindowTrace
open CensusReturn

variable {V A : Type} [Fintype V] {u : ℕ} {degree : V → ℕ}
  (l : Ports u → A) (r : OrderedVariablePorts degree → A) (sg : A → Bool)
  (h : ∀ a, Nat.card {k // l k=a}=Nat.card {k // r k=a})

abbrev Position (A : Type) := ℕ × Item A

def varPort (r : OrderedVariablePorts degree → A) (z : OrderedVariablePorts degree) :
    AtWordPort A := ⟨⟨degree z.1,fun j => r ⟨z.1,j⟩⟩,z.2⟩

def clPort (l : Ports u → A) (z : Ports u) : AtWordPort A :=
  ⟨⟨3,fun j => l (z.1,j)⟩,z.2⟩

theorem nominal_variable_children_sample {X : Type} (x : X) (v : V) (j : Fin (degree v)) (d : ℕ) :
    let E := balancedPhysical l r h
    let I := inventoryOfBalancedWords degree l r sg h
    let pos := physicalIndex E v j
    List.Perm (nominalChildren I (true,x,pos) (d+1))
      (((List.finRange (degree v)).filter (fun i => decide (i ≠ j))).map
        (fun i => ((true,x,physicalIndex E v i), d))) := by
  let E := balancedPhysical l r h
  let pos := physicalIndex E v j
  let I := inventoryOfBalancedWords degree l r sg h
  have he : (E pos).1 = v := by simp [pos,physicalIndex]
  have hf : ∀ t, (I (finProdFinEquiv.symm t)).1 = Fintype.equivFin V (E t).1 :=
    fun _ => rfl
  have hp := (physical_index_perm E v j).map (fun k => ((true,x,k),d))
  change List.Perm (nominalChildren I (true,x,pos) (d+1))
      (((List.finRange (degree v)).filter (fun i => decide (i ≠ j))).map
        (fun i => ((true,x,physicalIndex E v i), d)))
  have hfn : (List.ofFn fun k : Fin (u*3) => k) = List.finRange (u*3) := rfl
  simpa only [nominalChildren,localMarks,Nat.succ_ne_zero,ite_false,ite_true,hfn,
    List.filter_map,Function.comp_def,List.map_map,ne_eq,Prod.mk.injEq,true_and,
    Nat.add_sub_cancel,hf,Equiv.apply_eq_iff_eq,he] using hp

variable {X : Type} (L R : X → Fin (u*3) → A)

def exposedL (L : X → Fin (u*3) → A) (x : X) (z : Ports u) : A := L x (finProdFinEquiv z)
def exposedR (x : X) (z : OrderedVariablePorts degree) : A :=
  R x ((balancedPhysical l r h).symm z)

def expose (y : SideMark X u) : AtWordPort A :=
  if y.1 then varPort (exposedR l r h R y.2.1) (balancedPhysical l r h y.2.2) else clPort (exposedL L y.2.1) (finProdFinEquiv.symm y.2.2)

def slot (z : SideMark X u × ℕ) : Position A :=
  ((expose l r h L R z.1).2.val,z.1.1,(expose l r h L R z.1).1.2 (expose l r h L R z.1).2,z.2)

def off (s : Bool) (d : ℕ) (p : AtWordPort A) (root : Bool) : List (Position A) :=
  ((List.finRange p.1.1).filter fun i => root || decide (i ≠ p.2)).map
    (fun i => (i.val,s,p.1.2 i,d))

theorem off_project (s : Bool) (d : ℕ) (p : AtWordPort A) (root : Bool) :
    (off s d p root).map Prod.snd = children s d p root := by
  simp only [off,children,List.map_map,Function.comp_def]

theorem variable_slot (x : X) (v : V) (j : Fin (degree v)) (d : ℕ) :
    slot l r h L R ((true,x,physicalIndex (balancedPhysical l r h) v j),d) =
      (j.val,true,exposedR l r h R x ⟨v,j⟩,d) := by
  let E := balancedPhysical l r h
  let B : AtWordPort A → Position A := fun q => (q.2.val,true,q.1.2 q.2,d)
  change B (varPort (exposedR l r h R x) (E (E.symm ⟨v,j⟩))) = _
  rw [Equiv.apply_symm_apply]
  rfl

theorem clause_slot (x : X) (z : Ports u) (d : ℕ) :
    slot l r h L R ((false,x,finProdFinEquiv z),d) =
      (z.2.val,false,exposedL L x z,d) := by
  let B : AtWordPort A → Position A := fun q => (q.2.val,false,q.1.2 q.2,d)
  change B (clPort (exposedL L x) (finProdFinEquiv.symm (finProdFinEquiv z))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem child_perm (y : SideMark X u) (d : ℕ) :
    List.Perm
      ((nominalChildren (inventoryOfBalancedWords degree l r sg h) y (d+1)).map (slot l r h L R))
      (off y.1 d (expose l r h L R y) false) := by
  obtain ⟨s,x,i⟩ := y
  cases s
  · obtain ⟨⟨a,j⟩,rfl⟩ := finProdFinEquiv.surjective i
    have hz : expose l r h L R (false,x,finProdFinEquiv (a,j)) = clPort (exposedL L x) (a,j) := by
      change clPort (exposedL L x) (finProdFinEquiv.symm (finProdFinEquiv (a,j))) = _
      rw [Equiv.symm_apply_apply]
    rw [hz]
    simp only [nominalChildren,localMarks,Nat.succ_ne_zero,ite_false,Bool.false_eq_true,
      Equiv.symm_apply_apply,List.ofFn_eq_map,List.filter_map,List.map_map,Function.comp_def,ne_eq,
      Prod.mk.injEq,true_and,Equiv.apply_eq_iff_eq,Nat.add_sub_cancel,clause_slot,
      off,clPort,Bool.false_or]
    exact List.Perm.refl _
  · let E := balancedPhysical l r h
    obtain ⟨⟨v,j⟩,rfl⟩ := E.symm.surjective i
    have hp := (nominal_variable_children_sample l r sg h x v j d).map (slot l r h L R)
    change List.Perm _
      (off true d (varPort (exposedR l r h R x) (E (E.symm ⟨v,j⟩))) false)
    rw [Equiv.apply_symm_apply]
    simpa only [off,varPort,Bool.false_or,List.map_map,Function.comp_def,variable_slot] using! hp

#print axioms child_perm
end Response.SATModel.EnergyBridge.WindowTrace
end

/-! Physical-to-canonical transfer. A test of a named packet must be
blind to the order of the records, but may use the full sequence of
slot numbers naming each vertex. This retains literal multiplicities. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Response.ER Response.SATGraph
namespace Response.SATModel.EnergyBridge.WindowTrace
open CensusReturn Schedule
attribute [local instance] listSpace listSingle

abbrev Address := List ℕ
abbrev Visit (A : Type) := Address × Item A
abbrev Inquiry (X : Type) (u : ℕ) := Address × SideMark X u × ℕ

variable {V A : Type} [Fintype V] {u : ℕ} {degree : V → ℕ}
  (l : Ports u → A) (r : OrderedVariablePorts degree → A) (sg : A → Bool)
  (h : ∀ a, Nat.card {k // l k=a}=Nat.card {k // r k=a})

variable {X : Type} (L₀ R : X → Fin (u*3) → A)

def nameSlot (x : Address) (v : Position A) : Visit A := (v.1::x,v.2)
def visit (t : Inquiry X u) : Visit A := (t.1,(slot l r h L₀ R t.2).2)
def askChild (x : Address) (z : SideMark X u × ℕ) : Inquiry X u :=
  ((slot l r h L₀ R z).1::x,z)

def downward (t : Inquiry X u) (m : SideMark X u) : List (Inquiry X u) :=
  (nominalChildren (inventoryOfBalancedWords degree l r sg h) m t.2.2).map
    (askChild l r h L₀ R t.1)

def frontier (a : Visit A) (p : AtWordPort A) : List (Visit A) :=
  if a.2.2.2 = 0 then [] else
    (off (!a.2.1) (a.2.2.2-1) p false).map (nameSlot a.1)

theorem perm_down (t : Inquiry X u) (m : SideMark X u) (hs : m.1 = (!t.2.1.1)) :
    List.Perm ((downward l r sg h L₀ R t m).map (visit l r h L₀ R))
      (frontier (visit l r h L₀ R t) (expose l r h L₀ R m)) := by
  obtain ⟨a,z,j⟩ := t
  cases j with
  | zero => rfl
  | succ j =>
    change m.1 = (!z.1) at hs
    have hh := (child_perm l r sg h L₀ R m j).map (nameSlot a)
    rw [hs] at hh
    rw [List.map_map] at hh
    unfold downward
    rw [List.map_map]
    exact hh

theorem frontier_next (radius : ℕ) (t : Visit A) (tail : List (Item A)) (p : AtWordPort A) :
    expand radius (some (t.2 :: tail)) p = some (tail ++ (frontier t p).map Prod.snd) := by
  obtain ⟨a,s,b,j⟩ := t
  cases j with
  | zero => simp [expand,frontier]
  | succ j =>
    simp only [expand,frontier,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,
      List.map_map,Function.comp_def,nameSlot,off,children]

variable [Countable A] (pad : A) (ρ : Measure (AtWordPort A)) (H : Bool → A → Measure (AtWordPort A))
def visitK (a : Visit A) (p : AtWordPort A) := H a.2.1 a.2.2.1 {p}

theorem observable (radius fuel : ℕ) (u₀ : List (Inquiry X u))
    (L : Inquiry X u → SideMark X u → ℝ≥0∞)
    (row : ∀ t (g : AtWordPort A → ℝ≥0∞),
      (∑' m, L t m * g (expose l r h L₀ R m)) =
      ∑' p, visitK H (visit l r h L₀ R t) p * g p)
    (flip : ∀ t m, L t m ≠ 0 → m.1 = (!t.2.1.1))
    (f : List (Visit A × AtWordPort A) → Prop)
    (hf : ∀ ⦃x y⦄, List.Perm x y → (f x ↔ f y)) :
    scan L (downward l r sg h L₀ R) fuel u₀
      (fun recs => if f (recs.map (fun v => (visit l r h L₀ R v.1,expose l r h L₀ R v.2))) then 1 else 0) ≤
    complete (reading pad ρ H) radius (some ((u₀.map (visit l r h L₀ R)).map Prod.snd))
      {w | f (labelled frontier (u₀.map (visit l r h L₀ R)) w)} := by
  have symm : Symmetric (fun x => if f x then (1:ℝ≥0∞) else 0) :=
    fun _ _ hp => if_congr (hf hp) rfl rfl
  refine le_trans (project_scan (visitK H) frontier L (downward l r sg h L₀ R)
    (visit l r h L₀ R) (fun _ => expose l r h L₀ R) row
    (fun t m hm => perm_down l r sg h L₀ R t m (flip t m hm)) fuel u₀ symm).le ?_
  exact scan_le (reading pad ρ H) radius Prod.snd frontier
    (fun _ _ => rfl) (frontier_next radius) fuel _ f

#print axioms observable
end Response.SATModel.EnergyBridge.WindowTrace
end

/-! No hypothesis of slot-wise independence. To read a fresh matching
socket it suffices to transport the unconditional joint law of colour,
complete word and position. Colour conditioning is done only afterwards. -/
noncomputable section
open scoped Classical
open Finset Response.ER Response.ER.Probe Response.SATGraph Response.SATGraph.Slate
namespace Response.SATModel.EnergyBridge.WindowTrace

section Bayes
variable {Z Z' A T : Type} [Fintype Z] [Fintype Z'] [Fintype A]

theorem same_posterior (q : Probe.Law Z) (q' : Probe.Law Z')
    (c : Z → A) (c' : Z' → A) (f : Z → T) (f' : Z' → T)
    (same : ∀ g : A → T → ℝ,
      avg q (fun z => g (c z) (f z)) = avg q' (fun z => g (c' z) (f' z)))
    (a : A) (ha : 0 < (Response.SATGraph.push q c).w a)
    (F : T → ℝ) :
    avg (colorConditional c q a) (fun z => F (f z)) =
    avg (colorConditional c' q' a) (fun z => F (f' z)) := by
  let K := deterministicMarkColor c
  let K' := deterministicMarkColor c'
  have hw : (mix q K).w a = (mix q' K').w a :=
    same (fun b _ => (atom b).w a)
  have h := posterior_avg q K a (fun z => F (f z))
  have h' := posterior_avg q' K' a (fun z => F (f' z))
  change 0 < (mix q K).w a at ha
  apply mul_left_cancel₀ ha.ne'
  exact h.trans ((same (fun b t => (atom b).w a * F t)).trans (by rw [hw]; exact h'.symm))

end Bayes

section Reindex
variable {I O S A T : Type} [Fintype I] [Nonempty I] [Fintype O] [Fintype S]
variable (q : Probe.Law (O → S)) (owner : I → O) (p : S → Equiv.Perm I)

theorem exchange_mark (balance : ∀ g : I → ℝ,
    avg q (fun x => ∑ i, g (p (x (owner i)) i)) = ∑ i, g i)
    (c : I → A) (f : I → T) (observe : (O → S) → I → T)
    (read : ∀ x i, observe x i = f (p (x (owner i)) i)) (g : A → T → ℝ) :
    avg (macroMarkLaw q (fun x i => (x,i))) (fun z =>
      g (c (p (z.1 (owner z.2)) z.2)) (observe z.1 z.2)) =
    avg (Probe.uniform I) (fun i => g (c i) (f i)) := by
  simp only [macroMarkLaw,avg_mix,avg_push,read]
  have unif (u : I → ℝ) : avg (Probe.uniform I) u =
      (Fintype.card I : ℝ)⁻¹ * ∑ i, u i := by
    simp only [avg, Probe.uniform, mul_sum]
  simp_rw [unif]
  rw [Probe.scale,balance (fun i => g (c i) (f i))]

end Reindex

#print axioms same_posterior
#print axioms exchange_mark
end Response.SATModel.EnergyBridge.WindowTrace
end
