module

public import SATEnergyFixedWindowReadable
@[expose] public section

/-! The exact numerical compiler also gives an actual cylinder-tree
test of the physical dictionary. Sibling tests refer to distinct slot
indices, not distinct labels, so repeated messages cause no ambiguity. -/
noncomputable section
open scoped Classical ENNReal Topology
open MeasureTheory Filter
set_option Elab.async false
set_option maxHeartbeats 390000
namespace Response.SATModel.EnergyBridge.StreamTest
open WindowTrace FixedBank Schedule
attribute [local instance] listSpace listSingle

def check (f : Dict) : Cyl → Address → Prop
  | .any, _ => True
  | .openWord k P T, a => (f a).1.1=k ∧ P (f a)=true ∧
    ∀ i : Fin k, i.val ≠ (f a).2.val → check f (T i) (i.val::a)

def checks (f : Dict) (L : List Address) (T : List Cyl) : Prop :=
    ∀ e ∈ List.zipWith Prod.mk T L, check f e.1 e.2

theorem checks_zip {I : Type} (f : Dict) (l : List I) (A : I → Address) (G : I → Cyl)
    (h : checks f (l.map A) (l.map G)) : ∀ i ∈ l, check f (G i) (A i) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.forall_mem_cons]
    rw [checks,List.map_cons,List.map_cons,List.zipWith_cons_cons,List.forall_mem_cons] at h
    exact ⟨h.1,ih h.2⟩

theorem checks_app {f : Dict} {L M : List Address} {T U : List Cyl}
    (h : T.length = L.length) (hc : checks f (L++M) (T++U)) :
    checks f L T ∧ checks f M U := by
  rw [checks,List.zipWith_append h] at hc
  exact ⟨fun e he => hc e (List.mem_append_left _ he),
    fun e he => hc e (List.mem_append_right _ he)⟩

theorem demand_children (p : Word) (b : Bool) (d : ℕ)
    (Ts : List Cyl) (ht : Ts.length = (heirs b d p).length) :
    ∃ G : Fin p.1.1 → Cyl, (∀ n q, node n q = p →
      bankTerm n b p G q = forest n Ts (heirs b d q)) ∧
        ∀ (f : Dict) a (x : Level 0), p = f a → checks f ((frontier (a,b,x,d) p).map Prod.fst) Ts →
          check f (openSingle p G) a := by
  cases d with
  | zero =>
    refine ⟨fun _ => .any,?_,?_⟩
    · intro n q he
      subst p
      erw [bankTerm_eq _ _ _ _ _ rfl 0,cost_arms n b 0 q (fun _ => .any)]
      simp [heirs,forest,branch,WordCylinder.pull,wordCylinderRead]
    · intro f a _ he _
      rw [openSingle,check,← he]
      exact ⟨rfl,decide_eq_true rfl,fun _ _ => trivial⟩
  | succ d =>
    have hh : Ts.length = (ports p).length := by
      simpa only [heirs, Nat.succ_ne_zero,ite_false,children,List.length_map,ports,Bool.false_or] using ht
    let _ : Nonempty Cyl := ⟨.any⟩
    obtain ⟨G,hG⟩ := write_once _ (noDup_ports p) Ts hh
    refine ⟨G,?_,?_⟩
    · intro n q he
      rw [bankTerm_eq _ _ _ _ _ he d,hG]
      rfl
    intro f a x he hc
    rw [openSingle,check,← he]
    refine ⟨rfl,decide_eq_true rfl,?_⟩
    intro i hi
    rw [← hG] at hc
    have hx : (frontier (a,b,x,d+1) p).map Prod.fst =
        (ports p).map (fun j => j.val::a) := by
      simp only [WindowTrace.frontier,Nat.succ_ne_zero,ite_false,off,Bool.false_or,List.map_map,
        ports,nameSlot,Function.comp_def]
    rw [hx] at hc
    apply checks_zip f (ports p) (fun j => j.val::a) G hc i
    simp [ports,show i≠p.2 from fun h => hi (congrArg Fin.val h)]

theorem real_compile (r : ℕ) (u : List (Task 0)) (l : PlainWindow 0) (ht : terminal r (some u) l) :
    ∃ Ts : List Cyl, Ts.length = u.length ∧
      (∀ n (q : List (Task n)), q.map (down n) = u → weight r n (some q) l = forest n Ts q) ∧
      ∀ f (z : List Job), z.map Prod.snd=u → Runs r f z l → checks f (z.map Prod.fst) Ts := by
  induction l generalizing u with
  | nil =>
    simp [terminal] at ht
    subst u
    refine ⟨[],rfl,fun n q hq => ?_, by simp [checks]⟩
    simp only [List.map_eq_nil_iff] at hq
    subst q
    rw [weight,complete_empty,Measure.dirac_apply' _
      ((measurable_of_countable _) (measurableSet_singleton _))]
    simp [forest]
  | cons p l ih =>
    rcases u with _|⟨⟨b,a,d⟩,u⟩
    · exact (ht.1 rfl).elim
    rw [terminal,step_eq] at ht
    obtain ⟨Ts,hT,hf,hc⟩ := ih _ ht.2
    rw [List.length_append] at hT
    let old := Ts.take u.length
    let extra := Ts.drop u.length
    have ho : old.length = u.length := by simp [old,hT]
    have hx : extra.length = (heirs b d p).length := by simp [extra,hT]
    have hsplit : old ++ extra = Ts := List.take_append_drop _ _
    obtain ⟨G,hG,hA⟩ := demand_children p b d extra hx
    refine ⟨openSingle p G :: old,by simp [ho],?_,?_⟩
    case refine_2 =>
      rintro f (_|⟨⟨w,c,y,t⟩,z⟩) hz hr
      · contradiction
      simp only [List.map_cons,List.cons.injEq,Prod.mk.injEq] at hz
      rcases hz with ⟨⟨hb,ha,hd⟩,hz⟩
      subst b;subst a;subst d
      obtain ⟨he,ht⟩ := (run_step _ _ _ _ _ _).mp hr
      have hm : (z ++ frontier (w,c,y,t) p).map Prod.snd = u ++ heirs c t p := by
        apply Option.some.inj
        rw [← push_children r,step_eq,hz]
      have hcc := hc f _ hm ht
      rw [List.map_append,← hsplit] at hcc
      have hlen : old.length = (z.map Prod.fst).length := by rw [ho,← hz];simp
      obtain ⟨hl,hr⟩ := checks_app hlen hcc
      rw [checks,List.map_cons,List.zipWith_cons_cons,List.forall_mem_cons]
      exact ⟨hA f w y he hr,hl⟩
    rintro n (_|⟨⟨c,x,t⟩,q⟩) hq
    · contradiction
    simp only [List.map_cons,List.cons.injEq,down,Prod.mk.injEq] at hq
    rcases hq with ⟨⟨rfl,rfl,rfl⟩,hq⟩
    have hlen : old.length = q.length := ho.trans (by simpa using (congrArg List.length hq).symm)
    rw [weight_cons r n _ (by simp),forest,List.zipWith_cons_cons,List.prod_cons,one_read _ _ _ _ q,
      ← lintegral_mul_const _ (measurable_of_countable _)]
    apply lintegral_congr
    intro z
    by_cases hz : node n z = p
    · rw [ite_eq_left hz,step_eq,hf n _ (by rw [List.map_append,heirs_map,hz];exact congrArg (· ++ _) hq),
        hG n z hz,← hsplit,forest,List.zipWith_append hlen,List.prod_append,mul_comm]
      rfl
    rw [ite_eq_right hz,bankTerm_ne _ _ _ _ _ hz,zero_mul]


theorem physical_compile (r : ℕ) (p : Word) (l : PlainWindow 0)
    (hp : p.1.1=3) (ht : terminal r none (p::l)) :
    ∃ T, Compiled r p l T ∧ ∀ f, Follows r f (p::l) →
      f []=p ∧ ∀ i, check f (T i) [i.val] := by
  have hr : terminal r (some (children false r p true)) l := ht.2
  obtain ⟨Ts,hLen,hf,hc⟩ := real_compile _ _ _ hr
  have hL : Ts.length = (List.finRange 3).length := by
    simpa [children,hp] using hLen
  let _ : Nonempty Cyl := ⟨.any⟩
  obtain ⟨T,hT⟩ := write_once _ (List.nodup_finRange 3) Ts hL
  refine ⟨T,by unfold Compiled;rw [hT];exact hf,?_⟩
  rintro f ⟨he,hf⟩
  refine ⟨he.symm,fun i => ?_⟩
  have hu : (opening r p).map Prod.snd = children false r p true := by
    simp [opening,off,nameSlot,children,Function.comp_def]
  have hd : (opening r p).map Prod.fst = (List.finRange 3).map (fun i => [i.val]) := by
    simp [opening,off,nameSlot,Function.comp_def]
    exact congrArg (fun n => (List.finRange n).map fun i => [i.val]) hp
  have ha := hc f _ hu hf
  rw [hd,← hT] at ha
  exact checks_zip f _ (fun i : Fin 3 => [i.val]) T ha i (List.mem_finRange i)

#print axioms physical_compile
end Response.SATModel.EnergyBridge.StreamTest
end
