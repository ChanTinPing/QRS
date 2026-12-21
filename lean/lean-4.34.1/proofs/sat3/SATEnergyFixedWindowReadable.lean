module

public import SATEnergyFixedWindowSpliced
@[expose] public section

/-! Realize an atlas for any coupling of positional randomness with the
actual marked scene. Neither the extension nor the order is postulated
to carry a stationary or product law at this point. -/
noncomputable section
open scoped Classical
open MeasureTheory
set_option Elab.async false
set_option maxHeartbeats 260000
namespace Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Layout
open RepairClockInput
variable {Ω : Type} [MeasurableSpace Ω] {X₀ : Ω → RootClauseScene}
    (hx : Measurable X₀) (D : ∀ w, Layout (X₀ w))
    (ho : ∀ v, Measurable (fun w => (D w).orient v))
    (hp : ∀ c i, Measurable (fun w => (D w).perm c i))

/-- A full snapshot of a variable's positional choices is countable.
No sigma-algebra needs to be chosen on a dependent function space. -/
abbrev Snapshot := Σ N : Bool → ℕ, Order N
def snap {x : RootClauseScene} (d : Layout x) (v : Vtx) : Snapshot :=
  ⟨rootChildCount x.1 v,d.order v⟩

variable (hs : ∀ v z, Measurable (fun w => (D w).snap v = z))
theorem bit {p : Ω → Prop} (h : Measurable p) : Measurable (fun w => decide (p w)) :=
  (measurable_of_countable (fun a : Prop => decide a)).comp h

include hx ho in
theorem meas_head (v : Vtx) : Measurable (fun w => (D w).head v) := by
  exact ((measurable_of_countable (fun s => frameGauge s true)).comp (ho v)).prodMk
    (measurable_const.prodMk
      (((warningRead_measurable v.2).comp ((tripleMarkAt_measurable v.1).comp
        (measurable_snd.comp hx))).prodMk (bit ((sceneIncoming_measurable v).comp hx))))

include hx ho in
theorem meas_extra (v : Vtx) (s : Bool) (j : ℕ) :
    Measurable (fun w => (D w).extra v s j) := by
  have hr := (tripleMarkAt_measurable v.1).comp (measurable_snd.comp hx)
  have hh : Measurable (fun w => forward (x:=X₀ w) v s) := by
    cases s
    · exact ((completeLocalSafe_measurable v.2 true).comp hr).not
    exact ((sceneIncoming_measurable v).comp hx).or
      ((completeLocalSafe_measurable v.2 false).comp hr).not
  have hpair : Measurable (fun w => pairAt (X₀ w) v s j) :=
    (((warningRead_measurable _).comp hr).eq measurable_const).and
      (((warningRead_measurable _).comp hr).eq measurable_const)
  exact ((measurable_of_countable (fun t => frameGauge t (!s))).comp (ho v)).prodMk
    (measurable_const.prodMk ((bit hh).prodMk (bit hpair)))

include hx ho in
theorem meas_clWord (c : Cl) (i : Fin 3) :
    Measurable (fun w => (D w).clWord c i) := by
  rcases c with _|⟨v,s,j⟩
  · exact meas_head hx D ho _
  by_cases hi : i.val=0
  · simp only [clWord,hi,ite_true]; exact meas_extra hx D ho _ _ _
  simp only [clWord,hi,ite_false]; exact meas_head hx D ho _

def replay {x : RootClauseScene} (d : Layout x) (v : Vtx) (u : Snapshot) : Word :=
  Order.assemble u.2 (fun
    | none => d.head v
    | some ⟨s,j⟩ => d.extra v s j.val)

include hx ho in
theorem meas_replay (v : Vtx) (u : Snapshot) :
    Measurable (fun w => (D w).replay v u) := by
  let f : Ω → Option (Arm u.1) → X 0 := fun w => fun
    | none => (D w).head v
    | some ⟨s,j⟩ => (D w).extra v s j.val
  have hf : Measurable f := by
    apply Measurable.of_eval
    rintro (_|⟨s,j⟩)
    · exact meas_head hx D ho v
    · exact meas_extra hx D ho v s j.val
  exact (measurable_of_countable (Order.assemble u.2)).comp hf

theorem assemble_replay {x : RootClauseScene} (d : Layout x) (v : Vtx) :
    d.replay v (d.snap v) = d.nodes (.inl v) := by
  change Order.assemble (d.order v) _ = Order.assemble (d.order v) (d.varWord v)
  congr 1
  funext z
  rcases z with _|⟨s,j⟩ <;> rfl

theorem on_discrete {I Y : Type} [Countable I] [MeasurableSpace Y] [Countable Y]
    [MeasurableSingletonClass Y] (f : Ω → I) (hf : ∀ z, Measurable (fun w => f w=z))
    (g : Ω → I → Y) (hg : ∀ z, Measurable (fun w => g w z)) :
    Measurable (fun w => g w (f w)) := by
  apply measurable_to_countable'
  intro y
  have he : (fun w => g w (f w)) ⁻¹' {y} = {w | ∃ i, f w = i ∧ g w i = y} := by
    ext w;simp
  rw [he]
  exact Measurable.setOf (Measurable.exists fun i => (hf i).and ((hg i).eq measurable_const))

include hx ho hp hs in
theorem measurable_table : Measurable (fun w => (D w).table) := by
  refine Coding.read_measurable (fun w => (D w).code) (fun w => (D w).nodes) ?_ hp ?_
  · intro v a
    exact on_discrete (fun w => (D w).snap v) (hs v)
      (fun _ z => Order.tell z.2 a) (fun _ => measurable_const)
  rintro (v|c)
  · have h := on_discrete (fun w => (D w).snap v) (hs v)
      (fun w z => (D w).replay v z) (meas_replay hx D ho v)
    simp_rw [assemble_replay] at h
    exact h
  have hm (σ : Equiv.Perm (Fin 3)) : Measurable (fun w => (D w).perm c = σ) := by
    have he : (fun w => (D w).perm c = σ) =
        (fun w => ∀ i, (D w).perm c i=σ i) := by
      funext w; exact propext ⟨fun he i => by rw [he],fun he => Equiv.ext he⟩
    rw [he]
    exact Measurable.forall fun i => (hp c i).eq measurable_const
  exact on_discrete (fun w => (D w).perm c) hm (fun w σ => clause σ ((D w).clWord c))
    (fun σ => (measurable_of_countable (clause σ)).comp
      (Measurable.of_eval (meas_clWord hx D ho c)))

def extension {μ : Measure Ω} (h : MeasurePreserving X₀ μ rootedClauseWarningLaw)
    (h₁ : ∀ v, Measurable (fun w => (D w).orient v))
    (h₂ : ∀ c i, Measurable (fun w => (D w).perm c i))
    (h₃ : ∀ v z, Measurable (fun w => (D w).snap v = z)) :
    StreamTest.Atlas Ω μ where
  scene := X₀
  table := fun w => (D w).table
  law := h
  reads := measurable_table h.measurable D h₁ h₂ h₃
  valid := by
    filter_upwards [h.quasiMeasurePreserving.ae actualRootedClause_matches] with w hw
    exact ⟨_,(D w).complete hw⟩
  arity := Filter.Eventually.of_forall fun w => (D w).root_arity

#print axioms extension
end Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Layout
end
