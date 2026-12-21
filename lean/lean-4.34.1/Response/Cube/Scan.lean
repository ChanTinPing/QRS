module

public import Response.Cube.History
@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Response.Cube
variable {d : ℕ} {o : Vertex d} {I : Finset (Fin d)} {i j k l : Fin d}

theorem outside_spoke (hi : i ∈ I) (hj : j ∈ I) (k : Fin d) :
    ¬blockEdge o I i j (side o k) := by
  have no : ¬ initialized o I (side (flip o k) k) :=
    crossing_impossible (by rw [flip_flip]; simp)
  rw [side_flip] at no
  exact fun h => no ⟨_,hi,_,hj,h⟩

theorem only_roots {u v : Fin d} (hu : u ∈ I) (hv : v ∈ I)
    (h : blockEdge o I i j (side (flip o u) v)) (ne : u ≠ v) :
    ({u,v} : Finset (Fin d)) = {i,j} := by
  have e := inside_support h
  rw [edge_base] at e
  have sub := (root_support hu hv o).trans e
  exact eq_of_subset_of_card_le sub (by
    rw [show ({u,v} : Finset (Fin d)).card = 2 by simp [ne]]
    exact (card_insert_le _ _).trans (by simp))

/-- A record shape that also tracks which pair tests are eligible
during a fixed-star search. -/
def eligible (I : Finset (Fin d)) (Q : Pairs d) := ∀ p ∈ Q, p ∈ I.powersetCard 2

theorem only_rows (hi : i ∈ I) (hj : j ∈ I)
    {Q : Pairs d} {C : Finset (Finset (Edge d))} {K W V : Finset (Edge d)}
    (hQ : eligible I Q) (fresh : ({i,j} : Finset (Fin d)) ∉ Q)
    (rec : Recorded o I K Q C) (hw : ∀ e ∈ W, blockEdge o I i j e)
    (hv : V ∈ shorten K C) (nd : ¬Disjoint V W) :
    ∃ e ∈ K, ∃ l, l ≠ e.val.1 ∧ V = others e l \ K ∧ initialized o I e ∧ others e l ∈ C := by
  obtain ⟨A,hA,rfl⟩ := mem_image.mp hv
  obtain ⟨e,he,ew⟩ := not_disjoint_iff.mp nd
  have ea := (mem_sdiff.mp he).1
  have hin := hw e ew
  rcases rec A hA with ⟨k,hk,rfl⟩|⟨u,v,hq,rfl⟩|⟨f,hf,l,hl,rfl,init,_⟩
  · rw [mem_singleton.mp ea] at hin
    exact False.elim (outside_spoke hi hj k hin)
  · obtain ⟨sub,card⟩ := mem_powersetCard.mp (hQ _ hq)
    have hu := sub (show u ∈ ({u,v} : Finset (Fin d)) by simp)
    have hv := sub (show v ∈ ({u,v} : Finset (Fin d)) by simp)
    have ne : u ≠ v := by rintro rfl; simp at card
    exfalso
    apply fresh
    simp only [roots,mem_insert,mem_singleton] at ea
    rcases ea with rfl|rfl
    · rwa [← only_roots hu hv hin ne]
    · rwa [← only_roots hv hu hin ne.symm,pair_comm v u]
  · exact ⟨f,hf,l,hl,rfl,init,hA⟩

/-- A shortened negative triple equal to the proposal is blocked by
the read-once property. -/
def unseen (x : Vertex d) (a k : Fin d) (C : Finset (Finset (Edge d))) :=
  children x a k ∉ C

theorem scan_history (hi : i ∈ I) (hj : j ∈ I)
    {Q : Pairs d} {C : Finset (Finset (Edge d))} {K H V : Finset (Edge d)}
    (hQ : eligible I Q) (fresh : ({i,j} : Finset (Fin d)) ∉ Q)
    (rec : Recorded o I K Q C) (grow : K ⊆ H)
    {x : Vertex d} {a : Fin d} (hk : k ≠ a)
    (hw : ∀ e ∈ children x a k, blockEdge o I i j e)
    (once : unseen x a k C)
    (hv : V ∈ shorten K C) (nd : ¬Disjoint V (children x a k)) :
    ∃ r ∈ rows H, ∃ l, l ≠ r.2 ∧ V = triple r l \ K ∧
      initialized o I (side r.1 r.2) ∧ (side r.1 r.2 = side x a → l ≠ k) := by
  obtain ⟨e,he,l,hl,hv',init,hC⟩ := only_rows hi hj hQ fresh rec hw hv nd
  refine ⟨(e.val.2,e.val.1),mem_image.mpr ⟨e,grow he,rfl⟩,l,hl,hv',?_,?_⟩
  · simpa [edge_base] using init
  · change side e.val.2 e.val.1 = _ → _
    rw [edge_base]
    intro eq le
    subst e l
    have e1 : others (side x a) k = children x a k := by
      rcases side_base x a with e|e
      · unfold others; rw [e]; rfl
      · unfold others; rw [e]
        change children (flip x a) a k = _
        ext u
        simp only [children,mem_insert,mem_singleton,flip_comm x hk,side_flip,flip_flip]
        tauto
    rw [e1] at hC
    exact once hC

def rate (S : Sampling d) (T : Region d) (W : Finset (Edge d)) :=
  loss S (query W) T / mass S T

/-- Real row error with a different complete order transcript at every
proposal. The constraints and their contractions are inferred from
records. No per-proposal probability estimate is assumed. -/
theorem real_scan_error {τ : ℝ} (ht : 0 < τ) (hu : τ ≤ 1)
    (hi : i ∈ I) (hj : j ∈ I)
    {Q : Pairs d} (hQ : eligible I Q) (fresh : ({i,j} : Finset (Fin d)) ∉ Q)
    (x : Vertex d) (a : Fin d) (S : Finset (Fin d)) (hS : a ∉ S)
    (H : Finset (Edge d)) (K : Fin d → Finset (Edge d))
    (C : Fin d → Finset (Finset (Edge d))) (ρ : ∀ k, Ranking (K k))
    (grow : ∀ k ∈ S, K k ⊆ H)
    (rec : ∀ k ∈ S, Recorded o I (K k) Q (C k))
    (inside : ∀ k ∈ S, ∀ e ∈ children x a k, blockEdge o I i j e)
    (once : ∀ k ∈ S, unseen x a k (C k))
    (unk : ∀ k ∈ S, Disjoint (children x a k) (K k))
    (pos : ∀ k ∈ S, 0 < mass (clockSampling d τ ht.le hu) (transcript (K k) (ρ k) (C k))) :
    let n := ((rows H).filter fun r => hits o I i j (side r.1 r.2)).card
    let m := (H.filter (hits o I i j)).card
    ∑ k ∈ S, |rate (clockSampling d τ ht.le hu) (transcript (K k) (ρ k) (C k))
      (children x a k) - τ^3| ≤
      S.card * ((n:ℝ) * 3 * τ^4) + (n:ℝ) * ((m + (1:ℝ)) * 3) * τ^3 := by
  intro n m
  let D := fun k => shorten (K k) (C k)
  let T := fun k => transcript (K k) (ρ k) (C k)
  let M := clockSampling d τ ht.le hu
  have ex : ∀ k, ∃ P, k ∈ S →
      Bits τ (univ \ K k) P ∧ 0 < P (negative (D k)) ∧
      rate M (T k) (children x a k) = actual P (D k) (children x a k) := by
    intro k
    by_cases h : k ∈ S
    · obtain ⟨P,hp,b,e⟩ := transcript_kernel ht hu (K k) (ρ k) (C k) (pos k h)
      refine ⟨P,fun _ => ⟨hp,b,?_⟩⟩
      unfold rate M T D
      rw [e,sdiff_eq_self_of_disjoint (unk k h),mul_div_cancel_left₀ _ (pos k h).ne']
    · exact ⟨fun _ => 0,fun e => False.elim (h e)⟩
  choose P hP using ex
  have u : ∀ k ∈ S, children x a k ⊆ univ \ K k := by
    intro k hk e he
    exact mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp (unk k hk) he⟩
  have v : ∀ k ∈ S, ∀ V ∈ D k, V ⊆ univ \ K k := by
    intro k _ V hv
    obtain ⟨W,_,rfl⟩ := mem_image.mp hv
    exact sdiff_subset_sdiff (subset_univ _) Subset.rfl
  have c := local_row_error ht.le hu hi hj x a S hS inside (rows H) H K
    (fun k => univ \ K k) D P (fun k hk => (hP k hk).1) u v
    (fun k hk => (hP k hk).2.1) grow
    (fun k hk _ hv nd => scan_history hi hj hQ fresh (rec k hk) (grow k hk)
      (show k ≠ a from fun e => hS (e ▸ hk)) (inside k hk) (once k hk) hv nd)
  apply le_trans _ c
  apply sum_le_sum
  intro k hk
  exact le_of_eq (congrArg (fun t => |t-τ^3|) (hP k hk).2.2)

end Response.Cube
