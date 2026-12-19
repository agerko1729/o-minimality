module

public import PeriodStrata
public import PeriodSphere.Language
public import SharpPfaffian.Pfaffian.Main

@[expose] public section

/-!
# Triangular differential systems over the intrinsic period language

The base filtration supplies the format and degree for the open
domain and each partial derivative rule. The extension retains
these costs and includes the joint graph of each finite chain.
The definable sets are independent of the choice of base filtration.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.PfaffianExtension

open SharpLN SharpLN.LN SharpLN.Filtration SharpLN.Extension Converse Boxes LocalPeriods

variable {L M B : Assignment} {G : ℕ → ℕ}

/-- The partial rules may use the input and the indicated state prefix.
Tests may also have free variables. -/
def adjoin (L : Assignment) := Triangular.adjoin L (Chain.Graphs L)

theorem charged_iff {p n : ℕ} (g : Chain.Data p n) :
    (∃ F D, g.Charged L F D) ↔ Def L g.domain ∧ ∀ i j, Def L (g.rule i j).graph := by
  constructor
  · rintro ⟨_, _, h⟩
    exact ⟨Language.definable_of_cost h.domain, fun i j => Language.definable_of_cost (h.rule i j)⟩
  rintro ⟨hd, hr⟩
  obtain ⟨a, b, ha⟩ := (Language.definable_iff _).mp hd
  choose f d h using fun t : Fin n × Fin p => (Language.definable_iff _).mp (hr t.1 t.2)
  let F := max (p+n) (max a (Finset.univ.sup f))
  let D := max 1 (max b (Finset.univ.sup d))
  refine ⟨F, D, le_max_left _ _, by unfold D; omega,
    ha.enlarge (by unfold F; omega) (by unfold D; omega), ?_⟩
  intro i j
  have hf := Finset.le_sup (f := f) (Finset.mem_univ (i, j))
  have hd' := Finset.le_sup (f := d) (Finset.mem_univ (i, j))
  exact (h (i, j)).enlarge (by unfold F; omega) (by unfold D; omega)

/-- The tests add no new definable sets to the base and joint graphs. -/
private theorem test_definable {p n a r : ℕ} (g : Chain.Data p n)
    (s : Fin a → Fin (p+r) ⊕ Fin n) {Y : Set (RealSpace a)}
    (hg : Def M g.graph) (hy : Def M Y) : Def M (g.test s Y) := by
  let i : Fin (p+n) → Fin (p+r) ⊕ Fin n := Fin.append (Sum.inl ∘ Presentation.left p r) Sum.inr
  have eq (z : Fin (p+r) ⊕ Fin n → ℝ) :
      z ∘ i = Presentation.join (Presentation.project (Presentation.left p r) (z ∘ Sum.inl), z ∘ Sum.inr) := by
    refine funext (Fin.addCases (fun j => ?_) (fun j => ?_))
    · simp only [Function.comp_apply, i, Presentation.join, Fin.append_left]
      rfl
    · simp only [Function.comp_apply, i, Presentation.join, Fin.append_right]
  have h := ((hg.preimage_comp i).inter (hy.preimage_comp s)).image_comp Sum.inl
  refine (congrArg (Def M) ?_).mp h
  ext x
  constructor
  · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
    change z ∘ i ∈ g.graph at h1
    rw [eq] at h1
    simp only [Chain.Data.graph, Set.mem_ofPred_eq, Presentation.left_join, Presentation.right_join] at h1
    refine ⟨h1.1, ?_⟩
    rw [← h1.2, Chain.read, Sum.elim_comp_inl_inr]
    exact h2
  · intro hx
    let z := Sum.elim x (g.f (Presentation.project (Presentation.left p r) x))
    refine ⟨z, ⟨?_, hx.2⟩, rfl⟩
    change z ∘ i ∈ g.graph
    rw [eq]
    simp only [Chain.Data.graph, Set.mem_ofPred_eq, Presentation.left_join, Presentation.right_join]
    exact ⟨hx.1, rfl⟩

/-- Membership of the base sets and joint graphs in a second language. -/
def Contains (L M : Assignment) := Included L M ∧
  ∀ p n (g : Chain.Data p n), Def L g.domain → (∀ i j, Def L (g.rule i j).graph) → Def M g.graph

/-- This is the smallest expansion defining all such graphs. -/
theorem minimal : Included (adjoin L) M ↔ Contains L M := by
  constructor
  · intro h
    refine ⟨of_atoms (fun _ _ _ _ hx => h.atom (.inl (Cost.atom hx))), ?_⟩
    intro p n g hd hr
    obtain ⟨_, _, hc⟩ := (charged_iff g).mpr ⟨hd, hr⟩
    exact h.atom (.inr (.graph g hc))
  rintro ⟨h, hg⟩
  apply of_atoms
  intro n X F D hx
  rcases hx with hx | hx
  · exact h _ _ (Language.definable_of_cost hx)
  cases hx with
  | graph g hc =>
    obtain ⟨hd, hr⟩ := (charged_iff g).mp ⟨_, _, hc⟩
    exact hg _ _ g hd hr
  | test g s Y hc _ hy =>
    obtain ⟨hd, hr⟩ := (charged_iff g).mp ⟨_, _, hc⟩
    exact test_definable g s (hg _ _ g hd hr) (h _ _ (Language.definable_of_cost hy))

/-- The extension respects definability without a comparison of the costs. -/
theorem included (h : Included L M) : Included (adjoin L) (adjoin M) := by
  have hm : Contains M (adjoin M) := minimal.mp (fun _ _ hx => hx)
  exact minimal.mpr ⟨h.trans hm.1, fun p n g hd hr => hm.2 p n g (h _ _ hd) (fun i j => h _ _ (hr i j))⟩

theorem equivalent (h : ∀ m (Y : Set (RealSpace m)), Def L Y ↔ Def M Y)
    (n : ℕ) (X : Set (RealSpace n)) : Def (adjoin L) X ↔ Def (adjoin M) X :=
  ⟨included (fun m Y => (h m Y).mp) n X, included (fun m Y => (h m Y).mpr) n X⟩

/-- Convert the base cells without increasing the exponent or format. -/
private theorem base (h : Common.Sharp L B G) : Extension.Sharp B B G := by
  let t := h.structureTheorem
  refine ⟨t.monotone, fun _ _ _ _ hx => t.arity _ _ _ _ (t.closed _ _ _ _ hx),
    trivial_cost t.zero, fun _ _ _ _ hx => Cost.atom hx, fun _ _ _ _ hx => ⟨_, _, Cost.atom hx⟩, ?_⟩
  intro n N F D X hn hx
  obtain ⟨m, hm, P, hp⟩ := t.cells n N F D X hn (fun i => t.closed _ _ _ _ (hx i))
  let Q : Extension.Partition X m :=
    ⟨P.part, fun i => shape_of_cell (P.cell i), P.connected, P.covers, P.separate, P.cylindrical, P.compatible⟩
  exact ⟨m, hm, Q, fun i => Cost.atom (hp i)⟩

/-- The filtration uses the actual base prices while exhausting the
language of all chains defined over the original structure. -/
structure ExtensionBounds (L B A : Assignment) (E U : ℕ → ℕ) : Prop where
  sharp : Pfaffian.Full (adjoin B) A E U
  language : ∀ n (X : Set (RealSpace n)), (∃ F D, A n X F D) ↔ Def (adjoin L) X
  retain : ∀ n X F D, B n X F D → A n X F D
  joint : ∀ p n (g : Chain.Data p n) F D, g.Charged B F D → A (p+n) g.graph F D
  test : ∀ p n r a (g : Chain.Data p n) (s : Fin a → Fin (p+r) ⊕ Fin n) (Y : Set (RealSpace a)) F D,
    g.Charged B F D → p+r ≤ F → Cost B a Y F D → A (p+r) (g.test s Y) F D

theorem extend (h : Common.Sharp L B G) : ∃ A E U, ExtensionBounds L B A E U := by
  have hl : Included L B := by
    intro n X hx
    obtain ⟨_, _, hb⟩ := (h.exhaustive _ _).mpr hx
    exact Language.definable_of_cost (Cost.atom hb)
  have hb : Included B L := of_atoms fun _ _ _ _ hx => (h.exhaustive _ _).mp ⟨_, _, hx⟩
  obtain ⟨_, _, hr⟩ := Pfaffian.relative_extension
  obtain ⟨A, E, U, he⟩ := (hr _ _ _ (base h) h.structureTheorem.primitive).2
  exact ⟨A, E, U, he, fun n X => (he.exhaustive n X).trans ⟨included hb n X, included hl n X⟩,
    fun _ _ _ _ hx => he.generators _ _ _ _ (.inl (Cost.atom hx)),
    fun _ _ g _ _ hg => he.generators _ _ _ _ (.inr (.graph g hg)),
    fun _ _ _ _ g s Y _ _ hg ha hy => he.generators _ _ _ _ (.inr (.test g s Y hg ha hy))⟩

/-- The same base filtration that realizes the period estimates
provides the charges for every chain in the extension. -/
def Conclusion (L : Assignment) : Prop :=
  ∃ B G A E U, Common.Sharp L B G ∧ LocalClass.AllSections B G ∧
    Realized.Results B G periodFormat ∧ Realized.Results B G (Counts.upper 630) ∧
    LocalPeriods.Bounds B G periodFormat ∧ ExtensionBounds L B A E U

attribute [local irreducible] periodFormat Counts.upper

theorem conclusion (h : LocalClass.Conclusion L) : Conclusion L := by
  obtain ⟨B, G, hs, ha, hb, _, _, hc, _⟩ := h.1
  obtain ⟨A, E, U, he⟩ := extend hs
  exact ⟨B, G, A, E, U, hs, h.2 B G hs, ha, hb, hc, he⟩

structure Claims : Prop where
  generators : ∀ L M, Included (adjoin L) M ↔ Contains L M
  scheme : ∀ J, Conclusion (LocalClass.Generated J)
  strata : Conclusion Strata.Generated
  projective : ∀ J H n (X : Set (RealSpace n)),
    Def (adjoin (LocalClass.Generated J)) X ↔ Def (adjoin (Realized.Projective H)) X
  affine : ∀ J H n (X : Set (RealSpace n)),
    Def (adjoin (LocalClass.Generated J)) X ↔ Def (adjoin (Sphere.Generated H)) X
  integrals : ∀ J H n (X : Set (RealSpace n)),
    Def (adjoin (LocalClass.Generated J)) X ↔ Def (adjoin (Templates.Integrals H)) X

theorem verified : Claims where
  generators _ _ := minimal
  scheme J := conclusion (LocalClass.intrinsic J)
  strata := conclusion Strata.verified.generated
  projective J H := equivalent (LocalClass.same_projective J H)
  affine J H := equivalent fun n X =>
    ((LocalClass.same_sets J H n X).trans (LocalPeriods.same_sets H H n X)).trans
      (Sphere.same_sets H H n X).symm
  integrals J H := equivalent fun n X =>
    (LocalClass.same_sets J H n X).trans (LocalPeriods.same_sets H H n X)

end SharpPeriods.PfaffianExtension
