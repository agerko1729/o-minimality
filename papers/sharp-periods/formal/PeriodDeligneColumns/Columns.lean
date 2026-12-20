module

public import PeriodDeligneColumns.Single

@[expose] public section

/-! # The simplicial filtration by diagram degree -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneColumns
open Deligne DeligneComplex DeligneDiagram AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram
variable {G : Diagram.Shape} {C D : Block G} (P : Partition C) (Q : Partition D)

def depth (G : Diagram.Shape) := ∑ i,G.level i
theorem level_le (i : G.Node) : G.level i ≤ depth G :=
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

def index (i : G.Node) := depth G - G.level i
theorem index_le (i : G.Node) : index i ≤ depth G := Nat.sub_le ..
theorem index_eq (i : G.Node) : (index i : ℤ)=(depth G:ℤ)-G.level i := by
  unfold index
  exact Nat.cast_sub (level_le i)
theorem shift {i j : G.Node} (e : G.Edge i j) : index j + 1 = index i := by
  have := G.order i j e
  have := level_le j
  unfold index
  omega

/-- Ordinary simplicial weight on a diagram of pure complexes. -/
def columns : Weights P where
  node i := alone (row P i) (index i)
  loss n i j e := by
    by_cases h : index i ≤ n
    · rw [full _ (index j) (by have := shift e; omega)]
      exact fun _ _ => Submodule.mem_top
    rw [none _ (index i) (by omega)]
    exact bot_le

theorem exhaustive : ((columns P).total.W (depth G+1)).v=⊤ := by
  apply Weights.full
  intro i
  change ((alone (row P i) (index i)).W _).v=⊤
  rw [full _ _ (Nat.lt_succ_of_le (index_le i))];rfl

theorem support (n : ℕ) (x : C.E) : x∈((columns P).total.W n).v ↔
    ∀i,n ≤ index i → x i=0 := by
  change (∀i,x i∈((alone (row P i) (index i)).W n).v) ↔ _
  constructor
  · intro h i hi
    have he := h i
    rw [none _ _ hi] at he
    exact he
  intro h i
  rcases le_or_gt n (index i) with hi | hi
  · rw [h i hi];exact Submodule.zero_mem _
  rw [full _ _ hi]
  exact Submodule.mem_top

def respects (p : C.Morphism D) := ∀i,(row P i).Preserves (row Q i) (p.map i)
variable {P Q} {p : C.Morphism D}
theorem respects.maps (h : respects P Q p) : Maps p (columns P) (columns Q) :=
  fun i => filt (index i) _ (h i)
theorem respects.quasi (h : respects P Q p) (g : ∀i,Bijective (p.map i).h) : ∀i, (h.maps i).Quasi :=
  fun i => DeligneColumns.quasi (index i) _ (h i) ((h i).bijective · (g i))
def respects.bridge (h : respects P Q p) (g : ∀i,Bijective (p.map i).h) :
    Bridge (columns P) (columns Q) := h.maps.bridge (h.quasi g)

variable (R : Reality (columns P)) (F : Forms P)

/-- Node degree is total degree less the diagram level. -/
structure Purity : Prop where
  strict : ∀i,(F.node i).Strict
  pure : ∀i k, (Levels.flags (R.node i) (F.node i) (above _ (index i)) k).Pure ((k:ℤ)-G.level i)

variable {R F}
theorem Purity.hypotheses (h : Purity R F) (i : G.Node) :
    Levels.Hypotheses (R.node i) (F.node i) (-(depth G : ℤ)) (depth G + 1) := by
  refine deligne (index i) (F.node i) (R.node i) _ _ (h.strict i) (fun k => ?_)
  rw [index_eq,show (k:ℤ)+ -(depth G:ℤ)+((depth G:ℤ)-G.level i)=(k:ℤ)-G.level i by omega]
  exact h.pure i k

theorem Purity.mixed (h : Purity R F) (k : ℕ) :
    F.total.Strict ∧ (Levels.flags R.total F.total (exhaustive P) k).Mixed
      ((columns P).total.onWeight k) ((k:ℤ)-depth G) (depth G+1) := by
  have t := R.deligne F h.hypotheses
  exact ⟨t.strict_total (exhaustive P),t.mixed (exhaustive P) k⟩

end SharpPeriods.DeligneColumns


end

/-! ## Coefficient conjugation on singular cochains -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneColumns
open Deligne DeligneComplex DeligneDiagram AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram
variable {C D : System} {P : Grade C} {Q : Grade D}

variable {T : Levels P} (J : Conjugation C.E) (h : Levels.Filtered T T J.bar)
    {l : ℕ} (e : (T.W l).v=⊤) (k : ℕ)

def conjugate (x : C.Z) : C.Z := ⟨J.bar x.val,by
  change C.d (J.bar x.val)=0
  rw [h.diff,show C.d x.val=0 from x.prop,map_zero]⟩

theorem real_cycle (x : C.Z) :
    (Levels.conjugation (Levels.induced J h) e k).bar (P.at' k (C.cls x)) =
      P.at' k (C.cls (conjugate J h x)) := by
  let v := (T.stage l).lift k (P.part k x.val) (by rw [e];exact Submodule.mem_top)
    (P.cycle _ _ x.prop) (P.idem _ _)
  let u := (T.stage l).cls k v
  have he : Face.iso k e u = P.at' k (C.cls x) := Subtype.ext ((T.W l).a_val k v)
  rw [← he]
  refine (((Levels.induced J h).stage l k).real_transfer (Face.iso k e) u).symm.trans ?_
  apply Subtype.ext
  change ((T.W l).a k ((h.atStage l k).z v)).val=_
  rw [Face.a_val]
  exact congrArg C.cls (Subtype.ext (h.degree k x.val).symm)

variable {X : Type} [TopologicalSpace X] (A : Cochains.Kind X)

def coefficient : Conjugation A.total.E where
  bar := { toFun x k a := star (x k a)
           map_add' x y := funext fun k => funext fun a => star_add (x k a) (y k a)
           map_smul' c x := funext fun k => funext fun a => star_mul' c (x k a) }
  invol x := funext fun k => funext fun a => star_star (x k a)

theorem coefficient_diff (x) : A.total.d ((coefficient A).bar x)=(coefficient A).bar (A.total.d x) := by
  funext k a
  cases k with
  | zero => exact (star_zero ℂ).symm
  | succ k =>
    change ∑j:Fin (k+2),Cycles.Chains.sign j * star (x k _) =
      star (∑j:Fin (k+2),Cycles.Chains.sign j * x k _)
    simp [Cycles.Chains.sign]

variable {G : Diagram.Shape} {S : Diagram.System G} (F : Site S) (c : S.Cancel)

def coefficients (i : G.Node) : Conjugation (((F.block c).X i).E) := coefficient (F.sets i)

theorem conjugates (r : Real G) : Conjugates (coefficients F c) (columns (F.split c)) where
  real := r
  commutes _ _ _ _ := rfl
  filtered i := filtered (index i) _ (coefficient_diff (F.sets i)) (by
    intro k x
    funext n a
    change (if n+G.level i=k then (fun a => star (x n a)) else 0) a =
      star ((if n+G.level i=k then x n else 0) a)
    by_cases he : n+G.level i=k <;> simp [he])

abbrev reality (r : Real G) := (conjugates F c r).reality
abbrev starSite (r : Real G) (k : ℕ) :=
  Levels.conjugation (reality F c r).total (exhaustive (F.split c)) k

end SharpPeriods.DeligneColumns


end

/-! ## Composition of total comparisons -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneColumns
open Deligne DeligneComplex DeligneDiagram AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram
variable {C D : System} {P : Grade C} {Q : Grade D}

variable {J : System} {L : Grade J} {T : Levels P} {S : Levels Q} {W : Levels L}
  (e : Levels.Passage T S) (g : Levels.Passage S W) {l : ℕ}
  (h : (T.W l).v=⊤) (m : (S.W l).v=⊤) (r : (W.W l).v=⊤) (k : ℕ)

theorem trans : (e.trans g).total h r k = (e.total h m k).trans (g.total m r k) := by
  apply LinearEquiv.ext
  intro x
  obtain ⟨v,rfl⟩ := (Face.iso k h).surjective x
  rw [LinearEquiv.trans_apply,e.apply,g.apply,Levels.Passage.apply]
  rfl

theorem symm : e.symm.total m h k = (e.total h m k).symm := by
  apply LinearEquiv.ext
  intro x
  obtain ⟨v,rfl⟩ := (Face.iso k m).surjective x
  apply (e.total h m k).injective
  rw [e.symm.apply,e.apply,LinearEquiv.apply_symm_apply]
  exact congrArg _ ((e.step l k).apply_symm_apply v)

end SharpPeriods.DeligneColumns
