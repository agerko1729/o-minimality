module

public import PeriodDeligneLinePeriods.Reading

@[expose] public section

/-! # Checking periods on the two types of homogeneous simplices -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneLinePeriods
open Topology DeligneLine DeligneKummer AlgebraicBundleSheet
open scoped AffineRings
variable {n m : ℕ} (P : Poles ℂ n)
open AlgebraicBundleDiagram
variable {P} (M : Marks P m)
open DeligneLineBetti Cycles.Chains

variable (A : (D M).Presentation)
abbrev ambient := (AlgebraicBundleDiagram.Rings.space (D M)).Total
def lift (v : Q P m) := (DeligneLineBetti.absolute (D M)).rel.z (DeligneLine.z M v)

theorem cls (v : Q P m) : (DeligneLineBetti.abs (D M) 1 (classOf M v)).val = (D M).absolute.cls (lift M v) := by
  change (DeligneLineBetti.absolute (D M)).rel.h (classOf M v).val = _
  rw [value];rfl

theorem pack (v : Q P m) :
    (lift M v).val=DeligneLine.pack (D M).abs 0 (line ℂ P.Ring P.t v.1) (fn ℂ (Marks.Ring ℂ m) v.2) := by
  change (DeligneLineBetti.absolute (D M)).rel.f (DeligneLine.pair M v)=_
  conv_lhs => rw [← DeligneLine.graded M v,← (DeligneLineBetti.absolute (D M)).grade,DeligneLine.part (D M).abs 0]
  congr 1
  · change (DeRham.pull (AlgHom.id ℂ P.Ring) 1) ((DeligneLine.pair M v) 0 1)=_
    rw [DeRham.pull_id]
    exact pack₁ (D M) 0 (line ℂ P.Ring P.t v.1) (fn ℂ (Marks.Ring ℂ m) v.2)
  change (DeRham.pull (AlgHom.id ℂ (Marks.Ring ℂ m)) 0) ((DeligneLine.pair M v) 1 0)=_
  rw [DeRham.pull_id]
  exact pack₂ (D M) 0 (line ℂ P.Ring P.t v.1) (fn ℂ (Marks.Ring ℂ m) v.2)

def spot (k) (i : DeligneLine.G.Node) (σ : Simp ((D M).space.X i) k) :=
  Evaluation.place (D M).space k i (atom σ)

theorem same (v : Q P m) (f : ambient M →ₗ[ℂ] ℂ)
    (a : ∀σ:AlgebraicBundleCompare.simplex (A 0) univ 1,
      AlgebraicBundleCompare.read (A 0) univ 1 (line ℂ P.Ring P.t v.1) σ = f (spot M 1 0 σ.val))
    (b : ∀σ:AlgebraicBundleCompare.simplex (A 1) univ 0,
      AlgebraicBundleCompare.read (A 1) univ 0 (fn ℂ (Marks.Ring ℂ m) v.2) σ = f (spot M 0 1 σ.val)) :
    ((D M).integrate A).total.f (lift M v).val = ((D M).restrict A).total.f
      ((Evaluation.P _ (D M).square).part 1 (Evaluation.encode (D M).square f)) := by
  have h : (D M).abs.grade.part 1 (lift M v).val=(lift M v).val := by rw [pack,homogeneous]
  rw [← h,← (D M).preserve,← ((D M).tame A).preserve (D M).square]
  funext i k
  rw [Site.part,Site.part]
  split_ifs with e
  · fin_cases i
    · change k=1 at e;subst k
      funext σ
      change AlgebraicBundleCompare.read (A 0) univ 1 ((lift M v).val 0 1) σ = _
      rw [pack,pack₁]
      exact a _
    change k+1=1 at e
    have : k=0 := by omega
    subst k
    funext σ
    change AlgebraicBundleCompare.read (A 1) univ 0 ((lift M v).val 1 0) σ = _
    rw [pack,pack₂]
    exact b _
  rfl

theorem compare (v : Q P m) (f : ambient M →ₗ[ℂ] ℂ) (t : DeligneLineBetti.H M 1)
    (a : ∀σ:AlgebraicBundleCompare.simplex (A 0) univ 1,
      AlgebraicBundleCompare.read (A 0) univ 1 (line ℂ P.Ring P.t v.1) σ = f (spot M 1 0 σ.val))
    (b : ∀σ:AlgebraicBundleCompare.simplex (A 1) univ 0,
      AlgebraicBundleCompare.read (A 1) univ 0 (fn ℂ (Marks.Ring ℂ m) v.2) σ = f (spot M 0 1 σ.val))
    (c : ∀x:(D M).space.cycles 1,f x.val=t ((resolution M 1).linear ((D M).space.classOf 1 x))) :
    perfect M A 1 (classOf M v)=t := by
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := (resolution M 1).linear.surjective x
  rw [evaluates]
  change (D M).read A 1 (DeligneLineBetti.abs (D M) 1 (classOf M v)).val y = _
  rw [cls,criterion (D M) A 1 (lift M v) f (t.comp (resolution M 1).linear.toLinearMap) c (same M A v f a b)]
  rfl

end SharpPeriods.DeligneLinePeriods


end

/-! ## The period of a logarithmic class is the continuous logarithmic increment -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneLinePeriods
open Topology DeligneLine DeligneKummer AlgebraicBundleSheet
open scoped AffineRings
variable {n m : ℕ} (P : Poles ℂ n)
open AlgebraicBundleDiagram
variable {P} (M : Marks P m)
open DeligneLineBetti Cycles.Chains
open PathCocycles (Arc param)
variable (A : (D M).Presentation)

abbrev X (P : Poles ℂ n) := TopCat.of (MarkedLine.Line P.a)
abbrev projected (u : Arc (X P) → ℂ) : ambient M →ₗ[ℂ] ℂ :=
  (arcValue (X:=X P) u).comp (Hyperdescent.Pair.project (X:=X P) (D M).space (target M) 1)

theorem initial (u : Arc (X P) → ℂ) (σ : Simp ((D M).space.X 0) 1) :
    projected M u (spot M 1 0 σ) = u (((target M 0).comp σ).comp PathCocycles.param) := by
  rw [projected,LinearMap.comp_apply,spot,DeligneRational.project_here,mapping_atom,arcValue,extend_atom]

theorem lower (u : Arc (X P) → ℂ) (σ : Simp ((D M).space.X 1) 0) :
    projected M u (spot M 0 1 σ) = 0 := by
  rw [projected,LinearMap.comp_apply,spot,DeligneRational.project_other _ _ _ _ (by decide),map_zero]

theorem value (u : Arc (X P) → ℂ) (h : PathHomology.Cocycle (DeligneLineBetti.pair M) u)
    (x : (D M).space.cycles 1) : projected M u x.val =
    PathHomology.period _ ℂ h ((resolution M 1).linear ((D M).space.classOf 1 x)) :=
  (arc_period (X:=X P) (MarkedLine.marks P.a M.b) u h ((resolution M 1).represents x)).symm

theorem pole (i : Fin n) : perfect M A 1 (classOf M (P.u i,0)) =
    MarkedLine.omega (distinct M) i := by
  let u := PathCocycles.dlog (PuncturePeriods.pole P.a i)
  apply compare M A (P.u i,0) (projected M u)
  · intro σ
    have e : line ℂ P.Ring P.t (P.u i)=line ℂ P.Ring (P.g i) (P.u i) := by rw [via,via,P.diff_g]
    rw [initial]
    change AlgebraicBundleCompare.read (A 0) univ 1 (line ℂ P.Ring P.t (P.u i)) σ = _
    rw [e]
    refine (logReading (R:=P.Ring) (A 0) univ _ _ (P.mul' i) σ).trans ?_
    unfold u PathCocycles.dlog
    congr 1
    apply ContinuousMap.ext
    intro w
    let x : Pt P.Ring := σ.val (PathCocycles.param w)
    change x (P.t-P.c (P.a i)) = x P.t-P.a i
    rw [map_sub,AlgHom.commutes];rfl
  · intro σ;rw [lower]
    change AlgebraicBundleCompare.read (A 1) univ 0 (fn ℂ (Marks.Ring ℂ m) 0) σ=0
    rw [map_zero,AlgebraicBundleCompare.zero]
  exact value M _ (MarkedLine.closed_pole (distinct M) i)

end SharpPeriods.DeligneLinePeriods


end

/-! ## The period of a marked constant is the endpoint difference -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneLinePeriods
open Topology DeligneLine DeligneKummer AlgebraicBundleSheet
open scoped AffineRings
variable {n m : ℕ} (P : Poles ℂ n)
open AlgebraicBundleDiagram
variable {P} (M : Marks P m)
open DeligneLineBetti Cycles.Chains
open PathCocycles (Arc param)
variable (A : (D M).Presentation)

def vertex {Y : Type} [TopologicalSpace Y] (f : Y → ℂ) : Chain Y 0 →ₗ[ℂ] ℂ :=
  extend fun σ : Simp Y 0 => f (σ (.single 0))

theorem ends {Y : TopCat.{0}} (f : Y → ℂ) (z : Chain Y 1) :
    vertex f (boundary _ 0 z)=arcValue (X:=Y) (fun p => f (p 1)-f (p 0)) z := by
  rw [← sum_atoms z];simp only [map_sum,map_smul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  rw [boundary_atom,Fin.sum_univ_two,map_add,map_smul,map_smul,vertex,extend_atom,extend_atom,
    arcValue,extend_atom]
  simp [Cycles.Chains.sign,face,front,sub_eq_add_neg]

theorem transport {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    (g : C(Y,Z)) (f : Z → ℂ) (z : Chain Y 0) :
    vertex f (mapping g 0 z) = vertex (f ∘ g) z := by
  rw [← sum_atoms z];simp only [map_sum,map_smul,mapping_atom,vertex,extend_atom];rfl

def relative (j : Fin m) : ambient M →ₗ[ℂ] ℂ where
  toFun x := -vertex (MarkedLine.endpoint (distinct M) j ∘ target M 1) (x 0 1)
  map_add' x y := by rw [Pi.add_apply,Pi.add_apply,map_add,neg_add]
  map_smul' c x := by simp only [Pi.smul_apply,map_smul,smul_neg,RingHom.id_apply]

theorem boundary_value (j : Fin m) (z : (D M).space.cycles 1) :
    relative M j z.val=projected M (MarkedLine.delta (distinct M) j) z.val := by
  let f := MarkedLine.endpoint (distinct M) j
  let q := target M
  have e : Hyperdescent.Pair.project (X:=X P) (D M).space q 1 z.val=mapping (q 0) 1 (z.val 1 0) := by
    change (∑i,mapping (q i) 1 (z.val 1 i))=_
    rw [Fin.sum_univ_two,z.prop.1 1 1 (by decide),map_zero,add_zero]
  have d : (D M).space.diff z.val 0 0=0 := by rw [show (D M).space.diff z.val=0 from z.prop.2];rfl
  rw [DeligneLineBetti.step] at d
  change -vertex (f ∘ q 1) (z.val 0 1)=
    arcValue (X:=X P) (fun p => f (p 1)-f (p 0)) (Hyperdescent.Pair.project (D M).space q 1 z.val)
  rw [e,← ends,boundary_mapping,eq_neg_of_add_eq_zero_left d,map_neg,map_neg,transport,transport]
  rfl

theorem target_index (k : Fin (m+1)) : target M 1 (index k)=(distinct M).mark k := included M k

theorem indicator_eq (j : Fin m) (x : Pt (Marks.Ring ℂ m)) :
    x (indicator ℂ j) = -MarkedLine.endpoint (distinct M) j (target M 1 x) := by
  obtain ⟨k,rfl⟩ := indices x
  rw [target_index,MarkedLine.endpoint_eq]
  change (Pi.single j.succ (-1:ℂ):Marks.Ring ℂ m) k=_
  by_cases h : k=j.succ <;> simp [h]

theorem mark (j : Fin m) : perfect M A 1 (classOf M (0,indicator ℂ j)) =
    MarkedLine.eta (distinct M) j := by
  apply compare M A _ (relative M j)
  · intro σ
    change AlgebraicBundleCompare.read (A 0) univ 1 (line ℂ P.Ring P.t 0) σ =
      -vertex _ (Evaluation.place (D M).space 1 0 (atom σ.val) 0 1)
    rw [Evaluation.elsewhere _ _ (.inl (by decide)),map_zero,map_zero,neg_zero,AlgebraicBundleCompare.zero]
  · intro σ
    change AlgebraicBundleCompare.read (A 1) univ 0 (fn ℂ _ (indicator ℂ j)) σ =
      -vertex _ (Evaluation.place (D M).space 0 1 (atom σ.val) 0 1)
    rw [Evaluation.here,vertex,extend_atom]
    refine (pointReading (R:=Marks.Ring ℂ m) (A 1) univ _ σ).trans ?_
    rw [Subsingleton.elim (asDelta 0 : Delta 0) (.single 0)]
    exact indicator_eq M j _
  intro x
  rw [boundary_value]
  exact value M _ (MarkedLine.closed_delta (distinct M) j) x

end SharpPeriods.DeligneLinePeriods


end

/-! ## The period comparison in intrinsic path coordinates -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneLinePeriods
open Topology DeligneLine DeligneKummer AlgebraicBundleSheet
open scoped AffineRings
variable {n m : ℕ} (P : Poles ℂ n)
open AlgebraicBundleDiagram
variable {P} (M : Marks P m)
open DeligneLineBetti Cycles.Chains
open PathCocycles (Arc param)
variable (A : (D M).Presentation)

def forms : Marks.Index m n → DeligneLineBetti.H M 1 :=
  Sum.elim (MarkedLine.eta (distinct M)) (MarkedLine.omega (distinct M))

theorem column (i : Marks.Index m n) : comparison M A (Pi.single i 1)=forms M i := by
  change perfect M A 1 (entry M (Pi.single i 1)) = _
  rw [← basis_eq]
  cases i with
  | inl i => rw [basis_mark,mark];rfl
  | inr i => rw [basis_log,pole];rfl

theorem expands (v : DeligneLine.V ℂ m n) : comparison M A v=∑i, v i • forms M i := by
  conv_lhs => rw [← (Pi.basisFun ℂ (Marks.Index m n)).sum_repr v]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,Pi.basisFun_repr,Pi.basisFun_apply,column]

theorem independent (B : (D M).Presentation) (k : ℕ) : perfect M A k = perfect M B k := by
  apply LinearEquiv.ext
  intro x
  by_cases h : k=1
  · subst k
    obtain ⟨v,rfl⟩ := (linear M).surjective x
    exact (expands M A v).trans (expands M B v).symm
  exact (DeligneLineBetti.other M h _).trans (DeligneLineBetti.other M h _).symm

structure Claims : Prop where
  log : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (E : Emb R) (U : Set (Pt R))
    (u v : R) (_h : v*u=1) (σ : AlgebraicBundleCompare.simplex E U 1),
    AlgebraicBundleCompare.read E U 1 (line ℂ R u v) σ = PathCocycles.increment (path u σ.val)
  formula : ∀ {n m : ℕ} {P : Poles ℂ n} (M : Marks P m) (A : (D M).Presentation)
    (v : DeligneLine.V ℂ m n),comparison M A v=∑i, v i • forms M i
  independence : ∀ {n m : ℕ} {P : Poles ℂ n} (M : Marks P m) (A B : (D M).Presentation) k,
    perfect M A k=perfect M B k

theorem verified : Claims := ⟨logReading,expands,independent⟩

end SharpPeriods.DeligneLinePeriods
