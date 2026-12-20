module

public import PeriodDeligneAugmentation
public import PeriodDeligneGeometry

@[expose] public section

/-! # Degree shifts and their canonical comparisons -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneShift
open Deligne DeligneComplex DeligneDiagram DeligneColumns
open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram
variable {C D : System} {P Q : Grade C} {P' Q' : Grade D} {n : ℕ}

structure Shift (n : ℕ) (P Q : Grade C) : Prop where
  part : ∀k,Q.part (k+n)=P.part k
  before : ∀k,k<n → Q.part k=0

def plus (P : Grade C) (n : ℕ) : Grade C where
  part k := if n≤k then P.part (k-n) else 0
  idem k v := by
    by_cases h:n≤k
    · rw [ite_eq_left h,P.idem]
    rw [ite_eq_right h,LinearMap.zero_apply,LinearMap.zero_apply]
  succ k v := by
    by_cases h:n≤k
    · rw [ite_eq_left h,ite_eq_left (by omega),P.succ,show k+1-n=k-n+1 by omega]
    rw [ite_eq_right h,LinearMap.zero_apply,map_zero]
    by_cases e:n=k+1
    · subst n;rw [ite_eq_left le_rfl,Nat.sub_self,P.zero]
    rw [ite_eq_right (by omega),LinearMap.zero_apply]
  zero v := by
    by_cases e:n=0
    · subst n; rw [ite_eq_left le_rfl,P.zero]
    rw [ite_eq_right (by omega),LinearMap.zero_apply]

theorem shift (P : Grade C) (n) : Shift n P (plus P n) :=
  ⟨fun k => by simp [plus],fun k e => ite_eq_right (by omega)⟩

namespace Shift
variable (s : Shift n P Q) (t : Shift n P' Q')
include s in
theorem identify (k : ℕ) : Q.mark (k+n)=P.mark k := by
  apply LinearMap.ext;intro x
  obtain ⟨v,rfl⟩ := C.onto x
  exact congrArg C.cls (Subtype.ext (LinearMap.congr_fun (s.part k) v.val))

include s in
theorem vanish {k : ℕ} (h : k<n) : Subsingleton (Q.H k) := by
  apply Submodule.subsingleton_iff_eq_bot.mpr
  refine bot_unique ?_
  rintro x ⟨z,rfl⟩
  obtain ⟨v,rfl⟩ := C.onto z
  have e : Q.z k v=0 := Subtype.ext (LinearMap.congr_fun (s.before k h) _)
  rw [Q.cls,e,map_zero];exact Submodule.zero_mem _

def iso (k : ℕ) : P.H k ≃ₗ[ℂ] Q.H (k+n) :=
  LinearEquiv.ofEq _ _ (congrArg LinearMap.range (s.identify k).symm)

theorem eqn (k : ℕ) (x) : s.iso k (P.at' k x) = Q.at' (k+n) x :=
  Subtype.ext (LinearMap.congr_fun (s.identify k).symm x)

def F (U : Filtration P) : Filtration Q where
  sub := U.sub
  down := U.down
  diff := U.diff
  part k j := by
    by_cases e:k<n
    · rw [s.before k e]; exact fun _ _ => (U.sub j).zero_mem
    obtain ⟨l,rfl⟩ : ∃l,k=l+n := ⟨k-n,by omega⟩
    rw [s.part]
    exact U.part _ _

theorem strict (U : Filtration P) (h : U.Strict) : (s.F U).Strict := by
  intro j k x hx he
  by_cases e:k<n
  · rw [s.before k e] at hx
    exact ⟨0,(U.sub j).zero_mem,congrArg C.d hx⟩
  obtain ⟨l,rfl⟩ : ∃l,k=l+n := ⟨k-n,by omega⟩
  rw [s.part] at hx
  exact h j l x hx he

theorem image (U : Filtration P) (k : ℕ) (j : ℤ) :
    (U.on k j).map (s.iso k).toLinearMap = (s.F U).on (k+n) j := by
  unfold Filtration.on
  rw [←Submodule.map_comp]
  exact congrArg (fun f => Submodule.map f _) (LinearMap.ext fun x => s.eqn _ (C.cls x))
end Shift

end SharpPeriods.DeligneShift


end

/-! ## Naturality of shifts on maps and conjugations -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneShift
open Deligne DeligneComplex DeligneDiagram DeligneColumns
open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram
variable {C D : System} {P Q : Grade C} {P' Q' : Grade D} {n : ℕ}

namespace Shift
variable (s : Shift n P Q) (t : Shift n P' Q') {p : Map C D} (m : P.Preserves P' p)
include s t m in
theorem respect : Q.Preserves Q' p := by
  intro k x
  by_cases h:k<n
  · rw [s.before k h,t.before k h,LinearMap.zero_apply,LinearMap.zero_apply,map_zero]
  obtain ⟨i,rfl⟩ : ∃i,k=i+n := ⟨k-n,by omega⟩
  rw [s.part,t.part];exact m i x

theorem commute (k x) :
    (s.respect t m).map (k+n) (s.iso k x)=t.iso k (m.map k x) := rfl

theorem bijective (h : ∀k,Bijective (m.map k)) (k) : Bijective ((s.respect t m).map k) := by
  by_cases e:k<n
  · have := s.vanish e;have := t.vanish e
    exact ⟨fun _ _ _ => Subsingleton.elim ..,fun v => ⟨0,Subsingleton.elim _ v⟩⟩
  obtain ⟨i,rfl⟩ : ∃i,k=i+n := ⟨k-n,by omega⟩
  exact square (s.iso i).symm.bijective (t.iso i).symm.bijective (h i)
    (fun x => by obtain ⟨y,rfl⟩ := (s.iso i).surjective x;rw [s.commute t m,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply])

variable {J : Conjugation C.E} {U : Levels P} {W : Levels Q}
    (a : Levels.Filtered U U J.bar) (b : Levels.Filtered W W J.bar)
    {l m' : ℕ} (u : (U.W l).v=⊤) (w : (W.W m').v=⊤)

theorem real (k : ℕ) : (Levels.conjugation (Levels.induced J a) u k).Real
    (Levels.conjugation (Levels.induced J b) w (k+n)) (s.iso k).toLinearMap := by
  intro x
  obtain ⟨z,hz⟩ := C.onto x.val
  rw [←P.fixes k x,←hz,real_cycle]
  change s.iso k _ = (Levels.conjugation _ w _).bar (s.iso k _)
  rw [eqn,eqn,real_cycle]
  rfl
end Shift

variable {G : Diagram.Shape} {B : Block G}
abbrev Nodes (A : Block G) := ∀i,Grade (A.X i)
def Graded (A : Nodes B) := ∀i j e,(A i).Preserves (A j) (B.map i j e)
def split (A : Nodes B) (a : Graded A) : Partition B where
  cut i := (plus (A i) (G.level i)).part
  idem i := (plus (A i) (G.level i)).idem
  up i := (plus (A i) (G.level i)).succ
  zero i := (plus (A i) (G.level i)).zero
  step i j e k x := by
    have g := G.order i j e
    by_cases h:k<G.level i
    · rw [(shift _ _).before k h,(shift _ _).before (k+1) (by omega),LinearMap.zero_apply,LinearMap.zero_apply,map_zero]
    obtain ⟨l,rfl⟩ : ∃l,k=l+G.level i := ⟨k-G.level i,by omega⟩
    rw [show l+G.level i+1=l+G.level j by omega,(shift _ _).part,(shift _ _).part]
    exact (a i j e l x).symm
  null i j e x := by
    rw [(shift _ _).before 0 (by have := G.order i j e;omega),LinearMap.zero_apply]

def Shifted (A : Nodes B) (P : Partition B) := ∀i,Shift (G.level i) (A i) (row P i)
theorem shifted (A : Nodes B) (a : Graded A) : Shifted A (split A a) := fun i => shift (A i) (G.level i)

end SharpPeriods.DeligneShift


end

/-! ## Coherent comparison on internal degrees and on total complexes -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneShift
open Deligne DeligneComplex DeligneDiagram DeligneColumns
open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram
variable {G : Diagram.Shape} {C D E : Block G} {P : Partition C} {Q : Partition D} {R : Partition E}
  {A : Nodes C} {B : Nodes D} {S : Nodes E} (a : Shifted A P) (b : Shifted B Q)

abbrev Comparison (P : Partition C) (Q : Partition D) := Bridge (columns P) (columns Q)
namespace Comparison
variable (t : Comparison P Q) (i : G.Node) (k : ℕ)

abbrev nodeMap := (t.node i).total (above _ (index i)) (above _ (index i)) k
abbrev represented : (A i).H k ≃ₗ[ℂ] (B i).H k :=
    ((a i).iso k).trans ((nodeMap t i (k+G.level i)).trans ((b i).iso k).symm)
abbrev all := t.total.total (exhaustive P) (exhaustive Q) k

theorem inverse : represented b a t.symm i k = (represented a b t i k).symm := by
  have e : nodeMap t.symm i (k+G.level i)=(nodeMap t i (k+G.level i)).symm :=
    DeligneColumns.symm (t.node i) _ _ _
  unfold represented
  rw [e];rfl

theorem compose (c : Shifted S R) (u : Comparison Q R) :
    represented a c (t.trans u) i k = (represented a b t i k).trans (represented b c u i k) := by
  have e : nodeMap (t.trans u) i (k+G.level i)=
      (nodeMap t i (k+G.level i)).trans (nodeMap u i (k+G.level i)) :=
    DeligneColumns.trans (t.node i) (u.node i) _ _ _ _
  unfold represented
  rw [e]
  apply LinearEquiv.ext
  intro x
  simp only [LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
end Comparison

variable (f : C.Morphism D)
def Natural (A : Nodes C) (B : Nodes D) := ∀i,(A i).Preserves (B i) (f.map i)
variable {f} (m : Natural f A B)
def Quasi := ∀i k,Bijective ((m i).map k)
include a b m in
theorem aligned : respects P Q f := fun i => (a i).respect (b i) (m i)

variable (g : Quasi m)
def lift : Comparison P Q :=
  (aligned a b m).maps.bridge fun i =>
    quasi _ (f.map i) ((a i).respect (b i) (m i)) ((a i).bijective (b i) (m i) (g i))

theorem induced {C' D' : System} {P' : Grade C'} {Q' : Grade D'} {U : Levels P'} {W : Levels Q'}
    {p : Map C' D'} {v : Levels.Filtered U W p.f} (u : v.Quasi) {l : ℕ}
    (r : (U.W l).v=⊤) (s : (W.W l).v=⊤) (z : P'.Preserves Q' p) (k) :
    (u.passage.total r s k).toLinearMap=z.map k := by
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := (Face.iso k r).surjective x
  change u.passage.total r s k (Face.iso k r y)=_
  rw [Levels.Passage.apply]
  obtain ⟨w,rfl⟩ := (U.stage l).onto k y
  exact (z.comm k (C'.cls ((U.W l).z k w))).symm

theorem computes (k) : (Comparison.all (lift a b m g) k).toLinearMap=
    (P.preserves Q f (aligned a b m)).map k :=
  induced _ _ _ _ _

theorem atNode (i k) : (Comparison.represented a b (lift a b m g) i k).toLinearMap=(m i).map k := by
  have e : (Comparison.nodeMap (lift a b m g) i (k+G.level i)).toLinearMap=
        ((a i).respect (b i) (m i)).map (k+G.level i) := induced _ _ _ _ _
  apply LinearMap.ext
  intro x
  apply ((b i).iso k).injective
  change (b i).iso k (((b i).iso k).symm
    ((Comparison.nodeMap (lift a b m g) i _).toLinearMap ((a i).iso k x)))=_
  rw [LinearEquiv.apply_symm_apply,e]
  rfl

end SharpPeriods.DeligneShift


end

/-! ## From ordinary node purity to purity on the grades of the simplicial filtration -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneShift
open Deligne DeligneComplex DeligneDiagram DeligneColumns
open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram
variable {G : Diagram.Shape} {C : Block G} {P : Partition C} {A : Nodes C} (a : Shifted A P)
  {D : Diagram.System G} (h : D.Cancel)

abbrev singular : Nodes ((full D).block h) := fun i => DeligneAugmentation.grade (D.X i)

theorem ordinary : Shifted (singular h) ((full D).split h) := by
  intro i
  constructor
  · intro k
    apply LinearMap.ext
    intro x
    funext n
    change (if n+G.level i=k+G.level i then x n else 0)=(if n+0=k then x n else 0)
    simp only [Nat.add_right_cancel_iff,Nat.add_zero]
  intro k hk
  apply LinearMap.ext
  intro x
  funext n
  change (if n+G.level i=k then x n else 0)=0
  rw [ite_eq_right (by omega)]

variable {h} (t : Comparison P ((full D).split h))
abbrev node (i k) := Comparison.represented a (ordinary h) t i k
abbrev J (i k) : Conjugation ((A i).H k) := (DeligneAugmentation.starOrdinary (D.X i) k).transfer (node a t i k).symm

variable (r : Real G)
abbrev R := t.pull (reality (full D) h r)
abbrev target (i k) := Levels.conjugation ((R t r).node i) (above _ (index i)) k

theorem real (i : G.Node) (k : ℕ) :
    (J a t i k).Real (target t r i (k+G.level i)) ((a i).iso k).toLinearMap := by
  let e := node a t i k
  let g := Comparison.nodeMap t i (k+G.level i)
  let u := (ordinary h i).iso k
  let v := (a i).iso k
  have eq (x) : g (v x)=u (e x) := (u.apply_symm_apply _).symm
  have one : (J a t i k).Real (DeligneAugmentation.starOrdinary (D.X i) k) e.toLinearMap :=
    ((DeligneAugmentation.starOrdinary (D.X i) k).real_transfer e.symm).symm
  let B := Levels.conjugation ((reality (full D) h r).node i) (above _ (index i)) (k+G.level i)
  have two : (DeligneAugmentation.starOrdinary (D.X i) k).Real B u.toLinearMap :=
    (ordinary h i).real _ ((conjugates (full D) h r).filtered i) _ _ _
  have three : (target t r i (k+G.level i)).Real B g.toLinearMap :=
    (t.node i).real _ _ _ _
  intro x
  apply g.injective
  exact (eq _).trans ((congrArg u (one _)).trans ((two _).trans ((congrArg B.bar (eq x).symm).trans (three _).symm)))

structure Flags (A : Nodes C) where
  F : ∀i,Filtration (A i)
  edge : ∀i j e,(F i).Respects (F j) (C.map i j e)

def forms (U : Flags A) : Forms P where
  node i := (a i).F (U.F i)
  keeps p i j e := U.edge i j e p

variable (U : Flags A)

structure Pure : Prop where
  strict : ∀i,(U.F i).Strict
  opposed : ∀i k,((J a t i k).flags ((U.F i).on k) ((U.F i).mono k)).Pure k

variable {a t U}
theorem Pure.purity (s : Pure a t U) : Purity (R t r) (forms a U) where
  strict i := (a i).strict _ (s.strict i)
  pure i k := by
    by_cases e:k<G.level i
    · have := (a i).vanish e
      exact no_pure _ _
    obtain ⟨j,rfl⟩ : ∃j,k=j+G.level i := ⟨k-G.level i,by omega⟩
    rw [show ((j+G.level i:ℕ):ℤ)-G.level i=j by omega]
    exact (s.opposed i j).move (identifies (real a t r i j) ((a i).image _ _))

def Pure.resolution (s : Pure a t U) (q : DeligneRational.Defined G) :
    DeligneGeometry.Resolution D h q where
  C := C.total
  grade := P.grade
  W := (columns P).total
  B := (columns ((full D).split h)).total
  F := (forms a U).total
  b := -(depth G:ℤ)
  l := depth G+1
  complete := exhaustive _
  exhaustive := exhaustive _
  stable := DeligneRational.supports h
  comparison := t.total
  pure := (R t q.real).deligne (forms a U) (s.purity q.real).hypotheses

end SharpPeriods.DeligneShift


end

/-! ## The weight and Hodge steps of the resulting resolution -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneShift
open Deligne DeligneComplex DeligneDiagram DeligneColumns
open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram
variable {G : Diagram.Shape} {C : Block G} {P : Partition C} {A : Nodes C} (a : Shifted A P)
  {D : Diagram.System G} (h : D.Cancel)

def step (k : ℕ) (n : ℤ) (G : Diagram.Shape) := DeligneGeometry.cut ((k:ℤ)-depth G) (depth G+1) n
theorem support (k : ℕ) (n : ℤ) (x : C.total.E) :
    x∈((columns P).total.W (step k n G)).v ↔ ∀i,n<(k:ℤ)-G.level i → x i=0 := by
  rw [DeligneColumns.support]
  have e (i : G.Node) : step k n G ≤ index i ↔ n<(k:ℤ)-G.level i := by
    unfold step DeligneGeometry.cut
    have := index_le i
    have := index_eq i
    omega
  simp only [e]

variable {h} {t : Comparison P ((full D).split h)} {U : Flags A}
  {a} (s : Pure a t U) (q : DeligneRational.Defined G)

theorem realizes : (s.resolution q).F.Strict ∧
    (∀k n x,x∈((s.resolution q).W.W (step k n G)).v ↔
      ∀i,n<(k:ℤ)-G.level i → (show C.E from x) i=0) ∧
    (∀p x,x∈(s.resolution q).F.sub p ↔ ∀i,(show C.E from x) i∈(U.F i).sub p) :=
  ⟨(s.resolution q).pure.strict_total (s.resolution q).complete,fun k n x => support k n x,fun _ _ => Iff.rfl⟩

structure Claims : Prop where
  shift : ∀{C D:System}{P Q:Grade C}{P' Q':Grade D}{n:ℕ}
    (s:Shift n P Q)(t:Shift n P' Q'){m:Map C D}(u:P.Preserves P' m),
    (∀k,Bijective (u.map k)) → ∀k,Bijective ((s.respect t u).map k)
  descent : ∀{G:Diagram.Shape}{C:Block G}{P:Partition C}{A:Nodes C}
    {a:Shifted A P}{D:Diagram.System G}{h:D.Cancel}{t:Comparison P ((full D).split h)}{U:Flags A}
    (s:Pure a t U)(q:DeligneRational.Defined G),
      (s.resolution q).F.Strict ∧
      (∀k n x,x∈((s.resolution q).W.W (step k n G)).v ↔
        ∀i,n<(k:ℤ)-G.level i → (show C.E from x) i=0) ∧
      (∀p x,x∈(s.resolution q).F.sub p ↔ ∀i,(show C.E from x) i∈(U.F i).sub p)

theorem verified : Claims := ⟨@Shift.bijective,@realizes⟩

end SharpPeriods.DeligneShift
