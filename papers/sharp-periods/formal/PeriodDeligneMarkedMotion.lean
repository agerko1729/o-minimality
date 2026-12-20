module

public import PeriodDeligneEndpointsForm
public import PeriodBoundaryCover.Trace

@[expose] public section

/-! # Relative transport under moving labels -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneMarkedMotion
open CategoryTheory DeligneEndpoints DeligneRelativeCup DeligneLayers DeligneEndpointsForm
open Cycles.Transport (pair)
open DeligneCupLine (MixedAt)
open PathCocycles (Arc)
open unitInterval Topology
variable {X Y Z:TopCat.{0}} {U:Set X} {T:Set Y} {D:Set Z}

abbrev induced (f:pair U⟶pair D) : C(U,D) := f.hom.left.hom
theorem induces (f:pair U⟶pair D) (x:U) : (induced f x).val=Cycles.Chains.underlying f x.val :=
  congrArg (fun a:(pair U).left⟶(pair D).right => a.hom x) f.hom.w

variable (f:pair U⟶pair D) (g:pair T⟶pair D)
structure Labels where
  label : D → U
  constant : ∀p:Arc D,label (p 1)=label (p 0)
  first : ∀x,label (induced f x)=x
  last : Bijective (label ∘ induced g)
namespace Labels
variable {f g} (L:Labels f g)
def index : T≃U := Equiv.ofBijective _ L.last
def extend (u:X→ℂ) (a:Z) : ℂ := if h:a∈D then u (L.label ⟨a,h⟩).val else 0
theorem value (u:X→ℂ) (a:D) : L.extend u a.val=u (L.label a).val := dite_eq_left a.prop
theorem steady (u:X→ℂ) : Constant D (L.extend u) := by
  intro p
  rw [value,value,L.constant]
theorem enter (u:X→ℂ) (e:Constant U u) :
    RelativeBetti.pull 1 f (class_ D (L.extend u) (L.steady u))=class_ U u e := by
  rw [natural]
  apply equal _ _ _ 0
  intro x hx
  have a := value L u (induced f ⟨x,hx⟩)
  rw [induces,L.first] at a
  exact sub_eq_zero.mpr a
theorem motion (u:V U 1→ₗ[ℂ]V T 1) (a:∀v,u (RelativeBetti.pull 1 f v)=RelativeBetti.pull 1 g v)
    (c:Connected U) (d:Connected T) (v:K U) (w:K T) (e:u v.val=w.val) (x y:T) :
    read T d w (x,y)=read U c v (L.index x,L.index y) := by
  obtain ⟨z,h,t⟩ := representative U v
  have r : class_ T (L.extend z ∘ Cycles.Chains.underlying g) (pulls g _ (L.steady z))=w.val := by
    rw [←natural g _ (L.steady z),←a,L.enter z h,t,e]
  rw [DeligneEndpoints.computes _ _ _ _ r,DeligneEndpoints.computes _ _ _ _ t]
  simp only [Function.comp_apply,←induces,value]
  rfl
end Labels
end SharpPeriods.DeligneMarkedMotion


end

/-! ## Retracting a covering along a path -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneMarkedMotion
open CategoryTheory DeligneEndpoints DeligneRelativeCup DeligneLayers DeligneEndpointsForm
open Cycles.Transport (pair)
open DeligneCupLine (MixedAt)
open PathCocycles (Arc)
open unitInterval Topology
variable {X Y Z:TopCat.{0}} {U:Set X} {T:Set Y} {D:Set Z}

open BoundaryCover (Fiber)
variable {B A Q:Type} [TopologicalSpace B] [TopologicalSpace A] [TopologicalSpace Q]
    {u:A→B} (h:IsCoveringMap u) {x y:B} (γ:Path x y)
    (t:C(Q,I)) (w:C(Q,A)) (r:∀q,u (w q)=γ (t q))
include h r in
theorem retracts : ∃v:C(Q,Fiber u x),
    (∀q,t q=0 → (v q).val=w q) ∧
    (∀ (q:Q) (z:Fiber u y),t q=1 → w q=z.val → v q=h.monodromy (.mk γ.symm) z) := by
  let H:C(I×Q,B) := ⟨fun p => γ (unitInterval.symm p.1*t p.2),by fun_prop⟩
  have a (q:Q) : H (0,q)=u (w q) := by simp [H,r]
  let J := h.liftHomotopy H w a
  have p (s:I) (q:Q) : u (J (s,q))=γ (unitInterval.symm s*t q) :=
    congrFun (h.liftHomotopy_lifts H w a) (s,q)
  have e (q:Q) : J (0,q)=w q := h.liftHomotopy_zero H w a q
  have b (q:Q) : u (J (1,q))=x := by simp [p]
  let v:C(Q,Fiber u x) := ⟨fun q => ⟨J (1,q),b q⟩,by fun_prop⟩
  let f (q:Q) : C(I,A) := ⟨fun s => J (s,q),by fun_prop⟩
  refine ⟨v,?_,?_⟩
  · intro q hq
    let z:Fiber u x := ⟨w q,by simp [r,hq]⟩
    have c : u ∘ f q=Path.refl x := by ext i; simp [f,p,hq]
    have d := h.monodromy_eq_apply_one (γ:=Path.refl x) (e:=z) c (e q)
    change (h.monodromy (.refl x) z).val=(v q).val at d
    rw [h.monodromy_refl] at d
    exact d.symm
  intro q z hq hz
  have c : u ∘ f q=γ.symm := by ext i; simp [f,p,hq]
  exact Subtype.ext (h.monodromy_eq_apply_one (γ:=γ.symm) (e:=z) c ((e q).trans hz)).symm

end SharpPeriods.DeligneMarkedMotion


end

/-! ## The moving marking on the relative Betti cylinder -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneMarkedMotion
open CategoryTheory DeligneEndpoints DeligneRelativeCup DeligneLayers DeligneEndpointsForm
open Cycles.Transport (pair)
open DeligneCupLine (MixedAt)
open PathCocycles (Arc)
open unitInterval Topology
variable {X Y Z:TopCat.{0}} {U:Set X} {T:Set Y} {D:Set Z}

open AlgebraicGeometry Schemes BoundaryCover
open scoped Schemes
variable {S:Space} [Smooth S.hom] (P:GeometricPeriods.Pair S) {x y:Point S} (γ:Path x y)

abbrev toBase := along (P.i≫P.p)
abbrev embedding := (closed_embedding P.i).isEmbedding.toHomeomorph
def identify (z:Point S) : marks P z ≃ₜ Fiber (toBase P) z :=
  (closed_embedding (fiberMap P.p z P.i)).isEmbedding.toHomeomorph.symm.trans (fiberHomeo (P.i≫P.p) z)
theorem identifies (z:Point S) (v:marks P z) :
    along P.i (identify P z v).val=along (inclusion P.p z) v.val := by
  obtain ⟨b,rfl⟩ := (closed_embedding (fiberMap P.p z P.i)).isEmbedding.toHomeomorph.surjective v
  erw [identify,Homeomorph.trans_apply,Homeomorph.symm_apply_apply]
  change along P.i (along (inclusion (P.i≫P.p) z) b)=along (inclusion P.p z) (along (fiberMap P.p z P.i) b)
  simp only [along,Category.assoc,fiberMap_fac]
def time : C(edge P γ,I) := ⟨fun w => w.val.val.1,by fun_prop⟩
def point : C(edge P γ,Point P.Y) :=
  ⟨fun w => (embedding P).symm ⟨w.val.val.2,w.prop⟩,by fun_prop⟩
theorem underlying (w:edge P γ) : along P.i (point P γ w)=w.val.val.2 :=
  congrArg Subtype.val ((embedding P).apply_symm_apply ⟨w.val.val.2,w.prop⟩)
theorem relates (w:edge P γ) : toBase P (point P γ w)=γ (time P γ w) := by
  rw [toBase,along_comp,Function.comp_apply,underlying]
  exact w.val.prop
abbrev enter (i:I) {z:Point S} (hz:γ i=z) : pair (marks P z)⟶pair (edge P γ) := arrow P.space γ i hz
theorem identifies_enter (i:I) {z:Point S} (hz:γ i=z) (v:marks P z) :
    point P γ (induced (enter P γ i hz) v)=(identify P z v).val := by
  apply (closed_embedding P.i).injective
  rw [underlying,identifies]
  rfl
def Motion := Nonempty (Labels (enter P γ 0 γ.source) (enter P γ 1 γ.target))
theorem motion (h:IsCoveringMap (toBase P)) : Motion P γ := by
  obtain ⟨v,a,b⟩ := retracts h γ (time P γ) (point P γ) (relates P γ)
  let _ : DiscreteTopology (Fiber (toBase P) x) := (h x).1
  let f := (identify P x).symm ∘ v
  refine ⟨⟨f,fun p => congrArg (identify P x).symm (PreconnectedSpace.constant inferInstance
    (v.continuous.comp p.continuous) (x:=1) (y:=0)),?_,?_⟩⟩
  · intro t
    apply (identify P x).injective
    rw [show ∀w,identify P x (f w)=v w from fun _ => (identify P x).apply_symm_apply _]
    exact Subtype.ext ((a _ rfl).trans (identifies_enter P γ 0 γ.source t))
  have g : f ∘ induced (enter P γ 1 γ.target)=(identify P x).symm ∘ h.monodromy (.mk γ.symm) ∘ identify P y :=
    funext fun t => congrArg (identify P x).symm (b _ _ rfl (identifies_enter P γ 1 γ.target t))
  rw [g]
  exact (identify P x).symm.bijective.comp ((h.monodromy_bijective _).comp (identify P y).bijective)

end SharpPeriods.DeligneMarkedMotion


end

/-! ## Invariance of the bottom polarization under the actual transport -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneMarkedMotion
open CategoryTheory DeligneEndpoints DeligneRelativeCup DeligneLayers DeligneEndpointsForm
open Cycles.Transport (pair)
open DeligneCupLine (MixedAt)
open PathCocycles (Arc)
open unitInterval Topology
variable {X Y Z:TopCat.{0}} {U:Set X} {T:Set Y} {D:Set Z}

open AlgebraicGeometry Schemes BoundaryCover
open scoped Schemes
variable {S:Space} [Smooth S.hom] (P:GeometricPeriods.Pair S) {x y:Point S} (γ:Path x y)

open RationalHodge (Agrees)
open DeligneStrata (Structure Variation)
open DeligneSystems (act)
open DeligneCupLine (one Upper Line)
structure Lower (M:Structure (one P)) : Prop where
  kernel : ∀x,(M x).W 0=K (marks P x)
  joined : ∀x,Connected (marks P x)
  finite : ∀x,(marks P x).Finite
variable {M:Structure (one P)} (h:Variation M) (s:Lower P M)
abbrev coordinates (x:Point S) := readQ (U:=marks P x) (M x) (h.effective x) (s.kernel x) (s.joined x)
def bottom (x:Point S) : DeligneSystems.At M 0 2 x 0 :=
  letI := (s.finite x).fintype
  DeligneEndpointsForm.layer (U:=marks P x) (M x) (h.effective x) (s.kernel x) (s.joined x)

theorem coordinates_move (L:Labels (enter P γ 0 γ.source) (enter P γ 1 γ.target))
    (v:Bottom (U:=marks P x) (M x)) (i j:marks P y) :
    coordinates P h s y (act (d:=0) h γ (0:Fin 2) v) (i,j)=coordinates P h s x v (L.index i,L.index j) := by
  obtain ⟨v,rfl⟩ := (RationalHodge.low ((M x).W (-1)) ((M x).W 0)).mkQ_surjective v
  let a : (M y).W 0 := RationalHodge.restrict (path P γ 1) (DeligneSystems.moves (d:=0) h γ (1:Fin 3)) v
  exact L.motion (path P γ 1).toLinearMap (reads_cylinder P.space P.stable γ 1)
    (s.joined x) (s.joined y) (Submodule.inclusion (s.kernel x).le v) (Submodule.inclusion (s.kernel y).le a) rfl i j

theorem preserves (k:Motion P γ) (a b:Bottom (U:=marks P x) (M x)) :
    (bottom P h s y).H.B (act (d:=0) h γ (0:Fin 2) a) (act (d:=0) h γ (0:Fin 2) b)=(bottom P h s x).H.B a b := by
  obtain ⟨L⟩ := k
  let _ := (s.finite x).fintype
  let _ := (s.finite y).fintype
  let f := fun i => coordinates P h s x a i*coordinates P h s x b i
  let E := L.index.prodCongr L.index
  change (∑i,coordinates P h s y _ i * coordinates P h s y _ i)=∑i,f i
  rw [←E.sum_comp f]
  refine Finset.sum_congr rfl ?_
  rintro ⟨i,j⟩ _
  exact congrArg₂ (· * ·) (coordinates_move P γ h s L a i j) (coordinates_move P γ h s L b i j)
include s in
theorem line (k:∀x y (γ:Path x y),Motion P γ) : Line P h 0 := by
  refine ⟨bottom P h s,fun x y γ => ⟨1,one_ne_zero,fun a b => ?_⟩⟩
  rw [one_mul]
  exact preserves P γ h s (k x y γ) a b
include h s in
theorem system (u:Upper P M) (p:IsCoveringMap (toBase P)) : DeligneSystems.Realized M 0 2 :=
  DeligneCupLine.realize P h (line P h s fun _ _ γ => motion P γ p) (DeligneCupLine.line P h u)

structure Claims : Prop where
  motion : ∀{S:Space} [Smooth S.hom] (P:GeometricPeriods.Pair S) {x y:Point S} (γ:Path x y),
    IsCoveringMap (toBase P) → Motion P γ
  system : ∀{S:Space} [Smooth S.hom] (P:GeometricPeriods.Pair S) {M:Structure (one P)},
    Variation M → Lower P M → Upper P M → IsCoveringMap (toBase P) → DeligneSystems.Realized M 0 2
theorem verified : Claims := ⟨@motion,@system⟩
end SharpPeriods.DeligneMarkedMotion
