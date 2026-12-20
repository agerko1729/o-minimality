module

public import PeriodBoundaryV.Filtration

@[expose] public section

/-!
# The rational V-filtration and its nilpotent nearby operator
-/

namespace SharpPeriods.BoundaryV

open Set Function Filter Topology Matrix CurveTest CurveTest.DiscGerm BoundaryLattice

set_option autoImplicit false

noncomputable section

/-!
## Strictness of all horizontal morphisms for the specialization filtration
-/

section d15strict

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryPull (t nz Nil)
open BoundaryCyclic (cover up down start following label)
variable {r s e u : ℕ} [NeZero e] [NeZero u] {A:Sq K r} {B:Sq K s} {P:Submodule O (Row K r)}
open BoundaryCyclic (meet)
variable {I:Set ℚ} {H:Submodule K (Row K r)} {Q:Submodule O (Row K r)}

theorem closed (h:Normal (connection A) I P) (hl:MapsTo (operator A) H H) :
    BoundaryLattice.Tame (connection A) I (meet P H) := by
  obtain ⟨q,hq,ht⟩ := h.tame
  refine ⟨q,hq,fun x hx=>⟨ht.stable hx.1,hl hx.2⟩,?_⟩
  intro v hv
  obtain ⟨x,hx,he⟩ := ht.factors hv.1
  refine ⟨x,⟨hx,?_⟩,he⟩
  have hs : (connection A).Stable (H.restrictScalars O) := hl
  change X • x= _ at he
  change x∈H
  apply (H.smul_mem_iff nz).mp
  rw [IsScalarTower.algebraMap_smul,he]
  exact (connection A).run_mem hs q hv.2

theorem inclusion (hi:Separate I) (h:BoundaryLattice.Tame (connection A) I P)
    (g:BoundaryLattice.Tame (connection A) I Q) (hf:P.FG) (hv:∀x∈P,∃j:ℕ,X^j • x∈Q) : P≤Q := by
  obtain ⟨j,hj⟩ := Nearby.uniform hf hv
  induction j with
  | zero=>intro x hx;simpa only [pow_zero,one_smul] using hj (lower_mem _ _ hx)
  | succ j ih=>
    apply ih
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,he⟩ := h.lower g hi (Nat.succ_pos _) hj (lower_mem _ _ hx)
    change X • y=X^(j+1) • x at he
    rw [pow_succ',mul_smul] at he
    change X^j • x∈Q
    exact (Nearby.punctured prime.ne_zero).1 he ▸ hy

variable {U:Rect K r s}
theorem strict {Q:Submodule O (Row K s)} (hi:Separate I) (h:Normal (connection A) I P)
    (g:Normal (connection B) I Q) (hu:Horizontal A B U) :
    P.map (U.vecMulLinear.restrictScalars O)=meet Q U.vecMulLinear.range := by
  let f := U.vecMulLinear.restrictScalars O
  have hc : Semiconj f (connection A).op (connection B).op := hu.commutes
  have he : MapsTo (operator B) U.vecMulLinear.range U.vecMulLinear.range := by
    rintro _ ⟨x,rfl⟩
    exact ⟨_,hc x⟩
  refine le_antisymm (le_inf (h.morphism g hi (Nearby.punctured prime.ne_zero).1 rfl hc) ?_) ?_
  · rintro _ ⟨x,_,rfl⟩
    exact ⟨x,rfl⟩
  apply inclusion hi (closed g he) (h.tame.push rfl hc) (g.finite.of_le inf_le_left)
  rintro _ ⟨_,x,rfl⟩
  obtain ⟨j,hj⟩ := h.full x
  exact ⟨j,_,hj,map_smul f _ _⟩

theorem morphism (G:Grid A e) (J:Grid B u) (hu:Horizontal A B U) (a:ℚ) :
    (G.V a).map (U.vecMulLinear.restrictScalars O)=meet (J.V a) U.vecMulLinear.range ∧
    (G.higher a).map (U.vecMulLinear.restrictScalars O)=meet (J.higher a) U.vecMulLinear.range :=
  ⟨strict (ico a) (G.normV a) (J.normV a) hu,strict (ioc a) (G.normHigher a) (J.normHigher a) hu⟩

end d15strict

/-!
## The meromorphic left action and its residue on specialization quotients
-/

section d15linear

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryPull (t nz Nil)
open BoundaryCyclic (cover up down start following label)
variable {r s e u : ℕ} [NeZero e] [NeZero u] {A:Sq K r} {B:Sq K s} {P:Submodule O (Row K r)}
def E (A:Sq K r) : Module.End ℂ (Row K r) where
  toFun := operator A
  map_add' := map_add _
  map_smul' a v := by
    rw [←IsScalarTower.algebraMap_smul K,product,DiscGerm.scalar,euler_const,zero_smul,zero_add,←DiscGerm.scalar,
      IsScalarTower.algebraMap_smul]
    rfl

def scaleBy (a:K) : Module.End ℂ (Row K r) := (a • LinearMap.id : Module.End K (Row K r)).restrictScalars ℂ
def derivation (A:Sq K r) := (scaleBy t⁻¹).comp (E A)
def times (r:ℕ) : Module.End ℂ (Row K r) := scaleBy t
theorem times_eq (x:Row K r) : times r x=X • x := IsScalarTower.algebraMap_smul K X x
theorem commutator (A:Sq K r) : times r * derivation A=E A ∧ derivation A * times r=1+E A := by
  constructor
  · apply LinearMap.ext;intro x
    rw [Module.End.mul_apply,times_eq]
    exact scale x
  apply LinearMap.ext;intro x
  rw [Module.End.mul_apply,times_eq]
  exact left x

abbrev nilpart (A:Sq K r) (a:ℚ) : Module.End ℂ (Row K r) := E A - ((a-1:ℚ):ℂ) • 1
theorem cancels (A:Sq K r) (a:ℚ) (x:Row K r) : nilpart A a x=(connection A).step (a-1) x := by
  rw [nilpart,LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,EulerOp.apply_step]
  congr 1
  exact (IsScalarTower.algebraMap_smul O ((a-1:ℚ):ℂ) x).symm
theorem iterate (A:Sq K r) (a:ℚ) (b:ℕ) (x:Row K r) :
    (nilpart A a ^ b) x=(connection A).run (List.replicate b (a-1)) x := by
  induction b generalizing x with
  | zero=>rfl
  | succ b ih=>rw [pow_succ,Module.End.mul_apply,cancels,ih,List.replicate_succ,EulerOp.run,AddMonoidHom.comp_apply]

open BoundaryFlag (Below)
abbrev complex (P:Submodule O (Row K r)) := P.restrictScalars ℂ
abbrev Layer (P Q:Submodule O (Row K r)) := BoundaryFlag.Grade (complex P) (complex Q)
abbrev projection (P Q:Submodule O (Row K r)) := (Below (complex P) (complex Q)).mkQ
abbrev image (P Q:Submodule O (Row K r)) (H:Submodule K (Row K r)) :=
  BoundaryFlag.image (complex P) (complex Q) (H.restrictScalars ℂ)

variable {Q:Submodule O (Row K r)} {R S:Submodule O (Row K s)} (f:Row K r→ₗ[ℂ]Row K s)
  (p:MapsTo f P R) (q:MapsTo f Q S)
def induce : Layer P Q→ₗ[ℂ]Layer R S :=
  (Below (complex P) (complex Q)).mapQ (Below (complex R) (complex S)) (f.restrict p)
    (fun _ hx=>q hx)
theorem induces (x:complex P) : induce f p q (projection P Q x) =
    projection R S ⟨f x.val,p x.prop⟩ := rfl

theorem maps {F:Submodule K (Row K r)} {H:Submodule K (Row K s)} (h:MapsTo f F H) :
    MapsTo (induce f p q) (image P Q F) (image R S H) := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨⟨_,p x.prop⟩,h hx,rfl⟩

end d15linear

/-!
## Finite dimensionality and scalar action on a specialization grade
-/

section d15fin

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryPull (t nz Nil)
open BoundaryCyclic (cover up down start following label)
variable {r s e u : ℕ} [NeZero e] [NeZero u] {A:Sq K r} {B:Sq K s} {P:Submodule O (Row K r)}
open BoundaryFlag (Below)
variable {Q:Submodule O (Row K r)}
theorem killed (x:complex P) : projection P Q x=0 ↔ x.val∈Q :=
  Submodule.Quotient.mk_eq_zero _
theorem represents (x y:complex P) : projection P Q x=projection P Q y ↔ x.val-y.val∈Q := by
  rw [←sub_eq_zero,←map_sub,killed]
  rfl

def project (h:lower P X≤Q) : P→ₛₗ[place.residue] Layer P Q where
  toFun x := projection P Q ⟨x.val,x.prop⟩
  map_add' x y := map_add (projection P Q) ⟨x.val,x.prop⟩ ⟨y.val,y.prop⟩
  map_smul' b x := by
    rw [←map_smul,represents]
    change b • x.val - place.residue b • x.val∈Q
    rw [←IsScalarTower.algebraMap_smul O (place.residue b),←sub_smul]
    obtain ⟨c,hc⟩ := (place.divides (b-algebraMap ℂ O (place.residue b))).mp
      (by rw [map_sub];exact sub_self _)
    rw [hc,mul_smul]
    exact h (lower_mem P X (P.smul_mem _ x.prop))

theorem finite (h:P.FG) (g:lower P X≤Q) : FiniteDimensional ℂ (Layer P Q) := by
  let _ := Module.Finite.of_fg h
  let _ : RingHomSurjective place.residue := place.surjective
  refine Module.Finite.of_surjective (project g) ?_
  intro x
  obtain ⟨y,rfl⟩ := (Below (complex P) (complex Q)).mkQ_surjective x
  exact ⟨⟨_,y.prop⟩,rfl⟩

def residue (hp:(connection A).Stable P) (hq:(connection A).Stable Q) : Module.End ℂ (Layer P Q) :=
  induce (E A) hp hq
abbrev normalized (hp:(connection A).Stable P) (hq:(connection A).Stable Q) (a:ℚ) :=
  residue hp hq - ((a-1:ℚ):ℂ) • 1

theorem normalized_apply (hp:(connection A).Stable P) (hq:(connection A).Stable Q) (a:ℚ) (x:complex P) :
    normalized hp hq a (projection P Q x) =
      projection P Q ⟨(connection A).step (a-1) x.val,(connection A).step_mem hp _ x.prop⟩ := by
  rw [normalized,LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,
    show residue hp hq (projection P Q x)=projection P Q ⟨E A x.val,hp x.prop⟩ from rfl,
    ←map_smul,←map_sub]
  exact congrArg _ (Subtype.ext (cancels A a x.val))

theorem runs (hp:(connection A).Stable P) (hq:(connection A).Stable Q) (a:ℚ) (m:ℕ) (x:complex P) :
    (normalized hp hq a ^ m) (projection P Q x)=projection P Q
      ⟨(connection A).run (List.replicate m (a-1)) x.val,(connection A).run_mem hp _ x.prop⟩ := by
  induction m generalizing x with
  | zero=>rfl
  | succ m ih=>rw [pow_succ,Module.End.mul_apply,normalized_apply,ih];rfl

end d15fin

/-!
## The rational V-filtration and its nilpotent nearby operator
-/

section d15facts

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryPull (t nz Nil)
open BoundaryCyclic (cover up down start following label)
variable {r s e u : ℕ} [NeZero e] [NeZero u] {A:Sq K r} {B:Sq K s} {P:Submodule O (Row K r)}
variable (h:Specializable A) (a:ℚ)
abbrev Gr (A:Sq K r) (a:ℚ) := Layer (V A a) (higher A a)
abbrev gr (A:Sq K r) (a:ℚ) := projection (V A a) (higher A a)
abbrev induced (A:Sq K r) (a:ℚ) := image (V A a) (higher A a)

structure Properties (A:Sq K r) : Prop where
  decreasing : Antitone (V A)
  exhaustive : ∀v,∃a:ℚ,v∈V A a
  separated : ∀v,(∀a:ℚ,v∈V A a)→v=0
  discrete : ∃e:ℕ,0<e ∧ ∀a:ℚ,V A a=V A (index e (start e (a-1))) ∧
    higher A a=V A (index e (following e (a-1)))
  above : ∀a v,v∈higher A a ↔ ∃b:ℚ,a<b ∧ v∈V A b
  window : ∀a,Normal (connection A) (Ico (a-1) a) (V A a)
  strictWindow : ∀a,Normal (connection A) (Ioc (a-1) a) (higher A a)
  shift : ∀a,V A (a+1)=lower (V A a) X
  shift' : ∀a,higher A (a+1)=lower (higher A a) X
  derivative : ∀a,MapsTo (diff A) (V A a) (V A (a-1))
  powers : ∀a,∃m:ℕ,MapsTo ((connection A).run (List.replicate m (a-1))) (V A a) (higher A a)

include h in
theorem properties : Properties A := by
  obtain ⟨d,hd,⟨G⟩⟩ := h
  let _ : NeZero d := ⟨hd.ne'⟩
  obtain ⟨hf,hg⟩ := canonical G
  constructor <;> simp only [hf,hg]
  · exact G.antitone
  · exact G.exhaustive
  · exact fun _ hv=>G.separated hv
  · exact ⟨d,hd,fun _=>⟨(G.at_index _).symm,(G.at_index _).symm⟩⟩
  · exact G.mem_higher
  · exact G.normV
  · exact G.normHigher
  · exact G.shift
  · exact G.shift_higher
  · exact G.derivative
  · exact G.nilpotent

include h
theorem ordered : lower (V A a) X≤higher A a ∧ higher A a ≤ V A a := by
  have g := properties h
  refine ⟨fun x hx=>(g.above a x).mpr ⟨a+1,by linarith,by rwa [g.shift]⟩,fun x hx=>?_⟩
  obtain ⟨b,hb,hv⟩ := (g.above a x).mp hx
  exact g.decreasing hb.le hv

theorem dimension : FiniteDimensional ℂ (Gr A a) :=
  finite ((properties h).window a).finite (ordered h a).1

abbrev N := normalized ((properties h).window a).tame.stable ((properties h).strictWindow a).tame.stable a

theorem nilpotent : IsNilpotent (N h a) := by
  obtain ⟨m,hm⟩ := (properties h).powers a
  refine ⟨m,LinearMap.ext fun x=>?_⟩
  obtain ⟨v,rfl⟩ := (BoundaryFlag.Below _ _).mkQ_surjective x
  rw [LinearMap.zero_apply,N,runs,killed]
  exact hm v.prop

theorem lowers {F H:Submodule K (Row K r)} (hl:F≤H) (hc:MapsTo (operator A) F H) :
    MapsTo (N h a) (induced A a F) (induced A a H) := by
  rintro _ ⟨x,hx,rfl⟩
  change normalized _ _ a (projection _ _ x)∈_
  rw [normalized_apply]
  exact ⟨_, (H.restrictScalars O).sub_mem (hc hx) ((H.restrictScalars O).smul_mem _ (hl hx)), rfl⟩

end d15facts

end
end SharpPeriods.BoundaryV
