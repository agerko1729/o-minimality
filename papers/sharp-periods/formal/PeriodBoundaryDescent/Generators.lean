module

public import PeriodBoundaryDescent.Functions

@[expose] public section

/-!
# Local splitting of the descended subbundle
-/

namespace SharpPeriods.BoundaryDescent

open Set Function Filter Topology CategoryTheory

set_option autoImplicit false

noncomputable section

/-!
## Regular generators in a pulled-back frame
-/

section d36rows

open AlgebraicGeometry AlgebraicBundle
open scoped AffineRings Classical Schemes AlgebraicGeometry
open Schemes (Point origin along Character)
open TransverseSpecialization (ring ring_character)
variable {X Y:Schemes.Space}[Smooth X.hom][Smooth Y.hom](f:X⟶Y)

open HodgeComparison HodgeBundles MixedInverseImage
variable {M:Y.left.Modules}(V:Chart M)(H:Fibers M)
abbrev frame (y:Point Y)(hy:y∈Op.locus V.U):=Map.Frame.basis y V.basis hy

omit [Smooth X.hom] in
theorem scalar {U:Op X}{x:Point X}(hx:x∈Op.locus U)(v:Op.ring U) :
    MixedStalks.scalar x hx v=Op.char U hx v:=
  (Stalk.char_germ x U hx v).trans (Op.value_eq ..)

variable (U:Op X){d:ℕ}
abbrev Rows (d:ℕ) := Fin d→Fin V.r→Op.ring U
variable (a:Rows V U d)
def vector (x:Point X)(hx:x∈Op.locus U)(y:Point Y)(hy:y∈Op.locus V.U)(j:Fin d) :=
  (frame V y hy).equivFun.symm (Op.char U hx ∘ a j)
def det (g:Fin d→Fin V.r) := (Matrix.of fun i j=>a i (g j)).det
omit [Smooth X.hom] [Smooth Y.hom] in
theorem det_eq (x:Point X)(hx:x∈Op.locus U)(y:Point Y)(hy:y∈Op.locus V.U)(g:Fin d→Fin V.r):
    Op.char U hx (det V U a g)=HodgeFlags.plucker (frame V y hy) (vector V U a x hx y hy) g:=by
  rw [det,AlgHom.map_det,HodgeFlags.plucker]
  apply congrArg Matrix.det
  ext i j
  rw [HodgeFlags.matrix_eq,vector,LinearEquiv.apply_symm_apply];rfl

def Generates := ∀(x:Point X)(hx:x∈Op.locus U)(y:Point Y)(hy:y∈Op.locus V.U),along f x=y →
  LinearIndependent ℂ (vector V U a x hx y hy) ∧ HodgeFlags.span (vector V U a x hx y hy)=H y

variable (h:U.val≤f.left ⁻¹ᵁ V.U.val)(e:Generates f V H U a)
omit [Smooth X.hom] [Smooth Y.hom] in
include h e in
theorem common {x z:Point X}(hx:x∈Op.locus U)(hz:z∈Op.locus U)(p:along f x=along f z):
    ∃c:ℂ,c≠0 ∧ ∀g,Op.char U hx (det V U a g)=c*Op.char U hz (det V U a g):=by
  let y:=along f z
  have hy:y∈Op.locus V.U:=h hz
  obtain ⟨hh,h'⟩:=e x hx y hy p
  obtain ⟨kk,k'⟩:=e z hz y hy rfl
  obtain ⟨c,hc,eqn⟩:=HodgeFlags.change (frame V y hy) _ _ kk hh (h'.trans k'.symm).le
  refine ⟨c,hc,fun g=>?_⟩
  rw [det_eq _ _ _ x hx y hy,det_eq _ _ _ z hz y hy]
  exact congrFun eqn g

include h e in
omit [Smooth X.hom] [Smooth Y.hom] in
theorem pivot (x:Point X)(hx:x∈Op.locus U):∃g,Op.char U hx (det V U a g)≠0:=by
  obtain ⟨g,hg⟩:=HodgeFlags.pivot (frame V (along f x) (h hx)) _ (e x hx _ (h hx) rfl).1
  exact ⟨g,(det_eq V U a x hx _ _ g).symm ▸ hg⟩

end d36rows

/-!
## Descent of normalized Grassmannian coordinates
-/

section d36ratios

open AlgebraicGeometry AlgebraicBundle
open scoped AffineRings Classical Schemes AlgebraicGeometry
open Schemes (Point origin along Character)
open TransverseSpecialization (ring ring_character)
variable {X Y:Schemes.Space}[Smooth X.hom][Smooth Y.hom](f:X⟶Y)

open HodgeComparison HodgeBundles MixedInverseImage
variable {M:Y.left.Modules}(V:Chart M)(H:Fibers M)
variable (U:Op X){d:ℕ}(a:Rows V U d)(h:U.val≤f.left ⁻¹ᵁ V.U.val)(e:Generates f V H U a)
  (g:Fin d→Fin V.r)

abbrev zone := Op.basic U (det V U a g)
variable (A:Op X)(ha:A≤zone V U a g)
abbrev inside:A≤U:=ha.trans (Op.basic_le ..)

def ratio (j:Fin d→Fin V.r):Op.ring A :=
  Op.res _ _ ha (((SpecializationSheaf.unit U (det V U a g)).unit⁻¹ : _ˣ) *
    SpecializationSheaf.loc U (det V U a g) (det V U a j))

omit [Smooth X.hom] [Smooth Y.hom] in
theorem restrict {A:Op X}(ht:A≤U){x:Point X}(hx:x∈Op.locus A)(v:Op.ring U):
    Op.char A hx (Op.res U A ht v)=Op.char U (ht hx) v:=
  DFunLike.congr_fun (Op.char_res U A ht hx) _

omit [Smooth X.hom] [Smooth Y.hom] in
theorem eval {x:Point X}(hx:x∈Op.locus A)(j:Fin d→Fin V.r):
    Op.char A hx (ratio V U a g A ha j)=
      Op.char U (inside V U a g A ha hx) (det V U a j) / Op.char U (inside V U a g A ha hx) (det V U a g):=by
  have h' : x∈Op.locus U:=inside V U a g A ha hx
  have hz:x∈Op.locus (zone V U a g):=ha hx
  have hg:Op.char U h' (det V U a g)≠0:=(basic U h' _).mp hz
  rw [eq_div_iff hg,ratio,restrict]
  have he (v:Op.ring U):Op.char (zone V U a g) hz (SpecializationSheaf.loc U (det V U a g) v)=Op.char U h' v:=
    restrict U (Op.basic_le ..) hz v
  rw [←he,←he,←map_mul,mul_comm,←mul_assoc,IsUnit.mul_val_inv,one_mul]

variable [Smooth f.left] (B:Op Y)(ht:A.val≤f.left ⁻¹ᵁ B.val)(p:Hits f A B)
include h e p in
theorem descent (j:Fin d→Fin V.r):∃u:Op.ring B,ring f A B ht u=ratio V U a g A ha j:=by
  apply ExistsUnique.exists
  apply function f A B ht p
  intro x y hx hy he
  rw [eval,eval]
  obtain ⟨c,hc,k⟩:=common f V H U a h e (inside V U a g A ha hx) (inside V U a g A ha hy) he
  rw [k j,k g,mul_div_mul_left _ _ hc]

include h e p ht ha in
theorem ratios (hb:B≤V.U):∃b:Rows V B d,∀(y:Point Y)(hy:y∈Op.locus B),
    HodgeFlags.span (vector V B b y hy y (hb hy))=H y ∧ ∀i j,Op.char B hy (b i (g j))=(Pi.single j 1:Fin d→ℂ) i:=by
  choose c hc using descent f V H U a h e g A ha B ht p
  let b:=fun i j=>c (update g i j)
  refine ⟨b,fun y hy=>?_⟩
  obtain ⟨x,hx,rfl⟩:=p y hy
  have z:x∈Op.locus U:=inside V U a g A ha hx
  let E:=frame V (along f x) (hb hy)
  let u:=vector V U a x z (along f x) (hb hy)
  have hdet j : Op.char U z (det V U a j)=HodgeFlags.plucker E u j:=det_eq V U a x z (along f x) (hb hy) j
  have nz:HodgeFlags.plucker E u g≠0:=by
    rw [←hdet]
    exact (basic U z _).mp (ha hx)
  have eqn (j):Op.char B hy (c j)=HodgeFlags.plucker E u j/HodgeFlags.plucker E u g:=by
    rw [←ring_character f A B ht hx,hc,eval]
    exact congrArg₂ (· / ·) (hdet j) (hdet g)
  have ee:vector V B b (along f x) hy (along f x) (hb hy)=HodgeFlags.vector E u g :=
    funext fun i=>congrArg E.equivFun.symm (funext fun j=>eqn (update g i j))
  rw [ee,HodgeFlags.normalized E u g nz]
  exact ⟨(e x z _ (hb hy) rfl).2,fun i j=>(eqn (update g i (g j))).trans (HodgeFlags.pivot_row E u g nz i j)⟩

end d36ratios

/-!
## Local splitting of the descended subbundle
-/

section d36tile

open AlgebraicGeometry AlgebraicBundle
open scoped AffineRings Classical Schemes AlgebraicGeometry
open Schemes (Point origin along Character)
open TransverseSpecialization (ring ring_character)
variable {X Y:Schemes.Space}[Smooth X.hom][Smooth Y.hom](f:X⟶Y)

open HodgeComparison HodgeBundles MixedInverseImage
variable {M:Y.left.Modules}(V:Chart M)(H:Fibers M)
variable (U:Op X){d:ℕ}(a:Rows V U d)(h:U.val≤f.left ⁻¹ᵁ V.U.val)(e:Generates f V H U a)
  (g:Fin d→Fin V.r)

variable [Smooth f.left](hf:IsOpenMap f.left)
include h e hf in
theorem tile {x:Point X}(hx:x∈Op.locus U):∃T:Tile H,origin (along f x)∈T.open_:=by
  obtain ⟨g,hg⟩:=pivot f V H U a h e x hx
  have hz:x∈Op.locus (zone V U a g):=(basic U hx _).mpr hg
  obtain ⟨A,B,ha,hb,hx,ht,p⟩:=localize f (zone V U a g) V.U (fun _ hm=>h (Op.basic_le U _ hm)) hf hz
  obtain ⟨b,he⟩:=ratios f V H U a h e g A ha B ht p hb
  let r:=V.basis.frame hb
  let k:Fin d→Op.sections B M:=fun i=>r.equivFun.symm (b i)
  let l:Op.sections B M→ₗ[Op.ring B](Fin d→Op.ring B):=
    LinearMap.pi fun j=>(LinearMap.proj (g j)).comp r.equivFun.toLinearMap
  have hk (i:Fin d):l (k i)=Pi.single i 1:=by
    funext j
    change r.equivFun (r.equivFun.symm (b i)) (g j)=_
    rw [LinearEquiv.apply_symm_apply]
    refine TransverseSpecialization.character B fun y hy=>?_
    rw [(he y hy).2]
    by_cases q:i=j <;>simp [q,eq_comm]
  have hs (y:Point Y)(hy:y∈Op.locus B):H y=Submodule.span ℂ (range fun i=>sectionValue (k i) y):=by
    rw [←(he y hy).1]
    apply congrArg (Submodule.span ℂ)
    apply congrArg Set.range
    funext i
    refine Eq.trans ?_ (HodgeFlags.specializes V hb hy (b i)).symm
    exact congrArg (frame V y (hb hy)).equivFun.symm (funext fun _=>(scalar hy _).symm)
  exact ⟨⟨B.val,V.basis.restrict hb,d,k,l,hk,hs⟩,ht hx⟩

end d36tile

end
end SharpPeriods.BoundaryDescent
