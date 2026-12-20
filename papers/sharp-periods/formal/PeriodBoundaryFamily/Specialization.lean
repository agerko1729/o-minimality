module

public import PeriodBoundaryFamily.Presentation

@[expose] public section

/-!
# The special fiber of the identified family is exactly the pinched affine ring
-/

namespace SharpPeriods.BoundaryFamily

open Set Function Filter Topology CategoryTheory AlgebraicGeometry DeligneKummer

set_option autoImplicit false

noncomputable section

/-!
## The special fiber of the normalized line
-/

section d34special

open scoped Classical
variable {B:Type}[CommRing B]{n m:ℕ}{P:Poles B n}(M:Marks P m)
  {ι:Type}(p:Fin (m+1)→ι)

open scoped Schemes AlgebraicGeometry AffineRings
open Schemes (affine specMap along Character)
open MarkedScheme (Pt atPt base coord model)
variable [Algebra ℂ B]
open DeligneLineBase (move poles marks)
variable (x:Character B)

abbrev K (D:Type)[CommRing D][Algebra B D] : Ideal D := (RingHom.ker x).map (algebraMap B D)
section
variable (D:Type)[CommRing D][Algebra B D][Algebra ℂ D][IsScalarTower ℂ B D]
abbrev π := Ideal.Quotient.mkₐ ℂ (K x D)
theorem reduces (b:B) : π x D (algebraMap B D b)=algebraMap ℂ (D ⧸ K x D) (x b):=by
  rw [←(π x D).commutes,IsScalarTower.algebraMap_apply ℂ B D,←sub_eq_zero,←map_sub,←map_sub]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact Ideal.mem_map_of_mem _ (by change x (b-algebraMap ℂ B (x b))=0;rw [map_sub,x.commutes];exact sub_self _)
end

variable (P)
theorem mapped : K x P.Ring≤RingHom.ker (move P x):=by
  apply Ideal.map_le_iff_le_comap.mpr
  intro b hb
  change move P x (P.c b)=0
  rw [DeligneLineBase.move_c,show x b=0 from hb,map_zero]

def down: P.Ring ⧸ K x P.Ring →ₐ[ℂ] (poles P x).Ring :=
  Ideal.Quotient.liftₐ _ (move P x) (fun _ hv=>mapped P x hv)
def up : (poles P x).Ring →ₐ[ℂ] P.Ring ⧸ K x P.Ring :=
  DeligneLineBase.send (poles P x) (Algebra.ofId ℂ _) (π x P.Ring P.t) (by
    intro i
    change IsUnit (π x P.Ring P.t-algebraMap ℂ _ (x (P.a i)))
    rw [←reduces x P.Ring,←map_sub]
    exact (P.unit i).map (π x P.Ring))

theorem restore : (up P x).comp (move P x)=π x P.Ring:=by
  apply DeligneLineBase.ext
  · intro b
    rw [AlgHom.comp_apply,DeligneLineBase.move_c,AlgHom.commutes,reduces]
  rw [AlgHom.comp_apply,DeligneLineBase.move_t,up,DeligneLineBase.send_t]

theorem recover : (down P x).comp (up P x)=AlgHom.id ℂ _:=by
  apply DeligneLineBase.ext
  · intro b;exact ((down P x).comp (up P x)).commutes b
  rw [AlgHom.comp_apply,up,DeligneLineBase.send_t]
  exact DeligneLineBase.move_t P x

theorem line : Surjective (move P x) ∧ RingHom.ker (move P x)=K x P.Ring:=by
  refine ⟨?_,le_antisymm ?_ (mapped P x)⟩
  · intro u
    obtain ⟨v,hv⟩:=Ideal.Quotient.mkₐ_surjective ℂ (K x P.Ring) (up P x u)
    exact ⟨v,(congrArg (down P x) hv).trans (DFunLike.congr_fun (recover P x) u)⟩
  intro v hv
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change π x P.Ring v=0
  rw [←restore,AlgHom.comp_apply,show move P x v=0 from hv,map_zero]

end d34special

/-!
## A split inclusion of the pinched coordinate algebra as a module over the base
-/

section d34split

open scoped Classical
variable {B:Type}[CommRing B]{n m:ℕ}{P:Poles B n}(M:Marks P m)
  {ι:Type}(p:Fin (m+1)→ι)

def pick (j:ι) := if h:∃i,p i=j then h.choose else (0:Fin (m+1))
theorem p_pick (i:Fin (m+1)) : p (pick p (p i))=p i:=by
  have h:∃j,p j=p i:=⟨i,rfl⟩
  rw [pick,dite_eq_left h]
  exact h.choose_spec
def difference : P.Ring→ₗ[B]Marks.Ring B m :=
  LinearMap.pi fun i=>(M.at' i).toLinearMap - (M.at' (pick p (p i))).toLinearMap
def interpolate : Marks.Ring B m→ₗ[B]P.Ring :=
  ∑i,(LinearMap.proj (R:=B) (φ:=fun _:Fin (m+1)=>B) i).smulRight (P.lift (M.term i))
theorem formula (u:Marks.Ring B m) : interpolate M u=P.lift (M.interpolation u) := by
  rw [interpolate,LinearMap.sum_apply,Marks.interpolation,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change u i • P.lift (M.term i)=_
  rw [Algebra.smul_def,map_mul,P.constant]

def adjust := (LinearMap.id: P.Ring→ₗ[B]P.Ring)-(interpolate M).comp (difference M p)
theorem after (v:P.Ring)(i:Fin (m+1)) : M.eval (adjust M p v) i=M.eval v (pick p (p i)):=by
  change M.eval (v-interpolate M (difference M p v)) i=_
  rw [formula,map_sub,M.interpolates]
  exact sub_sub_cancel _ _
def retract : P.Ring→ₗ[B]Ring M p :=
  (adjust M p).codRestrict (Ring M p).toSubmodule (fun v=>(mem M p _).mpr fun i j h=>by rw [after,after,h])
theorem split (v:Ring M p) : retract M p v.val=v:=by
  have he:difference M p v.val=0:=by
    funext i
    exact sub_eq_zero.mpr ((mem M p _).mp v.2 _ _ (p_pick p i).symm)
  apply Subtype.ext
  change v.val-interpolate M (difference M p v.val)=v.val
  rw [he,map_zero,sub_zero]

variable {A D:Type}[CommRing A][CommRing D][Algebra B A][Algebra B D]
theorem linear_ideal (f:A→ₗ[B]D)(I:Ideal B){t:A}(h:t∈I.map (algebraMap B A)) :
    f t∈I.map (algebraMap B D):=by
  have he:∀z:A,f (t*z)∈I.map (algebraMap B D) := by
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨b,hb,rfl⟩:=hx
      intro z
      rw [←Algebra.smul_def,map_smul,Algebra.smul_def]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hb)
    | zero => simp
    | add x y hx hy a b =>
      intro z
      rw [add_mul,map_add]
      exact (I.map _).add_mem (a z) (b z)
    | smul c x hx ih =>
      intro z
      rw [smul_eq_mul,mul_comm c x,mul_assoc]
      exact ih _
  simpa only [mul_one] using he 1

end d34split

/-!
## The special fiber of the identified family is exactly the pinched affine ring
-/

section d34reduce

open scoped Classical
variable {B:Type}[CommRing B]{n m:ℕ}{P:Poles B n}(M:Marks P m)
  {ι:Type}(p:Fin (m+1)→ι)

open scoped Schemes AlgebraicGeometry AffineRings
open Schemes (affine specMap along Character)
open MarkedScheme (Pt atPt base coord model)
variable [Algebra ℂ B]
open DeligneLineBase (move poles marks)
variable (x:Character B)

abbrev Fiber := DelignePinchedCurves.same (marks x M) p
theorem agrees (v:P.Ring)(i:Fin (m+1)) :
    x (M.eval v i)=(marks x M).eval (move P x v) i:=congrFun (DeligneLineBase.agrees x M v) i

def reduce : Ring M p→ₐ[ℂ]Fiber M p x:=
  ((move P x).comp (inclusion M p)).codRestrict _ (fun v=> (DelignePinchedCurves.mem _ _ _).mpr fun i j e=>by
    change (marks x M).eval (move P x v.val) i=(marks x M).eval (move P x v.val) j
    rw [←agrees,←agrees,(mem _ _ _).mp v.2 _ _ e])

theorem reduce_c (b:B) : reduce M p x (algebraMap B (Ring M p) b)=algebraMap ℂ (Fiber M p x) (x b) :=
  Subtype.ext (DeligneLineBase.move_c P x b)

theorem adjust_lift (v:P.Ring)(hv:move P x v∈Fiber M p x) :
    move P x (adjust M p v)=move P x v:=by
  have e (i) : x (difference M p v i)=0:=by
    change x (M.eval v i-M.eval v (pick p (p i)))=0
    rw [map_sub,agrees,agrees,(DelignePinchedCurves.mem _ _ _).mp hv _ _ (p_pick p i).symm,sub_self]
  change move P x (v-interpolate M (difference M p v))=_
  rw [map_sub,sub_eq_self,formula,Marks.interpolation,map_sum,map_sum]
  exact Finset.sum_eq_zero fun i _=>by rw [map_mul,P.constant,map_mul,DeligneLineBase.move_c,e,map_zero,zero_mul]

theorem reduce_surj : Surjective (reduce M p x):=by
  intro y
  obtain ⟨v,hv⟩:=(line P x).1 y.val
  exact ⟨retract M p v,Subtype.ext ((adjust_lift M p x v (hv.symm ▸ y.2)).trans hv)⟩
theorem kernel : RingHom.ker (reduce M p x)=K x (Ring M p):=by
  apply le_antisymm
  · intro u hu
    have h:u.val∈K x P.Ring := by
      rw [←(line P x).2]
      exact congrArg Subtype.val (show reduce M p x u=0 from hu)
    rw [←split M p u]
    exact linear_ideal _ _ h
  apply Ideal.map_le_iff_le_comap.mpr
  intro b hb
  change reduce M p x (algebraMap B _ b)=0
  rw [reduce_c,show x b=0 from hb,map_zero]

def specialization : ((Ring M p) ⧸ K x (Ring M p))≃ₐ[ℂ] Fiber M p x :=
  (Ideal.quotientEquivAlgOfEq ℂ (kernel M p x).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (reduce_surj M p x))

end d34reduce

end
end SharpPeriods.BoundaryFamily
