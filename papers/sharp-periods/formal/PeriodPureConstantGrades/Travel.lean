module

public import PeriodConstantGrades
public import PeriodSaitoPolarizations

@[expose] public section

/-! # Transport on constant grades over an arbitrary effective weight interval -/

noncomputable section
open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical Topology ComplexOrder
namespace SharpPeriods.PureConstantGrades
open Schemes (Space Point)
open GeometricPeriods (Pair)
open DeligneStrata (Structure)
open DeligneSystems (space hi lo At Layers Span Realized travel slot)
open SaitoPolarizations (Ordinary)
open ConstantGrades (π F onto Loops Paths)
open scoped Schemes
variable {S:Space}[Smooth S.hom]{P:Pair S}{M:Structure P}(v:Ordinary M)
  {d l:ℕ} (j:Fin l) {x y z:Point S}

abbrev act (γ:Path x y):space M d x j≃ₗ[ℂ]space M d y j:=
  SaitoPolarizations.act v γ (slot d l j.castSucc) (slot d l j.succ)
abbrev high (γ:Path x y): hi M d l x j≃ₗ[ℂ]hi M d l y j:=
  RationalHodge.restrict (travel γ) (SaitoPolarizations.moves v γ (slot d l j.succ))

theorem apply (γ:Path x y)(a:hi M d l x j):act v j γ (π M d j x a)=π M d j y (high v j γ a):=rfl

theorem join (γ:Path x y)(δ:Path y z):act (d:=d) v j (γ.trans δ)=(act v j γ).trans (act v j δ):=by
  apply LinearEquiv.ext
  intro b
  obtain ⟨a,rfl⟩:=onto j b
  rw [LinearEquiv.trans_apply,apply,apply,apply]
  exact congrArg (π M d j z) (Subtype.ext (DFunLike.congr_fun (FiniteHodge.join P γ δ) a.val))

theorem undo (γ:Path x y)(a:space M d x j):act v j γ.symm (act v j γ a)=a:=by
  obtain ⟨b,rfl⟩:=onto j a
  rw [apply,apply]
  exact congrArg (π M d j x) (Subtype.ext (FiniteHodge.undo P γ b.val))

theorem same (u:Loops M d j)(γ δ:Path x y):act (d:=d) v j γ=act v j δ:=by
  apply LinearEquiv.ext
  intro a
  apply (act (d:=d) v j δ.symm).injective
  rw [undo,←LinearEquiv.trans_apply,←join]
  obtain ⟨b,rfl⟩:=onto j a
  rw [apply]
  exact (Submodule.Quotient.eq _).mpr (u x (γ.trans δ.symm) b.val b.prop)

theorem filtered (h:Paths M d j)(γ:Path x y)(p:ℤ):(F M d j x p).map (act v j γ).toLinearMap≤F M d j y p:=by
  rintro _ ⟨_,⟨a,k,rfl⟩,rfl⟩
  obtain ⟨b,⟨s,t⟩,r,g,q⟩:=Submodule.mem_sup.mp (h x y γ p a.val k a.prop)
  let w:hi M d l y j:=⟨b,t⟩
  have n:π M d j y (high v j γ a)=π M d j y w:=by
    apply (Submodule.Quotient.eq _).mpr
    change travel γ a.val-b∈lo M d l y j
    rwa [←q,add_sub_cancel_left]
  exact ⟨w,s,((apply v j γ a).trans n).symm⟩

theorem step (h:Paths M d j)(γ:Path x y)(p:ℤ):(F M d j x p).map (act v j γ).toLinearMap=F M d j y p:=by
  refine le_antisymm (filtered v j h γ p) ?_
  intro a k
  obtain ⟨b,rfl⟩:=(act v j γ).surjective a
  have t:=filtered v j h γ.symm p ⟨_,k,rfl⟩
  change act v j γ.symm (act v j γ b)∈F M d j x p at t
  rw [undo] at t
  exact ⟨b,t,rfl⟩

end SharpPeriods.PureConstantGrades
