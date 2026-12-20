module

public import PeriodPureCone.Affine

@[expose] public section

/-! # Affine charts and properness of homogeneous coordinate constructions -/

noncomputable section

open Set Function CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureCone
open Koszul SmoothProj Schemes

open Polynomial
variable {ι B : Type} [CommRing B] [Algebra ℂ B] (q : ι → B)


variable {X Y : Type} [CommRing X] [Algebra ℂ X] [CommRing Y] [Algebra ℂ Y]
  (u : X →ₐ[ℂ] B) (v : Y →ₐ[ℂ] B) (a : Injective u) (b : Injective v) (e : u.range = v.range)

def identify : X ≃ₐ[ℂ] Y := by
  let f := u.codRestrict v.range fun x => e ▸ ⟨x,rfl⟩
  let g := v.rangeRestrict
  have uf : Bijective f := by
    refine ⟨fun _ _ h => a (congrArg Subtype.val h),fun z => ?_⟩
    have hz : z.val ∈ u.range := by rw [e];exact z.prop
    obtain ⟨w,hw⟩ := hz
    exact ⟨w,Subtype.ext hw⟩
  have vg : Bijective g := by
    refine ⟨fun _ _ h => b (congrArg Subtype.val h),?_⟩
    rintro ⟨y,z,rfl⟩;exact ⟨z,rfl⟩
  exact (AlgEquiv.ofBijective f uf).trans (AlgEquiv.ofBijective g vg).symm

theorem identify_eq (x : X) : v (identify u v a b e x) = u x := by
  have h : Bijective v.rangeRestrict :=
    ⟨fun _ _ t => b (congrArg Subtype.val t),by rintro ⟨_,w,rfl⟩;exact ⟨w,rfl⟩⟩
  let f := AlgEquiv.ofBijective v.rangeRestrict h
  let z : v.range := ⟨u x,e ▸ ⟨x,rfl⟩⟩
  exact congrArg Subtype.val (f.apply_symm_apply z)

variable (S : Face ι) (h : ∀i∈ S.val,IsUnit (q i)) (Y' : Subalgebra ℂ B)

theorem le_of_ratios
    (t : ∀i j (hj : j∈S.val),affine q S h (Proj.frac ℂ (point q) S i j hj) ∈ Y') :
    (affine q S h).range ≤ Y' := by
  rintro _ ⟨x,rfl⟩
  refine Proj.induction ℂ _ S (P:=fun z => affine q S h z ∈ Y') t (fun c => ?_)
    (fun _ _ a b => ?_) (fun _ _ a b => ?_) x
  · rw [AlgHom.commutes]; exact Y'.algebraMap_mem c
  · rw [map_add]; exact Y'.add_mem a b
  rw [map_mul]; exact Y'.mul_mem a b

structure Claims : Prop where
  standard : ∀{ι B : Type} [CommRing B] [Algebra ℂ B] (q : ι → B),Proj.Standard ℂ (point q) (grading q)
  patch : ∀{ι B : Type} [LinearOrder ι] [CommRing B] [Algebra ℂ B] (q : ι → B) (S : Face ι)
    (h : ∀i∈ S.val,IsUnit (q i)),Injective (affine q S h) ∧
      ∀ i j (hj : j ∈ S.val),affine q S h (Proj.frac ℂ (point q) S i j hj) * q j = q i
  proper : ∀{ι B : Type} [Finite ι] [CommRing B] [Algebra ℂ B] [Nontrivial B] (q : ι → B),
    IsProper (SmoothProj.structureMap (grading q))

theorem verified : Claims where
  standard := standard
  patch q S h := ⟨injective q S h,ratio q S h⟩
  proper q := PureProj.proper (grading q) (point q) (standard q)

end SharpPeriods.PureCone
