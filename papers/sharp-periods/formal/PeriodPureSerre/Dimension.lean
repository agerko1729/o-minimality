module

public import PeriodPureSerre.Constants

@[expose] public section

/-! # The relative dimension of a smooth algebra finite free over a line -/

noncomputable section
open Function Set
open scoped Classical
namespace SharpPeriods.PureSerre
open PureTrace
open PureCurve (Generator)
variable {R A:Type} [CommRing R] [CommRing A] [Algebra ℂ R] [Algebra ℂ A]
    [Algebra R A] [IsScalarTower ℂ R A] {J:Type} [Fintype J] [DecidableEq J] (b:Module.Basis J R A)

attribute [local instance] action tower scalar
variable [IsDomain R] [IsDomain A]

variable (G:Generator ℂ R)

open PureFiniteLine (root line nonzero)
open AlgebraicGeometry Schemes

include b in
theorem rank [Module.Projective A (Ω A)] (r:R) (d:G.D r=1):Module.rank A (Ω A)=1:=by
  let v:Ω A:=root G
  have h:v≠0:=fun k=>nonzero b G r d (by change res b G.D v=0;rw [k,map_zero])
  obtain ⟨u,c⟩:=Module.projective_def.mp (inferInstance:Module.Projective A (Ω A))
  have n:u v≠0:=by intro t;exact h (c.injective (t.trans (map_zero _).symm))
  obtain ⟨i,hi⟩:=Finsupp.ne_iff.mp n
  let l:Ω A→ₗ[A]A:=(Finsupp.lapply i).comp u
  have k:Injective l:=by
    intro x y e;apply smul_right_injective (Ω A) (show l v≠0 from hi)
    change l v • x=l v • y
    rw [line b G l v x,line b G l v y,e]
  let m:=LinearMap.toSpanSingleton A (Ω A) v
  have t:Injective m:=by
    apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    exact (smul_eq_zero.mp ha).resolve_right h
  rw [←Module.rank_self A]
  exact le_antisymm (l.rank_le_of_injective k) (m.rank_le_of_injective t)


theorem dimension [Algebra.Smooth ℂ A] (u:Module.rank A (Ω A)=1):
    SmoothOfRelativeDimension 1 (affine A).hom:=by
  obtain ⟨s,hs,h⟩:=Algebra.Smooth.exists_span_eq_top_isStandardSmooth ℂ A
  refine (HasRingHomProperty.Spec_iff (P:=@SmoothOfRelativeDimension _) (φ:=CommRingCat.ofHom (algebraMap ℂ A))).mpr
    ⟨_,PurePolar.nonempty_span hs,?_⟩
  intro d hd
  have:=h d hd.1
  have:=hd.2
  have k:d≠0:=by
    intro t
    have:= (IsLocalization.subsingleton_iff (M:=Submonoid.powers d) (S:=Away d)).mpr
      (t ▸ Submonoid.mem_powers d)
    exact not_subsingleton (Away d) this
  have p:=powers_le_nonZeroDivisors_of_noZeroDivisors k
  change RingHom.IsStandardSmoothOfRelativeDimension _ ((algebraMap A (Away d)).comp (algebraMap ℂ A))
  rw [←IsScalarTower.algebraMap_eq,RingHom.isStandardSmoothOfRelativeDimension_algebraMap,
    Algebra.IsStandardSmoothOfRelativeDimension.iff_of_isStandardSmooth]
  have:=KaehlerDifferential.isLocalizedModule_map ℂ A (Away d) (Submonoid.powers d)
  rw [IsLocalization.rank_eq (Away d) _ p,IsLocalizedModule.rank_eq _ p (KaehlerDifferential.map ℂ ℂ A (Away d)),u,Nat.cast_one]

end SharpPeriods.PureSerre
