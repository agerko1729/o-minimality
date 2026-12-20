module

public import PeriodPurePairLattice
public import PeriodPureAll

@[expose] public section

/-! # Lifting relative classes in the image of compact cohomology -/

noncomputable section
open Set Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology
namespace SharpPeriods.PureExcised
open Schemes (Space Point along)
open PureCharts (SpaceOf)
open PurePunctured (Compactification)
open DeligneMarked (Mark arrow)
open DeligneRelativeCup (strip)
open RelativeBetti (pull)
open PureMarks (res)
open scoped Schemes
attribute [local instance] PureOpen.compact_curve PureOpen.separated_curve
variable {U:Space}(D:Compactification U){M:Mark U}(m:M.Finite)

open PureGerms (map hom)
open PureRelative (V)
attribute [local instance] PureOpen.finite_ambient
variable {N:Mark D.X}(s:MapsTo (along D.i) M N)

def ambient:C(SpaceOf U,SpaceOf D.X):=⟨along D.i,Schemes.continuous_along D.i⟩

theorem square (j:ℕ)(v:DeligneRelativeCup.V (X:=SpaceOf D.X) N j):
    strip (X:=SpaceOf U) M j (pull j (arrow D.i s) v)=map (ambient D) j (strip (X:=SpaceOf D.X) N j v):=by
  have e: DelignePairWeights.forget (X:=SpaceOf U) M ≫arrow D.i s=
      hom (ambient D) ≫ DelignePairWeights.forget (X:=SpaceOf D.X) N:=by
    apply Cycles.Transport.pair_ext
    ext
    rfl
  exact ((BettiModel.compound _ _ _ _).symm.trans (congrArg (fun q=>pull j q v) e)).trans
    (BettiModel.compound _ _ _ _)

theorem factor (v:PureCup.V (SpaceOf D.X) 1):map (ambient D) 1 v=
    PureRelative.equiv (X:=SpaceOf D.X) (Y:=SpaceOf U) D.points (res (X:=SpaceOf D.X) D.Z v):=by
  let f:C(SpaceOf U,D.openSpace):=⟨D.points,D.points.continuous⟩
  have e:hom (ambient D)=hom f ≫hom (PureGerms.i (X:=SpaceOf D.X) (PureMarks.W D.Z)):=by
    apply Cycles.Transport.pair_ext
    ext
    rfl
  exact (congrArg (fun q=>pull 1 q v) e).trans (BettiModel.compound _ _ _ _)

theorem absolute (h:D.Z.card≤1):Bijective (map (ambient D) 1):=by
  have k:Module.finrank ℂ (PureTate.Plane D.Z)=0:=by
    rw [PureTate.dimension,Fintype.card_coe];omega
  have:=Module.finrank_zero_iff.mp k
  have r:Surjective (res (X:=SpaceOf D.X) D.Z):=LinearMap.range_eq_top.mp (by
    rw [←D.open_curve.kernel];exact top_unique fun _ _=>Subsingleton.elim _ _)
  let q:= PureRelative.equiv (X:=SpaceOf D.X) (Y:=SpaceOf U) D.points
  rw [show ⇑(map (ambient D) 1)=q ∘ (res (X:=SpaceOf D.X) D.Z) from funext (factor D)]
  exact q.bijective.comp ⟨D.open_curve.injective,r⟩

theorem no_punctures (h:D.Z=∅)(k:ℕ):Bijective (map (ambient D) k):=by
  have s:Surjective (along D.i):=range_eq_univ.mp (by rw [D.image,h];simp [PureMarks.W])
  let f:Point U≃ₜPoint D.X:=(Schemes.along_embedding D.i).isEmbedding.toHomeomorphOfSurjective s
  exact (PureComplement.bettiEquiv (U:=SpaceOf U) (T:=SpaceOf D.X) f k).bijective
end SharpPeriods.PureExcised
end

noncomputable section
open Set Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology
namespace SharpPeriods.PureExcised
open Schemes (Space Point along)
open PureCharts (SpaceOf)
open PurePunctured (Compactification)
open DeligneMarked (Mark arrow)
open DeligneRelativeCup (strip)
open RelativeBetti (pull)
open PureMarks (res)
open scoped Schemes
attribute [local instance] PureOpen.compact_curve PureOpen.separated_curve
variable {U:Space}(D:Compactification U){M:Mark U}(m:M.Finite)

open PureGerms (map hom)
open PureRelative (V)
attribute [local instance] PureOpen.finite_ambient
variable {N:Mark D.X}(s:MapsTo (along D.i) M N)

open DeligneEndpoints (K class_)
variable (n:N.Finite)
include m n

theorem lifts (v:PureRelative.V (Y:=SpaceOf U) M)
    (w:strip (X:=SpaceOf U) M 1 v∈(map (ambient D) 1).range):v∈(pull 1 (arrow D.i s)).range:=by
  have:=D.discrete m
  have:= (PurePunctured.proper D.X).discrete n
  obtain ⟨a,ha⟩:=w
  obtain ⟨b,hb⟩:= DeligneFiniteMarks.surjective (empty_subset N) a
  have g:v-pull 1 (arrow D.i s) b∈K (X:=SpaceOf U) M:=by
    change strip (X:=SpaceOf U) M 1 (v-pull 1 (arrow D.i s) b)=0
    change strip (X:=SpaceOf D.X) N 1 b=a at hb
    rw [map_sub,square,hb,ha,sub_self]
  obtain ⟨q,hq,l⟩:=DeligneEndpoints.representative (X:=SpaceOf U) M ⟨_,g⟩
  let t:=extend (along D.i) q 0
  have v':∀x,t (along D.i x)=q x:=(Schemes.along_embedding D.i).injective.extend_apply q 0
  have z:=DeligneEndpoints.constant (X:=SpaceOf D.X) N t
  refine ⟨class_ N t z+b,?_⟩
  rw [map_add]
  apply eq_sub_iff_add_eq.mp
  refine (DeligneEndpoints.natural (X:=SpaceOf D.X) (Y:=SpaceOf U) (arrow D.i s) t z).trans (Eq.trans ?_ l)
  exact DeligneEndpoints.equal _ _ hq 0 (fun x _=>sub_eq_zero.mpr (v' x))

theorem higher (k:ℕ):Surjective (pull (k+2) (arrow D.i s)):=by
  by_cases a:D.Z=∅
  · have:=D.discrete m
    have:= (PurePunctured.proper D.X).discrete n
    have p:Bijective (strip (X:=SpaceOf U) M (k+2)):=
      RelativeBetti.Local.bijective_pull _ _ (DeligneFiniteMarks.iso (empty_subset M) k)
    have q:Bijective (strip (X:=SpaceOf D.X) N (k+2)):=
      RelativeBetti.Local.bijective_pull _ _ (DeligneFiniteMarks.iso (empty_subset N) k)
    intro v
    obtain ⟨y,e⟩:=(no_punctures D a _).2 (strip (X:=SpaceOf U) M (k+2) v)
    obtain ⟨z,f⟩:=q.2 y
    exact ⟨z,p.1 ((square D s _ z).trans ((congrArg _ f).trans e))⟩
  have p:Subsingleton (Compactification.betti M (k+2)):=by
    cases k with
    | zero => exact D.two m (Finset.nonempty_iff_ne_empty.mpr a)
    | succ k =>exact D.above m k
  exact fun v=>⟨0,p.elim _ v⟩

end SharpPeriods.PureExcised
