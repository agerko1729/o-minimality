module

public import PeriodBoundaryProjection.Theorem

@[expose] public section

/-!
# Horizontal projection preserves Griffiths transversality at locally constant rank
-/

namespace SharpPeriods.BoundaryTate

open Set Function Filter Topology Matrix CategoryTheory AlgebraicGeometry GeometricPeriods

set_option autoImplicit false

noncomputable section

/-!
## Testing transversality on generators at one point
-/

section d31enough

open scoped Classical AlgebraicGeometry Schemes
open RelativeBetti.Monodromy (forms cycles)
open MixedComparison (V)
open HodgeWeights (Flag)
open Schemes (Point)
variable {S:Schemes.Space}[Smooth S.hom]{P Q:Pair S}

open BoundaryProjection (Map)
open Hodge (Vec)
open AlgebraicBundle (Op)
open HodgeBundles
open Module (finrank)

theorem enough {n r:ℕ}{z w:Vec n}(U:Vec n→Submodule ℂ (Vec r))(W:Submodule ℂ (Vec r))
    (hw:U z≤W)(hr:∀ᶠy in 𝓝 z,finrank ℂ (U y)=finrank ℂ (U z))
    (h:∀x∈U z,∃c:Vec n→Vec r,AnalyticAt ℂ c z ∧ c z=x ∧
      (∀ᶠy in 𝓝 z,c y∈U y) ∧ fderiv ℂ c z w∈W)
    (v:Vec n→Vec r)(hv:AnalyticAt ℂ v z)(hm:∀ᶠ y in 𝓝 z,v y∈U y) :
    fderiv ℂ v z w∈W := by
  let m:=finrank ℂ (U z)
  let b:=Module.finBasis ℂ (U z)
  choose c hc h₀ h₁ h₂ using fun i:Fin m=>h _ (b i).property
  let t:=fun y i=>c i y
  have hi:LinearIndependent ℂ (t z):=by
    rw [show t z=(U z).subtype ∘ b from funext h₀]
    exact b.linearIndependent.map' _ (U z).ker_subtype
  have hi' := (continuousAt_pi.mpr (fun i=>(hc i).continuousAt)).eventually hi.eventually
  have hg {y:Vec n}(ha:LinearIndependent ℂ (t y)) : Injective (HodgeFlags.present t y) := by
    apply LinearMap.injective_of_linearIndependent (f:=(HodgeFlags.present t y).toLinearMap)
      (Pi.basisFun ℂ (Fin m)).span_eq
    exact (show (HodgeFlags.present t y).toLinearMap ∘ (Pi.basisFun ℂ (Fin m))=t y from
      funext (Flat.column _)) ▸ ha
  have hs:∀ᶠy in 𝓝 z,v y∈(HodgeFlags.present t y).toLinearMap.range:=by
    filter_upwards [hr,hm,hi',eventually_all.mpr h₁] with y hy hv hj hk
    have he:(HodgeFlags.present t y).toLinearMap.range=U y:=by
      apply Submodule.eq_of_le_of_finrank_eq
      · rintro _ ⟨u,rfl⟩
        exact Flat.within _ _ hk u
      rw [LinearMap.finrank_range_of_inj (f:=(HodgeFlags.present t y).toLinearMap) (hg hj),hy]
      exact Module.finrank_fin_fun _
    rw [he];exact hv
  exact HodgeFlags.tangent_span t hc (hg hi) v hv hs w W (fun i=>hw (h₁ i).self_of_nhds) h₂

end d31enough

/-!
## Horizontal projection preserves Griffiths transversality at locally constant rank
-/

section d31trans

open scoped Classical AlgebraicGeometry Schemes
open RelativeBetti.Monodromy (forms cycles)
open MixedComparison (V)
open HodgeWeights (Flag)
open Schemes (Point)
variable {S:Schemes.Space}[Smooth S.hom]{P Q:Pair S}

open BoundaryProjection (Map)
open Hodge (Vec)
open AlgebraicBundle (Op)
open HodgeBundles
open Module (finrank)

variable (f:BoundaryProjection.Map P Q) {d s:ℤ}
  (D:PerversePeriods.Realization P d)(E:PerversePeriods.Realization Q s) (A B:Flag P)

theorem transverse (hA:HodgeFlags.Step D.image A)(hB:HodgeFlags.Step E.image (f.sub A))
    (h:A≤B)(ht:HodgeFlags.Transverse D.image A B) :
    HodgeFlags.Transverse E.image (f.sub A) (f.sub B) := by
  intro L n p z hp hl v hv hm w
  let U:=fun y=>Flat.pull E.image.identify L (p y) (f.sub A (p y))
  let W:=Flat.pull E.image.identify L (p z) (f.sub B (p z))
  have hw:U z≤W:=Submodule.comap_mono (Submodule.map_mono (h (p z)))
  obtain ⟨Y,hy⟩:=(HodgeFlags.criterion _ _).mp hB
  have hr:∀ᶠ y in 𝓝 z,finrank ℂ (U y)=finrank ℂ (U z):=by
    have he (a):Flat.sub E.image.identify L Y.i (p a)=U a:=congrArg (Flat.pull _ _ _) (hy (p a))
    filter_upwards [hp.continuous.eventually (Flat.rank E.image.identify L Y.i Y.split hl)] with y h
    rw [←he y,←he z];exact h
  apply enough U W hw hr _ v hv hm
  intro x hx
  obtain ⟨x',hx',he⟩:=hx
  obtain ⟨C,hC⟩:=AlgebraicBundle.neighborhood D.image.M (p z)
  obtain ⟨t,ht',rfl⟩:=MixedFlags.generated _ _ hA (p z) C.U hC _ hx'
  obtain ⟨m,⟨hh,hf⟩,_⟩:=f.algebraic D E
  let u:=m.app C.U.val t
  have eqn (a:Point S)(ha:a∈Op.locus C.U)(b:Op.sections C.U D.image.M) :
      E.image.identify.sectionClass (m.app C.U.val b) a=f.field a (D.image.identify.sectionClass b a) := by
    have hx:=hh C.U.val a ha b
    exact (MixedFlags.value E.image ha _).symm.trans
      (hx.trans (congrArg (f.field a) (MixedFlags.value D.image ha b)))
  refine ⟨Flat.read L u ∘ p,HodgeFlags.period E.image L hp hl hC u,?_,?_,?_⟩
  · have inj:Injective (Flat.evaluate E.image.identify L (p z)):=by
      rw [Flat.equiv _ _ hl]
      exact (E.image.identify.coframe _).injective
    apply inj
    rw [Function.comp_apply,Flat.reading _ _ hl,eqn _ hC,←MixedFlags.value _ hC]
    exact he
  · filter_upwards [hp.continuous.eventually (L.opened.eventually_mem hl),
      hp.continuous.eventually ((Op.open_locus _).eventually_mem hC)] with y h₁ h₂
    change Flat.evaluate _ _ _ (Flat.read L u (p y))∈f.sub A _
    rw [Flat.reading _ _ h₁,eqn _ h₂]
    exact ⟨_,ht' _ h₂,rfl⟩
  obtain ⟨δ,hδ⟩:=C.tangent_exists hp hC w
  obtain ⟨N,hN,_⟩:=AlgebraicBundle.solutions D.image.F (p z) univ_mem
  have a:=HodgeFlags.lowered D.image A B N hp hN hC t ht ht' hδ
  change Flat.evaluate _ _ _ (fderiv ℂ _ _ _)∈f.sub B _
  rw [HodgeFlags.derivative E.image L hp hl hC _ hδ,Flat.reading _ _ hl,hf _ δ t,eqn _ hC]
  exact ⟨_,a,rfl⟩

theorem variation (G:ℤ→Flag P)(h:HodgeFlags.Variation D G)(hr:∀p,MixedFlags.Constant (f.sub (G p))) :
    HodgeFlags.Variation E (f.sub ∘ G) := by
  have g (p):=f.step D E (h.step p) (hr p)
  exact ⟨fun p x=>Submodule.map_mono (h.decreasing p x),g,
    fun p=>transverse f D E _ _ (h.step _) (g _) (h.decreasing p) (h.transverse p)⟩

end d31trans

end
end SharpPeriods.BoundaryTate
