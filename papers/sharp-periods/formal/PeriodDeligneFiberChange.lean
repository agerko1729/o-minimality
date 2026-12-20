module

public import PeriodDeligneMarkedSum

@[expose] public section

/-! # Associativity of base change in the category of complex schemes -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneFiberChange
open CategoryTheory AlgebraicGeometry Schemes
open scoped Schemes AlgebraicGeometry
variable {X Y S U V:Space} (p:X⟶S) (g:U⟶S)

open CategoryTheory.Limits
variable (h:V⟶U)
abbrev paste : pull (pr₂ p g) h ≅ pull p (h≫g) :=
  Over.isoMk (pullbackLeftPullbackSndIso p.left g.left h.left) (by
    rw [show (pull p (h≫g)).hom=pullback.snd p.left (h.left≫g.left)≫V.hom from rfl,←Category.assoc]
    exact congrArg (· ≫ V.hom) (pullbackLeftPullbackSndIso_hom_snd p.left g.left h.left))

theorem paste_fst : (paste p g h).hom≫pr₁ p (h≫g)=pr₁ (pr₂ p g) h≫pr₁ p g :=
  Over.OverMorphism.ext (pullbackLeftPullbackSndIso_hom_fst _ _ _)
theorem paste_snd : (paste p g h).hom≫pr₂ p (h≫g)=pr₂ (pr₂ p g) h :=
  Over.OverMorphism.ext (pullbackLeftPullbackSndIso_hom_snd _ _ _)
variable (x:Point U) (y:Point S) (s:y=along g x)
def iso : Schemes.fiber (pr₂ p g) x≅Schemes.fiber p y :=
  Over.isoMk (g:=Schemes.fiber p (along g x)) (pullbackLeftPullbackSndIso p.left g.left x.left)
    (pullbackLeftPullbackSndIso_hom_snd p.left g.left x.left) ≪≫ eqToIso (congrArg (Schemes.fiber p) s.symm)
theorem fst : (iso p g x y s).hom≫inclusion p y=inclusion (pr₂ p g) x≫pr₁ p g := by
  subst y
  rw [iso,eqToIso_refl,Iso.trans_refl]
  exact Over.OverMorphism.ext (pullbackLeftPullbackSndIso_hom_fst _ _ _)
theorem at_point (w:Point (Schemes.fiber (pr₂ p g) x)) :
    along (inclusion p y) (along (iso p g x y s).hom w)=along (pr₁ p g) (along (inclusion (pr₂ p g) x) w) := by
  unfold along;rw [Category.assoc,fst,Category.assoc]

end SharpPeriods.DeligneFiberChange


end

/-! ## The scheme isomorphism gives exactly the singular cohomology comparison -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneFiberChange
open CategoryTheory AlgebraicGeometry Schemes
open scoped Schemes AlgebraicGeometry
variable {X Y S U V:Space} (p:X⟶S) (g:U⟶S)

variable (i:Y⟶X) (x:Point U) (y:Point S) (s:y=along g x)
 [IsClosedImmersion x.left] [IsClosedImmersion y.left]

abbrev mark := DelignePairs.mark (fiberMap (pr₂ p g) x (pullMap p g i))
theorem iff_mem (w:Point (Schemes.fiber (pr₂ p g) x)) :
    w∈mark p g i x ↔ along (iso p g x y s).hom w∈DelignePairs.mark (fiberMap p y i) := by
  simp only [mark,DelignePairs.mark,fiber_mem,pull_mem,at_point]
theorem maps : MapsTo (along (iso p g x y s).hom) (mark p g i x) (DelignePairs.mark (fiberMap p y i)) :=
  fun w => (iff_mem p g i x y s w).mp

variable [IsClosedImmersion (along g x).left]
abbrev comparison :=
  ((pointIso (pr₂ p g) (pullMap p g i) x ≪≫ (geometric p i g).iso x) ≪≫
     (pointIso p i (along g x)).symm) ≪≫ eqToIso (congrArg (actual p i) s.symm)
theorem computes : (comparison p g i x y s).hom=DeligneMarked.arrow (iso p g x y s).hom (maps p g i x y s) := by
  subst y
  rw [comparison,eqToIso_refl,Iso.trans_refl]
  apply Cycles.Transport.pair_ext
  ext w
  apply (fiberHomeo p (along g x)).injective
  change fiberHomeo p (along g x) ((fiberHomeo p (along g x)).symm _)=fiberHomeo p (along g x) (along (iso p g x _ rfl).hom w)
  erw [Homeomorph.apply_symm_apply]
  exact Subtype.ext (at_point p g x _ rfl w).symm

def Claims := ∀ {X Y S U:Space} (p:X⟶S) (g:U⟶S) (i:Y⟶X) (x:Point U) (y:Point S) (s:y=along g x)
 [IsClosedImmersion x.left] [IsClosedImmersion y.left] [IsClosedImmersion (along g x).left],
  (comparison p g i x y s).hom=DeligneMarked.arrow (iso p g x y s).hom (maps p g i x y s)
theorem verified : Claims := @computes

end SharpPeriods.DeligneFiberChange
