module

public import PeriodDeligneRational.Post
public import PeriodRelativeBettiScalar.Generator
public import PeriodRelativeBettiScalar.Representatives
public import PeriodRelativeBettiResolve.Classes

@[expose] public section

/-! # Coefficient projections and the singular relative Kronecker pairing -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneRational
open Deligne DeligneComplex DeligneDiagram DeligneColumns AlgebraicBundleDiagram
open RelativeBetti RationalHodge Module

open CategoryTheory Kronecker
open Cycles.Chains Cycles.Transport
variable {X : TopCat.{0}} (A : Set X) (k : ℕ)
abbrev S := Scalar.short ℂ (pair A) k
abbrev dual := Cohomology (pair A) k

def functional (f : Cocycles (S A k)) : dual A k :=
  Scalar.identify ℂ (pair A) k (Kronecker.cls _ f)

theorem onto : Surjective (functional A k) :=
  (Scalar.identify ℂ (pair A) k).surjective.comp (Kronecker.onto (Kronecker.dual (S A k)))

theorem simplex (r : Op) (f : Cocycles (S A k)) (t : Simp X k) :
    (Scalar.liftCocycle (pair A) k r f).val (rel A k (atom t)) = r (f.val (rel A k (atom t))) := by
  unfold rel
  rw [LinearMap.comp_apply,encode_atom]
  exact Scalar.post_generator k (pair A) ((simplexEquiv X k).symm t) r f.val

theorem evaluation (f : Cocycles (S A k)) {v : Cycles.Chains.H A k} {x : Chain X k}
    (h : Represents A k x v) : functional A k f v = f.val (rel A k x) := by
  let T := S A k
  have hp : T.pOpcycles (rel A k x) = T.homologyι v := h
  have he : T.g (rel A k x)=0 := by
    have e := ConcreteCategory.congr_hom T.p_fromOpcycles (rel A k x)
    exact e.symm.trans ((congrArg T.fromOpcycles hp).trans
      (ConcreteCategory.congr_hom T.homologyι_comp_fromOpcycles v))
  let z : Closed T := ⟨_,he⟩
  have ex : Kronecker.cls T z = v := by
    apply (ModuleCat.mono_iff_injective T.homologyι).mp inferInstance
    rw [Kronecker.cls_eq,← hp]
    exact (ConcreteCategory.congr_hom T.homology_π_ι (T.moduleCatCyclesIso.inv z)).trans
      (congrArg T.pOpcycles (ConcreteCategory.congr_hom T.moduleCatCyclesIso_inv_iCycles z))
  rw [← ex]
  exact Kronecker.eval T f z

end SharpPeriods.DeligneRational


end

/-! ## The augmentation by the maps into the original pair -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneRational
open Deligne DeligneComplex DeligneDiagram DeligneColumns AlgebraicBundleDiagram
open RelativeBetti RationalHodge Module
open CategoryTheory Kronecker
open Cycles.Chains Cycles.Transport
variable {G : Diagram.Shape} {D : Diagram.System G} (h : D.Cancel) {X : TopCat.{0}}
  (A : Set X) (q : ∀i,C(D.X i,X)) (k : ℕ)

abbrev image := (rel A k).comp (Hyperdescent.Pair.project D q k)
def pulled (f : Cocycles (S A k)) := Evaluation.encode h (f.val.comp (image A q k))

theorem project_here (i : G.Node) (x : Chain (D.X i) k) :
    Hyperdescent.Pair.project D q k (Evaluation.place D k i x) = mapping (q i) k x := by
  change ∑j,mapping (q j) k (Evaluation.place D k i x k j) = _
  rw [Finset.sum_eq_single i]
  · rw [Evaluation.here]
  · intro j _ hj
    rw [Evaluation.elsewhere D _ (Or.inr hj.symm),map_zero]
  exact fun hi => (hi (Finset.mem_univ _)).elim

theorem project_other (i : G.Node) {n} (x : Chain (D.X i) n) (e : n ≠ k) :
    Hyperdescent.Pair.project D q k (Evaluation.place D n i x)=0 := by
  change ∑j,mapping (q j) k (Evaluation.place D n i x k j)=0
  apply Finset.sum_eq_zero
  intro j _
  rw [Evaluation.elsewhere D _ (Or.inl e),map_zero]

theorem pulled_post (r : Op) (f : Cocycles (S A k)) :
    pulled h A q k (Scalar.liftCocycle (pair A) k r f)=post h r (pulled h A q k f) := by
  funext i n a
  change (Scalar.liftCocycle (pair A) k r f).val
    (rel A k (Hyperdescent.Pair.project D q k (Evaluation.place D n i (atom a.val)))) =
    r (f.val (rel A k (Hyperdescent.Pair.project D q k (Evaluation.place D n i (atom a.val)))))
  by_cases e : n=k
  · subst n
    rw [project_here,mapping_atom]
    exact simplex A k r f _
  erw [project_other _ _ _ _ e,map_zero,map_zero,map_zero,map_zero]

variable {A q k} (u : Hyperdescent.Pair.Resolves D A q k)
abbrev comparison := (Evaluation.perfect h k).trans u.linear.symm.dualMap
def representing (x : (Evaluation.complex D h).Z) :=
  comparison h u ((Evaluation.P D h).at' k ((Evaluation.complex D h).cls x))

theorem computation (x : (Evaluation.complex D h).Z) (z : D.cycles k) :
    representing h u x (u.linear (D.classOf k z)) = Evaluation.value h k x.val z.val := by
  change Evaluation.pairing h k ((Evaluation.P D h).mark k ((Evaluation.complex D h).cls x)) (u.linear.symm (u.linear (D.classOf k z)))=_
  rw [LinearEquiv.symm_apply_apply,Evaluation.mark,Evaluation.formula]

theorem represents (x : (Evaluation.complex D h).Z) (f : Cocycles (S A k)) :
    representing h u x=functional A k f ↔
      ∀z:D.cycles k,Evaluation.value h k x.val z.val=Evaluation.value h k (pulled h A q k f) z.val := by
  have e (z : D.cycles k) : functional A k f (u.linear (D.classOf k z))=
      Evaluation.value h k (pulled h A q k f) z.val := by
    rw [pulled,Evaluation.reads h k _ z.prop.1]
    exact evaluation A k f (u.represents z)
  constructor
  · intro hg z
    rw [← e,← hg,computation]
  intro g
  apply LinearMap.ext
  intro y
  obtain ⟨z,rfl⟩ := u.linear.surjective y
  obtain ⟨w,rfl⟩ := Evaluation.onto D k z
  rw [computation,e,g]

theorem transformed (P : Defined G) (r : Op) (x : (Evaluation.complex D h).Z) :
    representing h u (transform h r P x) = Scalar.post (pair A) k r (representing h u x) := by
  obtain ⟨v,hv⟩ := onto A k (representing h u x)
  rw [← hv,functional,Scalar.post_cls]
  apply (represents h u _ _).mpr
  rw [pulled_post]
  exact respects h r P ((represents h u _ _).mp hv.symm)

end SharpPeriods.DeligneRational
