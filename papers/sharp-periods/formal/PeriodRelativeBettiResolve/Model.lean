module

public import PeriodRelativeBettiResolve.Comparison

@[expose] public section

/-!
# Naturality of finite comparisons under changes of coordinates
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent.Pair

open scoped BigOperators

open CategoryTheory Cycles.Chains

variable {G : Diagram.Shape} (L R : Diagram.System G)

structure Model where
  homeo : ∀ i, L.X i ≃ₜ R.X i
  law : ∀ i j e x, homeo i (L.map i j e x) = R.map i j e (homeo j x)

namespace Model

variable {L R} (U : Model L R)

def forward : L.Morphism R :=
  ⟨fun i => asMap (U.homeo i),fun i j e => ContinuousMap.ext (U.law i j e)⟩

def symm : Model R L where
  homeo i := (U.homeo i).symm
  law i j e x := (U.homeo i).injective (by rw [Homeomorph.apply_symm_apply,U.law,Homeomorph.apply_symm_apply])

theorem inverse (x : L.Total) : U.symm.forward.lift (U.forward.lift x) = x := by
  funext n i
  change mapping (asMap (U.homeo i).symm) n (mapping (asMap (U.homeo i)) n (x n i)) = _
  rw [← mapping_comp,show (asMap (U.homeo i).symm).comp (asMap (U.homeo i)) =
    ContinuousMap.id _ from ContinuousMap.ext (U.homeo i).symm_apply_apply,mapping_id]

theorem right (x : R.Total) : U.forward.lift (U.symm.forward.lift x) = x := U.symm.inverse x

end Model

variable {L R} {X Y : TopCat.{0}} {A : Set X} {B : Set Y} {p : ∀ i, C(L.X i,X)}
  {q : ∀ i, C(R.X i,Y)} {k : ℕ}

theorem natural (f : L.Morphism R) (g : C(X,Y)) (h : ∀ i x, g (p i x) = q i (f.map i x)) (z : L.Total) :
    mapping g k (project L p k z) = project R q k (f.lift z) := by
  change mapping g k (∑ i, mapping (p i) k (z k i)) = ∑ i, mapping (q i) k (mapping (f.map i) k (z k i))
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mapping_comp,← mapping_comp,show g.comp (p i) = (q i).comp (f.map i) from ContinuousMap.ext (h i)]

theorem Model.move (U : Model L R) {q : ∀ i, C(R.X i,X)} (hp : ∀ i x, p i x = q i (U.homeo i x))
    (h : Resolves R A q k) : Resolves L A p k := by
  have he : project L p k = (project R q k).comp U.forward.lift := LinearMap.ext fun x =>
    (mapping_id _).symm.trans (natural U.forward (ContinuousMap.id _) hp x)
  unfold Resolves
  rw [he]
  refine h.pull _ (fun _ => U.forward.cycle) (fun _ => U.forward.boundary) ?_ ?_
  · exact fun x _ he => U.inverse x ▸ U.symm.forward.boundary he
  exact fun x hx => ⟨_,U.symm.forward.cycle hx,by rw [U.right,sub_self]; exact Submodule.zero_mem _⟩

open Cycles.Transport

theorem Resolves.natural (h : Resolves L A p k) (t : Resolves R B q k) (f : L.Morphism R)
    (g : pair A ⟶ pair B) (he : ∀ j x, underlying g (p j x) = q j (f.map j x)) (v : L.H k) :
    (Cycles.Transport.singular k).map g (h.classes v) = t.classes (f.classes k v) := by
  obtain ⟨x,rfl⟩ := L.project_surjective k v
  rw [f.on_class]
  have hv := (Resolves.represents h x).map g
  rw [Pair.natural f (underlying g) he] at hv
  exact image_injective B k (hv.symm.trans (Resolves.represents t (f.cycles k x)))

end SharpPeriods.Hyperdescent.Pair
