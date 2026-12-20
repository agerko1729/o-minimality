module

public import PeriodRelativeBettiScalar.Homology

@[expose] public section

/-!
# Applying additive maps of coefficients to singular cohomology
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Scalar

open scoped BigOperators

open CategoryTheory Cycles.Transport Module
open scoped Classical

variable (K : Type) [Field K] (P : TopPair.{0}) (k : ℕ)

abbrev V := Dual K (H K P k)

def identify : cohom K P k ≃ₗ[K] V K P k :=
  Kronecker.equivalence (((chainFunctor K).obj P).sc k)

def pull {P Q : TopPair.{0}} (f : P ⟶ Q) : V K Q k →ₗ[K] V K P k := ((singular K k).map f).hom.dualMap

theorem identify_natural {Q : TopPair.{0}} (f : P ⟶ Q) (a : cohom K Q k) :
    identify K P k (HomologicalComplex.homologyMap ((cochainFunctor K).map f.op) k a) =
      pull K k f (identify K Q k a) :=
  LinearMap.ext fun x => Kronecker.evaluate_natural _ ((chainFunctor K).map f) k a x

variable {K} [CharZero K] {L : Type} [Field L] [CharZero L]
  (r : K →+ L) (z : V K P k)

def combine := r.comp (z.toAddMonoidHom.comp (inc K P k))

def transfer : V L P k := (exists_lift L P k (unit L) (combine P k r z)).choose

theorem onCycle (x : HZ P k) :
    transfer P k r z (inc L P k x) = r (z (inc K P k x)) :=
  (exists_lift L P k (unit L) (combine P k r z)).choose_spec x

def post : V K P k →+ V L P k where
  toFun := transfer P k r
  map_zero' := ext L P k (unit L) fun x => by
    rw [onCycle,LinearMap.zero_apply,map_zero,LinearMap.zero_apply]
  map_add' u v := ext L P k (unit L) fun x => by
    rw [onCycle,LinearMap.add_apply,map_add,LinearMap.add_apply,onCycle,onCycle]

theorem post_apply (x : HZ P k) :
    post P k r z (inc L P k x) = r (z (inc K P k x)) := onCycle P k r z x

theorem post_injective (hr : Function.Injective r) : Function.Injective (post P k r) := by
  intro u v e
  refine ext K P k (unit K) fun x => hr ?_
  rw [← post_apply,← post_apply,e]

theorem post_natural {Q : TopPair.{0}} (f : P ⟶ Q) (u : V K Q k) :
    post P k r (pull K k f u) = pull L k f (post Q k r u) := by
  refine ext L P k (unit L) fun x => ?_
  rw [post_apply]
  change r (u ((singular K k).map f (inc K P k x))) = post Q k r u ((singular L k).map f (inc L P k x))
  rw [← inc_natural,← inc_natural,post_apply]

theorem post_left (s : L →+ K) (hs : Function.LeftInverse s r) :
    Function.LeftInverse (post P k s) (post P k r) :=
  fun u => ext K P k (unit K) fun x => by rw [post_apply,post_apply];exact hs _

end SharpPeriods.RelativeBetti.Scalar
