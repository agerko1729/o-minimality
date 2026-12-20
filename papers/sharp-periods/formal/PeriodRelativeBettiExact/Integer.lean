module

public import PeriodRelativeBettiExact.Change

@[expose] public section

/-!
# The integral lattice and the singular connecting map
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.LongExact

open scoped BigOperators

open CategoryTheory HomologicalComplex RelativeBetti.Kronecker

namespace Integer
variable (P : TopPair.{0}) (k : ℕ)

def co (u : Scalar.co ℤ P k) : Scalar.co ℂ P k :=
  Scalar.Extension.lift (Scalar.degree ℂ P k) ((Int.castAddHom ℂ).comp u.toAddMonoidHom)

theorem tested (u : Scalar.co ℤ P k) (x : (Scalar.chain ℤ P).X k) :
    co P k u (Scalar.onChains ℂ P k x) = (u x : ℂ) := Scalar.Extension.lift_apply _ _ _

theorem diff (j : ℕ) (a : Scalar.co ℤ P k) :
    co P j ((cochains ℤ P).d k j a) = (cochains ℂ P).d k j (co P k a) := by
  refine Scalar.Extension.ext (Scalar.degree ℂ P j) fun x => ?_
  change co P j (a.comp ((Scalar.chain ℤ P).d j k).hom) (Scalar.onChains ℂ P j x) =
    co P k a ((Scalar.chain ℂ P).d j k (Scalar.onChains ℂ P j x))
  rw [tested,← Scalar.inc_d,tested]
  rfl

theorem maps {Q : TopPair.{0}} (f : P ⟶ Q) (a : Scalar.co ℤ Q k) :
    co P k (((RelativeBetti.cochainFunctor ℤ).map f.op).f k a) =
      ((RelativeBetti.cochainFunctor ℂ).map f.op).f k (co Q k a) := by
  refine Scalar.Extension.ext (Scalar.degree ℂ P k) fun x => ?_
  change co P k (a.comp (((chainFunctor ℤ).map f).f k).hom) (Scalar.onChains ℂ P k x) =
    co Q k a (((chainFunctor ℂ).map f).f k (Scalar.onChains ℂ P k x))
  rw [tested,← Scalar.inc_map,tested]
  rfl

def rep (u : representatives ℤ P k) : representatives ℂ P k := ⟨co P k u.val,by
  change (cochains ℂ P).d k _ (co P k u.val) = 0
  erw [← diff,show (cochains ℤ P).d k _ u.val = 0 from u.2]
  refine Scalar.Extension.ext (Scalar.degree ℂ P _) fun x => ?_
  exact (tested _ _ _ _).trans Int.cast_zero⟩

theorem classes (u : representatives ℤ P k) :
    includeClass P k (cls _ u) = identify P k (cls _ (rep P k u)) := by
  refine RelativeBetti.ext P k C fun x => ?_
  obtain ⟨z,rfl⟩ := onto (Scalar.short ℤ P k) x
  erw [include_eval,Scalar.inc_cls ℂ]
  change ((Kronecker.pair (Scalar.short ℤ P k) (cls _ u) (cls _ z) : ℤ) : ℂ) = Kronecker.pair _ (cls _ _) (cls _ _)
  erw [Kronecker.eval,Kronecker.eval]
  exact (tested _ _ _ _).symm

end Integer

def integral : Change ℤ where
  value P k := includeClass P k
  co := Integer.co
  rep := Integer.rep
  representative _ _ _ := rfl
  classes := Integer.classes
  diff := Integer.diff
  maps f k := Integer.maps _ k f
  natural f k := include_natural _ k f

theorem Row.lattice (A : Row) (j : Degree) :
    Set.MapsTo (A.linear j) (RelativeBetti.lattice (A.space j.tag) j.k)
      (RelativeBetti.lattice (A.space j.next.tag) j.next.k) := by
  rw [← image_lattice,← image_lattice]
  rintro _ ⟨z,rfl⟩
  exact ⟨_,(A.comparison integral j z).symm⟩

end SharpPeriods.RelativeBetti.LongExact
