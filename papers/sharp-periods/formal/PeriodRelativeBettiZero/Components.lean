module

public import PeriodRelativeBettiZero.Points

@[expose] public section

/-!
# The basis of zeroth homology indexed by unmarked components
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Zero

open scoped BigOperators

open CategoryTheory HomologicalComplex Opposite Set
open scoped Simplicial Classical

variable (P : SSetPair.{0}) (R : Type) [CommRing R]

def link (x y : vertex P) : Prop := ∃ u : edge P, endAt P 0 u = x ∧ endAt P 1 u = y
def Component := Quot (link P)
def component (x : vertex P) : Component P := Quot.mk _ x
def boundary := component P '' marked P
abbrev Free := {x : Component P // x ∉ boundary P}

def represent (x : Component P) : zeroth P R :=
  Quot.lift (point P R) (by rintro _ _ ⟨a,rfl,rfl⟩;exact ends P R a) x

def delta (a : Free P) : zeroth P R := represent P R a.val

theorem marked_zero {x : Component P} (h : x ∈ boundary P) : represent P R x = 0 := by
  obtain ⟨a,ha,rfl⟩ := h
  exact dies P R ha

abbrev space := Free P →₀ R

def unit (x : Component P) : space P R :=
  if h : x ∈ boundary P then 0 else Finsupp.single ⟨x,h⟩ 1

def weigh : (complex P R).X 0 →ₗ[R] space P R :=
  (Finsupp.linearCombination R (fun x : Relative.outside P 0 => unit P R (component P x.val))).comp
    (Relative.equivalence P R 0).symm.toLinearMap

theorem on_spot (x : vertex P) : weigh P R (spot P R 0 x) = unit P R (component P x) := by
  by_cases h : x ∈ marked P
  · have he : component P x ∈ boundary P := ⟨_,h,rfl⟩
    have hz : spot P R 0 x = 0 := by rw [spot,Relative.killed P R 0 h];rfl
    rw [hz,map_zero,unit,dite_eq_left he]
  let i : Relative.outside P 0 := ⟨x,h⟩
  have he : spot P R 0 x = Relative.equivalence P R 0 (Finsupp.single i 1) :=
    (Relative.encoded P R 0 i 1).symm
  rw [he,weigh,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,
    Finsupp.linearCombination_single,one_smul]

theorem weighs_zero : (weigh P R).comp ((complex P R).d 1 0).hom = 0 := by
  refine ext P R 1 fun x => ?_
  have h : component P (endAt P 0 x) = component P (endAt P 1 x) := Quot.sound ⟨x,rfl,rfl⟩
  change weigh P R ((complex P R).d 1 0 (spot P R 1 x)) = 0
  rw [border,map_sub,on_spot,on_spot,h,sub_self]

def tally : zeroth P R →ₗ[R] space P R :=
  Kronecker.factor (part P R) ((weigh P R).comp (Kronecker.Closed _).subtype) (by
    intro x
    let a := (part P R).moduleCatToCycles x
    have ha := (Kronecker.cls_zero _ a).mpr ⟨x,rfl⟩
    obtain ⟨b,hb⟩ := (zero_iff P R a.val).mp ha
    exact (congrArg (weigh P R) hb.symm).trans (LinearMap.congr_fun (weighs_zero P R) b))

theorem tally_point (x : vertex P) : tally P R (point P R x) = unit P R (component P x) :=
  (Kronecker.factor_cls _ _ _ _).trans (on_spot P R x)

theorem tally_rep (x : Component P) : tally P R (represent P R x) = unit P R x :=
  Quot.inductionOn x (tally_point P R)

theorem tally_delta (x : Free P) : tally P R (delta P R x) = Finsupp.single x 1 := by
  rw [delta,tally_rep,unit,dite_eq_right x.property]

def write : space P R →ₗ[R] zeroth P R := Finsupp.linearCombination R (delta P R)

theorem generated {M : Type} [AddCommGroup M] [Module R M]
    {f g : zeroth P R →ₗ[R] M} (h : ∀ x, f (point P R x) = g (point P R x)) : f = g := by
  have he : f.comp (cls P R) = g.comp (cls P R) := ext P R 0 h
  refine LinearMap.ext fun a => ?_
  obtain ⟨x,rfl⟩ := onto P R a
  exact LinearMap.congr_fun he x

theorem right : (tally P R).comp (write P R) = LinearMap.id := by
  refine Finsupp.lhom_ext fun x c => ?_
  simp [write,tally_delta]

theorem left : (write P R).comp (tally P R) = LinearMap.id := by
  refine generated P R fun x => ?_
  change write P R (tally P R (point P R x)) = represent P R (component P x)
  rw [tally_point,unit]
  split
  · rename_i h
    rw [map_zero,marked_zero P R h]
  · rw [write,Finsupp.linearCombination_single,one_smul]
    rfl

def basis : Module.Basis (Free P) R (zeroth P R) :=
  Module.Basis.ofRepr (LinearEquiv.ofLinearMap (tally P R) (write P R) (right P R) (left P R))

theorem basis_eq (x : Free P) : basis P R x = delta P R x := by
  apply (basis P R).repr.injective
  rw [Module.Basis.repr_self]
  exact (tally_delta P R x).symm

end SharpPeriods.RelativeBetti.Zero
