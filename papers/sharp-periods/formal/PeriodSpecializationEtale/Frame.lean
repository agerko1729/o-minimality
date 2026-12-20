module

public import PeriodSpecializationEtale.Coordinates

@[expose] public section

/-!
# Transporting coordinates by étale maps and base change
-/

namespace SharpPeriods.SpecializationEtale

open KaehlerDifferential Function

set_option autoImplicit false

noncomputable section

/-!
## Frames of exact differentials and their dual vector fields
-/

section Basis

variable (k B : Type) [CommRing k] [CommRing B] [Algebra k B] (ι : Type)

/-- A coframe consisting of exact differentials. -/
structure Frame where
  u : ι → B
  basis : Module.Basis ι B (KaehlerDifferential k B)
  exact' : ∀ i, basis i = D k B (u i)

namespace Frame
variable {k B ι} (F : Frame k B ι)

def dual (i : ι) : Derivation k B B := (F.basis.coord i).compDer (D k B)

theorem acts [DecidableEq ι] (i j : ι) : F.dual i (F.u j) = if i=j then 1 else 0 := by
  change F.basis.coord i (D k B (F.u j)) = _
  rw [← F.exact',Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_apply]
  simp only [eq_comm (a := j)]

theorem span : Submodule.span B (Set.range fun j => D k B (F.u j)) = ⊤ := by
  simp only [← F.exact',Module.Basis.span_eq]

theorem unique {N : Type} [AddCommGroup N] [Module B N] [Module k N] [IsScalarTower k B N]
    {d e : Derivation k B N} (h : ∀ i, d (F.u i) = e (F.u i)) : d = e := by
  have he : d.liftKaehlerDifferential = e.liftKaehlerDifferential := by
    apply F.basis.ext
    intro i
    rw [F.exact',Derivation.liftKaehlerDifferential_comp_D,Derivation.liftKaehlerDifferential_comp_D,h]
  ext x
  rw [← d.liftKaehlerDifferential_comp_D x,he,e.liftKaehlerDifferential_comp_D]

def extend (C : Type) [CommRing C] [Algebra k C] [Algebra B C] [IsScalarTower k B C]
    [Algebra.FormallyEtale B C] : Frame k C ι where
  u i := algebraMap B C (F.u i)
  basis := (F.basis.baseChange C).map (tensorKaehlerEquivOfFormallyEtale k B C)
  exact' i := by
    rw [Module.Basis.map_apply,tensorKaehlerEquivOfFormallyEtale_apply,
      coordinate_map F.u F.basis F.exact']

def line (k : Type) [CommRing k] : Frame k (Polynomial k) Unit where
  u _ := Polynomial.X
  basis := (Module.Basis.singleton Unit (Polynomial k)).map (polynomialEquiv k).symm
  exact' i := by
    rw [Module.Basis.map_apply,Module.Basis.singleton_apply,LinearEquiv.symm_apply_eq,polynomialEquiv_D]
    exact (Polynomial.derivative_X).symm

def space (k ι : Type) [CommRing k] : Frame k (MvPolynomial ι k) ι where
  u := MvPolynomial.X
  basis := mvPolynomialBasis k ι
  exact' := mvPolynomialBasis_apply k ι

end Frame

end Basis

/-!
## Transporting coordinates by étale maps and base change
-/

section Lift

namespace Frame

variable {k A B : Type} [CommRing k] [CommRing A] [CommRing B]
  [Algebra k A] [Algebra k B] {ι : Type}
  (F : Frame k A ι) (f : A →ₐ[k] B) (hf : f.toRingHom.Etale)

def transport : Frame k B ι := by
  letI : Algebra A B := f.toRingHom.toAlgebra
  haveI : IsScalarTower k A B := .of_algebraMap_eq fun a => (f.commutes a).symm
  haveI : Algebra.Etale A B := hf
  exact F.extend B

theorem transport_u (i : ι) : (F.transport f hf).u i = f (F.u i) := rfl

theorem smooth [Algebra.Smooth k A] (hf : f.toRingHom.Etale) : Algebra.Smooth k B := by
  let : Algebra A B := f.toRingHom.toAlgebra
  have : IsScalarTower k A B := .of_algebraMap_eq fun a => (f.commutes a).symm
  have : Algebra.Etale A B := hf
  exact Algebra.Smooth.comp k A B

variable (B) (S : Type) [CommRing S] [Algebra k S] [Algebra A B] [Algebra S B]
  [IsScalarTower k A B] [IsScalarTower k S B] [Algebra.IsPushout k S A B]

def changeBase : Frame S B ι where
  u i := algebraMap A B (F.u i)
  basis := (F.basis.baseChange B).map (tensorKaehlerEquiv k S A B)
  exact' i := by
    rw [Module.Basis.map_apply,Module.Basis.baseChange_apply,F.exact']
    exact (tensorKaehlerEquiv_tmul_D k S A B _ _).trans (one_smul _ _)

end Frame

end Lift

end
end SharpPeriods.SpecializationEtale
