module

public import PeriodIntrinsicFibers.Chart

@[expose] public section

/-!
# Functoriality and independence of the finite marked presentation
-/

noncomputable section

namespace SharpPeriods.IntrinsicFibers

open Set Function CategoryTheory AlgebraicGeometry
open GeometricPeriods (Pair)
open Schemes (Space along Point)
open DeligneTerms (Pure)
open DeligneMarked (Mark arrow mixed)
open DeligneStrata (Structure Variation)
open DeligneGeometry (Mixed)
open Cycles.Transport (pair pair_ext ofHomeomorph)
open RelativeBetti (pull lattice)
open scoped Schemes Classical Topology
set_option autoImplicit false
variable {S T X Y Z : Space} {A : Mark X} {B : Mark Y} {k : ℕ}


open DeligneExceptional (pull_comp)
theorem compose {P Q R : TopPair.{0}} {a : P ⟶ Q} {b : Q ⟶ R}
    {U : Mixed (lattice P k)} {V : Mixed (lattice Q k)} {W : Mixed (lattice R k)}
    (p : W.Maps V (pull k b)) (q : V.Maps U (pull k a)) :
    W.Maps U (pull k (a ≫ b)) := by
  rw [pull_comp];exact DeligneTransport.comp V p q

namespace Chart
variable (P : Chart A) (Q : Chart B) (f : X ⟶ Y) (h : MapsTo (along f) A B) (k : ℕ)
theorem natural : (Q.result k).Maps (P.result k) (pull k (arrow f h)) := by
  let b := P.e.inv ≫ f ≫ Q.e.hom
  have r (y : Point P.Y) : along b y=along Q.e.hom (along f ((Schemes.pointHomeo P.e).symm y)) := by
    change _ ≫ (_ ≫ _ ≫ _)=((_ ≫ _) ≫ _) ≫ _
    simp only [Category.assoc]
  have w : MapsTo (along b) P.U Q.U := by
    intro a g
    rw [r]
    apply (Q.real _).mp
    apply h
    apply (P.real _).mpr
    change (Schemes.pointHomeo P.e) ((Schemes.pointHomeo P.e).symm a)∈P.U
    rwa [Homeomorph.apply_symm_apply]
  have e : arrow b w=P.iso.inv ≫ arrow f h ≫ Q.iso.hom := by
    apply pair_ext
    ext y
    exact r y
  have u := compose (compose (Q.incoming k) (DeligneMarked.natural Q.finite P.finite b w k)) (P.outgoing k)
  rwa [e,Category.assoc,Category.assoc,Q.iso.hom_inv_id,Category.comp_id,←Category.assoc,P.iso.hom_inv_id,Category.id_comp] at u

theorem independent (L : Chart A) : P.result k=L.result k := by
  have e : MapsTo (along (𝟙 X)) A A := fun _ t => by simpa only [Schemes.along,Category.comp_id] using t
  have t := compose (L.outgoing k) (natural P L _ e k)
  rw [DeligneMarked.identity,Category.id_comp] at t
  exact L.reflects k t
end Chart

def Canonical (N : Coh A k) := ∃ P : Chart A,N=P.result k

theorem natural {N : Coh A k} {M : Coh B k} (r : Canonical N) (s : Canonical M)
    (f : X ⟶ Y) (h : MapsTo (along f) A B) : M.Maps N (pull k (arrow f h)) := by
  obtain ⟨P,rfl⟩ := r
  obtain ⟨Q,rfl⟩ := s
  exact P.natural Q f h k

theorem unique (t : Nonempty (Chart A)) : ∃! N:Coh A k,Canonical N :=
  ⟨_,⟨t.some,rfl⟩,fun _ ⟨J,w⟩ => w.trans (J.independent k t.some)⟩

end SharpPeriods.IntrinsicFibers
