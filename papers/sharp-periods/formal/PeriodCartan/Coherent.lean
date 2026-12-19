module

public import PeriodCartan.Degrees
public import PeriodGauss.Finite

@[expose] public section

/-!
# Transferred finiteness for the coherent pieces
-/

namespace SharpPeriods.Cartan

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## From coherent cohomology to integral de Rham cohomology
-/

section Coh

namespace Data

variable {K J : Type} {I R : J → Type} [Field K] [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)]
  [Fintype J] [∀ j, Fintype (I j)] {B : Index J} {T : Data B I R} (h : T.Relative K)
  {U : Lattice K R} (g : Stable U T)

def Relative.b : Cochains I R →ₗ[K] Cochains I R where
  toAddHom := T.boundary.toAddHom
  map_smul' := h.scalar.boundary

namespace Stable

def exteriorSum : U.entire I →ₗ[U.scalar] U.entire I :=
  (h.d.restrictScalars U.scalar).restrict fun _ hx => ⟨g.differential hx.1,T.skew hx.2⟩

theorem exteriorSum_square (x : U.entire I) : g.exteriorSum h (g.exteriorSum h x) = 0 :=
  Subtype.ext (T.square x.2.2)

def cech (k : ℕ) : U.block I k →ₗ[U.scalar] U.block I k :=
  (h.b.restrictScalars U.scalar).restrict fun _ hx =>
    ⟨⟨g.boundary hx.1.1,T.skew_boundary hx.1.2⟩,T.graded_boundary (K := K) k hx.2⟩

def signed (k : ℕ) := (-1:ℤ)^k • g.cech h k

def totalMap := U.unpack.comp ((g.exteriorSum h).comp U.pack)

theorem triangular : Gauss.Triangular id (g.totalMap h).toAddMonoidHom (fun i => (g.signed h i.val).toAddMonoidHom) := by
  intro k x hx
  apply Subtype.ext
  change layer K I R k.val (T.differential (U.pack x).val) = (-1:ℤ)^k.val • T.boundary (x k).val
  have he : ∀ u < k.val, layer K I R u (U.pack x).val = 0 := by
    intro u hu
    let v : Fin (size I) := ⟨u,hu.trans k.isLt⟩
    exact (U.layer_pack v x).trans (congrArg Subtype.val (hx v hu))
  rw [differential_apply,map_add,T.layer_internal _ _ he,zero_add,layer_signs,T.layer_boundary,U.layer_pack]

variable [CharZero K]

def columns : Gauss.Columns h.groups (U.space I) (U.Piece (I := I)) where
  differential := g.totalMap h
  cech k := g.signed h k.val
  square x := by
    simp only [totalMap,LinearMap.comp_apply,U.pack_unpack,g.exteriorSum_square,map_zero]
  diagonal := g.triangular h
  map := (U.entire I).subtype.comp U.pack
  exact x := by
    change (U.pack (U.unpack (g.exteriorSum h (U.pack x)))).val ∈ _
    rw [U.pack_unpack]
    exact ⟨_,(U.pack x).2.2,rfl⟩
  closed x hi hx := by
    let y : U.entire I := ⟨x,hi,hx.1⟩
    have hz : g.exteriorSum h y = 0 := Subtype.ext hx.2
    refine ⟨U.unpack y,?_,congrArg Subtype.val (U.pack_unpack y)⟩
    change U.unpack (g.exteriorSum h (U.pack (U.unpack y))) = 0
    rw [U.pack_unpack,hz,map_zero]

end Stable
end Data

end Coh

/-!
## Transferred finiteness for the coherent pieces
-/

section Finite

variable {S X Y : Type*} [CommRing S] [AddCommGroup X] [Module S X] [AddCommGroup Y] [Module S Y]
  (d : X →ₗ[S] X) (e : Y →ₗ[S] Y)

/-- A comparison need be surjective only on classes. -/
theorem finite_cover [IsNoetherianRing S] (hd : Gauss.finiteCohomology d) (f : X →ₗ[S] Y)
    (hf : ∀ x, f (d x) ∈ e.range) (he : ∀ y ∈ e.ker, ∃ x ∈ d.ker, y-f x ∈ e.range) :
    Gauss.finiteCohomology e := by
  let g := e.range.mkQ.comp f
  have hh : d.range ≤ g.ker := by rintro _ ⟨x,rfl⟩; exact (Submodule.Quotient.mk_eq_zero _).mpr (hf x)
  let t := d.range.liftQ g hh
  have hfg : ((d.ker.map d.range.mkQ).map t).FG := hd.map t
  refine hfg.of_le ?_
  rintro _ ⟨y,hy,rfl⟩
  obtain ⟨x,hx,hxy⟩ := he y hy
  refine ⟨d.range.mkQ x,⟨x,hx,rfl⟩,?_⟩
  change e.range.mkQ (f x) = e.range.mkQ y
  symm
  rw [← sub_eq_zero,← map_sub]
  exact (Submodule.Quotient.mk_eq_zero _).mpr hxy

theorem finite_equiv [IsNoetherianRing S] (hd : Gauss.finiteCohomology d) (f : X ≃ₗ[S] Y)
    (hf : ∀ x, f (d x) = e (f x)) : Gauss.finiteCohomology e := by
  refine finite_cover d e hd f.toLinearMap (fun x => ⟨_,(hf x).symm⟩) fun y hy => ?_
  obtain ⟨x,rfl⟩ := f.surjective y
  have hx : d x = 0 := f.injective ((hf x).trans (hy.trans (map_zero f).symm))
  exact ⟨x,hx,by simp⟩

theorem finite_sign (k : ℕ) (hd : Gauss.finiteCohomology d) :
    Gauss.finiteCohomology ((-1:ℤ)^k • d) := by
  have ht : ∀ n : ℕ, (-1:ℤ)^n = 1 ∨ (-1:ℤ)^n = -1 := by
    intro n
    induction n with
    | zero => exact .inl rfl
    | succ n ih => rcases ih with h | h <;> simp [pow_succ,h]
  rcases ht k with h | h
  · rwa [h,_root_.one_smul]
  · rw [h,neg_smul,_root_.one_smul,Gauss.finiteCohomology,LinearMap.ker_neg,LinearMap.range_neg]
    exact hd

namespace Data.Stable

variable {K J : Type} {I R : J → Type} [Field K] [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)]
  [Fintype J] [∀ j, Fintype (I j)] {B : Index J} {T : Data B I R} (h : T.Relative K)
  {U : Lattice K R} (g : Stable U T)

def Coherent := ∀ k < size I, Gauss.finiteCohomology (g.cech h k)

def Spans := ⊤ ≤ Submodule.span K (h.groups.classes U.scalar (U.space I) : Set h.groups.Cohomology)

variable [CharZero K]

theorem finite (hs : Arithmetic.Generated U.scalar) (hc : g.Coherent h) (ht : Spans (U := U) h) :
    h.groups.Finite U.scalar (U.space I) :=
  (g.columns h).finite hs (fun i => finite_sign _ _ (hc i.val i.isLt)) ht

end Data.Stable

end Finite

end
end SharpPeriods.Cartan
