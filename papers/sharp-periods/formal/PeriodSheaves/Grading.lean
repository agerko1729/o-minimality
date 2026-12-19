module

public import PeriodSheaves.Extension

@[expose] public section

/-!
# Evaluation of a localized homogeneous section
-/

namespace SharpPeriods.Sheaves

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## A finitely generated graded model of a projective sheaf
-/

section Pieces

open Koszul Coherent MvPolynomial
open scoped Classical

namespace Sheaf

variable {ι A : Type*} [LinearOrder ι] [CommRing A] {V : Face ι → Type*} [∀ i, AddCommGroup (V i)]
  [∀ i, Module A (V i)] [∀ i, Module (Poly ι A) (V i)]
  [∀ i, IsScalarTower A (Poly ι A) (V i)] (F : Sheaf A V)

abbrev Array (V : Face ι → Type*) := ∀ i, V i

def FiniteAt (i : Face ι) (s : Finset (V i)) :=
  ∀ x : V i, ∃ n : ℕ, prod A i ^ n • x ∈ Submodule.span (Poly ι A) (s : Set (V i))

def FiniteType := ∀ i, ∃ s, FiniteAt (A := A) (V := V) i s

variable {r : ℕ} (d : Fin r → ℕ) (z : Fin r → Array V)

def combine : Free ι A r →ₗ[Poly ι A] Array V where
  toFun x := ∑ i, x i • z i
  map_add' _ _ := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' a x := by
    change ∑ i, (a * x i) • z i = a • ∑ i, x i • z i
    simp only [mul_smul,Finset.smul_sum]

def model : Pieces ι A (Array V) where
  piece c := ((twist ι A (fun i => (d i:ℤ))).piece c).map ((combine z).restrictScalars A)
  mul := by
    rintro b c p _ hp ⟨x,hx,rfl⟩
    refine ⟨p • x,(twist _ _ _).mul hp hx,?_⟩
    exact map_smul (combine z) p x

omit [LinearOrder ι] in
theorem generated : (model (A := A) d z).Generated := ⟨r,_,combine z,fun _ => rfl⟩

omit [LinearOrder ι] in
theorem basis_mem (j : Fin r) : z j ∈ (model (A := A) d z).piece (d j:ℤ) := by
  refine ⟨Pi.single j 1,(mem_twist _ _ _).mpr (fun k => ?_),?_⟩
  · by_cases e : k=j
    · subst k
      rw [Pi.single_eq_same,sub_self,← Int.natCast_zero,forms_nat]
      exact isHomogeneous_one ι A
    · rw [Pi.single_eq_of_ne e]
      exact Submodule.zero_mem _
  · change ∑ i, Pi.single (M := fun _ : Fin r => Poly ι A) j 1 i • z i = z j
    simp [Pi.single_apply]

theorem agrees_model (hz : ∀ i, F.Agrees (d i) (z i)) {k : ℕ} {x : Array V}
    (hx : x ∈ (model (A := A) d z).piece k) : F.Agrees k x := by
  obtain ⟨p,hp,rfl⟩ := hx
  have hc (i : Fin r) : F.Agrees k (p i • z i) := by
    have hi := (mem_twist _ _ p).mp hp i
    by_cases hd : d i ≤ k
    · have he : (k:ℤ) - d i = (↑(k-d i):ℤ) := by omega
      rw [he] at hi
      have hm := F.agrees_mul _ (hz i) hi
      rwa [Nat.add_sub_of_le hd] at hm
    · have he : p i = 0 := by simpa [Coherent.forms,hd] using hi
      rw [he,zero_smul]
      exact F.agrees_zero k
  change F.Agrees k (∑ i, p i • z i)
  exact Finset.sum_induction _ _ (fun _ _ a b => F.agrees_add k a b) (F.agrees_zero k) (fun i _ => hc i)

end Sheaf

end Pieces

/-!
## Homogeneous representatives of local generators
-/

section Graded

open Koszul Coherent MvPolynomial
open scoped Classical

namespace Sheaf

variable {ι A : Type*} [LinearOrder ι] [CommRing A] {V : Face ι → Type*} [∀ i, AddCommGroup (V i)]
  [∀ i, Module A (V i)] [∀ i, Module (Poly ι A) (V i)]
  [∀ i, IsScalarTower A (Poly ι A) (V i)] (F : Sheaf A V)

/-- The generated pieces need only represent sections after
division by the monomials of the cover. -/
structure Graded where
  parts : Pieces ι A (Array V)
  finite : parts.Generated
  agrees : ∀ d : ℕ, ∀ x ∈ parts.piece d, F.Agrees d x
  lifts : ∀ i, ∃ s, FiniteAt (A := A) (V := V) i s ∧ ∀ y ∈ s, ∃ k : ℕ, ∃ x ∈ parts.piece (k*i.val.card : ℕ),
    x i = prod A i ^ k • y

variable [Fintype ι]

theorem graded (h : FiniteType (A := A) (V := V)) : Nonempty F.Graded := by
  choose s hs using h
  let J := Σ i, ↥(s i)
  let e := Fintype.equivFin J
  choose m z hz he using fun a : J => F.extend a.2.val
  let deg := fun a : J => m a * a.1.val.card
  let d := deg ∘ e.symm
  let w := z ∘ e.symm
  let W := model (A := A) d w
  refine ⟨W,generated d w,fun _ _ hx => F.agrees_model d w (fun j => hz (e.symm j)) hx,?_⟩
  intro i
  refine ⟨s i,hs i,fun y hy => ?_⟩
  let a : J := ⟨i,y,hy⟩
  refine ⟨m a,z a,?_,he a⟩
  have ht := basis_mem (A := A) d w (e a)
  rw [show d (e a) = m a * i.val.card by simp [d,deg,a],show w (e a) = z a by simp [w]] at ht
  exact ht

end Sheaf

end Graded

/-!
## Evaluation of a localized homogeneous section
-/

section Eval

open Koszul Coherent MvPolynomial

namespace Sheaf

variable {ι A : Type*} [LinearOrder ι] [CommRing A] {V : Face ι → Type*} [∀ i, AddCommGroup (V i)]
  [∀ i, Module A (V i)] [∀ i, Module (Poly ι A) (V i)] (F : Sheaf A V) (i : Face ι)

include F in
theorem end_unit (s : Submonoid.powers (prod A i)) :
    IsUnit (algebraMap (Poly ι A) (Module.End (Poly ι A) (V i)) s) := by
  obtain ⟨k,hk⟩ := s.prop
  rw [← hk,Module.End.isUnit_iff]
  exact F.product_bijective (le_refl i) k

def evaluate : Away.Loc (prod A i) (Array V) →ₗ[Poly ι A] V i :=
  LocalizedModule.lift _ (LinearMap.proj i) (F.end_unit i)

theorem evaluate_unit (x : Array V) : F.evaluate i (Away.unit (Array V) (prod A i) x) = x i :=
  DFunLike.congr_fun (LocalizedModule.lift_comp _ (LinearMap.proj i) (F.end_unit i)) x

theorem evaluate_fraction (k : ℕ) (x : Array V) :
    prod A i ^ k • F.evaluate i (Away.fraction (Array V) (prod A i) k x) = x i := by
  rw [← map_smul,Away.clear,F.evaluate_unit]

namespace Graded

variable [∀ i, IsScalarTower A (Poly ι A) (V i)] {F} (W : F.Graded)

abbrev Piece := ↥(W.parts.localPiece 0 i.val)

def read : W.Piece i →ₗ[A] V i := ((F.evaluate i).restrictScalars A).domRestrict _

def fraction (k : ℕ) (x : Array V) (hx : x ∈ W.parts.piece (k*i.val.card : ℕ)) : W.Piece i :=
  ⟨Away.fraction _ _ k x,(W.parts.mem_local 0 _).mpr ⟨k,x,by simpa [weightAt] using hx,rfl⟩⟩

theorem clear (k : ℕ) (x : Array V) (hx : x ∈ W.parts.piece (k*i.val.card : ℕ)) :
    prod A i ^ k • W.read i (W.fraction i k x hx) = x i :=
  F.evaluate_fraction i k x

theorem represent (x : W.Piece i) : ∃ (k : ℕ) (z : Array V) (hz : z ∈ W.parts.piece (k*i.val.card : ℕ)),
    W.fraction i k z hz = x := by
  obtain ⟨k,z,hz,he⟩ := (W.parts.mem_local 0 _).mp x.2
  exact ⟨k,z,by simpa [weightAt] using hz,Subtype.ext he⟩

theorem read_injective [Fintype ι] : Function.Injective (W.read i) := by
  apply LinearMap.ker_eq_bot.mp
  apply bot_unique
  intro x hx
  obtain ⟨k,z,hz,rfl⟩ := W.represent i x
  change W.read i (W.fraction i k z hz) = 0 at hx
  have he := W.clear i k z hz
  rw [hx,smul_zero] at he
  obtain ⟨m,hm⟩ := F.torsion (W.agrees _ _ hz) he.symm
  change W.fraction i k z hz = 0
  apply Subtype.ext
  change Away.fraction (Array V) (prod A i) k z = 0
  rw [← Away.shift _ _ m z,hm,map_zero]

end Graded
end Sheaf

end Eval

end
end SharpPeriods.Sheaves
