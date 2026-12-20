module

public import PeriodGeometricGlue.Coordinates

@[expose] public section

/-!
# Module structure and restriction of cohomology fields
-/

namespace SharpPeriods.GeometricGlue

open Set Function Filter CategoryTheory AlgebraicGeometry AlgebraicBundle GeometricPeriods ApparentPeriods

set_option autoImplicit false

noncomputable section

/-!
## Sections of the cohomology bundle as linear functionals on cycles
-/

section gSecs

open scoped Classical Topology AlgebraicGeometry Schemes
open SharpLN.LN
variable {S : Schemes.Space} [Smooth S.hom] (P : Pair S)

variable {P} {U V : S.left.Opens} {x : Schemes.Point S}
namespace Tile
variable {T : Tile P} {s t : Section P} {a b : T.Vec U}

theorem Rep.congr (ha : T.Rep s a) (h : ∀ x, Schemes.origin x ∈ U → t x = s x) : T.Rep t a :=
  fun x hx => (h x hx).trans (ha x hx)

theorem rep_zero : T.Rep 0 (0 : T.Vec U) := by
  intro x hx
  simp only [read,Pi.zero_apply,at_eq hx,map_zero,zero_smul,Finset.sum_const_zero]

theorem Rep.add (ha : T.Rep s a) (hb : T.Rep t b) : T.Rep (s+t) (a+b) := by
  intro x hx
  simp only [Pi.add_apply,ha x hx,hb x hx,read,at_eq hx,map_add,add_smul,Finset.sum_add_distrib]

theorem Rep.neg (ha : T.Rep s a) : T.Rep (-s) (-a) := by
  intro x hx
  simp only [Pi.neg_apply,ha x hx,read,at_eq hx,map_neg,neg_smul,Finset.sum_neg_distrib]

theorem Rep.scale (ha : T.Rep s a) (f : Γ(S.left,U)) :
    T.Rep (fun x => value f x • s x) (f • a) := by
  intro x hx
  simp only [Pi.smul_apply,ha x hx,read,at_eq hx,smul_eq_mul,map_mul,mul_smul,Finset.smul_sum]
end Tile

variable (P U)
def Regular (s : Section P) := ∀ (T : Tile P) (V : S.left.Opens), V ≤ U → V ≤ T.O → T.Has V s

def sections : AddSubgroup (Section P) where
  carrier := {s | Regular P U s ∧ ∀ x, Schemes.origin x ∉ U → s x = 0}
  zero_mem' := ⟨fun _ _ _ _ => ⟨_,Tile.rep_zero⟩,fun _ _ => rfl⟩
  add_mem' hs ht := by
    refine ⟨fun T V h k => ?_,fun x hx => by simp only [Pi.add_apply,hs.2 x hx,ht.2 x hx,add_zero]⟩
    obtain ⟨a,ha⟩ := hs.1 T V h k
    obtain ⟨b,hb⟩ := ht.1 T V h k
    exact ⟨a+b,ha.add hb⟩
  neg_mem' hs := by
    refine ⟨fun T V h k => ?_,fun x hx => by simp only [Pi.neg_apply,hs.2 x hx,neg_zero]⟩
    obtain ⟨a,ha⟩ := hs.1 T V h k
    exact ⟨-a,ha.neg⟩

variable {P U}
theorem ext {s t : sections P U} (h : ∀ x, Schemes.origin x ∈ U → s.val x = t.val x) : s = t :=
  Subtype.ext (funext fun x => if hx : Schemes.origin x ∈ U then h x hx else
    (s.prop.2 _ hx).trans (t.prop.2 _ hx).symm)

theorem Tile.regular (T : Tile P) (h : U ≤ T.O) (a : T.Vec U) : T.read a ∈ sections P U := by
  refine ⟨fun J V i j => ((T.self a).restrict i).other (i.trans h) J j,fun x hx => ?_⟩
  simp only [Tile.read,value,dite_eq_right hx,zero_smul,Finset.sum_const_zero]

end gSecs

/-!
## Module structure and restriction of cohomology fields
-/

section gAction

open scoped Classical Topology AlgebraicGeometry Schemes
open SharpLN.LN
variable {S : Schemes.Space} [Smooth S.hom] (P : Pair S)

variable {P} {U V : S.left.Opens} {x : Schemes.Point S}
def scale (a : Γ(S.left,U)) (s : sections P U) : sections P U := by
  refine ⟨fun x => value a x • s.val x,fun T V h k => ?_,fun x hx => by simp only [s.prop.2 x hx,smul_zero]⟩
  obtain ⟨b,hb⟩ := s.prop.1 T V h k
  exact ⟨_,(hb.scale (Stalk.cutRing h a)).congr (fun x hx => by simp only [at_cut h hx])⟩

instance : SMul Γ(S.left,U) (sections P U) := ⟨scale⟩

theorem scale_eq (a : Γ(S.left,U)) (s : sections P U) (x : Schemes.Point S) :
    (a • s).val x = value a x • s.val x := rfl

theorem add_eq (s t : sections P U) (x : Schemes.Point S) :
    (s+t).val x = s.val x + t.val x := rfl

theorem zero_eq (x : Schemes.Point S) : (0 : sections P U).val x = 0 := rfl

instance : Module Γ(S.left,U) (sections P U) where
  one_smul a := ext fun x hx => by rw [scale_eq,at_eq hx,map_one,one_smul]
  mul_smul a b c := ext fun x hx => by simp only [scale_eq,at_eq hx,map_mul,mul_smul]
  add_smul a b c := ext fun x hx => by simp only [scale_eq,add_eq,at_eq hx,map_add,add_smul]
  smul_add a b c := ext fun x hx => by simp only [add_eq,scale_eq,smul_add]
  smul_zero a := ext fun x _ => by rw [scale_eq,zero_eq,smul_zero]
  zero_smul a := ext fun x hx => by rw [scale_eq,zero_eq,at_eq hx,map_zero,zero_smul]

def restrict (h : V ≤ U) (s : sections P U) : sections P V := by
  refine ⟨fun x => if Schemes.origin x ∈ V then s.val x else 0,fun T W j k => ?_,fun _ hx => ite_eq_right hx⟩
  obtain ⟨b,hb⟩ := s.prop.1 T W (j.trans h) k
  exact ⟨b,hb.congr fun _ hx => ite_eq_left (j hx)⟩

theorem restrict_eq (h : V ≤ U) (s : sections P U) (hx : Schemes.origin x ∈ V) :
    (restrict h s).val x = s.val x := ite_eq_left hx

def res (P : Pair S) (h : V ≤ U) : sections P U →ₛₗ[Stalk.cutRing h] sections P V where
  toFun := restrict h
  map_add' a b := ext fun x hx => by simp only [restrict_eq _ _ hx,add_eq]
  map_smul' a b := ext fun x hx => by simp only [restrict_eq _ _ hx,scale_eq,at_cut h hx]

end gAction

end
end SharpPeriods.GeometricGlue
