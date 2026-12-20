module

public import PeriodGeometricGlue.Transitions

@[expose] public section

/-!
# Gluing sections in fixed cycle coordinates
-/

namespace SharpPeriods.GeometricGlue

open Set Function Filter CategoryTheory AlgebraicGeometry AlgebraicBundle GeometricPeriods ApparentPeriods

set_option autoImplicit false

noncomputable section

/-!
## Regular functions on opens of the smooth base
-/

section gScalar

open scoped Classical Topology AlgebraicGeometry Schemes
variable {S : Schemes.Space} {U V : S.left.Opens} {x : Schemes.Point S}

def atPoint (hx : Schemes.origin x ∈ U) : Γ(S.left,U) →+* ℂ :=
  (Stalk.char x).comp (Stalk.scalar _ hx)

theorem at_eq (hx : Schemes.origin x ∈ U) (a : Γ(S.left,U)) :
    value a x = atPoint hx a := dite_eq_left hx

theorem at_cut (h : V ≤ U) (hx : Schemes.origin x ∈ V) (a : Γ(S.left,U)) :
    value (Stalk.cutRing h a) x = value a x := by
  rw [at_eq hx,at_eq (h hx),atPoint,atPoint,RingHom.comp_apply,RingHom.comp_apply,Stalk.scalar_cut]

theorem at_op (W : Op S) (a : Op.ring W) (hx : x ∈ Op.locus W) :
    value a x = Op.value W a x := (at_eq hx a).trans (Stalk.char_germ x W hx a)

variable [Smooth S.hom]

theorem separates (a b : Γ(S.left,U)) (h : ∀ x, Schemes.origin x ∈ U → value a x = value b x) : a = b := by
  choose V hv hu using fun i : U => Region.near i.prop
  refine S.left.sheaf.eq_of_locally_eq' (fun i => (V i).U.val) U (fun i => homOfLE (hu i))
    (RationalMorphism.covers _ hv) a b fun i => ?_
  apply RationalSections.coordinate_ext (V i).hc
  intro x
  let y := Op.point (V i).U x
  have hy := Op.mem (V i).U x
  have he (v : Γ(S.left,U)) : x (Stalk.cutRing (hu i) v) = value v y :=
    (RationalMorphism.value (V i).U x _).symm.trans (value_res (V i).U (hu i) v hy)
  exact (he a).trans ((h y (hu i hy)).trans (he b).symm)

end gScalar

/-!
## Local coefficients evaluated on the cycle spaces
-/

section gRep

open scoped Classical Topology AlgebraicGeometry Schemes
open SharpLN.LN
variable {S : Schemes.Space} [Smooth S.hom] (P : Pair S)

abbrev Section := ∀ x : Schemes.Point S, Module.Dual ℂ (P.cycles x)

variable {P} {U V : S.left.Opens} {x : Schemes.Point S}
namespace Tile
variable (T : Tile P)

abbrev Vec (U : S.left.Opens) := Fin T.r → Γ(S.left,U)

def read (a : T.Vec U) : Section P := fun x =>
  ∑ i, value (a i) x • (LinearMap.proj i).comp (T.coord x)

theorem read_eq (a : T.Vec U) (x : Schemes.Point S) (c : P.cycles x) :
    T.read a x c = ∑ i, value (a i) x * T.coord x c i := by
  simp only [read,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.proj_apply,smul_eq_mul]

def Rep (s : Section P) (a : T.Vec U) := ∀ x, Schemes.origin x ∈ U → s x = T.read a x

theorem self (a : T.Vec U) : T.Rep (T.read a) a := fun _ _ => rfl

def cut (h : V ≤ U) (a : T.Vec U) : T.Vec V := fun i => Stalk.cutRing h (a i)

theorem read_cut (h : V ≤ U) (a : T.Vec U) (hx : Schemes.origin x ∈ V) :
    T.read (T.cut h a) x = T.read a x := by simp only [read,cut,at_cut h hx]

variable {T} {s t : Section P} {a b : T.Vec U}
theorem Rep.restrict (ha : T.Rep s a) (h : V ≤ U) : T.Rep s (T.cut h a) :=
  fun _ hx => (ha _ (h hx)).trans (T.read_cut h a hx).symm

theorem Rep.eq (ha : T.Rep s a) (hx : Schemes.origin x ∈ U) (c : P.cycles x) :
    s x c = ∑ i, value (a i) x * T.coord x c i := by rw [ha x hx,read_eq]

theorem Rep.unique (ha : T.Rep s a) (hb : T.Rep s b) (h : U ≤ T.O) : a = b := by
  funext i
  apply separates
  intro x hx
  obtain ⟨c,hc⟩ := (T.bijective (h hx)).2 (Pi.single i 1)
  have he := (ha.eq hx c).symm.trans (hb.eq hx c)
  simpa only [hc,Pi.single_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true] using he
end Tile

end gRep

/-!
## Gluing sections in fixed cycle coordinates
-/

section gRepGlue

open scoped Classical Topology AlgebraicGeometry Schemes
open SharpLN.LN
variable {S : Schemes.Space} [Smooth S.hom] (P : Pair S)

variable {P} {U V : S.left.Opens} {x : Schemes.Point S}
namespace Tile
variable (T : Tile P) {s : Section P}

def Has (U : S.left.Opens) (s : Section P) := ∃ a : T.Vec U, T.Rep s a

theorem patch (h : U ≤ T.O)
    (hs : ∀ z ∈ U, ∃ V : S.left.Opens, z ∈ V ∧ V ≤ U ∧ T.Has V s) : T.Has U s := by
  choose W hz hi a ha using fun z : U => hs z.val z.prop
  have hb (j k : U) : T.cut (inf_le_left : W j ⊓ W k ≤ W j) (a j) = T.cut inf_le_right (a k) :=
    ((ha j).restrict _).unique ((ha k).restrict _) (inf_le_left.trans ((hi j).trans h))
  have hc (i : Fin T.r) : ∃ b : Γ(S.left,U), ∀ j, Stalk.cutRing (hi j) b = a j i := by
    have he : S.left.presheaf.IsCompatible W (fun j => a j i) := fun j k => congrFun (hb j k) i
    obtain ⟨b,hb',_⟩ := S.left.sheaf.existsUnique_gluing' W U (fun j => homOfLE (hi j))
      (RationalMorphism.covers W hz) (fun j => a j i) he
    exact ⟨b,hb'⟩
  choose b hc using hc
  refine ⟨b,fun x hx => ?_⟩
  let z : U := ⟨Schemes.origin x,hx⟩
  have he : T.cut (hi z) b = a z := funext fun i => hc i z
  rw [← T.read_cut (hi z) b (hz z),he,ha z x (hz z)]

variable {T} {a : T.Vec U}
theorem Rep.other (ha : T.Rep s a) (h : U ≤ T.O) (J : Tile P) (hj : U ≤ J.O) : J.Has U s := by
  apply J.patch hj
  intro z hz
  obtain ⟨W,hw,hu⟩ := Region.near hz
  obtain ⟨b,hb⟩ := T.overlap J W (hu.trans h) (hu.trans hj) (T.cut hu a)
  refine ⟨W.U.val,hw,hu,b,fun x hx => LinearMap.ext fun c => ?_⟩
  rw [(ha.restrict hu).eq hx c,J.read_eq]
  simp only [at_op W.U _ hx]
  exact hb x hx c
end Tile

end gRepGlue

end
end SharpPeriods.GeometricGlue
