module

public import PeriodAlgebraicBundleStokes.Reading
public import PeriodAlgebraicBundleSheet.Pull

@[expose] public section

/-! # A common pointwise test for changing coefficients and domains -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleStokes

open AlgebraicBundleLine AlgebraicBundleSheet AlgebraicBundleForms SharpLN.LN Cycles.Chains Filter
open scoped Topology AffineRings
variable {R I : Type} [CommRing R] [Algebra ℂ R] [Fintype I]
open AlgebraicBundleCurve
variable (E : Emb R) (X : Sheet ℂ R I) (U : Set (Pt R))

structure Model where
  L : Type
  [ring : CommRing L]
  [scalar : Algebra ℂ L]
  P : Directions ℂ L I
  A : Reading P (frame E).map U
  atPoint : U → L →ₐ[ℂ] ℂ
  read : ∀ z a, A.V a (E.store z.val) = atPoint z a
  coords : ∀ z i, atPoint z (P.x i) = z.val (X.frame.x i)
attribute [instance] Model.ring Model.scalar

abbrev ordinary : Model E X U := ⟨R,alg X,algebra E X U,Subtype.val,fun _ _ => E.value_store _ _,fun _ _ => rfl⟩
variable {U}
abbrev hol (h : IsOpen U) : Model E X U :=
  ⟨(region X h).Scalar,Analytic.directions X h,Analytic.reading E X h,(region X h).atPoint,
    fun z a => Analytic.at_position E X h a z,fun _ _ => rfl⟩

namespace Model
variable {E X} (A : Model E X U)
abbrev form := Alt.Space I A.L
abbrev map := A.A.map
abbrev send : A.form →ₗ[ℂ] (cochains E U).E := A.A.linearMap
def value (z : U) := Clear.lift (A.atPoint z) I

variable {S J : Type} [CommRing S] [Algebra ℂ S] [Fintype J] {F : Emb S} {Y : Sheet ℂ S J} {V : Set (Pt S)}
    (B : Model F Y V)
theorem compare (w : A.form) (v : B.form) (g : C(Pt S,Pt R)) (h : MapsTo g V U)
    (k : Cochains.Preserves (kind F V) (kind E U) g) (e : J ↪ I)
    (hw : ∀ z : V, Alt.restrict e (A.value ⟨g z.val,h z.property⟩ w) = B.value z v)
    (hd : ∀ (z : V) j, g z.val (X.frame.x (e j)) = z.val (Y.frame.x j))
    (hz : ∀ i ∉ range e, ∃ c, ∀ z : V, g z.val (X.frame.x i) = c) :
    (Cochains.pull g k).f (A.send w) = B.send v := by
  funext n σ
  let u (p : Delta n) : V := ⟨σ.val p,σ.property.1 p⟩
  let t (p : Delta n) : U := ⟨g (u p).val,h (u p).property⟩
  apply Reading.compare e
  · intro x b
    exact (A.read (t x) _).trans ((congrArg (fun y : Alt.Space J ℂ => y.val b) (hw (u x))).trans (B.read (u x) _).symm)
  · intro x j
    exact ((A.read (t x) _).trans (A.coords _ _)).trans ((hd (u x) _).trans ((B.read (u x) _).trans (B.coords _ _)).symm)
  intro i hi
  obtain ⟨c,hc⟩ := hz i hi
  exact ⟨c,fun z => ((A.read (t z) _).trans (A.coords _ _)).trans (hc (u z))⟩

omit [Fintype I] in
theorem refl (x : Alt.Space I ℂ) : Alt.restrict (Embedding.refl I) x = x :=
  Subtype.ext <| funext fun t => congrArg x.val (List.map_id t)

theorem same {W : Set (Pt R)} (B : Model E X W) (w : A.form) (v : B.form) (h : W ⊆ U)
    (he : ∀ z : W, A.value ⟨z.val,h z.property⟩ w = B.value z v) : (cut E h).f (A.send w) = B.send v := by
  let g := ContinuousMap.id (Pt R)
  have k : Cochains.Preserves (kind E W) (kind E U) g := fun _ _ t => ⟨fun x => h (t.1 x),t.2⟩
  refine A.compare B w v g h k (Embedding.refl I) (fun z => ?_) (fun _ _ => rfl)
    (fun i hi => (hi ⟨i,rfl⟩).elim)
  rw [← he]
  exact refl _

theorem arrow {Y : Sheet ℂ S I} (B : Model F Y V) (w : A.form) (v : B.form)
    (C : Arrow X Y) (h : MapsTo (pre C.f) V U)
    (he : ∀ z : V, A.value ⟨pre C.f z.val,h z.property⟩ w = B.value z v) :
    (pull E F C.f h).f (A.send w) = B.send v := by
  refine A.compare B w v (pre C.f) h _ (Embedding.refl I) (fun z => ?_) (fun z j => congrArg z.val (C.x j).symm)
    (fun i hi => (hi ⟨i,rfl⟩).elim)
  rw [← he]
  exact refl _
end Model

end SharpPeriods.AlgebraicBundleStokes


end

/-! ## Functoriality under affine restrictions, relabeling and slicing -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleStokes

open AlgebraicBundleLine AlgebraicBundleSheet AlgebraicBundleForms SharpLN.LN Cycles.Chains Filter
open scoped Topology AffineRings
variable {R I : Type} [CommRing R] [Algebra ℂ R] [Fintype I]
open AlgebraicBundleCurve
variable (E : Emb R) (X : Sheet ℂ R I) {U V : Set (Pt R)} (ho : IsOpen U)

theorem restriction (h : V ⊆ U) (w) : (cut E h).f ((integrate E X U).f w) = (integrate E X V).f w :=
  (ordinary E X U).same (ordinary E X V) w w h fun _ => rfl

theorem analytic_eq (w) : (Analytic.integrate E X ho).f ((analytic X ho).f w) = (integrate E X U).f w :=
  (hol E X ho).same (ordinary E X U) _ _ Subset.rfl fun _ => rfl

variable {S J : Type} [CommRing S] [Algebra ℂ S] [Fintype J]
    (F : Emb S) (Y : Sheet ℂ S I) (C : Arrow X Y)

theorem square : Map.Commutes C.total (morphism E F C.f) (integrate E X univ) (integrate F Y univ) :=
  fun w => ((ordinary E X univ).arrow (ordinary F Y univ) w _ C (maps _) (fun _ => rfl)).symm

def Compared := Bijective (integrate E X univ).h

theorem transport (h : Bijective C.f) (hy : Compared F Y) : Compared E X := by
  have hu := C.total.bijective ⟨Forms.faithful (I := I) (f := C.f.toLinearMap) h.1,Forms.onto (I := I) h.2⟩
  have ht := hy.comp hu
  have he : ⇑(integrate F Y univ).h ∘ ⇑C.total.h = ⇑(morphism E F C.f).h ∘ ⇑(integrate E X univ).h :=
    funext (square E X F Y C).classes
  rw [he] at ht
  exact ⟨ht.1.of_comp,fun y => let ⟨x,hx⟩ := ht.2 ((morphism E F C.f).h y); ⟨x,(iso E F C.f h).1 hx⟩⟩

variable (e : J ≃ I)
def relabel : Map (Forms.total X.frame) (Forms.total (X.relabel e).frame) :=
  ⟨((Alt.change (R := R) e).restrictScalars ℂ).toLinearMap,fun v => Subtype.ext (Alt.differential e X.frame.frame v.val).symm⟩

theorem relabel_eq (w) : (integrate E (X.relabel e) univ).f ((relabel X e).f w) = (integrate E X univ).f w := by
  let h := (ordinary E X univ).compare (ordinary E (X.relabel e) univ) w ((relabel X e).f w)
    (ContinuousMap.id (Pt R)) (fun _ _ => mem_univ _) (fun _ _ h => h) e.toEmbedding (fun _ => rfl)
    (fun _ _ => rfl) (fun i hi => (hi (e.surjective i)).elim)
  exact h.symm

theorem permute (h : Compared E (X.relabel e)) : Compared E X := by
  have he := h.comp ((relabel X e).bijective (Alt.change (R := R) e).bijective)
  have eq : ⇑(integrate E (X.relabel e) univ).h ∘ ⇑(relabel X e).h = ⇑(integrate E X univ).h := by
    funext u
    obtain ⟨w,rfl⟩ := (Forms.total X.frame).onto u
    exact congrArg _ (Subtype.ext (relabel_eq E X e w.val))
  rwa [eq] at he

variable (Z : Sheet ℂ R (Option I)) (a : ℂ)
def slice (h : central Z a ⊆ U) := (center Z E a).comp (cut E h)

theorem Model.fiber {E Z} (A : Model E Z U) (h : central Z a ⊆ U) (w : A.form)
    (v : Alt.Space I (Z.Fiber a))
    (he : ∀ z : Pt (Z.Fiber a), (Alt.split (A.value ⟨pre (Z.cut a) z,h (inside _ _ (mem_univ _))⟩ w)).1 =
      Clear.lift z I v) : (slice E Z a h).f (A.send w) = (integrate (embedFiber Z a) (Z.fiber a) univ).f v := by
  let hu := fun z hz => h (inside Z a (x := z) hz)
  apply A.compare (ordinary (embedFiber Z a) (Z.fiber a) univ) _ _ (pre (Z.cut a)) hu (preserves _ _ _ hu)
    ⟨some,Option.some_injective _⟩ (fun z => he z.val) (fun _ _ => rfl)
  rintro (_|i) hi
  · refine ⟨a,fun z => ?_⟩
    change z.val (Z.cut a Z.t) = a
    rw [Z.cut_t,AlgHom.commutes]; rfl
  exact (hi ⟨i,rfl⟩).elim

end SharpPeriods.AlgebraicBundleStokes


end

/-! ## Vertical and transverse components of the integration map -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleStokes

open AlgebraicBundleLine AlgebraicBundleSheet AlgebraicBundleForms SharpLN.LN Cycles.Chains Filter
open scoped Topology AffineRings
variable {R I : Type} [CommRing R] [Algebra ℂ R] [Fintype I]
open AlgebraicBundleCurve
abbrev Form (I R : Type) [CommRing R] := Alt.Space I R
abbrev Pair (I R : Type) [CommRing R] := Form I R × Form I R

def merge : Pair I R ≃ₗ[ℂ] Form (Option I) R :=
  (Alt.decomposition (Cartan.unit_two ℂ R)).symm.restrictScalars ℂ

omit [Fintype I] in
theorem split_merge (v : Pair I R) : Alt.split (merge v) = v :=
  (Alt.decomposition (Cartan.unit_two ℂ R)).apply_symm_apply v

namespace Directions
variable (P : Directions ℂ R (Option I))
def direction : Module.End ℂ R where
  toFun := (P.frame none).op
  map_add' _ _ := map_add _ _ _
  map_smul' a w := by
    simp only [Algebra.smul_def,(P.frame none).product,P.base,zero_mul,zero_add,RingHom.id_apply]
def flow := Forms.lift (I := I) P.direction
def d := Forms.delta (P.frame ∘ some) (fun i => P.base (some i))
def diff (v : Pair I R) : Pair I R := (P.d v.1, P.flow v.1 - P.d v.2)

omit [Fintype I] in
theorem differential (v : Pair I R) : P.complex.d (merge v) = merge (P.diff v) := by
  apply Alt.split_injective (Cartan.unit_two ℂ R)
  change Alt.split (Alt.delta P.frame (merge v)) = _
  rw [split_merge]
  refine Prod.ext ?_ (Subtype.ext ?_)
  · rw [Alt.split_delta,split_merge]; rfl
  rw [Alt.split_delta₂,split_merge]; rfl

omit [Fintype I] in
theorem constant (v : Form I R) (a : R) (h : ∀ i, (P.frame (some i)).op a = 0) :
    P.d (a • v) = a • P.d v := Subtype.ext (Cartan.exterior_const _ h v.val)
omit [Fintype I] in
theorem product (v : Form I R) (a : R) : P.flow (a • v) = (P.frame none).op a • v + a • P.flow v :=
  Subtype.ext <| funext fun _ => (P.frame none).product _ _
end Directions

namespace Model
variable {E : Emb R} {X : Sheet ℂ R (Option I)} {U : Set (Pt R)} (A : Model E X U)
abbrev pack := Pair I A.L
def pairing : A.pack →ₗ[ℂ] (cochains E U).E := A.send.comp merge.toLinearMap

theorem deriv (v) : (cochains E U).d (A.pairing v) = A.pairing (A.P.diff v) :=
  (A.map.chain _).trans (congrArg A.send (A.P.differential v))

abbrev spot (z : U) := Clear.lift (A.atPoint z) I
def see (z : U) := (A.spot z).prodMap (A.spot z)
theorem seen (v) (z) : Alt.split (A.value z (merge v)) = A.see z v := by
  rw [value,Clear.split',split_merge]; rfl

theorem agree {W : Set (Pt R)} (B : Model E X W) (w : A.pack) (v : B.pack) (h : W ⊆ U)
    (e : ∀ z : W, A.see ⟨z.val,h z.property⟩ w = B.see z v) : (cut E h).f (A.pairing w) = B.pairing v := by
  apply A.same
  intro z
  exact Alt.split_injective (Cartan.unit_two ℂ ℂ) ((A.seen _ _).trans ((e z).trans (B.seen _ _).symm))

theorem center (a : ℂ) (h : central X a ⊆ U) (w : A.pack) (v : Form I (X.Fiber a))
    (e : ∀ z : Pt (X.Fiber a), A.spot ⟨pre (X.cut a) z,h (inside _ _ (mem_univ _))⟩ w.1 = Clear.lift z I v) :
    (slice E X a h).f (A.pairing w) = (integrate (embedFiber X a) (X.fiber a) univ).f v :=
  A.fiber a h (merge w) v fun z => (congrArg Prod.fst (A.seen w _)).trans (e z)
end Model

variable (E : Emb R) (X : Sheet ℂ R (Option I)) (U : Set (Pt R))
def joined : Map X.complex.cone (cochains E U) :=
  ⟨(ordinary E X U).pairing,(ordinary E X U).deriv⟩
theorem split_eq (u) : (joined E X U).f ((Forms.split X.frame).f u) = (integrate E X U).f u :=
  congrArg (integrate E X U).f ((Alt.decomposition (Cartan.unit_two ℂ R)).symm_apply_apply u)
theorem joined_iff : Bijective (joined E X univ).h ↔ Compared E X := by
  have eq : ⇑(joined E X univ).h ∘ ⇑(Forms.split X.frame).h = ⇑(integrate E X univ).h := by
    funext u
    obtain ⟨w,rfl⟩ := (Forms.total X.frame).onto u
    exact congrArg _ (Subtype.ext (split_eq E X univ w.val))
  have hi := Forms.split_bijective X.frame
  unfold Compared
  rw [← eq]
  exact ⟨fun h => h.comp hi,fun h => ⟨h.1.of_comp_right hi.2,h.2.of_comp⟩⟩

end SharpPeriods.AlgebraicBundleStokes
