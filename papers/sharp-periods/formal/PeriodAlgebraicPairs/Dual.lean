module

public import PeriodAffineRings.AffineClass

@[expose] public section

/-!
# Integration is linear in completed algebraic forms

A relation among forms on tangent germs yields
the same relation on every tame total cycle.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Cycles SharpPeriods.Cycles.Chains MeasureTheory Filter
open scoped Classical

namespace SharpPeriods.Hartshorne

variable {G : Diagram.Shape} {a k n d : ℕ} {B : Diagram.Bundle G (RealSpace a)}
    {F : Diagram.Coordinates B}

structure Combination (t : RealSpace a) (k : ℕ) (b : ℂ) (u v w : Diagram.Forms F) : Prop where
  first : u.Smooth t k
  second : v.Smooth t k
  identity : ∀ n j, n+G.level j = k → ∀ (g : RealSpace n → (B.fiber t).X j) x,
    ContDiffAt ℝ ⊤ ((F.place t j) ∘ g) x →
    density ((F.place t j) ∘ g) (w.field t n j) x =
      b * density ((F.place t j) ∘ g) (u.field t n j) x + density ((F.place t j) ∘ g) (v.field t n j) x

namespace Combination

variable {t : RealSpace a} {b : ℂ} {u v w : Diagram.Forms F} (h : Combination t k b u v w)
    {j : G.Node} (hn : n+G.level j = k) {σ : Simp ((B.fiber t).X j) n} (hs : σ ∈ tame (F.place t j) n)

include h hn hs in
theorem simplex_eq : w.cochain t n j (atom σ) = (b • u.cochain t n j + v.cochain t n j) (atom σ) := by
  have hu := Cech.Cohomologous.density_integrable hn hs h.first
  have hv := Cech.Cohomologous.density_integrable hn hs h.second
  have he := Cech.Cohomologous.analytic (F.place t j) hs
  simp only [Diagram.Forms.cochain,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,extend_atom]
  let f := (F.place t j) ∘ sample σ
  change (∫ x in simplex n, density f (w.field t n j) x) =
    b * (∫ x in simplex n, density f (u.field t n j) x) + ∫ x in simplex n, density f (v.field t n j) x
  rw [← integral_const_mul,← integral_add (hu.const_mul b) hv]
  exact integral_congr_ae (he.mono fun x hx => h.identity n j hn _ x hx)

include h in
theorem cycle (x : (B.fiber t).cycles k) (hx : F.Tame t x.val) :
    (w.cochain t).total k x.val = b * (u.cochain t).total k x.val + (v.cochain t).total k x.val := by
  have he (l i) : w.cochain t l i (x.val l i) =
      b * u.cochain t l i (x.val l i) + v.cochain t l i (x.val l i) := by
    by_cases hl : l+G.level i = k
    · exact supported_ext (fun _ hu => h.simplex_eq hl hu) (hx l i)
    rw [x.2.1 l i hl,map_zero,map_zero,map_zero,mul_zero,zero_add]
  change (∑ l ∈ Finset.range (k+1), ∑ i, w.cochain t l i (x.val l i)) =
    b * (∑ l ∈ Finset.range (k+1), ∑ i, u.cochain t l i (x.val l i)) +
    (∑ l ∈ Finset.range (k+1), ∑ i, v.cochain t l i (x.val l i))
  simp only [he,Finset.mul_sum,Finset.sum_add_distrib]

include h in
theorem evaluates {p q : (B.fiber t).H k → ℂ} (hp : u.Evaluates t k p) (hq : v.Evaluates t k q) :
    w.Evaluates t k (fun x => b*p x+q x) := by
  intro x hx
  rw [h.cycle x hx,← hp x hx,← hq x hx]

end Combination
end SharpPeriods.Hartshorne

end

/-!
## Linearity over the base

A function on the base acts on the fiberwise
pairing by its value at that complex point.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Cycles SharpPeriods.DeRham SharpPeriods.Intrinsic
open SharpPeriods.Diagram.Charted
open scoped Classical

namespace SharpPeriods.Hartshorne

variable {G : Diagram.Shape} {a k n d : ℕ} {K : Type} [CommRing K]
    {B : Diagram.Bundle G (RealSpace a)} {R : Algebras G K} {U : Set (RealSpace a)}
    {F : Diagram.Coordinates B} {t : RealSpace a} (ht : t ∈ U)

namespace Realization

variable (M : Realization F R U) (φ : K →+* ℂ) {j : G.Node}
    (f : Test (range (F.place t j)) n) (v : Fin n → RealSpace n)

def Over (t : RealSpace a) := ∀ i b x,
  slice (M.value i) t (algebraMap K (R.ring i) b) (F.place t i x) = φ b

theorem over_scale (h : M.Over φ t) (b : K) (u : R.Space n j) :
    M.eval ht f v (b • u) = φ b * M.eval ht f v u := by
  have he : (M.sample ht f v).point (algebraMap K (R.ring j) b) = φ b := by
    rw [sample,Reads.point_apply]
    obtain ⟨_,hx⟩ := f.mem
    rw [← hx,h]
  rw [← IsScalarTower.algebraMap_smul (R.ring j) b u,eval,Sample.scale,he]

theorem read_density {z : R.Cochain} {w : Representatives R} (h : R.Represents z w)
    (g : RealSpace n → (B.fiber t).X j) (x : RealSpace n) (hg : ContDiffAt ℝ ⊤ ((F.place t j) ∘ g) x) :
    density ((F.place t j) ∘ g) ((M.forms w).ambient.field t n j) x =
      M.eval ht (Diagram.Charted.test F t g x hg) (frame n) (z n j) := by
  rw [← M.read ht _ _ h,value_eq (M.smooth ht w n j rfl),Forms.field]
  rfl

include ht in
theorem combination (h : M.Over φ t) {b : K} {u v : R.Cochain} {x y z : Representatives R}
    (hx : R.Represents u x) (hy : R.Represents v y) (hz : R.Represents (b • u + v) z) :
    Combination t k (φ b) (M.forms x).ambient (M.forms y).ambient (M.forms z).ambient := by
  refine ⟨(M.smooth ht x).smooth,(M.smooth ht y).smooth,fun n j _ g q hg => ?_⟩
  rw [M.read_density ht hz g q hg,M.read_density ht hx g q hg,M.read_density ht hy g q hg,
    Pi.add_apply,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,map_add,M.over_scale ht φ _ _ h]

end Realization

variable (T : Diagram.Geometry B k d) (M : Realization T.coords R U) (h : U ⊆ T.valid)
    (φ : K →+* ℂ) (hφ : M.Over φ t) (c e : R.Cohomology k) (b : K)

def readClass (c : R.Cohomology k) (t : RealSpace a) : (B.fiber t).H k → ℂ := (pairing T M h c).value t

include ht hφ in
theorem read_linear : readClass T M h (b • c + e) t = φ b • readClass T M h c t + readClass T M h e t := by
  obtain ⟨x,rfl⟩ := R.surj k c
  obtain ⟨y,rfl⟩ := R.surj k e
  let z := b • x+y
  obtain ⟨X,hX⟩ := R.representatives x.val
  obtain ⟨Y,hY⟩ := R.representatives y.val
  obtain ⟨Z,hZ⟩ := R.representatives z.val
  have hw := (M.combination (k := k) ht φ hφ (b := b) hX hY hZ).evaluates
    (evaluates T M h _ ht x rfl X hX) (evaluates T M h _ ht y rfl Y hY)
  have he : R.classOf k z = b • R.classOf k x + R.classOf k y := by simp only [z,map_add,map_smul]
  exact (T.pairing t (h ht) _ (M.cocycle ht hZ (R.isClosed z.2)).realizes).unique
    (evaluates T M h _ ht z he Z hZ) hw

def specialized : R.Cohomology k →ₛₗ[φ] ((B.fiber t).H k → ℂ) where
  toFun c := readClass T M h c t
  map_add' x y := by simpa using read_linear ht T M h φ hφ x y 1
  map_smul' b x := by
    have hz := read_linear ht T M h φ hφ 0 0 1
    have h0 : readClass T M h 0 t = 0 := by simpa using hz.symm
    simpa only [add_zero,h0] using read_linear ht T M h φ hφ x 0 b

end SharpPeriods.Hartshorne

end

/-!
## The fiber of the de Rham module

Evaluation is a complex linear map on the base
change of completed de Rham cohomology, with
values in the dual of total Betti homology.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Cycles
open scoped Classical TensorProduct

namespace SharpPeriods.Hartshorne

variable {G : Diagram.Shape} {a k d : ℕ} {K : Type} [CommRing K]
    {B : Diagram.Bundle G (RealSpace a)} {R : Algebras G K} {U : Set (RealSpace a)}
    (T : Diagram.Geometry B k d) (M : Realization T.coords R U) (h : U ⊆ T.valid)
    {t : RealSpace a} (ht : t ∈ U) [Algebra K ℂ] (hK : M.Over (algebraMap K ℂ) t)

variable {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    (e : (B.fiber t).H k ≃ Y) (f : R.Cohomology k → Module.Dual ℂ Y)
    (hf : ∀ c x, f c (e x) = readClass T M h c t x)

def toDual : R.Cohomology k →ₗ[K] Module.Dual ℂ Y where
  toFun := f
  map_add' x y := by
    ext z
    obtain ⟨w,rfl⟩ := e.surjective z
    rw [LinearMap.add_apply,hf,hf,hf]
    exact congrFun ((specialized ht T M h _ hK).map_add _ _) w
  map_smul' b x := by
    ext z
    obtain ⟨w,rfl⟩ := e.surjective z
    rw [RingHom.id_apply,LinearMap.smul_apply,Algebra.smul_def,hf,hf]
    exact congrFun ((specialized ht T M h _ hK).map_smulₛₗ b x) w

include ht hK hf in
theorem tensor_dual : ∃! u : (ℂ ⊗[K] R.Cohomology k) →ₗ[ℂ] Module.Dual ℂ Y,
    ∀ c x, u (1 ⊗ₜ[K] c) (e x) = readClass T M h c t x := by
  let u := (toDual T M h ht hK e f hf).liftBaseChange ℂ
  have he (c x) : u (1 ⊗ₜ[K] c) (e x) = readClass T M h c t x := by
    rw [show u (1 ⊗ₜ[K] c) = f c by simp [u,toDual]]
    exact hf c x
  refine ⟨u,he,fun v hv => ?_⟩
  have ha c : v (1 ⊗ₜ[K] c) = u (1 ⊗ₜ[K] c) := by
    ext z
    obtain ⟨w,rfl⟩ := e.surjective z
    rw [hv,he]
  apply LinearMap.ext
  intro p
  induction p using TensorProduct.inductionOn with
  | add p q hp hq => rw [map_add,map_add,hp,hq]
  | tmul b c =>
    have hq : b ⊗ₜ[K] c = b • ((1:ℂ) ⊗ₜ[K] c) := by simp [TensorProduct.smul_tmul']
    rw [hq,map_smul,map_smul,ha]

include ht hK in
theorem betti_dual : ∃! u : (ℂ ⊗[K] R.Cohomology k) →ₗ[ℂ] Module.Dual ℂ ((B.fiber t).Betti k),
    ∀ c x, u (1 ⊗ₜ[K] c) ((B.fiber t).identify k x) = readClass T M h c t x := by
  choose f hf using fun c => functional T M h c ht
  exact tensor_dual T M h ht hK _ f hf

end SharpPeriods.Hartshorne

namespace SharpPeriods.AffineRings.Layout

variable {G : Diagram.Shape} {K : Type} [CommRing K] [Algebra ℂ K]
    {R : Hartshorne.Algebras G K} [∀ i, Algebra ℂ (R.ring i)] [∀ i, IsScalarTower ℂ K (R.ring i)]
    (E : Layout R) (hw : Constant R) (t : K →ₐ[ℂ] ℂ)

theorem over_point : (E.realize hw).Over t.toRingHom (E.base.store t) := by
  intro i b x
  rw [show (E.realize hw).value = E.value from rfl,value_at]
  exact (E.base.base_value _ _ _ _ x.property b).trans (E.base.value_store b t)

end SharpPeriods.AffineRings.Layout