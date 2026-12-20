module

public import PeriodAlgebraicBundleStokes.Integral

@[expose] public section

/-! # Comparing integrals in distinct presentations and coordinate fibers -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleStokes

open AlgebraicBundleForms SharpLN.LN Cycles.Chains Filter MeasureTheory
open scoped Topology
variable {R S I J : Type} [CommRing R] [CommRing S] [Fintype I] [Fintype J]
    {n : ℕ} (e : J ↪ I) (p : Cartan.Map I (Fin n) R ℂ) (q : Cartan.Map J (Fin n) S ℂ)

theorem transform (w : Cartan.Form I R) (v : Cartan.Form J S)
    (h : ∀ t, p.ring (w (t.map e)) = q.ring (v t))
    (hd : ∀ i j, p.matrix i (e j) = q.matrix i j)
    (hz : ∀ i j, j ∉ range e → p.matrix i j = 0) : p.pull w = q.pull v := by
  funext t
  induction t generalizing w v with
  | nil => exact h []
  | cons i t ih =>
    rw [Cartan.Map.pull_cons,Cartan.Map.pull_cons]
    have he : (Finset.univ.map e) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset he (fun j _ hj => mul_eq_zero_of_left (hz i j (by simpa using hj)) _),Finset.sum_map]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hd,ih _ (Cartan.ins j v) (fun u => h (j::u))]

namespace Reading
variable [Algebra ℂ R] [Algebra ℂ S] {P : Directions ℂ R I} {Q : Directions ℂ S J}
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {m k : ℕ}
    {f : C(X,RealSpace m)} {g : C(Y,RealSpace k)} {U : Set X} {V : Set Y}
    (A : Reading P f U) (B : Reading Q g V) (w : Alt.Space I R) (v : Alt.Space J S)

theorem compare (σ : Integral.selected f (U := U) n) (τ : Integral.selected g (U := V) n)
    (hv : ∀ (x : Delta n) (t : List J), A.V (w.val (t.map e)) (f (σ.val x)) = B.V (v.val t) (g (τ.val x)))
    (hd : ∀ (x : Delta n) j, A.V (P.x (e j)) (f (σ.val x)) = B.V (Q.x j) (g (τ.val x)))
    (hz : ∀ i ∉ range e, ∃ c, ∀ (x : Delta n), A.V (P.x i) (f (σ.val x)) = c) :
    A.eval w n σ = B.eval v n τ := by
  obtain ⟨_,hs⟩ := σ.prop.2
  obtain ⟨_,ht⟩ := τ.prop.2
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (Cycles.analytic_ae hs),ae_restrict_of_ae (Cycles.analytic_ae ht),
    ae_restrict_mem (Cycles.compact_simplex n).isClosed.measurableSet] with x hx hy he
  let s : Intrinsic.Test (f '' U) n := ⟨sample (f.comp σ.val),x,hx he,Eventually.of_forall fun y => ⟨_,σ.prop.1 _,rfl⟩⟩
  let t : Intrinsic.Test (g '' V) n := ⟨sample (g.comp τ.val),x,hy he,Eventually.of_forall fun y => ⟨_,τ.prop.1 _,rfl⟩⟩
  change Cycles.density s.map (A.trace w n) s.point = Cycles.density t.map (B.trace v n) t.point
  rw [A.density,B.density]
  apply congrFun (transform e _ _ _ _ ?_ ?_ ?_)
  · intro u
    change (A.reads.sample s (Cycles.frame n)).point _ = (B.reads.sample t (Cycles.frame n)).point _
    rw [Hartshorne.Reads.point_apply,Hartshorne.Reads.point_apply]; exact hv (asDelta x) u
  · intro i j
    change fderiv ℝ (A.V (P.x (e j)) ∘ s.map) x _ = fderiv ℝ (B.V (Q.x j) ∘ t.map) x _
    have eq : A.V (P.x (e j)) ∘ s.map = B.V (Q.x j) ∘ t.map := funext fun y => hd (asDelta y) j
    rw [eq]
  intro i j hj
  obtain ⟨c,hc⟩ := hz j hj
  change fderiv ℝ (A.V (P.x j) ∘ s.map) x _ = 0
  have eq : A.V (P.x j) ∘ s.map = fun _ => c := funext fun y => hc (asDelta y)
  rw [eq,fderiv_const_apply,zero_apply]
end Reading

end SharpPeriods.AlgebraicBundleStokes


end

/-! ## Integration on algebraic affine sheets -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleStokes

open AlgebraicBundleLine AlgebraicBundleSheet AlgebraicBundleForms SharpLN.LN Cycles.Chains Filter
open scoped Topology AffineRings
variable {R I : Type} [CommRing R] [Algebra ℂ R] [Fintype I]
variable (E : Emb R) (X : Sheet ℂ R I) (U : Set (Pt R))
abbrev alg : Directions ℂ R I := ⟨X.frame.frame,X.frame.x,X.frame.commute,X.frame.base,X.frame.dual⟩

def readAlg : Hartshorne.Reads ℂ R ((frame E).map '' U) E.value where
  point _ hx := hx.choose.toRingHom
  agrees z hz a := by
    have e : (frame E).map hz.choose = z := hz.choose_spec.2
    exact (E.value_store a hz.choose).symm.trans (congrArg (E.value a) e)
  base x hx y hy a := by
    obtain ⟨x,_,rfl⟩ := hx
    obtain ⟨y,_,rfl⟩ := hy
    change E.value _ (E.store x) = E.value _ (E.store y)
    simp [E.value_store]
  smooth _ _ a := ⟨E.value a,(E.polynomial a).smooth.contDiffAt,Eventually.of_forall fun _ _ => rfl⟩

theorem scalars : Integral.LinearValues (S := (frame E).map '' U) (V := E.value) := by
  rintro _ ⟨x,_,rfl⟩ a
  exact (E.value_store _ _).trans (x.commutes _)

theorem sampled {n} (T : DeRham.Sample ℂ R ℂ n) : (alg X).Tangent T := by
  intro b
  funext j
  let d : Spread.Cross T.point := {
    op := AddMonoidHom.mk' (fun a => T.tangent a j) (fun a b => congrFun (T.add a b) j)
    product a b := by
      have e := congrFun (T.mul a b) j
      change T.tangent (a*b) j = T.tangent a j*T.point b+T.point a*T.tangent b j
      change T.tangent (a*b) j = T.point a*T.tangent b j + T.point b*T.tangent a j at e
      rw [e,mul_comm (T.point b),add_comm] }
  exact (X.frame.chain d (fun a => congrFun (T.base a) j) b).symm

def algebra : Reading (alg X) (frame E).map U := ⟨E.value,readAlg E U,scalars E U,fun _ _ => sampled X _⟩
def integrate : Map (Forms.total X.frame) (cochains E U) := (algebra E X U).map

theorem constant (w : Alt.Space I R) (σ : Integral.selected (frame E).map (U := U) 0) :
    (integrate E X U).f w 0 σ = σ.val (asDelta 0) (w.val []) := by
  let B := algebra E X U
  let g := sample ((frame E).map.comp σ.val)
  have e : g = fun _ => g 0 := funext fun _ => congrArg g (Subsingleton.elim _ _)
  let t : Intrinsic.Test ((frame E).map '' U) 0 := ⟨g,0,by rw [e]; exact contDiffAt_const,
    Eventually.of_forall fun _ => ⟨_,σ.prop.1 _,rfl⟩⟩
  change Cycles.simplexIntegral g (B.trace w 0) = _
  rw [Cycles.simplexIntegral,Cycles.integral_zero_simplex]
  have h := B.density w t
  rw [List.ofFn_zero,Cartan.Map.pull_nil] at h
  exact h.trans ((B.reads.point_apply t (Cycles.frame 0) _).trans (E.value_store _ _))

end SharpPeriods.AlgebraicBundleStokes


end

/-! ## Reading analytic functions in an arbitrary affine embedding -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleStokes

open AlgebraicBundleLine AlgebraicBundleSheet AlgebraicBundleForms SharpLN.LN Cycles.Chains Filter
open scoped Topology AffineRings
variable {R I : Type} [CommRing R] [Algebra ℂ R] [Fintype I]
namespace Analytic
variable (E : Emb R) (X : Sheet ℂ R I) {U : Set (Pt R)} (ho : IsOpen U)
abbrev A := region X ho
abbrev S (U : Set (Pt R)) := (frame E).map '' U
def position (z : U) := E.store z.val
def select (y : E.Ambient) (hy : y ∈ S E U) : U := ⟨hy.choose,hy.choose_spec.1⟩
theorem select_eq (y) (hy : y ∈ S E U) : position E (select E y hy) = y := hy.choose_spec.2
theorem mem (z : U) : position E z ∈ S E U := ⟨z.val,z.property,rfl⟩
theorem embedding : Topology.IsEmbedding (position E (U := U)) :=
  (frame E).embedding.comp Topology.IsEmbedding.subtypeVal
theorem recover (z : U) : select E _ (mem E z) = z := (embedding E).injective (select_eq E _ _)

def read (g : (A X ho).Scalar) (y : E.Ambient) : ℂ :=
  if h : y ∈ S E U then g.val (select E y h) else 0

theorem at_position (g : (A X ho).Scalar) (z : U) : read E X ho g (position E z) = g.val z := by
  rw [read,dite_eq_left (mem E z),recover]

def q (y : E.Ambient) : Vec I := fun i => E.value (X.frame.x i) y
theorem q_eq (z : U) : q E X (position E z) = (A X ho).q z := funext fun _ => E.value_store _ _
theorem q_smooth : ContDiff ℝ 2 (q E X) := contDiff_pi.mpr fun i => (E.polynomial (X.frame.x i)).smooth

theorem eq (g : (A X ho).Scalar) (z : U) :
    ∀ᶠ y in 𝓝 (position E z), y ∈ S E U → read E X ho g y = (A X ho).model g z (q E X y) := by
  have e : ∀ᶠ x in 𝓝 z, g.val x = (A X ho).model g z ((A X ho).q x) := ((A X ho).models g z).2
  rw [(embedding E).isInducing.nhds_eq_comap,Filter.eventually_comap] at e
  filter_upwards [e] with y h hy
  obtain ⟨x,hx,rfl⟩ := hy
  change read E X ho _ (position E ⟨x,hx⟩) = (A X ho).model g z (q E X (position E ⟨x,hx⟩))
  rw [at_position,q_eq E X ho]
  exact h ⟨x,hx⟩ rfl

theorem scalars : Integral.LinearValues (S := S E U) (V := read E X ho) := by
  rintro y hy a
  rw [read,dite_eq_left hy]; rfl

def reads : Hartshorne.Reads ℂ (A X ho).Scalar (S E U) (read E X ho) where
  point y hy := ((A X ho).atPoint (select E y hy)).toRingHom
  agrees _ hy _ := by rw [read,dite_eq_left hy]; rfl
  base x hx y hy a := (scalars E X ho x hx a).trans (scalars E X ho y hy a).symm
  smooth y hy g := by
    let z := select E y hy
    have he : position E z = y := select_eq E _ _
    rw [← he]
    refine ⟨((A X ho).model g z) ∘ q E X,?_,(eq E X ho g z).mono fun _ h h' => (h h').symm⟩
    have h := ((A X ho).models g z).1
    rw [← q_eq E X ho] at h
    exact h.restrictScalars.contDiffAt.comp _ (q_smooth E X).contDiffAt

abbrev directions : Directions ℂ (A X ho).Scalar I :=
  ⟨(A X ho).field,(A X ho).xCoord,(A X ho).commute,(A X ho).base,(A X ho).dual⟩
end Analytic

end SharpPeriods.AlgebraicBundleStokes


end

/-! ## The chain rule on analytic test germs -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleStokes

open AlgebraicBundleLine AlgebraicBundleSheet AlgebraicBundleForms SharpLN.LN Cycles.Chains Filter
open scoped Topology AffineRings
variable {R I : Type} [CommRing R] [Algebra ℂ R] [Fintype I]
namespace Analytic
variable (E : Emb R) (X : Sheet ℂ R I) {U : Set (Pt R)} (ho : IsOpen U)
    {n : ℕ} (t : Intrinsic.Test (S E U) n)
abbrev point := select E t.atPoint t.mem
abbrev route := q E X ∘ t.map
theorem starts : route E X t t.point = (A X ho).q (point E t) :=
  ((congrArg (q E X) (select_eq E _ _)).symm.trans (q_eq E X ho _))
theorem route_diff : DifferentiableAt ℝ (route E X t) t.point :=
  ((q_smooth E X).differentiable (by simp) _).comp _ (t.smooth.differentiableAt (by simp))

theorem tangent (g : (A X ho).Scalar) (v : RealSpace n) :
    fderiv ℝ (read E X ho g ∘ t.map) t.point v =
    fderiv ℂ ((A X ho).model g (point E t)) ((A X ho).q (point E t)) (fderiv ℝ (route E X t) t.point v) := by
  let u := (A X ho).model g (point E t)
  have h := eq E X ho g (point E t)
  rw [show position E (point E t) = t.map t.point from select_eq E _ _] at h
  have e : read E X ho g ∘ t.map =ᶠ[𝓝 t.point] u ∘ route E X t :=
    ((t.smooth.continuousAt.tendsto.eventually h).and t.enters).mono fun _ a => a.1 a.2
  have hu := ((A X ho).models g (point E t)).1.differentiableAt.hasFDerivAt.restrictScalars ℝ
  rw [← starts E X ho t] at hu
  rw [e.fderiv_eq,(hu.comp _ (route_diff E X t).hasFDerivAt).fderiv,starts E X ho t]
  rfl

theorem take (i : I) (v : RealSpace n) :
    fderiv ℝ (read E X ho ((A X ho).xCoord i) ∘ t.map) t.point v = fderiv ℝ (route E X t) t.point v i := by
  have e : read E X ho ((A X ho).xCoord i) ∘ t.map =ᶠ[𝓝 t.point] (fun y => route E X t y i) := by
    filter_upwards [t.enters] with y hy
    obtain ⟨x,hx,eq⟩ := hy
    change read E X ho _ (t.map y) = q E X (t.map y) i
    change position E ⟨x,hx⟩ = t.map y at eq
    rw [← eq,at_position,q_eq E X ho]; rfl
  rw [e.fderiv_eq,fderiv_apply (route_diff E X t)]; rfl

theorem expand (v : Vec I) (d : Vec I →L[ℂ] ℂ) :
    (∑ i, v i * d (Pi.single i 1)) = d v := by
  have h := congrArg d ((Pi.basisFun ℂ I).sum_repr v)
  simpa only [Pi.basisFun_repr,Pi.basisFun_apply,map_sum,map_smul,smul_eq_mul] using h

theorem sampled : (directions X ho).Tangent ((reads E X ho).sample t (Cycles.frame n)) := by
  intro b
  funext j
  let v := Cycles.frame n j
  change (∑ i, fderiv ℝ (read E X ho ((A X ho).xCoord i) ∘ t.map) t.point v *
    (A X ho).deriv i b (point E t)) = fderiv ℝ (read E X ho b ∘ t.map) t.point v
  simp only [take,Domain.deriv]
  rw [tangent,expand]

def reading : Reading (directions X ho) (frame E).map U := ⟨_,reads E X ho,scalars E X ho,fun _ t => sampled E X ho t⟩
def integrate : Map (A X ho).complex (cochains E U) := (reading E X ho).map
end Analytic

end SharpPeriods.AlgebraicBundleStokes
