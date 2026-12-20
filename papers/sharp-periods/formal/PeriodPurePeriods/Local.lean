module

public import PeriodPurePeriods.Scalar

@[expose] public section

/-! # Imaginary periods and local holomorphic potentials on a smooth coframe. -/

noncomputable section

open Set Function Filter
open scoped Topology Classical
namespace SharpPeriods.PurePeriods
open AlgebraicBundleSheet
open AlgebraicBundleLine Cycles.Chains
open scoped AffineRings
open AlgebraicBundleForms AlgebraicBundleStokes
variable {R J : Type} [CommRing R] [Algebra ℂ R] [Fintype J]
    {E : Emb R} {X : Sheet ℂ R J} {U : Set (Pt R)}

def domain (X : Sheet ℂ R J) : Domain (Pt R) J := ⟨coords X,local_homeo X⟩

omit [Fintype J] in
theorem closed (w : Alt.Space J R) (h : Alt.delta X.frame.frame w=0) (i j : J) :
    (X.frame.frame i).op (w.val [j]) = (X.frame.frame j).op (w.val [i]) := by
  have e := congrArg (fun u : Alt.Space J R => u.val [i,j]) h
  change Cartan.exterior X.frame.frame w.val [i,j]=0 at e
  rw [Cartan.exterior_cons,Cartan.exterior_cons,Cartan.exterior_nil,sub_zero] at e
  exact sub_eq_zero.mp e

theorem holomorphic (w : Alt.Space J R) (h : Alt.delta X.frame.frame w=0) (x : Pt R) :
    ∃g : Vec J → ℂ, AnalyticAt ℂ g (coords X x) ∧
      ∀ᶠy in 𝓝 x, AnalyticAt ℂ g (coords X y) ∧ ∀i, PurePotential.D i g (coords X y)=y (w.val [i]) := by
  let A := region X isOpen_univ
  let f := fun i => algebraic X isOpen_univ (w.val [i])
  have a (i j : J) : A.partial' i (f j) = A.partial' j (f i) := by
    change ((region X _).field i).op (algebraic X _ _) = ((region X _).field j).op (algebraic X _ _)
    rw [derivative,derivative,closed w h]
  let incl : Pt R → ↥(univ : Set (Pt R)) := fun z => ⟨z,mem_univ _⟩
  have hc : Continuous incl := continuous_id.subtype_mk _
  obtain ⟨g,hg,h'⟩ := PurePotential.local_primitive A f a (incl x)
  exact ⟨g,hg,hc.continuousAt.eventually h'⟩

theorem exact_on (ho : IsOpen U) (w : Alt.Space J R) (hw : w.val ∈ Cartan.homogeneous J R 1)
    (g : Vec J → ℂ)
    (h : ∀y∈U, AnalyticAt ℂ g (coords X y) ∧ ∀i, PurePotential.D i g (coords X y)=y (w.val [i]))
    (σ : (kind E U).pick 1) :
    (ordinary E X U).send w 1 σ = g (coords X (σ.val (.single 1))) - g (coords X (σ.val (.single 0))) := by
  let A := region X ho
  let a : A.Scalar := ⟨g ∘ A.q,fun x => ⟨g,(h _ x.prop).1,EventuallyEq.rfl⟩⟩
  have e : Alt.delta A.field (scalar a) = (AlgebraicBundleSheet.analytic X ho).f w := by
    apply Subtype.ext
    funext v
    change (Alt.delta A.field (scalar a)).val v = algebraic X ho (w.val v)
    by_cases hv : v.length = 1
    · obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp hv
      rw [gradient]
      apply Subtype.ext
      funext y
      have b : A.Models a.val y g := ⟨(h _ y.prop).1,EventuallyEq.rfl⟩
      exact (A.partial_eq b i).trans ((h _ y.prop).2 i)
    · rw [homogeneous A.field a v hv, hw v hv,map_zero]
  have eq := analytic_eq E X ho w
  rw [←e] at eq
  exact (congrArg (fun v : (kind E U).Cochain => v 1 σ) eq.symm).trans
    (fundamental (hol E X ho) a σ)


theorem model (w : Alt.Space J R) (hw : w.val ∈ Cartan.homogeneous J R 1)
    (cw : Alt.delta X.frame.frame w=0) (u : Pt R → ℝ)
    (hu : ∀σ : (kind E univ).pick 1, ((ordinary E X univ).send w 1 σ).im =
      u (σ.val (.single 1))-u (σ.val (.single 0))) (x : Pt R) :
    PurePotential.Regular u x ∧ (IsLocalMax u x → ∀i,x (w.val [i])=0) := by
  obtain ⟨g,hg,p⟩ := holomorphic w cw x
  obtain ⟨U,hU,ho,hx⟩ := mem_nhds_iff.mp p
  have eq (σ : (kind E U).pick 1) :
      ((ordinary E X U).send w 1 σ).im = u (σ.val (.single 1))-u (σ.val (.single 0)) := by
    have a := restriction E X (subset_univ U) w
    exact (congrArg (fun v : (kind E U).Cochain => (v 1 σ).im) a.symm).trans
      (hu ⟨σ.val,fun _ => mem_univ _,σ.prop.2⟩)
  let f := fun y => u y - (g (coords X y)).im
  have e (σ : (kind E U).pick 1) : f (σ.val (.single 1))=f (σ.val (.single 0)) := by
    have a := eq σ
    rw [exact_on ho w hw g hU σ,Complex.sub_im] at a
    dsimp only [f]
    linarith
  have := PurePotential.paths (local_homeo X)
  have c := equal_near (frame E) U ((full E).open' ho) f e (ho.mem_nhds hx) (PurePotential.basis x)
  have a : PurePotential.Models (domain X) u x g := ⟨hg,c.mono fun y hy => by
    change u y-u x = (g (coords X y)).im-(g (coords X x)).im
    dsimp only [f] at hy
    linarith⟩
  exact ⟨a.regular, fun h i => ((hU hx).2 i).symm.trans ((a.max h).2 i)⟩

end SharpPeriods.PurePeriods
