module

public import PeriodFreeConnection.Derivative

@[expose] public section

/-!
# Comparison of generic vector fields in two bases
-/

noncomputable section

open Set Function Filter
open scoped Classical Topology

namespace SharpPeriods.FreeConnection

open CategoryTheory AlgebraicGeometry AlgebraicBundle
open scoped AlgebraicGeometry Schemes

variable {A : Type} [CommRing A] [Algebra ℂ A] {n r : ℕ}
  (D : Coframe.Coordinates ℂ A (Fin n)) (F : FormalConnection.Flat A (Fin r → A))

variable {L : Type} [Field L] [Algebra ℂ L] (p : FieldPoint (space A) L)

variable (g : A →ₐ[ℂ] L) {m : ℕ} (T : Lattice.Calculus L (Fin m))
  (hz : FieldPoint.ComplexLinear T) (hc : Spread.Commuting T)

/-- Pull the free module to a field and differentiate along its commuting vector fields. -/
def partials : Descent.Connection T (Fin r → L) where
  op i := (flat D F g (standard L r)).apply (FieldPoint.vectorField T hz i)
  product i := (flat D F g (standard L r)).leibniz (FieldPoint.vectorField T hz i)
  commute i j := (flat D F g (standard L r)).commutes _ _ (hc i j)

variable [Smooth (space A).hom]

def coordinates (r : ℕ) := (fieldFrame p r).equiv (standard L r) (.refl _)

theorem equivalent (i : Fin m) :
    Semiconj (coordinates p r) ((p.partials (model D F) T hz hc).op i)
      ((partials D F (Schemes.algebraMapOf p) T hz hc).op i) := by
  let δ := FieldPoint.vectorField T hz i
  let f := Schemes.algebraMapOf p
  let e := coordinates p r
  intro w
  have he := natural D F f (fieldFrame p r) δ (AlgHom.id ℂ L) (standard L r)
    e.toLinearMap.toAddMonoidHom (fun x y => map_smul e x y)
    (fun j => (fieldFrame p r).equiv_apply j (standard L r) (.refl _)) δ (fun _ => rfl) w
  rw [AlgHom.id_comp] at he
  change e (p.derivative (model D F) δ w) = (flat D F f (standard L r)).apply δ (e w)
  rw [operator_eq]
  exact he

variable {V W : Type} [AddCommGroup V] [Module L V] [AddCommGroup W] [Module L W]

omit [Algebra ℂ L] in
theorem transfer {G : Descent.Connection T V} {H : Descent.Connection T W} (e : V ≃ₗ[L] W)
    (h : ∀ i, Semiconj e (G.op i) (H.op i)) (hH : Mixed.Global H) : Mixed.Global G := by
  obtain ⟨t,E,R,hR,k⟩ := hH
  let Q := e.trans E
  have he (a) : e (Descent.vec Q a) = Descent.vec E a := e.apply_symm_apply _
  refine ⟨t,Q,R,hR,k.mono fun l hl hprime i => ?_⟩
  obtain ⟨d,hd⟩ := hl hprime i
  refine ⟨d,fun a b => ?_⟩
  change ∃ x ∈ R, E (e ((G.op i)^[l*d] (Descent.vec Q a))) b = l*x
  rw [(h i).iterate_right,he]
  exact hd a b

end SharpPeriods.FreeConnection
