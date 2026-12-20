module

public import PeriodCurveAlgebraicity.Residues

@[expose] public section

/-!
# All regular functions restricted to a tame path share one algebraic parameter
-/

noncomputable section

namespace SharpPeriods.CurveAlgebraicity

open Set Function Filter
open SharpLN.LN AlgebraicBundleSheet Cycles Cycles.Chains Volumes Boxes Charts
open scoped BigOperators Classical Topology
open scoped AffineRings
set_option autoImplicit false

variable {A B:Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B] [IsDomain B]
  (E:Emb A) {σ:Simp (Pt A) 1} (q : σ∈tame (frame E).map 1) (f:(Delta 1 → ℂ) →ₐ[ℂ] B)

def functions (σ:Simp (Pt A) 1) : A →ₐ[ℂ] (Delta 1 → ℂ) := AlgHom.pi fun x => σ x

include q in
theorem coordinates (i:Fin E.number) : f (functions σ (E.gen i))∈values (f (lift parameter)) := by
  let W := values (f (lift parameter))
  let g (i:Fin (E.number+E.number)) := lift (fun x => E.store (σ x) i)
  have w (j) : f (g j)∈W := confined f parameter _ separates (component q j)
  have r : functions σ (E.gen i)=g (i.castAdd E.number)+g (i.natAdd E.number)*algebraMap ℂ _ Complex.I := by
    funext x
    change σ x (E.gen i)=((E.store (σ x) (i.castAdd E.number):ℝ):ℂ)+
      ((E.store (σ x) (i.natAdd E.number):ℝ):ℂ)*Complex.I
    simp only [AffineRings.Affine.store,AffineRings.encode,Fin.append_left,Fin.append_right,
      Function.comp_apply,Complex.re_add_im]
  rw [r,map_add,map_mul,f.commutes]
  exact W.add_mem (w _) (W.mul_mem (w _) (W.algebraMap_mem _))

include q in
theorem all_functions : (f.comp (functions σ)).range≤values (f (lift parameter)) := by
  let g := (f.comp (functions σ)).comp E.π
  let W := values (f (lift parameter))
  rintro _ ⟨a,rfl⟩
  obtain ⟨p,rfl⟩ := E.onto a
  change g p∈W
  induction p using MvPolynomial.induction_on with
  | C c => exact g.commutes c ▸ W.algebraMap_mem c
  | add _ _ u v => rw [map_add]; exact W.add_mem u v
  | mul_X _ i h => rw [map_mul];exact W.mul_mem h (coordinates E q f i)


end SharpPeriods.CurveAlgebraicity
