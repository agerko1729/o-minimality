module

public import PeriodSpecializationComparison.Exchange

@[expose] public section

/-!
# Strict intertwining of the specialized connections and all prescribed flags
-/

namespace SharpPeriods.SpecializationComparison

open Set Function SpecializationRelative SpecializationPiece CategoryTheory AlgebraicGeometry AlgebraicBundle GeometricPeriods HodgeBundles

set_option autoImplicit false

noncomputable section

/-!
## Agreement of both sides of a jump and the simultaneous filtrations
-/

section omgrid

open scoped AlgebraicGeometry
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {D E : Image P}
  {l : ℕ} {depth : Fin l → ℕ} (B : Bifiltered D.F depth) (T : Bifiltered E.F depth)
  (e : D.M ≅ E.M) (U : Op S)

def onJets := jets (MixedComparison.sections e U.val)

variable {U} {g : Op.ring U} (A : KM (D.F.affine U) g) (C : KM (E.F.affine U) g)

def onGrade (a : ℚ) : Piece A a ≃ₗ[Op.ring U] Piece C a :=
  letI := SpecializationSheaf.finite D.M U
  letI := SpecializationSheaf.finite E.M U
  iso A C a (MixedComparison.sections e U.val)

structure Graph : Prop where
  base : Horizontal (graph (D.F.affine U) g) (graph (E.F.affine U) g) (onJets e U).toLinearMap
  t : ∀ v,target _ g (onJets e U v) = onJets e U (target _ g v)
  derivative : ∀ v,up (Op.ring U) _ (onJets e U v) = onJets e U (up (Op.ring U) _ v)
  V : ∀ a,(A.V a).map (onJets e U).toLinearMap = C.V a
  above : ∀ a,(above A a).map (onJets e U).toLinearMap = above C a
  W : ∀ i,(SpecializationFlags.weight B U i).map (onJets e U).toLinearMap = SpecializationFlags.weight T U i
  F : ∀ p,(SpecializationFlags.order B U p).map (onJets e U).toLinearMap = SpecializationFlags.order T U p
  triple : ∀ a i p,(A.V a ⊓ SpecializationFlags.both B U i p).map (onJets e U).toLinearMap =
    C.V a ⊓ SpecializationFlags.both T U i p

theorem matched (h : GeometricComparison.IsComparison E D e) (hs : MixedComparison.Preserves B T e) :
    Graph B T e A C := by
  have _ := SpecializationSheaf.finite D.M U
  have _ := SpecializationSheaf.finite E.M U
  let J := onJets e U
  let q := MixedComparison.sections e U.val
  have v (a) : (A.V a).map J.toLinearMap = C.V a := (jumps q A C a).1
  have w (i) : (SpecializationFlags.weight B U i).map J.toLinearMap = SpecializationFlags.weight T U i :=
    flags q _ _ (fun _ => hs.W i U.val)
  have f (p) : (SpecializationFlags.order B U p).map J.toLinearMap = SpecializationFlags.order T U p :=
    flags q _ _ (fun _ => hs.G _ U.val)
  refine ⟨along_jet q.toLinearMap g (h.2.1 U),target_jet _ _,raise_jet _,v,fun a => (jumps q A C a).2,w,f,
    fun a i p => ?_⟩
  change (A.V a ⊓ SpecializationFlags.both B U i p).map J.toLinearMap = _
  rw [SpecializationFlags.both,Submodule.map_inf _ J.injective,Submodule.map_inf _ J.injective,v,w,f]
  rfl

end omgrid

/-!
## Strict intertwining of the specialized connections and all prescribed flags
-/

section omgrade

open scoped AlgebraicGeometry
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {D E : Image P}
  {l : ℕ} {depth : Fin l → ℕ} (B : Bifiltered D.F depth) (T : Bifiltered E.F depth)
  (e : D.M ≅ E.M) (U : Op S)
variable {U} {g : Op.ring U} (A : KM (D.F.affine U) g) (C : KM (E.F.affine U) g) (a : ℚ)
open SpecializationMonodromy (W H M)

structure Grade : Prop where
  base : Horizontal (connection A a) (connection C a) (onGrade e A C a).toLinearMap
  t : (X C a).comp (onGrade e A C a).toLinearMap = (onGrade e A C (a+1)).toLinearMap.comp (X A a)
  derivative : (SpecializationPiece.D C a).comp (onGrade e A C (a+1)).toLinearMap =
    (onGrade e A C a).toLinearMap.comp (SpecializationPiece.D A a)
  nil : (N C a).comp (onGrade e A C a).toLinearMap = (onGrade e A C a).toLinearMap.comp (N A a)
  weight : ∀ i,(W B A a i).map (onGrade e A C a).toLinearMap = W T C a i
  hodge : ∀ p,(H B A a p).map (onGrade e A C a).toLinearMap = H T C a p
  monodromy : ∀ c k,(M B A a c k).map (onGrade e A C a).toLinearMap = M T C a c k
  triple : ∀ i p c k,(W B A a i ⊓ H B A a p ⊓ M B A a c k).map (onGrade e A C a).toLinearMap =
    W T C a i ⊓ H T C a p ⊓ M T C a c k

theorem grade (h : Graph B T e A C) : Grade B T e A C a := by
  have _ := SpecializationSheaf.finite D.M U
  have _ := SpecializationSheaf.finite E.M U
  let J := onGrade e A C a
  let q := MixedComparison.sections e U.val
  have he : (N C a).comp J.toLinearMap = J.toLinearMap.comp (N A a) := n_natural A C a q.toLinearMap
  have w i : (W B A a i).map J.toLinearMap = W T C a i := induced_map q A C a (h.W i)
  have p j : (H B A a j).map J.toLinearMap = H T C a j := induced_map q A C a (h.F j)
  have m c k : (M B A a c k).map J.toLinearMap = M T C a c k := relative_iso J he w c k
  refine ⟨(SpecializationPiece.preserves A C a q.toLinearMap).horizontal h.base,x_natural A C a q.toLinearMap,
    d_natural A C a q.toLinearMap,he,w,p,m,fun i j c k => ?_⟩
  change (W B A a i ⊓ H B A a j ⊓ M B A a c k).map J.toLinearMap = _
  rw [Submodule.map_inf _ J.injective,Submodule.map_inf _ J.injective,w,p,m]

end omgrade

end
end SharpPeriods.SpecializationComparison
