module

public import PeriodHodgeWeights.Frames

@[expose] public section

/-!
# Parallel transport of the dual quotient lattice
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.HodgeWeights

open AlgebraicBundle GeometricPeriods MixedComparison Hodge
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S}
  (D : Image P) {x y : Schemes.Point S} {r : ℕ}

open RationalHodge
variable {W : Flag P} (hw : RationalFlat W) (γ : Path x y) (b : Fin r → Dual D.M x)

abbrev move := parallel D.F (.mk γ) ∘ b

theorem read_move (v : V P x) :
    read D (move D γ b) (fiber P γ 1 γ.target v) = read D b v := by
  funext i
  rw [reads,reads]
  let a := (D.dual x).symm (b i)
  let c : P.cycles y := chain P.space P.degree P.stable γ 1 γ.target a
  have he : D.dual y c = move D γ b i := by
    rw [D.travel γ (show P.Travels γ a c from (enters P.space P.degree P.stable γ 1 γ.target a).symm)]
    exact congrArg _ ((D.dual x).apply_symm_apply _)
  rw [← he,LinearEquiv.symm_apply_apply]
  exact evaluate P.space P.degree P.stable γ 1 γ.target a v

include hw in
theorem fits_move (h : Fits D W b) : Fits D W (move D γ b) := by
  let u := fiber P γ 1 γ.target
  have hm := transport P.space P.degree P.stable γ 1 γ.target
    (RelativeBetti.contracts_scheme S).joins (fun z => W z) hw.parallel
  have hl := lattice P γ 1 γ.target
  constructor
  · ext w
    obtain ⟨v,rfl⟩ := u.surjective w
    rw [LinearMap.mem_ker,read_move,← LinearMap.mem_ker,h.kernel]
    exact (hm v).symm
  · intro w
    obtain ⟨v,rfl⟩ := h.onto w
    exact ⟨u v,read_move ..⟩
  rw [← h.integers]
  ext w
  constructor
  · rintro ⟨s,hs,rfl⟩
    obtain ⟨v,rfl⟩ := u.surjective s
    exact ⟨v,(hl v).mp hs,(read_move ..).symm⟩
  rintro ⟨v,hv,rfl⟩
  exact ⟨u v,(hl v).mpr hv,read_move ..⟩

abbrev Available (W : Flag P) (r : ℕ) (x : Schemes.Point S) :=
  ∃ b : Fin r → Dual D.M x, Fits D W b

include hw γ in
theorem available_move : Available D W r x ↔ Available D W r y :=
  ⟨fun ⟨b,h⟩ => ⟨_,fits_move D hw γ b h⟩,fun ⟨b,h⟩ => ⟨_,fits_move D hw γ.symm b h⟩⟩

end SharpPeriods.HodgeWeights
