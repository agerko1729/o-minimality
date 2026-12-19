module

public import PeriodCriterion.Contact
public import SharpLN.ChartGeometry

@[expose] public section

/-!
# Sharp rank strata for any family with polynomially controlled contact models

The colored-patch argument from `SharpLN.ChartGeometry` works for
an arbitrary class of independent blocks. The only differential
input is a contact model of degree at most the charged format plus one.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Criterion

open scoped BigOperators

open SharpLN SharpLN.LN SharpLN.Filtration SharpLN.Presentation ContactModel Set

theorem rank_of_models {R : Blocks}
    (hs : ∀ {m b f d} {W H : Set (RealSpace m)}, BlockProduct R m W H b f d →
      Nonempty (ContactModel W H (f+1))) : RankStrata R id stratumPower := by
  classical
  intro n m F D S hS e
  have h := hS
  obtain ⟨hm,W,H,b,f,d,c,L,hp,_,hf,hd,_,hW,hL,he⟩ := h
  obtain ⟨P⟩ := hs hp
  let C := (D+F+1+2)^patchPower m
  let M := (D+2)^stratumPower F
  have hL' : Signs (L : Set (RealSpace m)) D := hL.mono (by omega)
  obtain ⟨a,ha,T,hT,hc⟩ := P.colored hW (hL'.mono (show D ≤ D+F+1 by omega)) (by omega) (by omega)
  have hi (i : Fin a) : (T i).source ⊆ L := hT.symm ▸ subset_iUnion (fun j => (T j).source) i
  obtain ⟨h₁,h₂⟩ := stratum_cost hm D
  have hs (i : Fin a) : ∃ Q : RankStratum R e F M, Q.carrier = (T i).source ∩ H := by
    obtain ⟨K,g,hK,hg,hg'⟩ := patch_support S L hS hL' he (T i) (hi i) h₁ h₂
    exact P.rank_stratum (T i) e ((hi i).trans hW) (hc i) hK hg hg'
  choose Q hQ using hs
  have h₃ : C ≤ M := (Nat.le_add_left C m).trans ((Nat.le_add_left _ D).trans h₁)
  refine ⟨Finset.univ.image Q,Finset.card_image_le.trans ?_,?_⟩
  · simpa only [Finset.card_univ,Fintype.card_fin] using ha.trans h₃
  · rw [he,hT]
    ext x
    constructor
    · rintro ⟨hx,hH⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion₂.mpr ⟨Q i,Finset.mem_image_of_mem _ (Finset.mem_univ i),by rw [hQ]; exact ⟨hi,hH⟩⟩
    · intro hx
      obtain ⟨Q',hQ',hx⟩ := mem_iUnion₂.mp hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hQ'
      rw [hQ] at hx
      exact ⟨mem_iUnion_of_mem i hx.1,hx.2⟩

theorem rank (C : Family) : RankStrata (ListBlocks C) id stratumPower :=
  rank_of_models model

end SharpPeriods.Criterion
