module

public import PeriodRelativeBettiCone.Span
public import PeriodRelativeBettiHyper.Exact
public import PeriodHypercover.Naturality
public import PeriodSchemes.Identification

@[expose] public section

/-!
# Relative singular comparison on complex points of scheme pairs
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent

open scoped BigOperators

open Set Topology CategoryTheory Schemes Hypercover
open scoped Schemes

namespace Coskeleton

variable {N : ℕ} {D E : Truncated N} (a : Hom E D)

abbrev final (D : Truncated N) := object D le_rfl

def map : (final E).Hom (final D) where
  app _ := ⟨a.toMatch,a.continuous_toMatch⟩
  natural _ _ _ := rfl

theorem read_map {n : ℕ} (hn : n ≤ N) (x : Point (E.X n)) :
    (map a).app n (original E le_rfl hn x) = original D le_rfl hn (along (a.app n hn) x) := by
  apply Subtype.ext
  funext j u
  change (x ≫ _) ≫ a.app _ _ = (x ≫ a.app n hn) ≫ _
  rw [Category.assoc,Category.assoc,a.natural]

abbrev top (X : Space) := TopCat.of (Point X)

def functor {X Y : Space} (g : X ⟶ Y) : C(top X,top Y) := ⟨along g,continuous_along g⟩

variable {X Y : Space} (i : Y ⟶ X) (u : X ≅ D.X 0) (v : Y ≅ E.X 0)
  (e : v.hom ≫ a.app 0 (Nat.zero_le N) = i ≫ u.hom)

def identify (u : X ≅ D.X 0) : (final D).X 0 ≃ₜ top X :=
  (original D le_rfl (Nat.zero_le N)).symm.trans (pointHomeo u).symm

def span : Span (map a) (functor i) where
  ambient := identify u
  marked := identify v
  square z := by
    let p := E.entry z.1 (Nat.zero_le N) OrderHom.id
    change (p ≫ a.app 0 _) ≫ u.inv = (p ≫ v.inv) ≫ i
    have h : a.app 0 (Nat.zero_le N) ≫ u.inv = v.inv ≫ i := by
      apply (cancel_epi v.hom).mp
      rw [← Category.assoc,e,Category.assoc,Iso.hom_inv_id,Category.comp_id,Iso.hom_inv_id_assoc]
    rw [Category.assoc,Category.assoc,h]

theorem computes (k : ℕ) (hi : IsEmbedding (along i)) (hd : D.Bounded) (he : E.Bounded)
    (cd : D.Covers) (ce : E.Covers) :
    Computes (range (along i)) k ((span a i u v e).project k)
      ((map a).cone.cycles k) ((map a).cone.bounds k) :=
  (span a i u v e).computes k hi (acyclic E he ce le_rfl) (acyclic D hd cd le_rfl)

end Coskeleton

end SharpPeriods.Hyperdescent
