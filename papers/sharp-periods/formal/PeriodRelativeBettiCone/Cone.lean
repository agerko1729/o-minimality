module

public import PeriodRelativeBettiComplex.Quasi

@[expose] public section

/-!
# Homological mapping cones
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent

open scoped BigOperators

namespace Map

variable {C D : Complex} (f : Map C D)

def delta : D.V × C.V →ₗ[ℂ] D.V × C.V where
  toFun x := (D.d x.1 + f x.2,-C.d x.2)
  map_add' _ _ := by ext <;> simp [add_add_add_comm];abel
  map_smul' _ _ := by ext <;> simp [smul_add]

abbrev cone : Complex where
  V := D.V × C.V
  grade k := (D.grade k).prod (C.grade (k-1))
  negative _ h := bot_unique fun _ hx => Prod.ext (D.neg_zero hx.1 h) (C.neg_zero hx.2 (by omega))
  d := f.delta
  lowers h := ⟨Submodule.add_mem _ (D.lowers h.1) (f.graded h.2),Submodule.neg_mem _ (C.lowers h.2)⟩
  square x := by
    change (D.d (D.d x.1 + f x.2) + f (-C.d x.2), -C.d (-C.d x.2)) = (0,0)
    simp [D.square,C.square,f.commutes]

theorem delta_fst (x : f.cone.V) : (f.delta x).1 = D.d x.1 + f x.2 := rfl
theorem delta_snd (x : f.cone.V) : (f.delta x).2 = -C.d x.2 := rfl

variable {f} {k : ℤ} {x : f.cone.V}

theorem cone_fst (h : x ∈ f.cone.cycles k) : D.d x.1 = -f x.2 :=
  eq_neg_of_add_eq_zero_left (congrArg Prod.fst h.2)

theorem cone_snd (h : x ∈ f.cone.cycles k) : x.2 ∈ C.cycles (k-1) :=
  ⟨h.1.2,neg_eq_zero.mp (congrArg Prod.snd h.2)⟩

theorem cone_cycle {x : D.V} {y : C.V} (hx : x ∈ D.grade k) (hy : y ∈ C.cycles (k-1))
    (hc : D.d x = -f y) : (x,y) ∈ f.cone.cycles k :=
  ⟨⟨hx,hy.1⟩,Prod.ext ((congrArg (· + f y) hc).trans (neg_add_cancel _)) (neg_eq_zero.mpr hy.2)⟩

theorem cone_bound (h : x.1 ∈ D.bounds k) (hy : x.2 = 0) : x ∈ f.cone.bounds k := by
  obtain ⟨z,hz,he⟩ := h
  exact ⟨(z,0),⟨hz,Submodule.zero_mem _⟩,Prod.ext (by simp [delta,he]) (by simp [delta,hy])⟩

end Map

variable {C D E F : Complex}

structure Square (f : Map C D) (g : Map E F) where
  a : Map C E
  b : Map D F
  law : ∀ x, b (f x) = g (a x)

namespace Square

variable {f : Map C D} {g : Map E F} (S : Square f g)

def map : Map f.cone g.cone where
  toLinear := S.b.toLinear.prodMap S.a.toLinear
  graded h := ⟨S.b.graded h.1,S.a.graded h.2⟩
  commutes x := by
    change (F.d (S.b x.1) + g (S.a x.2),-E.d (S.a x.2)) = (S.b (D.d x.1 + f x.2),S.a (-C.d x.2))
    simp [S.a.commutes,S.b.commutes,S.law]

theorem apply (x : f.cone.V) : S.map x = (S.b x.1,S.a x.2) := rfl

end Square

end SharpPeriods.Hyperdescent
