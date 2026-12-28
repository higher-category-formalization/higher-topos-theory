module

public import HigherToposTheory.Foundations.SimplicialEilenbergMacLane
public import Mathlib.Data.ZMod.Basic

/-!
# Products of mod-two Eilenberg–MacLane complexes for the Wieland tower

We use tuples of normalized cocycles so that a simplex can be restricted to the
generators of low degree. The product itself needs no finiteness assumption.
-/

@[expose] public section

open CategoryTheory Limits Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

variable {ι : Type} (d : ι → ℕ)

/-- The generalized Eilenberg–MacLane space with one factor in degree `d i` for each `i`. -/
noncomputable def gem : SSet.{0} where
  obj k := ∀ i, (cocycles (ZMod 2) (d i) : SSet.{0}).obj k
  map θ := TypeCat.ofHom fun x i ↦ (cocycles (ZMod 2) (d i) : SSet.{0}).map θ (x i)

/-- The vertex given by the zero cocycle in every factor. -/
def gemPoint : (gem d) _⦋0⦌ := fun i ↦ zeroVertex (ZMod 2) (d i)

/-- Projection to the cocycle complex of the generator `i`. -/
noncomputable def gemProjection (i : ι) : gem d ⟶ (cocycles (ZMod 2) (d i) : SSet.{0}) where
  app _ := TypeCat.ofHom fun x ↦ x i

/-- Assemble maps to the individual cocycle complexes into a map to their product. -/
noncomputable def gemLift {X : SSet.{0}}
    (f : ∀ i, X ⟶ (cocycles (ZMod 2) (d i) : SSet.{0})) : X ⟶ gem d where
  app k := TypeCat.ofHom fun x i ↦ (f i).app k x
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun x ↦
    funext fun i ↦ (f i).naturality_apply θ x

@[simp]
theorem gemLift_projection {X : SSet.{0}}
    (f : ∀ i, X ⟶ (cocycles (ZMod 2) (d i) : SSet.{0})) (i : ι) :
    gemLift d f ≫ gemProjection d i = f i := rfl

/-- The coordinate projections exhibit `gem d` as the categorical product in simplicial sets. -/
noncomputable def gemIsLimit : IsLimit (Fan.mk (gem d) (gemProjection d)) :=
  Fan.IsLimit.mk _ (fun s ↦ gemLift d s.proj)
    (fun s i ↦ gemLift_projection d s.proj i) (fun _ g hg ↦ by
      apply NatTrans.ext
      funext k
      apply ConcreteCategory.hom_ext
      intro x
      funext i
      exact ConcreteCategory.congr_hom (congr_app (hg i) k) x)

end HigherToposTheory.WielandTower
