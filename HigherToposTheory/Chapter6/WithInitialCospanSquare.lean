module

public import HigherToposTheory.Chapter4.StrictKanLimitCones
public import HigherToposTheory.Chapter6.SquareShapeComparison
public import Mathlib.CategoryTheory.WithTerminal.Basic
import all HigherToposTheory.Chapter4.PushoutPasting
import all HigherToposTheory.Chapter6.SquareShapeCharts

/-! The ordinary cone on the walking cospan, in the coordinates of the Book's pullback square. -/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

open SimplicialObjectRestriction (FaceCospan)
open SquareShapeComparison

noncomputable section

/-- The four corners of the ordinary cone, in Book order: the apex, left leg, right leg and common
target go to `(0,0)`, `(1,0)`, `(0,1)` and `(1,1)` respectively. -/
@[expose] def withInitialCospanToSquare : WithInitial FaceCospan.{u} ⥤ SquarePoset.{u} :=
  let G : FaceCospan.{u} ⥤ SquarePoset.{u} := {
    obj j := ⟨(faceCospanToCospanPoset.obj j).down.val⟩
    map f := homOfLE (faceCospanPoint_le f.down) }
  WithInitial.lift (Z := ⟨(0, 0)⟩) G
    (fun _ ↦ homOfLE ⟨Fin.zero_le _, Fin.zero_le _⟩) (fun _ _ _ ↦ Subsingleton.elim _ _)

/-- The cone on the inclusion of the walking cospan into the category with initial object adjoined. -/
@[expose] def withInitialCospanCone : Cone (WithInitial.incl : FaceCospan.{u} ⥤ _) :=
  ⟨WithInitial.star, {
    app _ := WithInitial.starInitial.to _
    naturality _ _ _ := WithInitial.starInitial.hom_ext _ _ }⟩

set_option backward.isDefEq.respectTransparency false in
/-- The nerve of the ordinary cone followed by the corner functor is the Book's square chart. -/
@[reassoc]
theorem nerveLeftCone_withInitialCospanToSquare :
    nerveLeftCone withInitialCospanCone.{u} ≫ nerveMap withInitialCospanToSquare =
      faceSquareShapeIso.hom ≫ squareIsoNerve.hom := by
  apply nerve_poset_join_hom_ext
  · intro x
    have h :
        simplicialJoinInl (Δ[0] : SSet.{u}) (nerve FaceCospan.{u}) ≫
            faceSquareShapeIso.hom ≫ squareIsoNerve.hom =
          stdZeroIsoNerveDiscretePUnit.hom ≫
            nerveMap (Join.inclLeft (Discrete PUnit.{u + 1}) CospanPoset.{u}) ≫
            joinCospanNerveIsoSquare.hom := by
      dsimp only [faceSquareShapeIso, Iso.trans_hom, Functor.mapIso_hom]
      rw [Iso.prod_hom, Iso.refl_hom, Category.assoc, ← Category.assoc (simplicialJoinInl _ _),
        simplicialJoinInl_naturality, Category.id_comp, simplicialJoinInl_horn22LeftConeIsoSquare]
    refine Eq.trans ?_ (congrArg (fun f ↦ f.app (op ⦋0⦌) x) h).symm
    have hp :
        simplicialLeftConePoint.app _ ≫ nerveLeftCone withInitialCospanCone.{u} ≫
            nerveMap withInitialCospanToSquare =
          nervePoint WithInitial.star ≫ nerveMap withInitialCospanToSquare := by
      rw [← Category.assoc, simplicialLeftConePoint_nerveLeftCone]
      rfl
    refine (congrArg (fun f ↦ f.app (op ⦋0⦌) x) hp).trans ?_
    exact ComposableArrows.ext₀ rfl
  · intro y
    have h :
        simplicialJoinInr (Δ[0] : SSet.{u}) (nerve FaceCospan.{u}) ≫
            faceSquareShapeIso.hom ≫ squareIsoNerve.hom =
          nerveMap faceCospanToCospanPoset ≫
            nerveMap (Join.inclRight (Discrete PUnit.{u + 1}) CospanPoset.{u}) ≫
            joinCospanNerveIsoSquare.hom := by
      dsimp only [faceSquareShapeIso, Iso.trans_hom, Functor.mapIso_hom]
      rw [Iso.prod_hom, Iso.refl_hom, Category.assoc, ← Category.assoc (simplicialJoinInr _ _),
        simplicialJoinInr_naturality, Category.assoc, simplicialJoinInr_horn22LeftConeIsoSquare]
      dsimp only [nerveFaceCospanIsoHorn, Iso.trans_hom, Iso.symm_hom]
      rw [Category.assoc, Iso.inv_hom_id_assoc]
      rfl
    refine Eq.trans ?_ (congrArg (fun f ↦ f.app (op ⦋0⦌) y) h).symm
    have hd :
        simplicialLeftConeDiagram.app _ ≫ nerveLeftCone withInitialCospanCone.{u} ≫
            nerveMap withInitialCospanToSquare =
          nerveMap WithInitial.incl ≫ nerveMap withInitialCospanToSquare := by
      rw [← Category.assoc, simplicialLeftConeDiagram_nerveLeftCone]
    refine (congrArg (fun f ↦ f.app (op ⦋0⦌) y) hd).trans ?_
    exact ComposableArrows.ext₀ rfl

set_option backward.isDefEq.respectTransparency false in
/-- A diagram on the nerve of the square is a Book pullback square exactly when the associated
ordinary cone is a limit diagram. -/
theorem isLimitDiagram_withInitialCospanSquare_iff {Y : SSet.{u}}
    (σ : nerve SquarePoset.{u} ⟶ Y) :
    IsLimitDiagram (nerveLeftCone withInitialCospanCone ≫ nerveMap withInitialCospanToSquare ≫ σ) ↔
      IsPullbackSquare (squareIsoNerve.hom ≫ σ) := by
  rw [nerveLeftCone_withInitialCospanToSquare_assoc, isLimitDiagram_faceSquareShapeIso_iff]

end

end HigherToposTheory
