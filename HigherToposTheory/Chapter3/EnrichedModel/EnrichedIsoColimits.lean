module

public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedIsoTests

@[expose] public section

open CategoryTheory Limits ConcreteCategory MonoidalCategory HomotopicalAlgebra MorphismProperty

universe w u

namespace HigherToposTheory.EnrichedModel

noncomputable section

attribute [local instance] enrichedCategory

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [ModelCategory V]
  [(weakEquivalences V).IsMonoidal]

variable [HasColimitsOfSize.{w,w} V]
  [∀ v : V, PreservesColimitsOfSize.{w,w} (tensorLeft v)]
  [∀ v : V, PreservesColimitsOfSize.{w,w} (tensorRight v)]
  {κ : Cardinal.{w}} [Fact κ.IsRegular]
  [(localizedPoints (𝟙_ V)).IsCardinalAccessible κ]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
def isoWitnesses_colimit {J : Type w} [SmallCategory J] [IsCardinalFiltered J κ]
    {D : J ⥤ Enr (V := V)} {c : Cocone D} (hc : IsColimit c)
    (j : J) (p : (pairs (V := V)).obj (D.obj j)) :
    IsColimit ((isoWitnesses (V := V)).mapCocone
      (pointedTailCocone (B := pairs (V := V)) (i := j) c p)) := by
  let : IsFiltered J := isFiltered_of_isCardinalFiltered J κ
  let : IsCardinalFiltered (Under j) κ := inferInstance
  let T := localizedPoints (𝟙_ V)
  let : PreservesColimitsOfShape (Under j) T :=
    T.preservesColimitsOfShape_of_isCardinalAccessible κ (Under j)
  have h (q : (pairs (V := V)).obj (D.obj j)) :
      IsColimit ((forwardPoints (V := V)).mapCocone
        (pointedTailCocone (B := pairs (V := V)) (i := j) c q)) :=
    isColimitOfPreserves T (pairHoms_colimit hc j q.1 q.2)
  have h' (α : pairs (V := V) ⟶ pairs) :
      IsColimit ((elementTransform (F := 𝟭 _) α ⋙ forwardPoints).mapCocone
        (pointedTailCocone (B := pairs (V := V)) (i := j) c p)) :=
    isColimit_pointedTransform (F := 𝟭 _) α c p forwardPoints (h (α.app (D.obj j) p))
  exact isColimit_testEqualities (composeCandidates (V := V) true) (identityCandidates true)
    (composeCandidates false) (identityCandidates false)
    (isColimit_testProduct (h p) (h' swapPair)) (h' (diagPair true)) (h' (diagPair false))

end

end HigherToposTheory.EnrichedModel
