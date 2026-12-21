module

public import HigherToposTheory.Chapter3.EnrichedModel.PairHoms
public import HigherToposTheory.Chapter3.EnrichedModel.ElementTransform
public import HigherToposTheory.Chapter3.EnrichedModel.BaseWeakTests

@[expose] public section

open CategoryTheory Limits ConcreteCategory MonoidalCategory MorphismProperty HomotopicalAlgebra
open HigherToposTheory.EnrichedModel.FilteredEnrichedColimits

universe w u

namespace HigherToposTheory.EnrichedModel

noncomputable section

attribute [local instance] enrichedCategory

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]

abbrev EnrArrow := Arrow (Enr (V := V))

abbrev arrowPairs : EnrArrow (V := V) ⥤ Type w := Arrow.leftFunc ⋙ pairs

abbrev targetPairs : EnrArrow (V := V) ⥤ Type w := Arrow.rightFunc ⋙ pairs

def pairImage : arrowPairs (V := V) ⟶ targetPairs where
  app f := ↾fun p ↦ (f.hom.obj p.1, f.hom.obj p.2)
  naturality _ _ f := by
    ext p
    exact Prod.ext
      (congrArg (fun g ↦ EnrichedFunctor.obj g p.1) (Arrow.w f))
      (congrArg (fun g ↦ EnrichedFunctor.obj g p.2) (Arrow.w f))

abbrev arrowPairSource : (arrowPairs (V := V)).Elements ⥤ Pairs V :=
  elementTransform (F := Arrow.leftFunc) (𝟙 _)

abbrev arrowPairTarget : (arrowPairs (V := V)).Elements ⥤ Pairs V :=
  elementTransform (F := Arrow.rightFunc) pairImage

abbrev originalHomMap (a : (arrowPairs (V := V)).Elements) :
    (a.val.1 ⟶[V] a.val.2) ⟶ (a.obj.hom.obj a.val.1 ⟶[V] a.obj.hom.obj a.val.2) :=
  a.obj.hom.map a.val.1 a.val.2

set_option backward.isDefEq.respectTransparency false in
def homArrows : (arrowPairs (V := V)).Elements ⥤ Arrow V where
  obj a := Arrow.mk (originalHomMap a)
  map {a b} f := Arrow.homMk (pairHoms.map (arrowPairSource.map f))
    (pairHoms.map (arrowPairTarget.map f)) (by
      let l := arrowPairSource.map f
      let r := arrowPairTarget.map f
      let e₁ := congrArg Prod.fst l.map_val
      let e₂ := congrArg Prod.snd l.map_val
      let d₁ := congrArg Prod.fst r.map_val
      let d₂ := congrArg Prod.snd r.map_val
      change mapHom f.hom.left e₁ e₂ ≫ originalHomMap b =
        originalHomMap a ≫ mapHom f.hom.right d₁ d₂
      simp only [← mapHom_rfl b.obj.hom b.val.1 b.val.2,
        ← mapHom_rfl a.obj.hom a.val.1 a.val.2]
      exact (mapHom_comp rfl e₁ e₂ rfl rfl (congrArg b.obj.hom.obj e₁)
        (congrArg b.obj.hom.obj e₂)).trans
        (mapHom_comp (Arrow.w f.hom).symm rfl rfl d₁ d₂
          (congrArg b.obj.hom.obj e₁) (congrArg b.obj.hom.obj e₂)).symm)
  map_id a := Arrow.hom_ext _ _
    ((arrowPairSource ⋙ pairHoms).map_id a)
    ((arrowPairTarget ⋙ pairHoms).map_id a)
  map_comp f g := Arrow.hom_ext _ _
    ((arrowPairSource ⋙ pairHoms).map_comp f g)
    ((arrowPairTarget ⋙ pairHoms).map_comp f g)

variable [HasColimitsOfSize.{w,w} V]
  [HasColimitsOfSize.{w,w} (Enr (V := V))]
  [∀ v : V, PreservesColimitsOfSize.{w,w} (tensorLeft v)]
  [∀ v : V, PreservesColimitsOfSize.{w,w} (tensorRight v)]

set_option backward.isDefEq.respectTransparency false in
def homArrowsColimit {J : Type w} [SmallCategory J] [IsFiltered J]
    {D : J ⥤ EnrArrow (V := V)} {c : Cocone D} (hc : IsColimit c)
    (j : J) (p : (arrowPairs (V := V)).obj (D.obj j)) :
    IsColimit (homArrows.mapCocone (pointedTailCocone c p)) := by
  apply Comma.fstSndJointlyReflectColimit
  · let L : EnrArrow (V := V) ⥤ Enr (V := V) := Arrow.leftFunc
    exact isColimit_pointedTransform (F := L) (𝟙 _) c p pairHoms
      (pairHoms_colimit (isColimitOfPreserves L hc) j p.1 p.2)
  · let R : EnrArrow (V := V) ⥤ Enr (V := V) := Arrow.rightFunc
    exact isColimit_pointedTransform (F := R) pairImage c p pairHoms
      (pairHoms_colimit (isColimitOfPreserves R hc) j
        (pairImage.app (D.obj j) p).1 (pairImage.app (D.obj j) p).2)

variable {κ : Cardinal.{w}} [Fact κ.IsRegular]

theorem homTotal_accessible (T : Arrow V ⥤ Type w) [T.IsCardinalAccessible κ] :
    (total (homArrows (V := V) ⋙ T)).IsCardinalAccessible κ where
  preservesColimitOfShape J _ _ := by
    let : IsFiltered J := isFiltered_of_isCardinalFiltered J κ
    let := T.preservesColimitsOfShape_of_isCardinalAccessible κ J
    refine ⟨fun {D} ↦ ⟨fun {c} hc ↦ ⟨?_⟩⟩⟩
    exact isColimit_total c _ (isColimitOfPreserves arrowPairs hc)
      (fun j p ↦ by
        let := T.preservesColimitsOfShape_of_isCardinalAccessible κ (Under j)
        exact isColimitOfPreserves T (homArrowsColimit hc j p))

variable [ModelCategory V]
  (d : FunctorialFactorizationData (trivialCofibrations V) (fibrations V))

abbrev homTestSource (a : Arrow V) : EnrArrow (V := V) ⥤ Type w :=
  total (homArrows ⋙ rightFactor d ⋙ lifts a)

abbrev homTestTarget (a : Arrow V) : EnrArrow (V := V) ⥤ Type w :=
  total (homArrows ⋙ rightFactor d ⋙ squares a)

def homTest (a : Arrow V) : homTestSource d a ⟶ homTestTarget d a :=
  totalMap (Functor.whiskerLeft (homArrows ⋙ rightFactor d) (liftToSquare a))

omit [HasColimitsOfSize.{w,w} V] [HasColimitsOfSize.{w,w} (Enr (V := V))]
  [∀ v : V, PreservesColimitsOfSize.{w,w} (tensorLeft v)]
  [∀ v : V, PreservesColimitsOfSize.{w,w} (tensorRight v)] in
theorem homTests_iff (I : MorphismProperty V) (hI : I.rlp = trivialFibrations V)
    (f : EnrArrow (V := V)) :
    (∀ a : I.toSet, Function.Surjective ((homTest d a.val).app f)) ↔
      ∀ x y, WeakEquivalence (f.hom.map x y) := by
  have h (a : I.toSet) :
      Function.Surjective ((homTest d a.val).app f) ↔
      ∀ p : f.left × f.left, Function.Surjective
        ((liftToSquare a.val).app ((rightFactor d).obj (Arrow.mk (f.hom.map p.1 p.2)))) :=
    totalMap_surjective_iff _ _
  constructor
  · intro hf x y
    exact (weakEquivalence_iff_rightFactor_tests d I hI (Arrow.mk (f.hom.map x y))).2
      (fun a ↦ (h a).1 (hf a) (x,y))
  · intro hf a
    exact (h a).2 (fun p ↦
      (weakEquivalence_iff_rightFactor_tests d I hI (Arrow.mk (f.hom.map p.1 p.2))).1
        (hf p.1 p.2) a)

end

end HigherToposTheory.EnrichedModel
