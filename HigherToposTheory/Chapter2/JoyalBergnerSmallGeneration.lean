module

public import HigherToposTheory.Chapter2.JoyalBergnerComparison
import all HigherToposTheory.Chapter2.JoyalBergnerComparison
import all HigherToposTheory.Chapter1.AccessibleSurjectivitySubcategories
import all HigherToposTheory.Chapter1.AccessibleGeometricEquivalences
import all HigherToposTheory.Chapter1.SimplicialCategoryFilteredHoms
import HigherToposTheory.Chapter1.CoherentRealizationComponents
import HigherToposTheory.Chapter3.FiniteEquivalenceDetector
import HigherToposTheory.Chapter3.EnrichedModel.TotalTests
import Mathlib.CategoryTheory.Presentable.IsDiscrete

/-!
# Small generation of the Bergner weak equivalences

The homwise tests are indexed by actual object pairs in the source of a
simplicial functor. Keeping the pairs in the total sets of tests makes them
functorial even when a transition functor identifies objects. The tests for
essential surjectivity use the finite equivalence detector in the nerve of
the ordinary component category.

For a fixed arrow, the same tests in its slice are augmented by diagonal tests.
Their surjectivity forces injectivity on objects and simplices in the maps into
the fixed arrow. The domains of the diagonal tests are bounded by pairs of the
original probes on finitely presentable stages, uniformly in the fixed arrow.
The resulting presentations use a common regular cardinal.
-/

public section

open CategoryTheory Limits ConcreteCategory Opposite EnrichedCategory HomotopicalAlgebra MorphismProperty
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap homMap_comp)
open HigherToposTheory.SimplicialCategoryFilteredHoms
open scoped Simplicial

universe u v w

namespace HigherToposTheory.JoyalBergner

noncomputable section

open HigherToposTheory.EnrichedModel
  (total totalMap totalMap_surjective_iff pointedTail pointedTailCocone isColimit_total)

private abbrev ScatArrow := Arrow SmallSimplicialCategory.{u}

private def objectPairs : ScatArrow.{u} ⥤ Type u where
  obj A := A.left × A.left
  map f := ↾fun x ↦ (f.left.obj x.1, f.left.obj x.2)
  map_id _ := rfl
  map_comp _ _ := rfl

set_option backward.isDefEq.respectTransparency false in
private instance : PreservesFilteredColimitsOfSize.{u,u} objectPairs.{u} where
  preserves_filtered_colimits J _ _ := by
    let O : ScatArrow.{u} ⥤ Type u := Arrow.leftFunc ⋙ simplicialCategoryObjects
    let := preservesColimitsOfShape_objects (J := J)
    refine ⟨fun {D} ↦ ⟨fun {c} hc ↦ ⟨?_⟩⟩⟩
    let hO := isColimitOfPreserves O hc
    apply Types.FilteredColimit.isColimitOf'
    · rintro ⟨a, b⟩
      obtain ⟨j, x, y, hx, hy⟩ := Types.FilteredColimit.jointly_surjective_of_isColimit₂ hO a b
      exact ⟨j, (x, y), Prod.ext hx.symm hy.symm⟩
    · rintro i ⟨a, b⟩ ⟨a', b'⟩ h
      obtain ⟨j, f, hf⟩ := (Types.FilteredColimit.isColimit_eq_iff' hO a a').1 (congrArg Prod.fst h)
      have hb : O.map (c.ι.app j) (O.map (D.map f) b) =
          O.map (c.ι.app j) (O.map (D.map f) b') := by
        have hb' : O.map (c.ι.app i) b = O.map (c.ι.app i) b' := congrArg Prod.snd h
        have hcomp := congr_hom ((O.map_comp _ _).symm.trans (congrArg O.map (c.w f)))
        exact (hcomp b).trans (hb'.trans (hcomp b').symm)
      obtain ⟨k, g, hg⟩ := (Types.FilteredColimit.isColimit_eq_iff' hO _ _).1 hb
      change O.map (D.map f) a = O.map (D.map f) a' at hf
      change O.map (D.map g) (O.map (D.map f) b) = O.map (D.map g) (O.map (D.map f) b') at hg
      refine ⟨k, f ≫ g, Prod.ext ?_ ?_⟩
      · change O.map (D.map (f ≫ g)) a = O.map (D.map (f ≫ g)) a'
        simpa only [Functor.map_comp, ConcreteCategory.comp_apply] using congrArg (O.map (D.map g)) hf
      · change O.map (D.map (f ≫ g)) b = O.map (D.map (f ≫ g)) b'
        simpa only [Functor.map_comp, ConcreteCategory.comp_apply] using hg

private abbrev pairHom (A : objectPairs.{u}.Elements) :
    (A.val.1 ⟶[SSet.{u}] A.val.2) ⟶ (A.obj.hom.obj A.val.1 ⟶[SSet.{u}] A.obj.hom.obj A.val.2) :=
  A.obj.hom.map _ _

private theorem left_obj_eq {A B : objectPairs.{u}.Elements} (f : A ⟶ B) :
    f.hom.left.obj A.val.1 = B.val.1 ∧ f.hom.left.obj A.val.2 = B.val.2 :=
  ⟨congrArg Prod.fst f.map_val, congrArg Prod.snd f.map_val⟩

private theorem right_obj_eq {A B : objectPairs.{u}.Elements} (f : A ⟶ B) (x : A.obj.left)
    {y : B.obj.left} (h : f.hom.left.obj x = y) :
    f.hom.right.obj (A.obj.hom.obj x) = B.obj.hom.obj y :=
  (congrArg (fun p : A.obj.left ⟶ B.obj.right ↦ p.obj x) (Arrow.w f.hom).symm).trans
    (congrArg B.obj.hom.obj h)

set_option backward.isDefEq.respectTransparency false in
private def homArrows : objectPairs.{u}.Elements ⥤ Arrow SSet.{u} where
  obj A := Arrow.mk (pairHom A)
  map {A B} f :=
    Arrow.homMk
      (homMap f.hom.left (left_obj_eq f).1 (left_obj_eq f).2)
      (homMap f.hom.right (right_obj_eq f _ (left_obj_eq f).1) (right_obj_eq f _ (left_obj_eq f).2))
      (by
        have h₁ := homMap_comp (Arrow.w f.hom).symm rfl rfl
          (right_obj_eq f _ (left_obj_eq f).1) (right_obj_eq f _ (left_obj_eq f).2)
          (congrArg B.obj.hom.obj (left_obj_eq f).1) (congrArg B.obj.hom.obj (left_obj_eq f).2)
        have h₂ := homMap_comp rfl (left_obj_eq f).1 (left_obj_eq f).2 rfl rfl
          (congrArg B.obj.hom.obj (left_obj_eq f).1) (congrArg B.obj.hom.obj (left_obj_eq f).2)
        change homMap f.hom.left _ _ ≫ pairHom B = pairHom A ≫ homMap f.hom.right _ _
        calc
          _ = homMap f.hom.left (left_obj_eq f).1 (left_obj_eq f).2 ≫
              homMap B.obj.hom (a := B.val.1) (b := B.val.2) rfl rfl :=
            congrArg (_ ≫ ·) (Category.comp_id _).symm
          _ = homMap A.obj.hom (a := A.val.1) (b := A.val.2) rfl rfl ≫
              homMap f.hom.right (right_obj_eq f _ (left_obj_eq f).1)
                (right_obj_eq f _ (left_obj_eq f).2) := h₂.trans h₁.symm
          _ = _ := congrArg (· ≫ _) (Category.comp_id _))
  map_id A := Arrow.hom_ext _ _ (by exact Category.comp_id _) (by exact Category.comp_id _)
  map_comp f g := Arrow.hom_ext _ _
    (homMap_comp rfl (left_obj_eq f).1 (left_obj_eq f).2 (left_obj_eq g).1 (left_obj_eq g).2
      (left_obj_eq (f ≫ g)).1 (left_obj_eq (f ≫ g)).2).symm
    (homMap_comp rfl (right_obj_eq f _ (left_obj_eq f).1) (right_obj_eq f _ (left_obj_eq f).2)
      (right_obj_eq g _ (left_obj_eq g).1) (right_obj_eq g _ (left_obj_eq g).2)
      (right_obj_eq (f ≫ g) _ (left_obj_eq (f ≫ g)).1)
      (right_obj_eq (f ≫ g) _ (left_obj_eq (f ≫ g)).2)).symm

private theorem homMap_change_pair {A B : SmallSimplicialCategory.{u}} (f : A ⟶ B)
    {x y x' y' : A} {a b a' b' : B} (hx : x = x') (hy : y = y')
    (ha : a = a') (hb : b = b') (h₁ : f.obj x = a) (h₂ : f.obj y = b)
    (h₁' : f.obj x' = a') (h₂' : f.obj y' = b') :
    homMap f h₁ h₂ ≫ eqToHom (congrArg₂ (EnrichedCategory.Hom (V := SSet.{u})) ha hb) =
      eqToHom (congrArg₂ (EnrichedCategory.Hom (V := SSet.{u})) hx hy) ≫ homMap f h₁' h₂' := by
  subst x' y' a' b'
  simp

variable {J : Type u} [SmallCategory J] [IsFiltered J]
  {D : J ⥤ Arrow SmallSimplicialCategory.{u}} {c : Cocone D}

set_option backward.isDefEq.respectTransparency false in
private def isColimit_homArrows (hc : IsColimit c)
    (i : J) (b : objectPairs.obj (D.obj i)) :
    IsColimit (homArrows.mapCocone (pointedTailCocone (B := objectPairs) c b)) := by
  let F := D ⋙ Arrow.leftFunc
  let G := D ⋙ Arrow.rightFunc
  let η := Functor.whiskerLeft D Arrow.leftToRight
  let S := Arrow.leftFunc.mapCocone c
  let T := Arrow.rightFunc.mapCocone c
  let hS := isColimitOfPreserves Arrow.leftFunc hc
  let hT := isColimitOfPreserves Arrow.rightFunc hc
  apply Comma.fstSndJointlyReflectColimit
  · change IsColimit (tailHomCocone S b.1 b.2)
    exact isColimitTailHomCocone S hS b.1 b.2
  · let a : G.obj i := (η.app i).obj b.1
    let d : G.obj i := (η.app i).obj b.2
    let e := tailObject_naturality η b.1
    let e' := tailObject_naturality η b.2
    let p : (pointedTail (B := objectPairs) b ⋙ homArrows ⋙ Arrow.rightFunc) ≅ tailHoms (F := G) a d :=
      NatIso.ofComponents (fun j ↦ by
        change ((η.app j.right).obj (tailObject (F := F) b.1 j) ⟶[SSet.{u}]
          (η.app j.right).obj (tailObject (F := F) b.2 j)) ≅
          (tailObject (F := G) a j ⟶[SSet.{u}] tailObject (F := G) d j)
        exact eqToIso (congrArg₂ (EnrichedCategory.Hom (V := SSet.{u})) (e j) (e' j))) (by
          intro j k f
          let g := (pointedTail (B := objectPairs) b).map f
          exact homMap_change_pair (G.map f.right) (e j) (e' j) (e k) (e' k)
            (right_obj_eq g _ (left_obj_eq g).1) (right_obj_eq g _ (left_obj_eq g).2)
            (tailObject_map a f) (tailObject_map d f))
    let q : (c.pt.hom.obj ((S.ι.app i).obj b.1) ⟶[SSet.{u}] c.pt.hom.obj ((S.ι.app i).obj b.2)) ≅
        ((T.ι.app i).obj a ⟶[SSet.{u}] (T.ι.app i).obj d) :=
      eqToIso (congrArg₂ (EnrichedCategory.Hom (V := SSet.{u}))
        (congrArg (fun m : F.obj i ⟶ c.pt.right ↦ m.obj b.1) (Arrow.w (c.ι.app i)))
        (congrArg (fun m : F.obj i ⟶ c.pt.right ↦ m.obj b.2) (Arrow.w (c.ι.app i))))
    let s := Arrow.rightFunc.mapCocone (homArrows.mapCocone (pointedTailCocone (B := objectPairs) c b))
    let t := tailHomCocone T a d
    refine (IsColimit.equivOfNatIsoOfIso p s t (Cocone.ext (by exact q) (fun j ↦ ?_))).symm
      (isColimitTailHomCocone T hT a d)
    change (p.app j).inv ≫ s.ι.app j ≫ q.hom = t.ι.app j
    rw [Iso.inv_comp_eq]
    let g := (pointedTailCocone (B := objectPairs) c b).ι.app j
    exact homMap_change_pair (T.ι.app j.right) (e j) (e' j)
      (congrArg (fun m : F.obj i ⟶ c.pt.right ↦ m.obj b.1) (Arrow.w (c.ι.app i)))
      (congrArg (fun m : F.obj i ⟶ c.pt.right ↦ m.obj b.2) (Arrow.w (c.ι.app i)))
      (right_obj_eq g _ (left_obj_eq g).1) (right_obj_eq g _ (left_obj_eq g).2)
      (tailObject_ι T a j) (tailObject_ι T d j)

private abbrev homLifts (n : ℕ) : objectPairs.{u}.Elements ⥤ Type u :=
  homArrows ⋙ kanRightFactor ⋙ boundaryLifts n

private abbrev homSquares (n : ℕ) : objectPairs.{u}.Elements ⥤ Type u :=
  homArrows ⋙ kanRightFactor ⋙ boundarySquares n

private def homLiftsToSquares (n : ℕ) : homLifts.{u} n ⟶ homSquares n :=
  Functor.whiskerLeft (homArrows ⋙ kanRightFactor) (boundaryLiftToSquare n)

private theorem homTests_iff (A : ScatArrow.{u}) :
    (∀ n, Function.Surjective ((totalMap (homLiftsToSquares n)).app A)) ↔
      ∀ x y : A.left, simplicialGeometricWeakEquivalences (A.hom.map x y) := by
  have test (b : objectPairs.obj A) :
      (∀ n, Function.Surjective ((homLiftsToSquares n).app (objectPairs.elementsMk A b))) ↔
        simplicialGeometricWeakEquivalences (A.hom.map b.1 b.2) := by
    let B := Arrow.mk (A.hom.map b.1 b.2)
    change _ ↔ simplicialGeometricWeakEquivalences B.hom
    rw [geometricWeakEquivalence_iff_kanRightFactor_rlp, SSet.rlp_monomorphisms]
    refine ⟨fun h _ _ _ ⟨n⟩ ↦ ?_, fun h n ↦ ?_⟩
    · exact (boundaryLiftToSquare_surjective_iff n _).1 (h n)
    · exact (boundaryLiftToSquare_surjective_iff n _).2 (h _ ⟨n⟩)
  simp only [totalMap_surjective_iff]
  exact ⟨fun h x y ↦ (test (x, y)).1 (fun n ↦ h n (x, y)),
    fun h n b ↦ (test b).2 (h b.1 b.2) n⟩

private instance (n : ℕ) : PreservesFilteredColimitsOfSize.{u,u} (total (homLifts.{u} n)) where
  preserves_filtered_colimits J _ _ := by
    let P := coyoneda.obj (op (SSet.stdSimplex.obj (SimplexCategory.mk n) : SSet.{u}))
    let : PreservesFilteredColimitsOfSize.{u,u} P :=
      (isFinitelyPresentable_iff_preservesFilteredColimitsOfSize
        (X := (SSet.stdSimplex.obj (SimplexCategory.mk n) : SSet.{u}))).1 inferInstance
    let : PreservesColimitsOfShape J (Arrow.leftFunc ⋙ P : Arrow SSet.{u} ⥤ Type u) :=
      inferInstance
    refine ⟨fun {D} ↦ ⟨fun {c} hc ↦ ⟨isColimit_total c _ (isColimitOfPreserves objectPairs hc)
      (fun i b ↦ ?_)⟩⟩⟩
    exact isColimitOfPreserves (kanRightFactor ⋙ Arrow.leftFunc ⋙ P) (isColimit_homArrows hc i b)

private instance (n : ℕ) : PreservesFilteredColimitsOfSize.{u,u} (total (homSquares.{u} n)) where
  preserves_filtered_colimits J _ _ := by
    let : PreservesFilteredColimitsOfSize.{u,u} (boundarySquares.{u} n) :=
      (isFinitelyPresentable_iff_preservesFilteredColimitsOfSize
        (X := boundarySquare n)).1 inferInstance
    refine ⟨fun {D} ↦ ⟨fun {c} hc ↦ ⟨isColimit_total c _ (isColimitOfPreserves objectPairs hc)
      (fun i b ↦ ?_)⟩⟩⟩
    exact isColimitOfPreserves (kanRightFactor ⋙ boundarySquares n) (isColimit_homArrows hc i b)

section MatchingTests

variable {C : Type v} [Category.{w} C] {F G O : C ⥤ Type u} (α : F ⟶ O) (β : G ⟶ O)

private def matching : C ⥤ Type u where
  obj X := {p : F.obj X × G.obj X // α.app X p.1 = β.app X p.2}
  map f := ↾fun p ↦ ⟨(F.map f p.val.1, G.map f p.val.2), by
    change α.app _ (F.map f p.val.1) = β.app _ (G.map f p.val.2)
    rw [α.naturality_apply, β.naturality_apply, p.property]⟩
  map_id X := by
    apply ConcreteCategory.hom_ext
    intro p
    exact Subtype.ext (Prod.ext (by simp) (by simp))
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro p
    exact Subtype.ext (Prod.ext (by simp) (by simp))

set_option backward.isDefEq.respectTransparency false in
private instance [PreservesFilteredColimitsOfSize.{u,u} F]
    [PreservesFilteredColimitsOfSize.{u,u} G] [PreservesFilteredColimitsOfSize.{u,u} O] :
    PreservesFilteredColimitsOfSize.{u,u} (matching α β) where
  preserves_filtered_colimits J _ _ := by
    refine ⟨fun {D} ↦ ⟨fun {c} hc ↦ ⟨?_⟩⟩⟩
    let hF := isColimitOfPreserves F hc
    let hG := isColimitOfPreserves G hc
    let hO := isColimitOfPreserves O hc
    apply Types.FilteredColimit.isColimitOf
    · rintro ⟨⟨x, y⟩, h⟩
      obtain ⟨i, a, rfl⟩ := Types.jointly_surjective_of_isColimit hF x
      obtain ⟨j, b, rfl⟩ := Types.jointly_surjective_of_isColimit hG y
      have h' : O.map (c.ι.app i) (α.app (D.obj i) a) =
          O.map (c.ι.app j) (β.app (D.obj j) b) :=
        (α.naturality_apply _ _).symm.trans (h.trans (β.naturality_apply _ _))
      obtain ⟨k, f, g, e⟩ := (Types.FilteredColimit.isColimit_eq_iff (D ⋙ O) hO).1 h'
      have e' : α.app (D.obj k) (F.map (D.map f) a) =
          β.app (D.obj k) (G.map (D.map g) b) :=
        (α.naturality_apply _ _).trans (e.trans (β.naturality_apply _ _).symm)
      refine ⟨k, ⟨(F.map (D.map f) a, G.map (D.map g) b), e'⟩, Subtype.ext (Prod.ext ?_ ?_)⟩
      · exact (congr_hom ((F.map_comp _ _).symm.trans (congrArg F.map (c.w f))) a).symm
      · exact (congr_hom ((G.map_comp _ _).symm.trans (congrArg G.map (c.w g))) b).symm
    · intro i j x y h
      obtain ⟨k, f, g, e⟩ := (Types.FilteredColimit.isColimit_eq_iff (D ⋙ F) hF).1
        (congrArg (Prod.fst ∘ Subtype.val) h)
      have hg (l : J) (a : l ⟶ k) (z : G.obj (D.obj l)) :
          G.map (c.ι.app k) (G.map (D.map a) z) = G.map (c.ι.app l) z :=
        congr_hom ((G.map_comp _ _).symm.trans (congrArg G.map (c.w a))) z
      have h' : G.map (c.ι.app k) (G.map (D.map f) x.val.2) =
          G.map (c.ι.app k) (G.map (D.map g) y.val.2) :=
        (hg i f _).trans ((congrArg (Prod.snd ∘ Subtype.val) h).trans (hg j g _).symm)
      obtain ⟨l, q, eq⟩ := (Types.FilteredColimit.isColimit_eq_iff' hG _ _).1 h'
      change F.map (D.map f) x.val.1 = F.map (D.map g) y.val.1 at e
      change G.map (D.map q) (G.map (D.map f) x.val.2) =
        G.map (D.map q) (G.map (D.map g) y.val.2) at eq
      refine ⟨l, f ≫ q, g ≫ q, Subtype.ext (Prod.ext ?_ ?_)⟩
      · change F.map (D.map (f ≫ q)) x.val.1 = F.map (D.map (g ≫ q)) y.val.1
        simpa only [Functor.map_comp, ConcreteCategory.comp_apply] using
          congrArg (F.map (D.map q)) e
      · change G.map (D.map (f ≫ q)) x.val.2 = G.map (D.map (g ≫ q)) y.val.2
        simpa only [Functor.map_comp, ConcreteCategory.comp_apply] using eq

end MatchingTests

open FiniteEquivalenceDetector SimplicialComponents

private abbrev sourceObjects : ScatArrow.{u} ⥤ Type u :=
  Arrow.leftFunc ⋙ simplicialCategoryObjects

private abbrev targetObjects : ScatArrow.{u} ⥤ Type u :=
  Arrow.rightFunc ⋙ simplicialCategoryObjects

private abbrev componentNerve : ScatArrow.{u} ⥤ SSet.{u} :=
  Arrow.rightFunc ⋙ simplicialComponentFunctor ⋙ nerveFunctor

private abbrev componentPaths : ScatArrow.{u} ⥤ Type u :=
  componentNerve ⋙ coyoneda.obj (op shape.{u})

private instance : PreservesFilteredColimitsOfSize.{u,u} sourceObjects.{u} where
  preserves_filtered_colimits J _ _ := by
    let := preservesColimitsOfShape_objects (J := J)
    change PreservesColimitsOfShape J (Arrow.leftFunc ⋙ simplicialCategoryObjects)
    infer_instance

private instance : PreservesFilteredColimitsOfSize.{u,u} targetObjects.{u} where
  preserves_filtered_colimits J _ _ := by
    let := preservesColimitsOfShape_objects (J := J)
    change PreservesColimitsOfShape J (Arrow.rightFunc ⋙ simplicialCategoryObjects)
    infer_instance

private instance : PreservesFilteredColimitsOfSize.{u,u} componentPaths.{u} where
  preserves_filtered_colimits J _ _ := by
    let := preservesColimitsOfShape_ordinaryNerve (J := J)
    let : PreservesFilteredColimitsOfSize.{u,u} (coyoneda.obj (op shape.{u})) :=
      (isFinitelyPresentable_iff_preservesFilteredColimitsOfSize (X := shape.{u})).1 inferInstance
    change PreservesColimitsOfShape J
      (Arrow.rightFunc ⋙ simplicialComponentFunctor ⋙ nerveFunctor ⋙ coyoneda.obj (op shape.{u}))
    infer_instance

private abbrev imageObjects : sourceObjects.{u} ⟶ targetObjects :=
  Functor.whiskerRight Arrow.leftToRight simplicialCategoryObjects

private abbrev componentEdge {A : ScatArrow.{u}} (g : componentPaths.obj A) :
    ComposableArrows (ComponentCategory.{u} A.right) 1 :=
  SSet.yonedaEquiv (edge ≫ g)

private def componentPathSource : componentPaths.{u} ⟶ targetObjects where
  app _ := ↾fun g ↦ (componentEdge g).left
  naturality A B f := by
    apply ConcreteCategory.hom_ext
    intro g
    change (SSet.yonedaEquiv (edge ≫ (g ≫ componentNerve.map f))).left =
      (componentFunctor f.right).obj (componentEdge g).left
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
    rfl

private def componentPathTarget : componentPaths.{u} ⟶ targetObjects where
  app _ := ↾fun g ↦ (componentEdge g).right
  naturality A B f := by
    apply ConcreteCategory.hom_ext
    intro g
    change (SSet.yonedaEquiv (edge ≫ (g ≫ componentNerve.map f))).right =
      (componentFunctor f.right).obj (componentEdge g).right
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
    rfl

private def essSurjWitnesses : matching imageObjects.{u} componentPathSource ⟶ targetObjects where
  app A := ↾fun p ↦ componentPathTarget.app A p.val.2
  naturality A B f := by
    apply ConcreteCategory.hom_ext
    intro p
    exact congr_hom (componentPathTarget.naturality f) p.val.2

private def isoOfComponentPath {A : ScatArrow.{u}} (g : componentPaths.obj A) :
    (componentEdge g).left ≅ (componentEdge g).right := by
  let e := (SSet.Edge.mk' (SSet.yonedaEquiv edge.{u})).map g
  let h := edgeInvStruct.map g
  have he : e.edge = componentEdge g := (SSet.yonedaEquiv_comp _ _).symm
  let iso : nerveEquiv _ ≅ nerveEquiv _ :=
    { hom := nerve.homEquiv e
      inv := nerve.homEquiv h.inv
      hom_inv_id := (nerve.homEquiv_comp h.homInvId).trans (nerve.homEquiv_id _)
      inv_hom_id := (nerve.homEquiv_comp h.invHomId).trans (nerve.homEquiv_id _) }
  exact eqToIso ((congrArg ComposableArrows.left he).symm.trans (nerve.left_edge e)) ≪≫
    iso ≪≫ eqToIso ((nerve.right_edge e).symm.trans (congrArg ComposableArrows.right he))

set_option backward.isDefEq.respectTransparency false in
private theorem essSurjTest_iff (A : ScatArrow.{u}) :
    Function.Surjective (essSurjWitnesses.app A) ↔ (componentFunctor A.hom).EssSurj := by
  constructor
  · intro h
    refine ⟨fun y ↦ ?_⟩
    obtain ⟨⟨⟨x, g⟩, hg⟩, hy⟩ := h y
    exact ⟨x, ⟨eqToIso hg ≪≫ isoOfComponentPath g ≪≫ eqToIso hy⟩⟩
  · intro h y
    obtain ⟨x, ⟨e⟩⟩ := h.mem_essImage y
    let E : WalkingIso.{u} ⥤ ComponentCategory.{u} A.right := WalkingIso.fromIso e
    let f : SSet.coherentIso.{u} ⟶ componentNerve.obj A := by
      change nerve WalkingIso.{u} ⟶ nerve (ComponentCategory.{u} A.right)
      exact { app _ := ↾fun s ↦ (E.mapComposableArrows _).obj s }
    let g : componentPaths.obj A := toCoherentIso ≫ f
    have hg : componentEdge g = ComposableArrows.mk₁ e.hom := by
      change SSet.yonedaEquiv (edge ≫ toCoherentIso ≫ f) =
        ComposableArrows.mk₁ e.hom
      rw [edge_toCoherentIso_assoc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      change (E.mapComposableArrows 1).obj (ComposableArrows.mk₁ WalkingIso.iso.hom) =
        ComposableArrows.mk₁ e.hom
      exact ComposableArrows.ext₁ rfl rfl (by
        change E.map WalkingIso.iso.hom = eqToHom rfl ≫ e.hom ≫ eqToHom rfl
        simp only [E, WalkingIso.fromIso_hom, eqToHom_refl, Category.id_comp, Category.comp_id])
    exact ⟨⟨(x, g), (congrArg ComposableArrows.left hg).symm⟩,
      congrArg ComposableArrows.right hg⟩

private def testSources (t : Option ℕ) : ScatArrow.{u} ⥤ Type u :=
  match t with
  | .none => matching imageObjects componentPathSource
  | .some n => total (homLifts n)

private def testTargets (t : Option ℕ) : ScatArrow.{u} ⥤ Type u :=
  match t with
  | .none => targetObjects
  | .some n => total (homSquares n)

private def testMaps (t : Option ℕ) : testSources.{u} t ⟶ testTargets t :=
  match t with
  | .none => essSurjWitnesses
  | .some n => totalMap (homLiftsToSquares n)

private instance (t : Option ℕ) : PreservesFilteredColimitsOfSize.{u,u} (testSources.{u} t) := by
  cases t <;> (unfold testSources; infer_instance)

private instance (t : Option ℕ) : PreservesFilteredColimitsOfSize.{u,u} (testTargets.{u} t) := by
  cases t <;> (unfold testTargets; infer_instance)

attribute [local instance] Cardinal.fact_isRegular_aleph0

section EmbeddedSubarrows

open Cardinal.SharplyLT

private abbrev Probe := Bool × Option SimplexCategory

private def probe (t : Probe) : ScatArrow.{u} ⥤ Type u :=
  (if t.1 then Arrow.rightFunc else Arrow.leftFunc) ⋙ generatorTest t.2

private instance (t : Probe) : PreservesFilteredColimitsOfSize.{u,u} (probe.{u} t) where
  preserves_filtered_colimits J _ _ := by
    have h (n : Option SimplexCategory) : PreservesColimitsOfShape J (generatorTest.{u} n) := by
      cases n with
      | none => exact preservesColimitsOfShape_objects
      | some d => exact preservesColimitsOfShape_degreeArrows (op d)
    let := h t.2
    rcases t with ⟨(_ | _), n⟩
    · exact comp_preservesColimitsOfShape Arrow.leftFunc (generatorTest n)
    · exact comp_preservesColimitsOfShape Arrow.rightFunc (generatorTest n)

private instance (A : ScatArrow.{u}) : IsCardinalAccessibleCategory (Over A) Cardinal.aleph0.{u} :=
  let := isLocallyFinitelyPresentable_smallSimplicialCategory.{u}
  Comma.isCardinalAccessibleCategory (𝟭 ScatArrow.{u}) (Functor.fromPUnit A) Cardinal.aleph0.{u}

private instance (A : ScatArrow.{u}) (κ : Cardinal.{u}) [Fact κ.IsRegular]
    [IsCardinalAccessibleCategory ScatArrow.{u} κ] :
    (Over.forget A).PreservesCardinalPresentable κ :=
  inferInstanceAs ((Comma.fst (𝟭 ScatArrow.{u}) (Functor.fromPUnit A)).PreservesCardinalPresentable κ)

private instance (A : ScatArrow.{u}) :
    PreservesFilteredColimitsOfSize.{u,u} (Over.forget A) where
  preserves_filtered_colimits _ _ _ := inferInstance

private instance {C : Type v} [Category.{w} C] (T : Type u) :
    PreservesFilteredColimitsOfSize.{u,u} ((Functor.const C).obj T) where
  preserves_filtered_colimits J _ _ := by
    let := IsFiltered.isConnected J
    exact ⟨fun {_} ↦ ⟨fun {_} _ ↦ ⟨isColimitConstCocone J T⟩⟩⟩

private def probeComparison (A : ScatArrow.{u}) (t : Probe) :
    Over.forget A ⋙ probe t ⟶ (Functor.const _).obj ((probe t).obj A) where
  app B := (probe t).map B.hom
  naturality B C f := by
    change (probe t).map f.left ≫ (probe t).map C.hom = (probe t).map B.hom ≫ 𝟙 _
    rw [Category.comp_id, ← Functor.map_comp, Over.w]

private def probeDiagonal (A : ScatArrow.{u}) (t : Probe) :
    Over.forget A ⋙ probe t ⟶ matching (probeComparison A t) (probeComparison A t) where
  app _ := ↾fun x ↦ ⟨(x, x), rfl⟩
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext
    intro x
    rfl

private theorem probeDiagonal_surjective_iff (A : ScatArrow.{u}) (t : Probe) (B : Over A) :
    Function.Surjective ((probeDiagonal A t).app B) ↔
      Function.Injective ((probe t).map B.hom) := by
  constructor
  · intro h x y eq
    obtain ⟨z, hz⟩ := h ⟨(x, y), eq⟩
    exact (congrArg (Prod.fst ∘ Subtype.val) hz).symm.trans (congrArg (Prod.snd ∘ Subtype.val) hz)
  · intro h ⟨⟨x, y⟩, eq⟩
    have hxy : x = y := h eq
    subst y
    exact ⟨x, rfl⟩

private abbrev AllTests := ULift.{u} (Option ℕ ⊕ Probe)

private def boundedTest (t : AllTests.{u}) : ScatArrow.{u} ⥤ Type u :=
  match t.down with
  | .inl n => testTargets n
  | .inr t => probe t

private def sliceTestSources (A : ScatArrow.{u}) (t : AllTests.{u}) : Over A ⥤ Type u :=
  match t.down with
  | .inl n => Over.forget A ⋙ testSources n
  | .inr t => Over.forget A ⋙ probe t

private def sliceTestTargets (A : ScatArrow.{u}) (t : AllTests.{u}) : Over A ⥤ Type u :=
  match t.down with
  | .inl n => Over.forget A ⋙ testTargets n
  | .inr t => matching (probeComparison A t) (probeComparison A t)

private def sliceTests (A : ScatArrow.{u}) (t : AllTests.{u}) :
    sliceTestSources A t ⟶ sliceTestTargets A t :=
  match t with
  | ⟨.inl n⟩ => Functor.whiskerLeft (Over.forget A) (testMaps n)
  | ⟨.inr t⟩ => probeDiagonal A t

private instance (A : ScatArrow.{u}) (t : AllTests.{u}) :
    PreservesFilteredColimitsOfSize.{u,u} (sliceTestSources A t) := by
  rcases t with ⟨n | t⟩ <;> (unfold sliceTestSources; infer_instance)

private instance (A : ScatArrow.{u}) (t : AllTests.{u}) :
    PreservesFilteredColimitsOfSize.{u,u} (sliceTestTargets A t) := by
  rcases t with ⟨n | t⟩ <;> (unfold sliceTestTargets; infer_instance)

private theorem bergner_iff_tests (B : ScatArrow.{u}) :
    bergnerWeakEquivalences B.hom ↔ ∀ n, Function.Surjective ((testMaps n).app B) := by
  have hH := homTests_iff B
  have hE := essSurjTest_iff B
  exact ⟨fun w n ↦ match n with
    | .none => hE.2 w.2
    | .some n => hH.2 w.1 n,
    fun h ↦ ⟨hH.1 (fun n ↦ h (some n)), hE.1 (h none)⟩⟩

private theorem sliceTests_iff (A : ScatArrow.{u}) (B : Over A) :
    (∀ t, Function.Surjective ((sliceTests A t).app B)) ↔
      bergnerWeakEquivalences B.left.hom ∧
        ∀ t, Function.Injective ((probe t).map B.hom) := by
  refine ⟨fun h ↦ ⟨(bergner_iff_tests B.left).2 (fun n ↦ h ⟨.inl n⟩),
    fun t ↦ (probeDiagonal_surjective_iff A t B).1 (h ⟨.inr t⟩)⟩, fun h t ↦ ?_⟩
  rcases t with ⟨n | t⟩
  · exact (bergner_iff_tests B.left).1 h.1 n
  · exact (probeDiagonal_surjective_iff A t B).2 (h.2 t)

/-- An embedding of simplicial categories is injective on objects and, in every
degree, on the set of simplices equipped with their source and target. -/
def IsSimplicialCategoryEmbedding {A B : SmallSimplicialCategory.{u}} (f : A ⟶ B) : Prop :=
  Function.Injective f.obj ∧
    ∀ d : SimplexCategoryᵒᵖ, Function.Injective ((degreeArrows d).map f)

/-- In an embedding, each actual enriched hom map is injective degreewise. -/
theorem IsSimplicialCategoryEmbedding.hom_injective {A B : SmallSimplicialCategory.{u}}
    {f : A ⟶ B} (h : IsSimplicialCategoryEmbedding f) (x y : A) (d : SimplexCategoryᵒᵖ) :
    Function.Injective ((f.map x y).app d) := by
  intro a b e
  apply Arrow.mk_injective (T := degreeCat A d) x y
  apply h.2 d
  exact congrArg (fun z ↦ @Arrow.mk (degreeCat B d) _ (f.obj x) (f.obj y) z) e

private theorem embeds_of_probe_injective {A B : ScatArrow.{u}} (f : A ⟶ B)
    (h : ∀ t, Function.Injective ((probe t).map f)) :
    IsSimplicialCategoryEmbedding f.left ∧ IsSimplicialCategoryEmbedding f.right :=
  ⟨⟨h (false, none), fun d ↦ h (false, some d.unop)⟩,
    ⟨h (true, none), fun d ↦ h (true, some d.unop)⟩⟩

/-- One small family of actual weak equivalences, up to isomorphism, gives
directed colimit presentations by weak-equivalence subarrows. Both components
of each inclusion embed the objects and every degree of the homs. -/
theorem bergnerWeakEquivalences_small_subarrow_presentations :
    ∃ (κ : Cardinal.{u}) (_ : Fact κ.IsRegular)
      (Q : ObjectProperty (Arrow SmallSimplicialCategory.{u})) (_ : ObjectProperty.Small.{u} Q),
      (∀ B, Q B → bergnerWeakEquivalences B.hom) ∧
      ∀ A, bergnerWeakEquivalences A.hom →
        ∃ (J : Type u) (_ : PartialOrder J) (_ : IsCardinalFiltered J κ)
          (p : Q.isoClosure.ColimitOfShape J A),
          (∀ j, bergnerWeakEquivalences (p.diag.obj j).hom ∧
            IsSimplicialCategoryEmbedding (p.ι.app j).left ∧
            IsSimplicialCategoryEmbedding (p.ι.app j).right) ∧
          ∀ (B) (f : B ⟶ A), IsCardinalPresentable B κ →
            ∃ (j : J) (g : B ⟶ p.diag.obj j), g ≫ p.ι.app j = f := by
  let := isLocallyFinitelyPresentable_smallSimplicialCategory.{u}
  let R := ⨆ t, (isCardinalPresentable ScatArrow.{u} Cardinal.aleph0.{u}).map (boundedTest t)
  obtain ⟨κ₁, hκ₁, h₁⟩ := HasCardinalLT.exists_regular_cardinal.{u} AllTests.{u}
  obtain ⟨κ₂, _, h₂⟩ := ObjectProperty.le_isCardinalPresentable.{u} R
  let : Fact κ₁.IsRegular := ⟨hκ₁⟩
  obtain ⟨κ, _, hκ, hκI, hκG⟩ := Cardinal.SharplyLT.exists_of_triple Cardinal.aleph0.{u} κ₁ κ₂
  let : IsCardinalAccessibleCategory ScatArrow.{u} κ := hκ.isCardinalAccessibleCategory _
  let P : ObjectProperty ScatArrow.{u} :=
    isCardinalPresentable ScatArrow.{u} κ ⊓ fun B ↦ bergnerWeakEquivalences B.hom
  let : ObjectProperty.EssentiallySmall.{u} P := ObjectProperty.EssentiallySmall.of_le inf_le_left
  obtain ⟨Q, hQ, hQP, hPQ⟩ := ObjectProperty.EssentiallySmall.exists_small_le P
  refine ⟨κ, inferInstance, Q, hQ, hQP.trans inf_le_right, fun A hA ↦ ?_⟩
  have hbound {B : ScatArrow.{u}} (hB : IsFinitelyPresentable.{u} B) (t : AllTests.{u}) :
      HasCardinalLT ((boundedTest t).obj B) κ := by
    let : IsCardinalPresentable ((boundedTest t).obj B) κ₂ :=
      h₂ _ ((le_iSup (fun t ↦ (isCardinalPresentable ScatArrow.{u} Cardinal.aleph0.{u}).map
        (boundedTest t)) t) _ (ObjectProperty.prop_map_obj _ _ hB))
    exact (Types.isCardinalPresentable_iff κ).1 (isCardinalPresentable_of_le _ hκG.le)
  have hsbound {B : Over A} (hB : IsFinitelyPresentable.{u} B) (t : AllTests.{u}) :
      HasCardinalLT ((sliceTestTargets A t).obj B) κ := by
    let : IsFinitelyPresentable.{u} B := hB
    have hL : IsFinitelyPresentable.{u} B.left :=
      Functor.le_inverseImage_isCardinalPresentable (Over.forget A) Cardinal.aleph0.{u} B hB
    rcases t with ⟨n | t⟩
    · exact hbound hL ⟨.inl n⟩
    · have hT : HasCardinalLT ((probe t).obj B.left) κ := hbound hL ⟨.inr t⟩
      exact (hasCardinalLT_prod hκ.le hT hT).of_injective Subtype.val Subtype.val_injective
  let X := Over.mk (𝟙 A)
  have hx : ∀ t, Function.Surjective ((sliceTests A t).app X) :=
    (sliceTests_iff A X).2 ⟨hA, fun t ↦ by
      change Function.Injective ((probe t).map (𝟙 A))
      rw [CategoryTheory.Functor.map_id (probe t) A]
      exact fun _ _ e ↦ e⟩
  obtain ⟨J, hJ, hF, ⟨p⟩⟩ := exists_small_surjectivity_presentation
    (sliceTestSources A) (sliceTestTargets A) (sliceTests A) hκ (h₁.of_le hκI.le) hsbound hx
  let : IsCardinalAccessibleCategory (Over A) κ := hκ.isCardinalAccessibleCategory _
  let F := Over.forget A
  let c := F.mapCocone p.cocone
  have hc := isColimitOfPreserves F p.isColimit
  refine ⟨J, hJ, hF, ⟨⟨p.diag ⋙ F, c.ι, hc⟩, fun j ↦ ?_⟩, fun j ↦ ?_, fun B f hB ↦ ?_⟩
  · let : IsCardinalPresentable (p.diag.obj j) κ := (p.prop_diag_obj j).1
    exact hPQ _ ⟨Functor.le_inverseImage_isCardinalPresentable F κ _ (p.prop_diag_obj j).1,
      ((sliceTests_iff A _).1 (p.prop_diag_obj j).2).1⟩
  · have hj : (p.ι.app j).left = (p.diag.obj j).hom := by
      have hw := Over.w (p.ι.app j)
      change (p.ι.app j).left ≫ 𝟙 A = (p.diag.obj j).hom at hw
      exact (Category.comp_id _).symm.trans hw
    have hTest := (sliceTests_iff A _).1 (p.prop_diag_obj j).2
    refine ⟨hTest.1, ?_⟩
    change IsSimplicialCategoryEmbedding ((p.ι.app j).left).left ∧
      IsSimplicialCategoryEmbedding ((p.ι.app j).left).right
    rw [hj]
    exact embeds_of_probe_injective _ hTest.2
  · let : IsCardinalPresentable B κ := hB
    exact IsCardinalPresentable.exists_hom_of_isColimit κ hc f

end EmbeddedSubarrows

/-- The actual Bergner weak-equivalence arrows form an accessible full subcategory.
The small family of representatives is obtained from the subarrow presentations. -/
theorem isAccessibleSubcategory_bergnerWeakEquivalences :
    IsAccessibleSubcategory.{u}
      (fun A : Arrow SmallSimplicialCategory.{u} ↦ bergnerWeakEquivalences A.hom) := by
  obtain ⟨κ, hκ, Q, hQ, hW, hGen⟩ := bergnerWeakEquivalences_small_subarrow_presentations.{u}
  refine ⟨κ, hκ, ⟨fun J _ _ ↦ ?_, ⟨Q, hQ, hW, fun A hA ↦ ?_⟩⟩⟩
  · let := isFiltered_of_isCardinalFiltered J κ
    exact ⟨fun A ⟨p⟩ ↦ bergnerWeakEquivalences_of_isColimit_filtered p.isColimit p.prop_diag_obj⟩
  · obtain ⟨J, hJ, hF, p, _⟩ := hGen A hA
    refine ⟨J, inferInstance, hF, ?_⟩
    simpa only [ObjectProperty.colimitsOfShape_isoClosure] using p.colimitsOfShape

/-- The printed Bergner weak equivalences have a small family of generators under
small directed colimits, and hence form a perfect morphism class. -/
theorem isPerfectMorphismClass_bergnerWeakEquivalences :
    IsPerfectMorphismClass.{u} bergnerWeakEquivalences.{u} :=
  isPerfectMorphismClass_bergnerWeakEquivalences_of_accessible
    isAccessibleSubcategory_bergnerWeakEquivalences

/-- The printed Bergner model structure and the Quillen equivalence for the
original coherent realization and coherent nerve. -/
theorem exists_bergnerModelCategory_quillenEquivalence :
    ∃ M : ModelCategory SmallSimplicialCategory.{u}, letI := M
      IsLeftProper SmallSimplicialCategory.{u} ∧
      ∃ (hC : cofibrations SmallSimplicialCategory.{u} = weakSaturation.{u} bergnerGenerators)
        (hW : weakEquivalences SmallSimplicialCategory.{u} = bergnerWeakEquivalences),
        fibrations SmallSimplicialCategory.{u} =
          (weakSaturation.{u} bergnerGenerators ⊓ bergnerWeakEquivalences).rlp ∧
        (∃ (J : MorphismProperty SmallSimplicialCategory.{u}) (_ : IsSmall.{u} J),
          trivialCofibrations SmallSimplicialCategory.{u} = weakSaturation.{u} J) ∧
        (letI := joyalModelCategory.{u}
         let q := isQuillenAdjunction_coherentRealization hC hW
         q.leftDerived.IsEquivalence ∧ IsIso q.derivedAdjunction.unit ∧ IsIso q.derivedAdjunction.counit) :=
  exists_bergnerModelCategory_quillenEquivalence_of_accessible
    isAccessibleSubcategory_bergnerWeakEquivalences


end

end HigherToposTheory.JoyalBergner
