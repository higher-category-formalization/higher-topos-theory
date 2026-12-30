module

public import HigherToposTheory.Chapter1.OrdinaryPresentability
public import HigherToposTheory.Chapter4.OrdinaryNerveCocones
public import HigherToposTheory.Chapter6.LiteralAccessibility
import Mathlib.CategoryTheory.Presentable.Adjunction
import all HigherToposTheory.Chapter4.OrdinaryNerveCocones
import HigherToposTheory.Chapter4.FilteredDiagramSimplices
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter4.OrdinaryQuillenTheoremA
import all HigherToposTheory.Chapter5.CompactObjectsInProducts
import HigherToposTheory.Chapter5.FilteredSpaceColimits
import all HigherToposTheory.Chapter5.IndSmallColimitCocompletion
import all HigherToposTheory.Chapter5.OrdinaryNerveAdjunction
import all HigherToposTheory.Chapter5.PresheafSimplicialResolution
import HigherToposTheory.Chapter6.CompactSubobjectStability.SubobjectBoundedness

/-!
# Presentable categories and presentable ∞-categories (HTT Remark A.1.1.3)

By [HTT Remark A.1.1.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=806) (April 9, 2017,
printed p. 788), the presentable ∞-categories of HTT Section 5.5 generalize the presentable
categories of HTT Definition A.1.1.2. The remark only refers to Section 5.5. Its precise meaning is
taken to be the following: for an ordinary category `C`, the ∞-category `N(C)` is presentable if
and only if `C` is presentable. This is proved here, together with the comparison of all notions
that enter in the two definitions, for the same regular cardinal `κ`.

Small means `u`-small. The objects of `C` form a type in the universe `u + 1`. The theorems are
stated for morphisms in the universe `u + 1`, where the smallness of the sets of morphisms is a part
of the presentability of `C`, and again for morphisms in the universe `u`, with `largeCategory` in
the name.

## Main statements

* `isIndAccessible_and_admitsSmallColimits_nerve_iff_isOrdinaryPresentable`: `N(C)` is accessible in
  the sense of HTT Definition 5.4.2.1 and has small colimits, which is HTT Definition 5.5.0.1, if
  and only if `C` is presentable in the sense of HTT Definition A.1.1.2.
* `isPresentableQuasicategory_nerve_iff_isLocallyPresentable`: the same with the predicate
  `IsPresentableQuasicategory` of the Book and the class `IsLocallyPresentable` of Mathlib.
* `isIndKappaAccessible_and_admitsSmallColimits_nerve_iff`: `N(C)` is `κ`-accessible with small
  colimits if and only if `C` is locally `κ`-presentable.
* `isIndKappaAccessible_nerve_iff`, `isIndAccessible_nerve_iff`: `N(C)` is (`κ`-)accessible if and
  only if `C` is (`κ`-)accessible as an ordinary category.
* `isKappaCompactObject_nerveVertex_iff`: the `κ`-compact objects of `N(C)` are the
  `κ`-presentable objects of `C`, provided that `C` has `κ`-filtered colimits;
  `isKappaCompactObject_nerveVertex_iff_isPosetCompact` uses HTT Definition A.1.1.1.
* `admitsSmallColimits_nerve_iff_hasColimitsOfSize`, `hasSmallKappaFilteredColimits_nerve_iff`:
  small colimits and small `κ`-filtered colimits.
* `isColimitDiagram_compactTestCone_nerveCoconeDiagram_iff`: for a filtered category `J` and a
  cocone on `D : J ⥤ C`, the functor `N(C) ⟶ 𝒮` corepresented by `x` sends the cocone to a colimit
  of spaces if and only if `Hom(x, -)` sends it to a colimit of sets.

## The argument

The left fibration over a cone `N(J)▹ ⟶ N(C)` which is corepresented by `x` is the nerve of the
category of arrows from `x` to the values of the cone. The colimit condition in spaces says that the
part over `N(J)` has the same weak homotopy type. On path components this is the colimit condition
in sets. Conversely, over the cone point the comma categories of Quillen's Theorem A are filtered if
`J` is filtered, so they are contractible.

A small simplicial set receives a cofinal map from the nerve of a small category, and a small
`κ`-filtered one from the nerve of a small `κ`-directed poset. Hence all colimits in question are
colimits over nerves, where `N(C)` and `C` have the same colimits.
-/

public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits)
open scoped CategoryTheory.Join CategoryTheory.Prod Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

/-! ### The test for compact objects in a nerve -/

section Geometry

variable {J C : Type v} [SmallCategory J] [SmallCategory C]

private abbrev ConePt : Type v := ULift.{v} (Fin 1)

/-- The nerve of the ordinary right cone is the right cone of the nerve. -/
private def rightConeNerveIso (J : Type v) [SmallCategory J] :
    nerve (J ⋆ ConePt.{v}) ≅ simplicialRightCone (nerve J) :=
  nerveJoinIso J ConePt.{v} ≪≫
    simplicialJoinBifunctor.mapIso ((Iso.refl _).prod (SSet.stdSimplex.isoNerve.{v} 0).symm)

private theorem nerveJoinIso_inl' (A B : Type v) [SmallCategory A] [SmallCategory B] :
    simplicialJoinInl _ _ ≫ (nerveJoinIso A B).inv = nerveMap (Join.inclLeft A B) :=
  LeanFormalizations.Quasicategories.nerveJoinIso_inl A B

private theorem inclLeft_rightConeNerveIso :
    nerveMap (Join.inclLeft J ConePt.{v}) ≫ (rightConeNerveIso J).hom =
      simplicialRightConeDiagram.app (nerve J) := by
  have h := (Iso.comp_inv_eq _).1 (nerveJoinIso_inl' J ConePt.{v})
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h.symm).trans ?_)
  exact (simplicialJoinInl_naturality _ _).trans (Category.id_comp _)

/-- The functor on the ordinary right cone given by a cocone. -/
private abbrev coneFunctor {D : J ⥤ C} (s : Cocone D) : J ⋆ ConePt.{v} ⥤ C :=
  coconeJoinExtension ((Functor.const ConePt.{v}).obj s)

private theorem rightConeNerveIso_nerveCoconeDiagram {D : J ⥤ C} (s : Cocone D) :
    (rightConeNerveIso J).hom ≫ nerveCoconeDiagram s = nerveMap (coneFunctor s) := by
  exact (Category.assoc _ _ _).trans ((Iso.eq_inv_comp _).1 (nerveCoconeDiagram_on_join s))

/-- Restriction to the base of the cone, on categories of arrows out of `x`. -/
private abbrev arrowsToCone {D : J ⥤ C} (s : Cocone D) (x : C) :
    StructuredArrow x D ⥤ StructuredArrow x (coneFunctor s) :=
  StructuredArrow.pre x (Join.inclLeft J ConePt.{v}) (coneFunctor s)

private abbrev underProj (x : C) :=
  simplicialUndercategoryProjection (SSet.const (nerveVertex x) : (Δ[0] : SSet.{v}) ⟶ nerve C)

private theorem isPullback_nerve_structuredArrow {A : Type v} [SmallCategory A] (F : A ⥤ C)
    (x : C) {f : nerve A ⟶ nerve C} (hf : f = nerveMap F) :
    IsPullback (nerveStructuredArrowToPullback F x ≫ pullback.snd _ _)
      (nerveMap (StructuredArrow.proj x F)) (underProj x) f := by
  subst hf
  have h := nerveStructuredArrowToPullback_fst F x
  refine (IsPullback.of_iso_pullback ⟨?_⟩ (nerveStructuredArrowIso F x) h rfl).flip
  rw [← h, Category.assoc, pullback.condition, Category.assoc]
  rfl

private theorem nerveMap_arrowsToCone_snd {D : J ⥤ C} (s : Cocone D) (x : C) :
    nerveMap (arrowsToCone s x) ≫ nerveStructuredArrowToPullback (coneFunctor s) x ≫
      pullback.snd _ _ = nerveStructuredArrowToPullback D x ≫ pullback.snd _ _ := by
  apply SSet.hom_ext
  rintro ⟨d⟩
  induction d using SimplexCategory.rec with | _ n
  ext t
  apply SSet.yonedaEquiv.symm.injective
  refine (SSet.yonedaEquiv_symm_comp _ _).symm.trans (Eq.trans ?_ (SSet.yonedaEquiv_symm_comp _ _))
  rw [← Category.assoc, SSet.yonedaEquiv_symm_comp]
  apply (nerveUndercategoryHomEquiv x n).injective
  apply Subtype.ext
  refine (nerveUndercategoryHomEquiv_nerveStructuredArrowToPullback_snd (coneFunctor s) x
    (t ⋙ arrowsToCone s x)).trans ?_
  exact (nerveUndercategoryHomEquiv_nerveStructuredArrowToPullback_snd D x t).symm

/-- The compactness test for a cone in a nerve, in terms of ordinary categories of arrows. -/
private theorem geometric_test_iff {D : J ⥤ C} (s : Cocone D) (x : C) :
    simplicialGeometricWeakEquivalences (pullback.fst (pullback.snd (underProj x)
      (nerveCoconeDiagram s)) (simplicialRightConeDiagram.app (nerve J))) ↔
      simplicialGeometricWeakEquivalences (nerveMap (arrowsToCone s x)) := by
  have h₁ : IsPullback (nerveStructuredArrowToPullback (coneFunctor s) x ≫ pullback.snd _ _)
      (nerveMap (StructuredArrow.proj x (coneFunctor s)) ≫ (rightConeNerveIso J).hom)
      (underProj x) (nerveCoconeDiagram s) := by
    have h := isPullback_nerve_structuredArrow (coneFunctor s) x
      (rightConeNerveIso_nerveCoconeDiagram s)
    exact .of_iso h (Iso.refl _) (Iso.refl _) (rightConeNerveIso J) (Iso.refl _)
      (by simp) (by simp) (by simp) (by simp)
  have h₂ : IsPullback (nerveMap (arrowsToCone s x)) (nerveMap (StructuredArrow.proj x D))
      (nerveMap (StructuredArrow.proj x (coneFunctor s)) ≫ (rightConeNerveIso J).hom)
      (simplicialRightConeDiagram.app (nerve J)) := by
    refine IsPullback.of_right (h₁₂ := nerveStructuredArrowToPullback (coneFunctor s) x ≫
      pullback.snd _ _) (h₂₂ := nerveCoconeDiagram s) (v₁₃ := underProj x) ?_ ?_ h₁
    · rw [nerveMap_arrowsToCone_snd]
      exact isPullback_nerve_structuredArrow D x (nerveCoconeDiagram_inl s)
    · rw [← inclLeft_rightConeNerveIso]
      rfl
  have h₃ : IsPullback (nerveMap (arrowsToCone s x) ≫ h₁.isoPullback.hom)
      (nerveMap (StructuredArrow.proj x D)) (pullback.snd (underProj x) (nerveCoconeDiagram s))
      (simplicialRightConeDiagram.app (nerve J)) :=
    .of_iso h₂ (Iso.refl _) h₁.isoPullback (Iso.refl _) (Iso.refl _) (by simp) (by simp)
      ((Category.comp_id _).trans h₁.isoPullback_hom_snd.symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  exact simplicialGeometricWeakEquivalences.{v}.arrow_mk_iso_iff
    (Arrow.isoMk h₃.isoPullback h₁.isoPullback h₃.isoPullback_hom_fst).symm

/-- The arrows of the ordinary right cone into the cone point. -/
private def coneFunctorToApex {D : J ⥤ C} (s : Cocone D) :
    coneFunctor s ⟶ (Functor.const _).obj s.pt where
  app
    | .left j => s.ι.app j
    | .right _ => 𝟙 s.pt
  naturality := by
    rintro (j | j) (k | k) f
    · exact s.ι.naturality f.down
    · exact (Category.comp_id _).trans (Category.comp_id _).symm
    · exact f.elim
    · rfl

private abbrev homFunctor (D : J ⥤ C) (x : C) : J ⥤ Type v := D ⋙ coyoneda.obj (op x)

/-- The components of the category of arrows from `x` to `D`. -/
private def classOfArrow (D : J ⥤ C) (x : C) :
    π₀ (nerve (StructuredArrow x D)) → colimit (homFunctor D x) :=
  π₀.lift (fun v ↦ colimit.ι (homFunctor D x) (nerveEquiv v).right (nerveEquiv v).hom) (by
    intro v w e
    have h := nerve.homEquiv e
    have h' : colimit.ι (homFunctor D x) _ ((nerveEquiv v).hom ≫ D.map h.right) =
        colimit.ι (homFunctor D x) _ (nerveEquiv v).hom :=
      ConcreteCategory.congr_hom (colimit.w (homFunctor D x) h.right) (nerveEquiv v).hom
    rw [StructuredArrow.w h] at h'
    exact h'.symm)

private def arrowToApex {D : J ⥤ C} (s : Cocone D) (x : C) :
    π₀ (nerve (StructuredArrow x (coneFunctor s))) → (x ⟶ s.pt) :=
  π₀.lift (fun v ↦ (nerveEquiv v).hom ≫ (coneFunctorToApex s).app (nerveEquiv v).right) (by
    intro v w e
    have h := nerve.homEquiv e
    have h' := (coneFunctorToApex s).naturality h.right
    rw [← StructuredArrow.w h, Category.assoc, h']
    exact congrArg _ (Category.comp_id _).symm)

private theorem arrowToApex_mapπ₀ {D : J ⥤ C} (s : Cocone D) (x : C)
    (a : π₀ (nerve (StructuredArrow x D))) :
    arrowToApex s x (mapπ₀ (nerveMap (arrowsToCone s x)) a) =
      colimit.desc (homFunctor D x) ((coyoneda.obj (op x)).mapCocone s) (classOfArrow D x a) := by
  induction a with | _ v
  exact (ConcreteCategory.congr_hom (colimit.ι_desc ((coyoneda.obj (op x)).mapCocone s) _) _).symm

/-- An arrow to the cone point. -/
private abbrev atApex {D : J ⥤ C} (s : Cocone D) {x : C} (f : x ⟶ s.pt) :
    StructuredArrow x (coneFunctor s) :=
  StructuredArrow.mk (T := coneFunctor s) (Y := Join.right (ULift.up 0)) f

/-- An arrow to `D i` maps to its composite with the leg of the cocone. -/
private def toAtApex {D : J ⥤ C} (s : Cocone D) {x : C} {i : J} (g : x ⟶ D.obj i) :
    (arrowsToCone s x).obj (StructuredArrow.mk g) ⟶ atApex s (g ≫ s.ι.app i) :=
  StructuredArrow.homMk (Join.edge i (ULift.up 0)) rfl

/-- If the test map is a weak homotopy equivalence, then `Hom(x, -)` preserves the colimit. -/
private theorem isColimit_of_geometric {D : J ⥤ C} (s : Cocone D) (x : C)
    (h : simplicialGeometricWeakEquivalences (nerveMap (arrowsToCone s x))) :
    Nonempty (IsColimit ((coyoneda.obj (op x)).mapCocone s)) := by
  have hb : Function.Bijective (mapπ₀ (nerveMap (arrowsToCone s x))) :=
    (isIso_iff_bijective _).1 (simplicialGeometricWeakEquivalences_invertedBy_components _ h)
  suffices IsIso ((colimit.isColimit (homFunctor D x)).desc
      ((coyoneda.obj (op x)).mapCocone s)) from
    ⟨(colimit.isColimit (homFunctor D x)).ofPointIso⟩
  refine (isIso_iff_bijective _).2 ⟨fun a b hab ↦ ?_, fun f ↦ ?_⟩
  · obtain ⟨i, g, rfl⟩ := Types.jointly_surjective' a
    obtain ⟨j, k, rfl⟩ := Types.jointly_surjective' b
    have hg (i : J) (g : x ⟶ D.obj i) :
        mapπ₀ (nerveMap (arrowsToCone s x)) (π₀.mk (nerveEquiv.symm (StructuredArrow.mk g))) =
          π₀.mk (nerveEquiv.symm (atApex s (g ≫ s.ι.app i))) :=
      (congrArg π₀.mk (nerveMap_app_mk₀ (arrowsToCone s x) (StructuredArrow.mk g))).trans
        (π₀.sound (nerve.edgeMk (toAtApex s g)))
    have hdesc (i : J) := colimit.ι_desc (F := homFunctor D x) ((coyoneda.obj (op x)).mapCocone s) i
    have hgk : g ≫ s.ι.app i = k ≫ s.ι.app j :=
      (ConcreteCategory.congr_hom (hdesc i) g).symm.trans
        (hab.trans (ConcreteCategory.congr_hom (hdesc j) k))
    have h₀ : (π₀.mk (nerveEquiv.symm (StructuredArrow.mk g)) : π₀ (nerve (StructuredArrow x D))) =
        π₀.mk (nerveEquiv.symm (StructuredArrow.mk k)) := by
      apply hb.1
      rw [hg, hg, hgk]
    exact congrArg (classOfArrow D x) h₀
  · obtain ⟨a, ha⟩ := hb.2 (π₀.mk (nerveEquiv.symm (atApex s f)))
    refine ⟨classOfArrow D x a, ?_⟩
    exact (arrowToApex_mapπ₀ s x a).symm.trans
      ((congrArg (arrowToApex s x) ha).trans (Category.comp_id f))

/-- If `J` is filtered and `Hom(x, -)` preserves the colimit, then the test map is a weak homotopy
equivalence. -/
private theorem geometric_of_isColimit [CategoryTheory.IsFiltered J] {D : J ⥤ C} (s : Cocone D)
    (x : C) (h : IsColimit ((coyoneda.obj (op x)).mapCocone s)) :
    simplicialGeometricWeakEquivalences (nerveMap (arrowsToCone s x)) := by
  apply simplicialGeometricWeakEquivalences_nerveMap_of_isWeaklyContractible_nerve_costructuredArrow
  rintro ⟨⟨⟨⟩⟩, (j | ⟨j⟩), (f : x ⟶ _)⟩
  · have : (Join.inclLeft J ConePt.{v}).Full := (Join.inclLeftFullyFaithful _ _).full
    have : (Join.inclLeft J ConePt.{v}).Faithful := (Join.inclLeftFullyFaithful _ _).faithful
    have : (arrowsToCone s x).Full :=
      inferInstanceAs (StructuredArrow.pre x (Join.inclLeft J ConePt.{v}) (coneFunctor s)).Full
    have : (arrowsToCone s x).Faithful :=
      inferInstanceAs (StructuredArrow.pre x (Join.inclLeft J ConePt.{v}) (coneFunctor s)).Faithful
    exact isWeaklyContractible_nerve_of_isTerminal
      (CostructuredArrow.mkIdTerminal (S := arrowsToCone s x) (Y := StructuredArrow.mk (T := D) f))
  · obtain rfl : j = 0 := Subsingleton.elim _ _
    have key (a : CostructuredArrow (arrowsToCone s x) (atApex s f)) :
        a.left.hom ≫ s.ι.app a.left.right = f := by
      have h := StructuredArrow.w a.hom
      rwa [Subsingleton.elim (α := Join.left _ ⟶ Join.right _) a.hom.right
        (Join.edge a.left.right _)] at h
    let mk (i : J) (g : x ⟶ D.obj i) (hg : g ≫ s.ι.app i = f) :
        CostructuredArrow (arrowsToCone s x) (atApex s f) :=
      CostructuredArrow.mk (Y := StructuredArrow.mk g) (StructuredArrow.homMk (Join.edge i _) hg)
    let hom {a b : CostructuredArrow (arrowsToCone s x) (atApex s f)} (u : a.left ⟶ b.left) :
        a ⟶ b := CostructuredArrow.homMk u
        (StructuredArrow.hom_ext _ _ (Subsingleton.elim (α := Join.left _ ⟶ Join.right _) _ _))
    have : CategoryTheory.IsFiltered (CostructuredArrow (arrowsToCone s x) (atApex s f)) := by
      have : Nonempty (CostructuredArrow (arrowsToCone s x) (atApex s f)) := by
        obtain ⟨i, g, hg⟩ := Types.jointly_surjective_of_isColimit h f
        exact ⟨mk i g hg⟩
      refine { cocone_objs := fun a b ↦ ?_, cocone_maps := fun a b u w ↦ ?_ }
      · obtain ⟨k, p, q, hpq⟩ := (Types.FilteredColimit.isColimit_eq_iff _ h).1
          ((key a).trans (key b).symm)
        change a.left.hom ≫ D.map p = b.left.hom ≫ D.map q at hpq
        refine ⟨mk k (a.left.hom ≫ D.map p) ?_, hom (StructuredArrow.homMk p rfl),
          hom (StructuredArrow.homMk q hpq.symm), trivial⟩
        rw [Category.assoc, s.w, key]
      · let p := CategoryTheory.IsFiltered.coeqHom u.left.right w.left.right
        refine ⟨mk _ (b.left.hom ≫ D.map p) ?_, hom (StructuredArrow.homMk p rfl), ?_⟩
        · rw [Category.assoc, s.w, key]
        · apply CostructuredArrow.hom_ext
          apply StructuredArrow.hom_ext
          exact CategoryTheory.IsFiltered.coeq_condition u.left.right w.left.right
    exact isWeaklyContractible_nerve_of_isFiltered
      (C := CostructuredArrow (arrowsToCone s x) (atApex s f))

/-- Every cone in the nerve of a category is the nerve of an ordinary cocone. -/
private theorem exists_nerveCoconeDiagram_eq (c : simplicialRightCone (nerve J) ⟶ nerve C) :
    ∃ (D : J ⥤ C) (s : Cocone D), nerveCoconeDiagram s = c := by
  obtain ⟨D, hD⟩ : ∃ D : J ⥤ C, nerveMap D = simplicialJoinInl _ _ ≫ c :=
    ⟨(nerveFunctor.preimage (X := Cat.of J) (Y := Cat.of C) (simplicialJoinInl _ _ ≫ c)).toFunctor,
      nerveFunctor.map_preimage (X := Cat.of J) (Y := Cat.of C) _⟩
  let v := (simplicialUndercategoryVertexEquiv (nerveMap D)).symm ⟨c, hD.symm⟩
  let s : Cocone D := nerveEquiv ((nerveCoconeIso D).inv.app (op ⦋0⦌) v)
  refine ⟨D, s, ?_⟩
  have hv : (nerveCoconeIso D).hom.app (op ⦋0⦌) (nerveEquiv.symm s) = v :=
    (congrArg _ (nerveEquiv.symm_apply_apply _)).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (nerveCoconeIso D).inv_hom_id _) v)
  rw [nerveCoconeDiagram_eq_vertexEquiv]
  exact (congrArg (fun v ↦ (simplicialUndercategoryVertexEquiv (nerveMap D) v).val) hv).trans
    (congrArg Subtype.val (Equiv.apply_symm_apply _ _))

/-- **Compactness in a nerve.** Let `J` be filtered and let `s` be a cocone on `D : J ⥤ C`. The
functor `N(C) ⟶ 𝒮` corepresented by `x` sends `N(s)` to a colimit diagram of spaces if and only if
`Hom(x, -)` sends `s` to a colimit of sets. -/
theorem isColimitDiagram_compactTestCone_nerveCoconeDiagram_iff [CategoryTheory.IsFiltered J]
    {D : J ⥤ C} (s : Cocone D) (x : C) :
    IsColimitDiagram (compactTestCone (nerveVertex x) (nerveCoconeDiagram s)) ↔
      Nonempty (IsColimit ((coyoneda.obj (op x)).mapCocone s)) := by
  refine (isColimitDiagram_compactTestCone_iff (nerveVertex x) (nerveCoconeDiagram s)).trans ?_
  exact (geometric_test_iff s x).trans
    ⟨isColimit_of_geometric s x, fun ⟨h⟩ ↦ geometric_of_isColimit s x h⟩

/-- Colimits of shape `J` in `C` give colimits in `N(C)` over each `K` with a cofinal map from
`N(J)`. -/
private theorem exists_isColimitDiagram_nerve [HasColimitsOfShape J C] {K : SSet.{v}}
    {j : nerve J ⟶ K} (hj : IsCofinal j) (p : K ⟶ nerve C) :
    ∃ c : simplicialRightCone K ⟶ nerve C,
      simplicialRightConeDiagram.app K ≫ c = p ∧ IsColimitDiagram c := by
  let D : J ⥤ C := (nerveFunctor.preimage (X := Cat.of J) (Y := Cat.of C) (j ≫ p)).toFunctor
  have hD : nerveMap D = j ≫ p := nerveFunctor.map_preimage (X := Cat.of J) (Y := Cat.of C) _
  exact exists_colimit_of_isCofinal hj p ⟨nerveCoconeDiagram (colimit.cocone D),
    (nerveCoconeDiagram_inl _).trans hD,
    (isColimitDiagram_nerveCoconeDiagram_iff _).2 ⟨colimit.isColimit D⟩⟩

private theorem hasColimitsOfShape_of_nerve
    (h : ∀ p : nerve J ⟶ nerve C, ∃ c : simplicialRightCone (nerve J) ⟶ nerve C,
      simplicialRightConeDiagram.app _ ≫ c = p ∧ IsColimitDiagram c) : HasColimitsOfShape J C := by
  refine ⟨fun D ↦ ?_⟩
  obtain ⟨c, hc, hcol⟩ := h (nerveMap D)
  obtain ⟨D', s, rfl⟩ := exists_nerveCoconeDiagram_eq c
  obtain rfl : D' = D := by
    have h' : nerveMap D' = nerveMap D := (nerveCoconeDiagram_inl s).symm.trans hc
    exact congrArg (·.toFunctor) (nerveFunctor.map_injective (X := Cat.of J) (Y := Cat.of C)
      (a₁ := D'.toCatHom) (a₂ := D.toCatHom) h')
  exact ⟨⟨s, ((isColimitDiagram_nerveCoconeDiagram_iff s).1 hcol).some⟩⟩

end Geometry

/-! ### Colimits, compact objects and accessibility -/

section Small

variable {C : Type (u + 1)} [SmallCategory C] {κ : Cardinal.{u}} [Fact κ.IsRegular]

/-- The ∞-category `N(C)` has small colimits if and only if `C` does. -/
theorem admitsSmallColimits_nerve_iff_hasColimitsOfSize :
    AdmitsSmallColimits.{u, u + 1} (nerve C) ↔ HasColimitsOfSize.{u, u} C := by
  constructor
  · intro h
    refine ⟨fun J _ ↦ ?_⟩
    have : FunctorToTypes.Small.{u} (nerve (AsSmall.{u + 1} J)) := fun d ↦
      small_of_injective
        (f := fun x ↦ (((nerveAsSmallIso.{u, u, u + 1} J).app d).toEquiv.symm x).down)
        (ULift.down_injective.comp (Equiv.injective _))
    have : HasColimitsOfShape (AsSmall.{u + 1} J) C := hasColimitsOfShape_of_nerve fun p ↦ h p
    exact hasColimitsOfShape_of_equivalence (AsSmall.equiv (C := J)).symm
  · intro h K _ p
    obtain ⟨I, _, j, hj⟩ := PresheafSimplicialResolution.exists_cofinalNerve_small (K := K)
    have : HasColimitsOfShape (AsSmall.{u + 1} I) C :=
      hasColimitsOfShape_of_equivalence (AsSmall.equiv (C := I))
    exact exists_isColimitDiagram_nerve hj p

private theorem isCardinalFiltered_of_isKappaFiltered_nerve {A : Type v} [PartialOrder A]
    (h : IsKappaFiltered (nerve A) κ) : IsCardinalFiltered A κ := by
  refine ⟨fun {J} _ F hF ↦ ?_⟩
  obtain ⟨b, hb⟩ := (isKappaFiltered_nerve_iff (Fact.out : κ.IsRegular)).1 h (Set.range F.obj)
    ((hasCardinalLT_of_hasCardinalLT_arrow hF).of_surjective _ Set.rangeFactorization_surjective)
  exact ⟨{ pt := b, ι := { app := fun j ↦ homOfLE (hb _ ⟨j, rfl⟩) } }⟩

private theorem isKappaFiltered_nerve_poset (A : Type v) [PartialOrder A] [IsCardinalFiltered A κ] :
    IsKappaFiltered (nerve A) κ :=
  (isKappaFiltered_nerve_iff (Fact.out : κ.IsRegular)).2 fun S hS ↦
    ⟨IsCardinalFiltered.max (Subtype.val : S → A) hS,
      fun a ha ↦ leOfHom (IsCardinalFiltered.toMax (Subtype.val : S → A) hS ⟨a, ha⟩)⟩

private theorem small_nerve_thin (A : Type v) [PartialOrder A] [Small.{u} A] :
    FunctorToTypes.Small.{u} (nerve A) := fun d ↦
  small_of_injective (f := fun (x : (nerve A).obj d) i ↦ x.obj i)
    fun a b h ↦ ComposableArrows.ext (congrFun h) (by subsingleton)

/-- A `κ`-filtered category admits a final functor from a `κ`-directed poset, in the next
universe. -/
private theorem exists_final_poset (J : Type u) [SmallCategory J] [IsCardinalFiltered J κ] :
    ∃ (A : Type (u + 1)) (_ : PartialOrder A) (_ : Small.{u} A) (_ : IsCardinalFiltered A κ)
      (F : A ⥤ J), F.Final := by
  obtain ⟨A, _, _, F, _⟩ := IsCardinalFiltered.exists_cardinal_directed J κ
  let e : ULift.{u + 1} A ≌ A := OrderIso.equivalence { Equiv.ulift with map_rel_iff' := Iff.rfl }
  have := IsCardinalFiltered.of_equivalence κ e.symm
  exact ⟨ULift.{u + 1} A, inferInstance, inferInstance, inferInstance, e.functor ⋙ F,
    inferInstance⟩

/-- The ∞-category `N(C)` has small `κ`-filtered colimits if and only if `C` does. -/
theorem hasSmallKappaFilteredColimits_nerve_iff :
    HasSmallKappaFilteredColimits.{u + 1, u, u} (nerve C) κ ↔
      HasCardinalFilteredColimits.{u} C κ := by
  constructor
  · refine fun h ↦ ⟨fun J _ _ ↦ ?_⟩
    obtain ⟨A, _, _, _, F, _⟩ := exists_final_poset (κ := κ) J
    have := small_nerve_thin A
    have : HasColimitsOfShape A C := hasColimitsOfShape_of_nerve fun p ↦
      h.exists_colimit (isKappaFiltered_nerve_poset A) p
    exact Functor.Final.hasColimitsOfShape_of_final F
  · refine fun h ↦ ⟨inferInstance, Fact.out, fun {K} _ hK p ↦ ?_⟩
    obtain ⟨A, _, _, j, hA, hj⟩ := exists_small_cofinal_filteredPoset hK
    have := isCardinalFiltered_of_isKappaFiltered_nerve hA
    have := HasCardinalFilteredColimits.hasColimitsOfShape C κ A
    exact exists_isColimitDiagram_nerve hj p

/-- **Compact objects.** An object `x` is `κ`-compact in `N(C)` if and only if it is `κ`-presentable
in `C`. The definition of a `κ`-compact object of an ∞-category includes the existence of small
`κ`-filtered colimits. -/
theorem isKappaCompactObject_nerveVertex_iff (x : C) :
    IsKappaCompactObject.{u + 1, u, u} κ (nerveVertex x) ↔
      HasCardinalFilteredColimits.{u} C κ ∧ IsCardinalPresentable x κ := by
  refine (and_congr_left' hasSmallKappaFilteredColimits_nerve_iff).trans
    (and_congr_right fun hC ↦ ⟨fun h ↦ ⟨fun J _ _ ↦ ?_⟩, fun h K _ hK c hc ↦ ?_⟩)
  · obtain ⟨A, _, _, _, F, _⟩ := exists_final_poset (κ := κ) J
    have := small_nerve_thin A
    have := isFiltered_of_isCardinalFiltered A κ
    have : PreservesColimitsOfShape A (coyoneda.obj (op x)) := by
      refine ⟨fun {D} ↦ ⟨fun {s} hs ↦ ?_⟩⟩
      exact (isColimitDiagram_compactTestCone_nerveCoconeDiagram_iff s x).1
        (h (isKappaFiltered_nerve_poset A) _ ((isColimitDiagram_nerveCoconeDiagram_iff s).2 ⟨hs⟩))
    exact Functor.Final.preservesColimitsOfShape_of_final F _
  · obtain ⟨A, _, _, j, hA, hj⟩ := exists_small_cofinal_filteredPoset hK
    have := isCardinalFiltered_of_isKappaFiltered_nerve hA
    have := isFiltered_of_isCardinalFiltered A κ
    have := preservesColimitsOfShape_of_isCardinalPresentable_of_essentiallySmall x κ A
    obtain ⟨D, s, hs⟩ := exists_nerveCoconeDiagram_eq (simplicialRightConeFunctor.map j ≫ c)
    have hs' : IsColimitDiagram (nerveCoconeDiagram s) :=
      hs.symm ▸ (hj.isColimitDiagram_reindex_iff c).2 hc
    have h₁ := (isColimitDiagram_compactTestCone_nerveCoconeDiagram_iff s x).2
      ⟨isColimitOfPreserves _ ((isColimitDiagram_nerveCoconeDiagram_iff s).1 hs').some⟩
    have h₂ : compactTestCone (nerveVertex x) (nerveCoconeDiagram s) = _ :=
      (congrArg _ hs).trans (compactTestCone_reindex j (nerveVertex x) c)
    exact (((isCofinal_cofinalLift_iff j).2 hj).isColimitDiagram_reindex_iff _).1 (h₂ ▸ h₁)

/-- The `κ`-compact objects of `N(C)` are the `κ`-compact objects of `C` in the sense of HTT
Definition A.1.1.1. -/
theorem isKappaCompactObject_nerveVertex_iff_isPosetCompact [HasCardinalFilteredColimits.{u} C κ]
    (x : C) : IsKappaCompactObject.{u + 1, u, u} κ (nerveVertex x) ↔ IsPosetCompact x κ :=
  (isKappaCompactObject_nerveVertex_iff x).trans
    ((and_iff_right ‹_›).trans (isPosetCompact_iff_isCardinalPresentable x κ).symm)

private theorem homMk_edgeMk_injective (x y : C) : Function.Injective fun f : x ⟶ y ↦
    SSet.HomotopyCategory.homMk (nerve.edgeMk f) := by
  intro f g h
  have h' := (nerveHomotopyCategoryFunctor_map_homMk (nerve.edgeMk f)).symm.trans
    ((congrArg (nerveHomotopyCategoryFunctor C).map h).trans
      (nerveHomotopyCategoryFunctor_map_homMk (nerve.edgeMk g)))
  rwa [nerve.homEquiv_edgeMk, nerve.homEquiv_edgeMk] at h'

private theorem nonempty_iso_of_homotopyCategory {x y : C}
    (e : HomotopyCategory.mk (nerveVertex x) ≅ HomotopyCategory.mk (nerveVertex y)) :
    Nonempty (x ≅ y) :=
  ⟨(nerveHomotopyCategoryFunctor C).mapIso e⟩

private theorem nerveCoconeDiagram_vertex {J : Type (u + 1)} [SmallCategory J] {D : J ⥤ C}
    (s : Cocone D) : (nerveCoconeDiagram s).app (op ⦋0⦌) (simplicialRightConeVertex (nerve J)) =
      nerveVertex s.pt := by
  exact (congrArg SSet.yonedaEquiv (nerveCoconeDiagram_inr s)).trans
    (SSet.yonedaEquiv.apply_symm_apply _)

/-- `N(C)` has small `κ`-filtered colimits and is generated under them by a small full subcategory
of `κ`-compact objects if and only if `C` is a `κ`-accessible category. That the sets of morphisms
of `C` are small is a part of the conclusion. -/
theorem isKappaAccessibleQuasicategory_nerve_iff :
    IsKappaAccessibleQuasicategory.{u + 1, u, u} (nerve C) κ ↔
      IsCardinalAccessibleCategory C κ := by
  constructor
  · rintro ⟨hCol, B, _, _, f, hf, hcomp, hgen⟩
    let P : ObjectProperty C := ObjectProperty.ofObj fun b : B _⦋0⦌ ↦ nerveEquiv (f.app _ b)
    have : Small.{u} (B _⦋0⦌) := inferInstance
    have hP : P.IsCardinalFilteredGenerator κ := by
      refine .mk' ?_ fun X ↦ ?_
      · rintro _ ⟨b⟩
        refine ((isKappaCompactObject_nerveVertex_iff _).1 ?_).2
        have h : nerveVertex (nerveEquiv (f.app _ b)) = f.app _ b := nerveEquiv.symm_apply_apply _
        exact h ▸ hcomp b
      · obtain ⟨K, _, hK, d, c, hcd, hc, ⟨e⟩⟩ := hgen (nerveVertex X)
        obtain ⟨A, _, _, j, hA, hj⟩ := exists_small_cofinal_filteredPoset hK
        have := isCardinalFiltered_of_isKappaFiltered_nerve hA
        obtain ⟨D, s, hs⟩ := exists_nerveCoconeDiagram_eq (simplicialRightConeFunctor.map j ≫ c)
        have hs' : IsColimitDiagram (nerveCoconeDiagram s) :=
          hs.symm ▸ (hj.isColimitDiagram_reindex_iff c).2 hc
        have hD : nerveMap D = j ≫ d ≫ f := by
          rw [← hcd]
          exact (nerveCoconeDiagram_inl s).symm.trans ((congrArg _ hs).trans
            ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ c)
              (simplicialRightConeDiagram.naturality j).symm).trans (Category.assoc _ _ _))))
        have hpt : c.app (op ⦋0⦌) (simplicialRightConeVertex K) = nerveVertex s.pt := by
          refine Eq.trans ?_ (nerveCoconeDiagram_vertex s)
          rw [hs]
          exact congrArg (c.app (op ⦋0⦌)) (simplicialRightConeVertex_map j).symm
        obtain ⟨i⟩ := nonempty_iso_of_homotopyCategory
          (eqToIso (congrArg HomotopyCategory.mk hpt.symm) ≪≫ e)
        refine ⟨A, inferInstance, inferInstance, inferInstance, ⟨.ofIso (X := s.pt)
          { diag := D, ι := s.ι
            isColimit := ((isColimitDiagram_nerveCoconeDiagram_iff s).1 hs').some
            prop_diag_obj := fun a ↦ ?_ } i⟩⟩
        have ha : D.obj a = nerveEquiv (f.app _ (d.app _ (j.app _ (nerveVertex a)))) :=
          (congrArg nerveEquiv (ConcreteCategory.congr_hom (NatTrans.congr_app hD _)
            (nerveVertex a)) :)
        exact ha ▸ ⟨_⟩
    have := hasSmallKappaFilteredColimits_nerve_iff.1 hCol
    have hv (b : B _⦋0⦌) : nerveVertex (nerveEquiv (f.app _ b)) = f.app _ b :=
      nerveEquiv.symm_apply_apply _
    have hsmall (b : B _⦋0⦌) (Y : C) : Small.{u} (nerveEquiv (f.app _ b) ⟶ Y) := by
      have := small_hom_from_generator f hf hcomp hgen b (nerveVertex Y)
      rw [← hv] at this
      exact @small_of_injective _ _ this _ (homMk_edgeMk_injective (nerveEquiv (f.app _ b)) Y)
    have : LocallySmall.{u} C := ⟨fun X Y ↦ by
      obtain ⟨J, _, _, ⟨p⟩⟩ := hP.exists_colimitsOfShape X
      have (j : J) : Small.{u} (p.diag.obj j ⟶ Y) := by
        obtain ⟨b, hb⟩ := (ObjectProperty.ofObj_iff _ _).1 (p.prop_diag_obj j)
        exact hb ▸ hsmall b Y
      exact small_of_injective (f := fun (g : X ⟶ Y) (j : J) ↦ p.ι.app j ≫ g)
        fun g g' h ↦ p.isColimit.hom_ext fun j ↦ congrFun h j⟩
    have := hP.hasCardinalFilteredGenerator
    exact { }
  · intro _
    obtain ⟨P, _, hP⟩ := HasCardinalFilteredGenerator.exists_small_generator C κ
    have hC : HasCardinalFilteredColimits.{u} C κ := inferInstance
    have : FunctorToTypes.Small.{u} (nerve P.FullSubcategory) := fun d ↦
      inferInstanceAs (Small.{u} (Fin (d.unop.len + 1) ⥤ P.FullSubcategory))
    refine ⟨hasSmallKappaFilteredColimits_nerve_iff.2 hC, nerve P.FullSubcategory, inferInstance,
      this, nerveMap P.ι, isFullyFaithful_nerveMap P.fullyFaithfulι, fun b ↦ ?_, fun x ↦ ?_⟩
    · obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective b
      have h := (isKappaCompactObject_nerveVertex_iff (κ := κ) b.obj).2
        ⟨hC, hP.le_isCardinalPresentable _ b.property⟩
      exact (nerveMap_app_mk₀ P.ι b).symm ▸ h
    · obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
      obtain ⟨J, _, _, ⟨p⟩⟩ := hP.exists_colimitsOfShape x
      obtain ⟨A, _, _, _, F, _⟩ := exists_final_poset (κ := κ) J
      let q := p.reindex F
      let s : Cocone (P.lift q.diag q.prop_diag_obj ⋙ P.ι) := Cocone.mk x q.ι
      exact ⟨nerve A, small_nerve_thin A, isKappaFiltered_nerve_poset A,
        nerveMap (P.lift q.diag q.prop_diag_obj), nerveCoconeDiagram s, nerveCoconeDiagram_inl s,
        (isColimitDiagram_nerveCoconeDiagram_iff s).2 ⟨q.isColimit⟩,
        ⟨eqToIso (congrArg HomotopyCategory.mk (nerveCoconeDiagram_vertex s))⟩⟩

/-- **Accessibility.** The ∞-category `N(C)` is `κ`-accessible in the sense of HTT Definition
5.4.2.1 if and only if `C` is a `κ`-accessible category. -/
theorem isIndKappaAccessible_nerve_iff :
    IsIndKappaAccessible.{u} (nerve C) κ ↔ IsCardinalAccessibleCategory C κ :=
  isIndKappaAccessible_iff.trans isKappaAccessibleQuasicategory_nerve_iff

/-- **Presentability at a given cardinal.** The ∞-category `N(C)` is `κ`-accessible and has small
colimits if and only if `C` is locally `κ`-presentable. -/
theorem isIndKappaAccessible_and_admitsSmallColimits_nerve_iff :
    IsIndKappaAccessible.{u} (nerve C) κ ∧ AdmitsSmallColimits.{u, u + 1} (nerve C) ↔
      IsCardinalLocallyPresentable C κ := by
  rw [isIndKappaAccessible_nerve_iff, admitsSmallColimits_nerve_iff_hasColimitsOfSize]
  exact ⟨fun ⟨_, _⟩ ↦ { }, fun _ ↦ ⟨inferInstance, inferInstance⟩⟩

variable (C) in
/-- The ∞-category `N(C)` is accessible if and only if `C` is an accessible category. -/
theorem isIndAccessible_nerve_iff :
    IsIndAccessible.{u} (nerve C) ↔ IsAccessibleCategory.{u} C :=
  ⟨fun ⟨κ, h⟩ ↦ have : Fact κ.IsRegular := ⟨h.1⟩
      ⟨κ, this, isIndKappaAccessible_nerve_iff.1 h⟩,
    fun h ↦ h.exists_cardinal.imp fun _ ⟨_, h⟩ ↦ isIndKappaAccessible_nerve_iff.2 h⟩

variable (C) in
/-- **HTT Remark A.1.1.3.** The ∞-category `N(C)` is presentable, that is, accessible with small
colimits, if and only if the category `C` is presentable in the sense of HTT Definition A.1.1.2. -/
theorem isIndAccessible_and_admitsSmallColimits_nerve_iff_isOrdinaryPresentable :
    IsIndAccessible.{u} (nerve C) ∧ AdmitsSmallColimits.{u, u + 1} (nerve C) ↔
      IsOrdinaryPresentable.{u} C := by
  rw [isOrdinaryPresentable_iff_isLocallyPresentable]
  constructor
  · rintro ⟨⟨κ, h⟩, h'⟩
    have : Fact κ.IsRegular := ⟨h.1⟩
    exact ⟨κ, ⟨h.1⟩, isIndKappaAccessible_and_admitsSmallColimits_nerve_iff.1 ⟨h, h'⟩⟩
  · intro h
    obtain ⟨κ, _, h⟩ := h.exists_cardinal
    have := isIndKappaAccessible_and_admitsSmallColimits_nerve_iff.2 h
    exact ⟨⟨κ, this.1⟩, this.2⟩

variable (C) in
/-- **HTT Remark A.1.1.3**, with the predicates of the Book and of Mathlib. -/
theorem isPresentableQuasicategory_nerve_iff_isLocallyPresentable :
    IsPresentableQuasicategory.{u, u + 1} (nerve C) ↔ IsLocallyPresentable.{u} C :=
  isPresentableQuasicategory_iff_isIndAccessible.trans
    ((isIndAccessible_and_admitsSmallColimits_nerve_iff_isOrdinaryPresentable C).trans
      (isOrdinaryPresentable_iff_isLocallyPresentable C))

end Small

/-! ### Morphisms in the smaller universe -/

section LargeCategory

variable {C : Type (u + 1)} [Category.{u} C] {κ : Cardinal.{u}} [Fact κ.IsRegular]

variable (C) in
/-- Raising the universe of the morphisms does not change the nerve. -/
private def nerveRaiseHomsIso : (nerve (AsSmall.{u + 1} C) : SSet.{u + 1}) ≅ nerve C where
  hom := { app _ := ↾fun x ↦ (x ⋙ AsSmall.down : ComposableArrows _ _) }
  inv := { app _ := ↾fun x ↦ (x ⋙ AsSmall.up : ComposableArrows _ _) }

variable (C) in
private theorem nerveRaiseHomsIso_hom_mem : categoricalEquivalences (nerveRaiseHomsIso C).hom :=
  categoricalEquivalences.of_isIso _

variable (C) in
private theorem nerveRaiseHomsIso_inv_mem : categoricalEquivalences (nerveRaiseHomsIso C).inv :=
  categoricalEquivalences.of_isIso _

private theorem nerveRaiseHomsIso_vertex (x : C) :
    (nerveRaiseHomsIso C).hom.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj x)) = nerveVertex x :=
  ComposableArrows.ext₀ rfl

private theorem nerveRaiseHomsIso_inv_vertex (x : C) :
    (nerveRaiseHomsIso C).inv.app (op ⦋0⦌) (nerveVertex x) = nerveVertex (AsSmall.up.obj x) :=
  ComposableArrows.ext₀ rfl

/-- The ∞-category `N(C)` has small colimits if and only if `C` does. -/
theorem admitsSmallColimits_nerve_largeCategory_iff_hasColimitsOfSize :
    AdmitsSmallColimits.{u, u + 1} (nerve C) ↔ HasColimitsOfSize.{u, u} C := by
  have e := AsSmall.equiv.{u, u + 1, u + 1} (C := C)
  have h : AdmitsSmallColimits.{u, u + 1} (nerve C) ↔
      AdmitsSmallColimits.{u, u + 1} (nerve (AsSmall.{u + 1} C)) :=
    ⟨admitsSmallColimits_of_categoricalEquivalences (nerveRaiseHomsIso_inv_mem C),
      admitsSmallColimits_of_categoricalEquivalences (nerveRaiseHomsIso_hom_mem C)⟩
  refine h.trans (admitsSmallColimits_nerve_iff_hasColimitsOfSize.trans ?_)
  exact ⟨fun _ ↦ Adjunction.has_colimits_of_equivalence e.functor,
    fun _ ↦ Adjunction.has_colimits_of_equivalence e.inverse⟩

/-- An object `x` is `κ`-compact in `N(C)` if and only if it is `κ`-presentable in `C`. The
definition of a `κ`-compact object of an ∞-category includes the existence of small `κ`-filtered
colimits. -/
theorem isKappaCompactObject_nerveVertex_largeCategory_iff (x : C) :
    IsKappaCompactObject.{u + 1, u, u} κ (nerveVertex x) ↔
      HasCardinalFilteredColimits.{u} C κ ∧ IsCardinalPresentable x κ := by
  have e := AsSmall.equiv.{u, u + 1, u + 1} (C := C)
  have h : IsKappaCompactObject.{u + 1, u, u} κ (nerveVertex x) ↔
      IsKappaCompactObject.{u + 1, u, u} κ (nerveVertex (AsSmall.up.{u, u + 1, u + 1}.obj x)) :=
    ⟨fun h ↦ nerveRaiseHomsIso_inv_vertex x ▸
        isKappaCompactObject_of_categoricalEquivalences (nerveRaiseHomsIso_inv_mem C) h,
      fun h ↦ nerveRaiseHomsIso_vertex x ▸
        isKappaCompactObject_of_categoricalEquivalences (nerveRaiseHomsIso_hom_mem C) h⟩
  have : (AsSmall.up.{u, u + 1, u + 1} (C := C)).IsEquivalence :=
    AsSmall.equiv.isEquivalence_functor
  refine h.trans ((isKappaCompactObject_nerveVertex_iff _).trans
    (and_congr ⟨fun h ↦ ⟨fun J _ _ ↦ ?_⟩, fun h ↦ ⟨fun J _ _ ↦ ?_⟩⟩
      (isCardinalPresentable_iff_of_isEquivalence x κ AsSmall.up)))
  · have := h.hasColimitsOfShape' J
    exact Adjunction.hasColimitsOfShape_of_equivalence e.functor
  · have := h.hasColimitsOfShape' J
    exact Adjunction.hasColimitsOfShape_of_equivalence e.inverse

/-- The ∞-category `N(C)` is `κ`-accessible in the sense of HTT Definition 5.4.2.1 if and only if
`C` is a `κ`-accessible category. -/
theorem isIndKappaAccessible_nerve_largeCategory_iff :
    IsIndKappaAccessible.{u} (nerve C) κ ↔ IsCardinalAccessibleCategory C κ := by
  have h : IsIndKappaAccessible.{u} (nerve C) κ ↔
      IsIndKappaAccessible.{u} (nerve (AsSmall.{u + 1} C)) κ := by
    rw [isIndKappaAccessible_iff, isIndKappaAccessible_iff]
    exact ⟨isKappaAccessibleQuasicategory_of_categoricalEquivalences
        (nerveRaiseHomsIso_inv_mem C),
      isKappaAccessibleQuasicategory_of_categoricalEquivalences
        (nerveRaiseHomsIso_hom_mem C)⟩
  exact h.trans (isIndKappaAccessible_nerve_iff.trans
    ⟨fun _ ↦ AsSmall.equiv.symm.isCardinalAccessibleCategory κ,
      fun _ ↦ AsSmall.equiv.isCardinalAccessibleCategory κ⟩)

variable (C) in
/-- The ∞-category `N(C)` is accessible if and only if `C` is an accessible category. -/
theorem isIndAccessible_nerve_largeCategory_iff :
    IsIndAccessible.{u} (nerve C) ↔ IsAccessibleCategory.{u} C :=
  ⟨fun ⟨κ, h⟩ ↦ have : Fact κ.IsRegular := ⟨h.1⟩
      ⟨κ, this, isIndKappaAccessible_nerve_largeCategory_iff.1 h⟩,
    fun h ↦ h.exists_cardinal.imp fun _ ⟨_, h⟩ ↦ isIndKappaAccessible_nerve_largeCategory_iff.2 h⟩

/-- The ∞-category `N(C)` is `κ`-accessible and has small colimits if and only if `C` is locally
`κ`-presentable. -/
theorem isIndKappaAccessible_and_admitsSmallColimits_nerve_largeCategory_iff :
    IsIndKappaAccessible.{u} (nerve C) κ ∧ AdmitsSmallColimits.{u, u + 1} (nerve C) ↔
      IsCardinalLocallyPresentable C κ := by
  rw [isIndKappaAccessible_nerve_largeCategory_iff,
    admitsSmallColimits_nerve_largeCategory_iff_hasColimitsOfSize]
  exact ⟨fun ⟨_, _⟩ ↦ { }, fun _ ↦ ⟨inferInstance, inferInstance⟩⟩

variable (C) in
/-- **HTT Remark A.1.1.3**, with the predicates of the Book and of Mathlib, for a category with
small sets of morphisms. -/
theorem isPresentableQuasicategory_nerve_largeCategory_iff_isLocallyPresentable :
    IsPresentableQuasicategory.{u, u + 1} (nerve C) ↔ IsLocallyPresentable.{u} C :=
  (isPresentableQuasicategory_iff_of_categoricalEquivalences
    (nerveRaiseHomsIso_inv_mem C)).trans
      ((isPresentableQuasicategory_nerve_iff_isLocallyPresentable _).trans
        ⟨fun _ ↦ AsSmall.equiv.symm.isLocallyPresentable,
          fun _ ↦ AsSmall.equiv.isLocallyPresentable⟩)

variable (C) in
/-- **HTT Remark A.1.1.3** for a category with small sets of morphisms. The ∞-category `N(C)` is
accessible with small colimits if and only if `C` is presentable in the sense of HTT Definition
A.1.1.2. -/
theorem isIndAccessible_and_admitsSmallColimits_nerve_largeCategory_iff_isOrdinaryPresentable :
    IsIndAccessible.{u} (nerve C) ∧ AdmitsSmallColimits.{u, u + 1} (nerve C) ↔
      IsOrdinaryPresentable.{u} C :=
  isPresentableQuasicategory_iff_isIndAccessible.symm.trans
    ((isPresentableQuasicategory_nerve_largeCategory_iff_isLocallyPresentable C).trans
      (isOrdinaryPresentable_iff_isLocallyPresentable C).symm)

end LargeCategory

end

end HigherToposTheory
