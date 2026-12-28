module

public import HigherToposTheory.Chapter7.HypercoverFixedCompletedEndpointComparison
import all HigherToposTheory.Chapter7.HypercoverFixedCompletedEndpointComparison
import all HigherToposTheory.Chapter7.HypercoverFixedCompletedHomMap
import all HigherToposTheory.Chapter7.HypercoverCompletedHomComparison
import all HigherToposTheory.Chapter7.HypercoverFixedLocalHomEquivalence
import all HigherToposTheory.Chapter7.HypercoverShapeCoefficients
import all HigherToposTheory.Chapter7.HypercoverMappingTransformations
import all HigherToposTheory.Chapter7.HypercoverLocalizationCylinder
import all HigherToposTheory.Chapter7.HypercoverMappingSpaces
import all HigherToposTheory.Chapter7.HypercoverIndex
import all HigherToposTheory.Chapter5.AdjointMappingSpaceDiagrams
import all HigherToposTheory.Chapter5.AdjunctionUnitComparison
import all HigherToposTheory.Chapter5.CovariantDiagramLabels
import all HigherToposTheory.Chapter5.PrintedYoneda
import all HigherToposTheory.Chapter5.CoherentCollageCylinder
import all HigherToposTheory.Chapter5.TwoVariableHomEdges
import all HigherToposTheory.Chapter6.AdjunctionCounits
import all HigherToposTheory.Chapter4.CorepresentableLeftFibrations
import HigherToposTheory.Chapter1.CoherentRealizationOpposite
import HigherToposTheory.Chapter1.HomotopyCategoryUniverseLift

/-!
# The coefficient path on the completed bounded Hom chart

The strict and native Hom paths are transported along the literal strict
coefficient edge, with one comparison on the whole chart.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet HomotopicalAlgebra
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial SSet.modelCategoryQuillen HigherToposTheory.HypercoverExInfinity

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open HypercoverInitiality HypercoverIndex CoherentHypercoverIndex HypercoverExInfinity
  LocalModelStructure HoyoisLocalizedComparison SliceClassification StrictHypercoverMapping
  NativeCoherentOpposite

universe u v
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
attribute [local instance] diagramSimplicialEnrichment kanQuillenModelCategory

private theorem postcompose_mapping_component {T D Y : SSet.{v}} {f g : D ⟶ Y}
    (W : SSet.Homotopy f g) (r : T ⟶ D) :
    homMk (homEdge (simplicialHomotopyPostcompose T W) (functionSpaceVertexEquiv T D r)) =
      eqToHom (functorHomotopyObj_post r f) ≫
        natTransHom (homotopyPrecomp r W) ≫ eqToHom (functorHomotopyObj_post r g).symm := by
  symm
  refine eqToHom_homMk_eqToHom _ _ ?_ _ _
  apply SSet.yonedaEquiv.symm.injective
  rw [homEdge_yoneda]
  change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (curry ((r ▷ Δ[1]) ≫ W.h))) = _
  rw [Equiv.symm_apply_apply]
  apply uncurry_injective
  change uncurry (curry _) = uncurry (_ ≫ curry _)
  rw [uncurry_curry, ← curry_natural_left, uncurry_curry]
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro x
  rfl

private theorem natTransHom_interchange {T D Y : SSet.{v}} {f g : D ⟶ Y} {r s : T ⟶ D}
    (W : SSet.Homotopy f g) (E : SSet.Homotopy r s) :
    natTransHom (homotopyPostcomp f E) ≫ natTransHom (homotopyPrecomp s W) =
      natTransHom (homotopyPrecomp r W) ≫ natTransHom (homotopyPostcomp g E) := by
  have h := homEdge_naturality (simplicialHomotopyPostcompose T W) (natTransEdge E)
  rw [postcompose_mapping_component W r, postcompose_mapping_component W s,
    ← mapHomotopyCategory_map_homMk, ← mapHomotopyCategory_map_homMk] at h
  have a := natTransWhiskerRight_natTransHom f rfl rfl E (homotopyPostcomp f E) rfl
  have b := natTransWhiskerRight_natTransHom g rfl rfl E (homotopyPostcomp g E) rfl
  change eqToHom (functorHomotopyObj_post r f).symm ≫
      (mapHomotopyCategory ((ihom T).map f)).map (natTransHom E) ≫
        eqToHom (functorHomotopyObj_post s f) = _ at a
  change eqToHom (functorHomotopyObj_post r g).symm ≫
      (mapHomotopyCategory ((ihom T).map g)).map (natTransHom E) ≫
        eqToHom (functorHomotopyObj_post s g) = _ at b
  rw [← a, ← b]
  have h' := congrArg (fun m ↦ eqToHom (functorHomotopyObj_post r f).symm ≫
    m ≫ eqToHom (functorHomotopyObj_post s g)) h
  simpa [natTransHom, Category.assoc] using h'


section HomPath

variable (C : Type u) [SmallCategory C] (J : GrothendieckTopology C) (X : C)

private abbrev rawNativeHom :=
  UL.map (chartSmallHom C) ≫ spacesValueUniverseLift.{u}

private def boundedCompletedHomPath
    {q₀ q₁ : BoundedMappingIndex J X ⟶ simplicialNerveFunctor.obj (raisedCompletedPresheaves C)}
    (E : SSet.Homotopy q₀ q₁) :
    SSet.Homotopy (boundedCompletedHomPair C J X (𝟙 _) q₀)
      (boundedCompletedHomPair C J X (𝟙 _) q₁) :=
  simplicialHomotopyOfCylinder (boundedCompletedHomPair C J X
    (fst (BoundedMappingIndex J X) Δ[1]) E.h)
    (by simp [boundedCompletedHomPair, CartesianMonoidalCategory.comp_lift])
    (by simp [boundedCompletedHomPair, CartesianMonoidalCategory.comp_lift])

private def liftedBoundedCompletedHomPath
    {q₀ q₁ : BoundedMappingIndex J X ⟶ simplicialNerveFunctor.obj (raisedCompletedPresheaves C)}
    (E : SSet.Homotopy q₀ q₁) :
    SSet.Homotopy (UL.map (boundedCompletedHomPair C J X (𝟙 _) q₀))
      (UL.map (boundedCompletedHomPair C J X (𝟙 _) q₁)) :=
  let H := boundedCompletedHomPath C J X E
  liftedHomotopy (UL.map H.h)
    (by rw [← UL.map_comp]; exact congrArg UL.map H.h₀)
    (by rw [← UL.map_comp]; exact congrArg UL.map H.h₁)

/-- The native endpoint of the restriction of the product comparison is the small Hom
of the same two labels. This equality also applies to the entire coefficient cylinder. -/
private theorem boundedCompletedHom_nativeEndpoint {T : SSet.{u + 1}}
    (r : T ⟶ BoundedMappingIndex J X)
    (q : T ⟶ simplicialNerveFunctor.obj (raisedCompletedPresheaves C)) :
    UL.map (boundedCompletedHomPair C J X r q) ≫ rawNativeHom C =
      UL.map (smallMappingDiagram (locallySmallPresheaves C)
        (r ≫ boundedPresheafProjectionOp J X) (q ≫ raisedCompletedPresheafHomChart C)) ≫
          spacesValueUniverseLift.{u} := by
  rw [rawNativeHom, ← Category.assoc, ← UL.map_comp, boundedCompletedHomPair_chart]

/-- Before inverting any comparison, a coefficient path gives a commuting square on
the whole original opposite bounded index. Its vertical arrows are restrictions of the
same completed Hom comparison on the whole product. -/
private theorem boundedCompletedHomComparison_naturality
    {q₀ q₁ : BoundedMappingIndex J X ⟶ simplicialNerveFunctor.obj (raisedCompletedPresheaves C)}
    (E : SSet.Homotopy q₀ q₁) :
    let P := liftedBoundedCompletedHomPath C J X E
    let W := completedPresheafSmallHomComparison C
    natTransHom (homotopyPostcomp (oppositeStrictPairing C) P) ≫
        natTransHom (homotopyPrecomp (UL.map (boundedCompletedHomPair C J X (𝟙 _) q₁)) W) =
      natTransHom (homotopyPrecomp (UL.map (boundedCompletedHomPair C J X (𝟙 _) q₀)) W) ≫
        natTransHom (homotopyPostcomp (rawNativeHom C) P) :=
  natTransHom_interchange _ _

private def completedCoefficientPath {P Q : Cᵒᵖ ⥤ SSet.{u}} (f : P ⟶ Q) :
    SSet.Homotopy (SSet.const (completedCoefficientVertex C P) : BoundedMappingIndex J X ⟶ _)
      (SSet.const (completedCoefficientVertex C Q)) := by
  let e := completedPresheafEdge C f
  let q := snd (BoundedMappingIndex J X) (Δ[1] : SSet.{u + 1}) ≫ e.val
  refine simplicialHomotopyOfCylinder q ?_ ?_
  · have h := (coherentNerveVertexEquiv (raisedCompletedPresheaves C)).injective
      (e.property.1.trans ((coherentNerveVertexEquiv (raisedCompletedPresheaves C)).apply_symm_apply P).symm)
    change SSet.yonedaEquiv (stdSimplex.δ 1 ≫ e.val) = _ at h
    rw [stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h
    dsimp only [q]
    rw [← Category.assoc, SSet.ι₀_snd, SSet.const_comp, h]
    rfl
  · have h := (coherentNerveVertexEquiv (raisedCompletedPresheaves C)).injective
      (e.property.2.trans ((coherentNerveVertexEquiv (raisedCompletedPresheaves C)).apply_symm_apply Q).symm)
    change SSet.yonedaEquiv (stdSimplex.δ 0 ≫ e.val) = _ at h
    rw [stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h
    dsimp only [q]
    rw [← Category.assoc, SSet.ι₁_snd, SSet.const_comp, h]
    rfl

end HomPath

section ComparisonSquare

private theorem interchange_with_endpoints {T D Y : SSet.{v}} {F G : D ⟶ Y} {a b : T ⟶ D}
    (W : SSet.Homotopy F G) (E : SSet.Homotopy a b)
    {A B : T ⟶ Y} (hA : a ≫ G = A) (hB : b ≫ G = B)
    (s : SSet.Homotopy (a ≫ F) A) (t : SSet.Homotopy (b ≫ F) B)
    (n : SSet.Homotopy A B)
    (hs : s.h = (homotopyPrecomp a W).h) (ht : t.h = (homotopyPrecomp b W).h)
    (hn : n.h = (homotopyPostcomp G E).h) :
    natTransHom (homotopyPostcomp F E) ≫ natTransHom t = natTransHom s ≫ natTransHom n := by
  subst A B
  rw [natTransHom_congr hs, natTransHom_congr ht, natTransHom_congr hn]
  exact natTransHom_interchange W E

variable (C : Type u) [SmallCategory C] (J : GrothendieckTopology C) (X : C)

private abbrev boundedNativeHomEndpoint
    (q : BoundedMappingIndex J X ⟶ simplicialNerveFunctor.obj (raisedCompletedPresheaves C)) :=
  UL.map (smallMappingDiagram (locallySmallPresheaves C)
    (𝟙 _ ≫ boundedPresheafProjectionOp J X) (q ≫ raisedCompletedPresheafHomChart C)) ≫
      spacesValueUniverseLift.{u}

private def boundedCompletedNativePath
    {q₀ q₁ : BoundedMappingIndex J X ⟶ simplicialNerveFunctor.obj (raisedCompletedPresheaves C)}
    (E : SSet.Homotopy q₀ q₁) :
    SSet.Homotopy (boundedNativeHomEndpoint C J X q₀) (boundedNativeHomEndpoint C J X q₁) :=
  let H := homotopyPostcomp (rawNativeHom C) (liftedBoundedCompletedHomPath C J X E)
  simplicialHomotopyOfCylinder H.h
    (H.h₀.trans (boundedCompletedHom_nativeEndpoint C J X (𝟙 _) q₀))
    (H.h₁.trans (boundedCompletedHom_nativeEndpoint C J X (𝟙 _) q₁))

/-- Naturality with the very bounded comparison representatives and their stated native
endpoints. Specializing both labels to constant vertices retains the fixed-coefficient
comparison at both ends. -/
private theorem boundedCompletedHomComparison_naturality_chart
    {q₀ q₁ : BoundedMappingIndex J X ⟶ simplicialNerveFunctor.obj (raisedCompletedPresheaves C)}
    (E : SSet.Homotopy q₀ q₁) :
    natTransHom (homotopyPostcomp (oppositeStrictPairing C)
        (liftedBoundedCompletedHomPath C J X E)) ≫
      natTransHom (boundedCompletedHomComparison C J X (𝟙 _) q₁) =
    natTransHom (boundedCompletedHomComparison C J X (𝟙 _) q₀) ≫
      natTransHom (boundedCompletedNativePath C J X E) :=
  interchange_with_endpoints (completedPresheafSmallHomComparison C)
    (liftedBoundedCompletedHomPath C J X E)
    (boundedCompletedHom_nativeEndpoint C J X (𝟙 _) q₀)
    (boundedCompletedHom_nativeEndpoint C J X (𝟙 _) q₁)
    (boundedCompletedHomComparison C J X (𝟙 _) q₀)
    (boundedCompletedHomComparison C J X (𝟙 _) q₁)
    (boundedCompletedNativePath C J X E) rfl rfl rfl


end ComparisonSquare

section CoefficientLabel

private theorem reversal_double (A : SmallSimplicialCategory.{u}) :
    (opFunctorCompOpFunctorIso.app (simplicialNerveFunctor.obj A)).inv ≫
      opFunctor.map (reversedNerveIso A).hom ≫ (reversedNerveIso (NativeCoherentOpposite.O A)).hom =
    simplicialNerveFunctor.map (toOpOpHom A) := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro σ
  let T := cosimplicialThickening.{u}.obj n.unop
  let r := revForward.{u} n.unop
  have h : r ≫ enrichedOp.map r = toOpOpHom T := by
    let : IsIso (opOpHom T) := (involution.app T).isIso_hom
    apply (cancel_mono (opOpHom T)).1
    rw [Category.assoc]
    exact (stdOppositeIso n.unop).hom_inv_id.trans ((involution.app T).inv_hom_id).symm
  change r ≫ enrichedOp.map (r ≫ enrichedOp.map σ) = σ ≫ toOpOpHom A
  rw [Functor.map_comp, ← Category.assoc, h]
  exact (involution.inv.naturality σ).symm

/-- The two reversals of the coefficient label preserve the exact coefficient edge
under the enriched double-opposite functor. -/
private theorem completedCoefficientNerveLabel {C : Type u} [SmallCategory C]
    {P Q : Cᵒᵖ ⥤ SSet.{u}} (f : P ⟶ Q) :
    (completedPresheafEdge C f).val ≫ dualCoefficientLabel C ≫
      (reversedNerveIso (NativeCoherentOpposite.O (raisedCompletedPresheaves C))).hom =
    ((completedPresheafEdge C f).map (toOpOpHom (raisedCompletedPresheaves C))).val := by
  rw [dualCoefficientLabel, Category.assoc, reversal_double]
  rfl

private abbrev Nerve := simplicialNerveFunctor.{u}

private theorem enrichedIntervalNerveIso_inv :
    enrichedIntervalNerveIso.{u}.inv =
      SSet.yonedaEquiv.symm (𝟙 enrichedCollageInterval.{u}) := by
  apply (cancel_mono enrichedIntervalNerveIso.hom).1
  rw [Iso.inv_hom_id]
  apply intervalMap_ext
  apply ConcreteCategory.hom_ext
  intro v
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
  change stdSimplex.obj₀Equiv.symm i = enrichedIntervalNerveIso.hom.app (op ⦋0⦌)
    ((SSet.yonedaEquiv.symm (𝟙 enrichedCollageInterval.{u})).app
      (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i))
  rw [enrichedIntervalNerveIso_vertex, ← yonedaEquiv_vertex]
  apply congrArg stdSimplex.obj₀Equiv.symm
  rw [coherentNerveVertexEquiv_eval, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
  rfl

private theorem intervalNerve_eq_map {A : SmallSimplicialCategory.{u}}
    (q : (Δ[1] : SSet.{u}) ⟶ Nerve.obj A) :
    enrichedIntervalNerveIso.hom ≫ q = Nerve.map (SSet.yonedaEquiv q) := by
  apply (cancel_epi enrichedIntervalNerveIso.inv).1
  rw [Iso.inv_hom_id_assoc, enrichedIntervalNerveIso_inv]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  exact (Category.id_comp _).symm

private def enrichedCylinderPair {I A B : SmallSimplicialCategory.{u}}
    (q : (Δ[1] : SSet.{u}) ⟶ Nerve.obj A) (p : I ⟶ B) :
    simplicialCollage (𝟙 I) ⟶ SimplicialCategoryProduct.obj A B :=
  SimplicialCategoryProduct.pair
    (identityCollageIntervalProjection I ≫ SSet.yonedaEquiv q)
    (identityCollageCategoryProjection I ≫ p)

/-- The Hom label on a simplex of the coefficient cylinder is the pair of its
actual coefficient simplex and its original refinement simplex. -/
private theorem enrichedCylinderPair_nerve {I A B : SmallSimplicialCategory.{u}}
    (q : (Δ[1] : SSet.{u}) ⟶ Nerve.obj A) (p : I ⟶ B) :
    (coherentIdentityCollageIso I).inv ≫ Nerve.map (enrichedCylinderPair q p) =
      lift (snd (Nerve.obj I) Δ[1] ≫ q) (fst (Nerve.obj I) Δ[1] ≫ Nerve.map p) ≫
        nerveProductPair A B := by
  apply (cancel_epi (coherentIdentityCollageIso I).hom).1
  rw [Iso.hom_inv_id_assoc, CartesianMonoidalCategory.comp_lift_assoc, ← Category.assoc _ _ q,
    coherentIdentityCollageIso_hom_snd, Category.assoc, intervalNerve_eq_map,
    ← Category.assoc _ _ (Nerve.map p), coherentIdentityCollageIso_hom_fst,
    ← Nerve.map_comp, ← Nerve.map_comp]
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro σ
  change σ.comp SSet.{u} (enrichedCylinderPair q p) =
    SimplicialCategoryProduct.pair
      (σ.comp SSet.{u} (identityCollageIntervalProjection I ≫ SSet.yonedaEquiv q))
      (σ.comp SSet.{u} (identityCollageCategoryProjection I ≫ p))
  exact EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun _ _ ↦ Category.comp_id _)

private abbrev oppositeCompletedCategory (C : Type u) [SmallCategory C] :=
  NativeCoherentOpposite.O (raisedCompletedPresheaves C)

private def completedCoefficientCollageHom (C : Type u) [SmallCategory C]
    {P Q : Cᵒᵖ ⥤ SSet.{u}} (f : P ⟶ Q) :
    EnrichedFunctor SSet.{u + 1} (simplicialCollage (𝟙 (oppositeCompletedCategory C))) KanCat.{u + 1} :=
  (enrichedCylinderPair ((completedPresheafEdge C f).map
      (toOpOpHom (raisedCompletedPresheaves C))).val (𝟙 (oppositeCompletedCategory C))).comp _
    (coherentTwoVariableHom (oppositeCompletedCategory C)
      (fun x y ↦ raisedCompletedPresheaves_kan C y.unop x.unop))

/-- The strict horizontal prism is the nerve of the enriched Hom of the coefficient
collage, with the actual bounded projection and the stage-zero unit point. -/
private theorem completedCoefficientPath_strict_cylinder (C : Type u) [SmallCategory C]
    (J : GrothendieckTopology C) (X : C)
    {P Q : Cᵒᵖ ⥤ SSet.{u}} (f : P ⟶ Q) :
    (homotopyPostcomp (oppositeStrictPairing C)
      (liftedBoundedCompletedHomPath C J X (completedCoefficientPath C J X f))).h =
    (liftedCylinderIso _).inv ≫
      UL.map ((boundedRaisedHomProjection C J X ▷ (Δ[1] : SSet.{u + 1})) ≫
        (coherentIdentityCollageIso (oppositeCompletedCategory C)).inv) ≫
      liftedSimplicialNerveMap (completedCoefficientCollageHom C f) := by
  let S := BoundedMappingIndex J X
  let D := (Δ[1] : SSet.{u + 1})
  let g := boundedRaisedHomProjection C J X
  let R := oppositeCompletedCategory C
  let q := ((completedPresheafEdge C f).map (toOpOpHom (raisedCompletedPresheaves C))).val
  let p := boundedCompletedHomPair C J X (fst S D) (snd S D ≫ (completedPresheafEdge C f).val)
  change ((liftedCylinderIso S).inv ≫ UL.map p) ≫ oppositeStrictPairing C = _
  rw [Category.assoc, oppositeStrictPairing, strictNervePairing, map_nerveHomDiagram]
  have h₀ : p ≫ fst (oppositeChartSource C).op (oppositeChartSource C) ≫
      (reversedNerveIso R).hom = snd S D ≫ q := by
    dsimp only [p]
    rw [boundedCompletedHomPair, CartesianMonoidalCategory.lift_fst_assoc,
      Category.assoc, Category.assoc, completedCoefficientNerveLabel]
  have h₁ : p ≫ snd (oppositeChartSource C).op (oppositeChartSource C) = fst S D ≫ g := by
    dsimp only [p]
    rw [boundedCompletedHomPair, CartesianMonoidalCategory.lift_snd]
  change (liftedCylinderIso S).inv ≫ nerveHomDiagram _ _ _ = _
  rw [h₀, h₁, nerveHomDiagram, completedCoefficientCollageHom,
    ← StrictDiagram.liftedSimplicialNerveMap_precomp]
  have hq : (g ▷ D) ≫ (coherentIdentityCollageIso R).inv ≫
      simplicialNerveFunctor.map (enrichedCylinderPair q (𝟙 R)) =
    lift (snd S D ≫ q) (fst S D ≫ g) ≫ nerveProductPair _ _ := by
    rw [enrichedCylinderPair_nerve, CartesianMonoidalCategory.comp_lift_assoc]
    rw [CartesianMonoidalCategory.whiskerRight_snd_assoc,
      CartesianMonoidalCategory.whiskerRight_fst_assoc, Nerve.map_id, Category.comp_id]
  rw [← hq]
  simp only [UL.map_comp, Category.assoc]
  rfl


end CoefficientLabel

section Composition

variable (C : Type u) [SmallCategory C]

/-- Composition of the ordinary representatives of the stage-zero arrows is
composition of the actual arrows in the completed presheaf nerve. -/
private theorem completedPresheafEdge_homMk_comp {P Q R : Cᵒᵖ ⥤ SSet.{u}}
    (f : P ⟶ Q) (g : Q ⟶ R) :
    let F := toRaisedCompletedPresheaves C
    homMk (simplicialNerveEdge (F.map f)) ≫ homMk (simplicialNerveEdge (F.map g)) =
      homMk (simplicialNerveEdge (F.map (f ≫ g))) := by
  dsimp only
  rw [Functor.map_comp, homMk_simplicialNerveEdge_comp]


end Composition

section OriginalCylinder

variable (C : Type u) [SmallCategory C] (J : GrothendieckTopology C) (X : C)
  {P Q : Cᵒᵖ ⥤ SSet.{u}}

private abbrev fixedCompletedStrictPathClass (g : P ⟶ Q) :=
  natTransHom (homotopyPostcomp (oppositeStrictPairing C)
    (liftedBoundedCompletedHomPath C J X (completedCoefficientPath C J X g)))

private abbrev coefficientNerve := simplicialNerveFunctor.obj (raisedCompletedPresheaves C)

private abbrev strictEndpoint (P : Cᵒᵖ ⥤ SSet.{u}) :=
  UL.map (boundedCompletedHomPair C J X (𝟙 _) (SSet.const (completedCoefficientVertex C P))) ≫
    oppositeStrictPairing C

private def strictCoefficientPairing :
    UL.obj (BoundedMappingIndex J X) ⊗ UL.obj (coefficientNerve C) ⟶ spaces.{u + 1} :=
  Functor.LaxMonoidal.μ UL _ _ ≫
    UL.map (boundedCompletedHomPair C J X (fst _ _) (snd _ _)) ≫ oppositeStrictPairing C

private abbrev strictCoefficientAction :=
  homotopyCategoryULiftUp.{u + 2} (coefficientNerve C) ⋙
    mapHomotopyCategory (curry (strictCoefficientPairing C J X))

private theorem strictCoefficientAction_obj (P : Cᵒᵖ ⥤ SSet.{u}) :
    (strictCoefficientAction C J X).obj
      (HomotopyCategory.mk (simplicialNerveVertex ((toRaisedCompletedPresheaves C).obj P))) =
    functorHomotopyObj (strictEndpoint C J X P) := by
  have hP : simplicialNerveVertex ((toRaisedCompletedPresheaves C).obj P) =
      completedCoefficientVertex C P := by
    apply (coherentNerveVertexEquiv (raisedCompletedPresheaves C)).injective
    rw [completedCoefficientVertex, Equiv.apply_symm_apply, coherentNerveVertexEquiv_eval]
    rfl
  rw [hP]
  change (mapHomotopyCategory (curry (strictCoefficientPairing C J X))).obj
    (HomotopyCategory.mk (ULift.up (completedCoefficientVertex C P))) = _
  rw [mapHomotopyCategory_obj_mk]
  apply congrArg HomotopyCategory.mk
  apply SSet.yonedaEquiv.symm.injective
  simp only [functionSpaceVertexEquiv, Equiv.trans_apply, curryHomEquiv'_apply, Iso.homCongr_apply,
    Iso.refl_hom, Category.comp_id, Equiv.symm_apply_apply]
  rw [← SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero, ← curry_natural_left,
    curry', ← curry_natural_left]
  apply congrArg curry
  let T := BoundedMappingIndex J X
  let A := coefficientNerve C
  let D := (Δ[0] : SSet.{u + 2})
  let p := completedCoefficientVertex C P
  have hp : UL.obj T ◁ (SSet.const (ULift.up p) : D ⟶ UL.obj A) ≫
      Functor.LaxMonoidal.μ UL T A =
      fst (UL.obj T) D ≫ UL.map (lift (𝟙 T) (SSet.const p)) := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨x⟩, y⟩
    change (Functor.LaxMonoidal.μ UL T A).app d
        ⟨ULift.up x, ULift.up ((SSet.const p : T ⟶ A).app d x)⟩ =
      ULift.up (x, (SSet.const p : T ⟶ A).app d x)
    exact uliftFunctor_μ_app d _ _
  rw [strictCoefficientPairing, ← Category.assoc, hp, Category.assoc, ← UL.map_comp_assoc,
    CartesianMonoidalCategory.rightUnitor_hom, CartesianMonoidalCategory.whiskerLeft_fst_assoc]
  apply congrArg (fun m ↦ fst (UL.obj T) D ≫ UL.map m ≫ oppositeStrictPairing C)
  rw [boundedCompletedHomPair, CartesianMonoidalCategory.comp_lift,
    CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_snd_assoc]
  rfl

private theorem fixedCompletedStrictPathClass_action {P Q : Cᵒᵖ ⥤ SSet.{u}} (g : P ⟶ Q) :
    fixedCompletedStrictPathClass C J X g =
      eqToHom (strictCoefficientAction_obj C J X P).symm ≫
        (strictCoefficientAction C J X).map
          (homMk (simplicialNerveEdge ((toRaisedCompletedPresheaves C).map g))) ≫
        eqToHom (strictCoefficientAction_obj C J X Q) := by
  change _ = eqToHom _ ≫
    (mapHomotopyCategory (curry (strictCoefficientPairing C J X))).map
      ((homotopyCategoryULiftUp.{u + 2} (coefficientNerve C)).map
        (homMk (simplicialNerveEdge ((toRaisedCompletedPresheaves C).map g)))) ≫ eqToHom _
  rw [homotopyCategoryULiftUp_map, mapHomotopyCategory_map_homMk]
  symm
  unfold fixedCompletedStrictPathClass natTransHom
  refine eqToHom_homMk_eqToHom _ _ ?_ _ _
  simp only [Edge.map_edge, edgeULiftUp, natTransEdge, Edge.mk_edge]
  rw [← completedPresheafEdge_yoneda]
  have he : ULift.up (SSet.yonedaEquiv (completedPresheafEdge C g).val) =
      SSet.yonedaEquiv ((uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫
        UL.map (completedPresheafEdge C g).val) := rfl
  rw [he, ← SSet.yonedaEquiv_comp, ← curry_natural_left]
  apply congrArg SSet.yonedaEquiv
  apply congrArg curry
  let T := BoundedMappingIndex J X
  let A := coefficientNerve C
  let D := (Δ[1] : SSet.{u + 1})
  let e := (completedPresheafEdge C g).val
  let j := (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv
  have hμ : UL.obj T ◁ (j ≫ UL.map e) ≫ Functor.LaxMonoidal.μ UL T A =
      (liftedCylinderIso T).inv ≫ UL.map (T ◁ e) := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨x⟩, y⟩
    change (Functor.LaxMonoidal.μ UL T A).app d
        ⟨ULift.up x, ULift.up (e.app d (j.app d y).down)⟩ =
      ULift.up (x, e.app d (j.app d y).down)
    exact uliftFunctor_μ_app d _ _
  change UL.obj T ◁ (j ≫ UL.map e) ≫ strictCoefficientPairing C J X =
    ((liftedCylinderIso T).inv ≫ UL.map (boundedCompletedHomPair C J X (fst T D)
      (snd T D ≫ e))) ≫ oppositeStrictPairing C
  rw [strictCoefficientPairing, ← Category.assoc, hμ, Category.assoc, ← UL.map_comp_assoc,
    Category.assoc]
  apply congrArg (fun m ↦ (liftedCylinderIso T).inv ≫ UL.map m ≫ oppositeStrictPairing C)
  rw [boundedCompletedHomPair, CartesianMonoidalCategory.comp_lift,
    CartesianMonoidalCategory.whiskerLeft_fst_assoc, CartesianMonoidalCategory.whiskerLeft_snd_assoc]
  rfl

/-- The raised strict cylinders compose along the literal presheaf maps. -/
private theorem fixedCompletedStrictPathClass_comp {P Q R : Cᵒᵖ ⥤ SSet.{u}}
    (g : P ⟶ Q) (f : Q ⟶ R) :
    fixedCompletedStrictPathClass C J X g ≫ fixedCompletedStrictPathClass C J X f =
      fixedCompletedStrictPathClass C J X (g ≫ f) := by
  simp only [fixedCompletedStrictPathClass_action, Category.assoc, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp]
  rw [← Category.assoc ((strictCoefficientAction C J X).map
    (homMk (simplicialNerveEdge ((toRaisedCompletedPresheaves C).map g)))),
    ← Functor.map_comp, completedPresheafEdge_homMk_comp]

end OriginalCylinder

end
end HigherToposTheory.HoyoisTestSpaceNaturality
