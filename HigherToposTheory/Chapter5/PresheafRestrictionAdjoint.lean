module

public import HigherToposTheory.Chapter5.LocallySmallYoneda
public import HigherToposTheory.Chapter5.PresheafUniversalProperty
public import HigherToposTheory.Chapter5.AdjointColimitPreservation
public import HigherToposTheory.Chapter5.AdjunctionEquivalences
import all HigherToposTheory.Chapter4.GeneralLeftExtension
import all HigherToposTheory.Chapter4.GeneralLeftKanExtensionAdjunction
import all HigherToposTheory.Chapter4.GeometricUniverseLift
import all HigherToposTheory.Chapter5.PresheafUniversalProperty
import all HigherToposTheory.Chapter5.PrintedYonedaNaturality
import all HigherToposTheory.Chapter5.PrintedYoneda
import all HigherToposTheory.Chapter5.PrintedYonedaMapping
import all HigherToposTheory.Chapter5.PrintedYonedaStrictSectionEquivalence
import all HigherToposTheory.Chapter5.LocalizationUniversalProperty
import all HigherToposTheory.Chapter5.LocalizationColimits
import all HigherToposTheory.Chapter1.SpacesComponents
import HigherToposTheory.Chapter1.FunctorSimplicialSetEdges
import HigherToposTheory.Chapter4.CocartesianLeftKanExtension
import HigherToposTheory.Chapter4.SpacesColimitExistence
import HigherToposTheory.Chapter4.PointwiseKanExtensionSection
import HigherToposTheory.Chapter4.PointwiseKanExtensionTheorem
import HigherToposTheory.Chapter4.FullInclusionKanExtension
import HigherToposTheory.Chapter4.FullInclusionKanExtensionFunctor
import HigherToposTheory.Chapter4.NecklaceReplacement
import HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness
import HigherToposTheory.Chapter5.PresheafLimitsColimits
import HigherToposTheory.Chapter7.YonedaPathComponents
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
# Left adjoint to presheaf restriction (HTT Proposition 5.2.6.3)

For any functor `f : A ⟶ B` between small quasicategories, precomposition
`G = (pre (L.map (opFunctor.map f))).app spaces.{u} : P(B) ⟶ P(A)` admits a
left adjoint `Pf : P(A) ⟶ P(B)` which preserves small colimits and satisfies
`printedYonedaEmbedding A ≫ Pf ≃ L.map f ≫ printedYonedaEmbedding B`.

## Proof outline

1. **Existence of `Pf ⊣ G`**: Factor `LeftExtensionCylinder.projection (opFunctor.map f)`
   as an inner anodyne map followed by an inner fibration in `SSet.{u}`, lift to
   `SSet.{u + 1}` via `SSet.uliftFunctor`, verify that every comma link is `u`-small
   (`small_commaLink`) so `spaces.{u}` supplies all pointwise left Kan extensions
   (`exists_colimitDiagram_spaces`), take a strict section of the resulting trivial
   Kan fibration, and apply HTT Proposition 4.3.3.7 (`LeftKanExtension.leftKanExtension_isLeftAdjoint`).
2. **Compatibility with Yoneda**: Combine the Yoneda naturality prism
   `printedYonedaNaturality f : j_A ⟹ L(f) ≫ j_B ≫ G` with a counit `ε : G ≫ Pf ⟹ 𝟙`
   to form a natural transformation `θ : j_A ≫ Pf ⟹ L(f) ≫ j_B`. At each vertex `a`,
   `nonempty_corepresentableBy_printedYonedaVertex` (HTT Lemma 5.1.5.2) and Yoneda in
   the homotopy category show that `θ_a` is an isomorphism, so `j_A ≫ Pf ≃ L(f) ≫ j_B`.
3. **Colimit preservation and uniqueness**: `Pf` preserves small colimits as a left
   adjoint (`IsQuasicategoryLeftAdjoint.isColimitDiagram_comp`), and any colimit-preserving
   functor `P'` with `j_A ≫ P' ≃ L(f) ≫ j_B` is homotopic to `Pf` by HTT Theorem 5.1.5.6,
   hence also left adjoint to `G`.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Universe lift of `LeftExtensionCylinder` -/

private theorem mapHomotopyCategory_comp {A B C : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    SSet.mapHomotopyCategory (f ≫ g) = SSet.mapHomotopyCategory f ⋙ SSet.mapHomotopyCategory g :=
  congrArg CategoryTheory.Cat.Hom.toFunctor (SSet.hoFunctor.map_comp f g)

private theorem ι₀_whiskerRight {A B : SSet.{u}} (f : A ⟶ B) :
    SSet.ι₀ ≫ (f ▷ (Δ[1] : SSet.{u})) = f ≫ SSet.ι₀ := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀]

private theorem ι₁_whiskerRight {A B : SSet.{u}} (f : A ⟶ B) :
    SSet.ι₁ ≫ (f ▷ (Δ[1] : SSet.{u})) = f ≫ SSet.ι₁ := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁]

private theorem ulift_preserves_walkingSpan :
    PreservesColimitsOfShape WalkingSpan SSet.uliftFunctor.{u + 1, u} := by
  unfold SSet.uliftFunctor SimplicialObject.whiskering
  infer_instance

private def uliftIntervalProdIso (K : SSet.{u}) :
    (SSet.uliftFunctor.{u + 1, u}).obj K ⊗ (Δ[1] : SSet.{u + 1}) ≅
      (SSet.uliftFunctor.{u + 1, u}).obj (K ⊗ (Δ[1] : SSet.{u})) := by
  let L := SSet.uliftFunctor.{u + 1, u}
  exact tensorIso (Iso.refl (L.obj K)) (uliftStdIso.{u, u + 1} ⦋1⦌).symm ≪≫
    asIso (Functor.LaxMonoidal.μ L K (Δ[1] : SSet.{u}))

private theorem exists_edge_of_mk {X : SSet.{u}} [X.Quasicategory] {x y : X _⦋0⦌}
    (f : SSet.HomotopyCategory.mk x ⟶ SSet.HomotopyCategory.mk y) :
    ∃ e : X.Edge x y, SSet.HomotopyCategory.homMk e = f := by
  obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom f
  exact ⟨e, he⟩

/-- Functorial action of `F : X ⟶ Y` on morphisms `mk x ⟶ mk y` with explicit
endpoints `mk (F.app (op ⦋0⦌) x) ⟶ mk (F.app (op ⦋0⦌) y)`, avoiding `isDefEq`
unfolding of `mapHomotopyCategory F`. -/
private def mapMkHom {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (F : X ⟶ Y) {x y : X _⦋0⦌}
    (α : SSet.HomotopyCategory.mk x ⟶ SSet.HomotopyCategory.mk y) :
    SSet.HomotopyCategory.mk (F.app (op ⦋0⦌) x) ⟶
      SSet.HomotopyCategory.mk (F.app (op ⦋0⦌) y) :=
  SSet.HomotopyCategory.homMk ((exists_edge_of_mk α).choose.map F)

private theorem mapMkHom_homMk {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (F : X ⟶ Y) {x y : X _⦋0⦌} (e : X.Edge x y) :
    mapMkHom F (SSet.HomotopyCategory.homMk e) = SSet.HomotopyCategory.homMk (e.map F) := by
  unfold mapMkHom
  have heq : SSet.HomotopyCategory.homMk (exists_edge_of_mk (SSet.HomotopyCategory.homMk e)).choose ≫
      SSet.HomotopyCategory.homMk (Edge.id y) = SSet.HomotopyCategory.homMk e := by
    rw [SSet.HomotopyCategory.homMk_id, Category.comp_id]
    exact (exists_edge_of_mk (SSet.HomotopyCategory.homMk e)).choose_spec
  obtain ⟨c⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq heq
  have hF := SSet.HomotopyCategory.homMk_comp_homMk (c.map F)
  have hid : (Edge.id y).map F = Edge.id (F.app (op ⦋0⦌) y) := by
    apply Edge.ext
    exact SSet.σ_naturality_apply F 0 y
  rw [hid, SSet.HomotopyCategory.homMk_id, Category.comp_id] at hF
  exact hF

private theorem mapMkHom_id {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (F : X ⟶ Y) (x : X _⦋0⦌) :
    mapMkHom F (𝟙 (SSet.HomotopyCategory.mk x)) =
      𝟙 (SSet.HomotopyCategory.mk (F.app (op ⦋0⦌) x)) := by
  rw [← SSet.HomotopyCategory.homMk_id, mapMkHom_homMk]
  have hid : (Edge.id x).map F = Edge.id (F.app (op ⦋0⦌) x) :=
    Edge.ext (SSet.σ_naturality_apply F 0 x)
  rw [hid, SSet.HomotopyCategory.homMk_id]

private theorem mapMkHom_comp {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (F : X ⟶ Y) {x y z : X _⦋0⦌}
    (α : SSet.HomotopyCategory.mk x ⟶ SSet.HomotopyCategory.mk y)
    (β : SSet.HomotopyCategory.mk y ⟶ SSet.HomotopyCategory.mk z) :
    mapMkHom F (α ≫ β) = mapMkHom F α ≫ mapMkHom F β := by
  obtain ⟨e₁, rfl⟩ := exists_edge_of_mk α
  obtain ⟨e₂, rfl⟩ := exists_edge_of_mk β
  obtain ⟨e₃, he₃⟩ := exists_edge_of_mk (SSet.HomotopyCategory.homMk e₁ ≫ SSet.HomotopyCategory.homMk e₂)
  obtain ⟨c⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq he₃.symm
  rw [← he₃, mapMkHom_homMk, mapMkHom_homMk, mapMkHom_homMk]
  exact (SSet.HomotopyCategory.homMk_comp_homMk (c.map F)).symm

private theorem mapMkHom_comp_functor {X Y Z : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    [Z.Quasicategory] (F : X ⟶ Y) (G : Y ⟶ Z) {x y : X _⦋0⦌}
    (α : SSet.HomotopyCategory.mk x ⟶ SSet.HomotopyCategory.mk y) :
    mapMkHom (F ≫ G) α = mapMkHom G (mapMkHom F α) := by
  obtain ⟨e, rfl⟩ := exists_edge_of_mk α
  rw [mapMkHom_homMk, mapMkHom_homMk, mapMkHom_homMk]
  rfl

private theorem mapMkHom_eq_mapHomotopyCategory {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (F : X ⟶ Y) {x y : X _⦋0⦌}
    (α : SSet.HomotopyCategory.mk x ⟶ SSet.HomotopyCategory.mk y) :
    mapMkHom F α =
      eqToHom (SSet.mapHomotopyCategory_obj_mk F x).symm ≫
        (SSet.mapHomotopyCategory F).map α ≫
        eqToHom (SSet.mapHomotopyCategory_obj_mk F y) := by
  obtain ⟨e, rfl⟩ := exists_edge_of_mk α
  rw [mapMkHom_homMk, SSet.mapHomotopyCategory_map_homMk]
  change _ = 𝟙 _ ≫ _ ≫ 𝟙 _
  simp

set_option backward.isDefEq.respectTransparency false in
private theorem bijective_unit_mapMkHom {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {L : C ⟶ D} {R : D ⟶ C} (η : AdjunctionUnitTransformation L R) (hη : η.IsUnit)
    (x : C _⦋0⦌) (y : D _⦋0⦌) :
    Function.Bijective (fun (β : SSet.HomotopyCategory.mk (L.app (op ⦋0⦌) x) ⟶
        SSet.HomotopyCategory.mk y) ↦
      SSet.HomotopyCategory.homMk (η.component x) ≫ mapMkHom R β) := by
  have hb := bijective_ordinaryUnit η hη (SSet.HomotopyCategory.mk x) (SSet.HomotopyCategory.mk y)
  have heq : (fun (β : SSet.HomotopyCategory.mk (L.app (op ⦋0⦌) x) ⟶
        SSet.HomotopyCategory.mk y) ↦
      SSet.HomotopyCategory.homMk (η.component x) ≫ mapMkHom R β) =
      fun β ↦ (ordinaryUnit η).app (SSet.HomotopyCategory.mk x) ≫
        (SSet.mapHomotopyCategory R).map β := by
    funext β
    obtain ⟨e, rfl⟩ := exists_edge_of_mk β
    rw [mapMkHom_homMk, ordinaryUnit_app, SSet.mapHomotopyCategory_map_homMk]
  rw [heq]
  exact hb

private theorem homMk_ofEq {X : SSet.{u}} {x y x' y' : X _⦋0⦌}
    (e : X.Edge x y) (hx : x = x') (hy : y = y') :
    SSet.HomotopyCategory.homMk (e.ofEq hx hy) =
      eqToHom (congrArg SSet.HomotopyCategory.mk hx.symm) ≫
        SSet.HomotopyCategory.homMk e ≫
        eqToHom (congrArg SSet.HomotopyCategory.mk hy) := by
  subst hx hy
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact congrArg SSet.HomotopyCategory.homMk (Edge.ext rfl)

private theorem evalAtVertex_functionSpaceVertexEquiv {K C : SSet.{u}}
    (F : K ⟶ C) (x : K _⦋0⦌) :
    (evalAtVertex x C).app (op ⦋0⦌) (SSet.functionSpaceVertexEquiv K C F) =
      F.app (op ⦋0⦌) x := by
  have h := congrArg SSet.yonedaEquiv (comp_evalAtVertex x (SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv K C F)))
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h
  refine h.trans ?_
  have hu : uncurry (SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv K C F)) =
      fst K Δ[0] ≫ F := by
    rw [functionSpaceVertexEquiv_eq_yoneda_curry_fst, Equiv.symm_apply_apply, uncurry_curry]
  rw [hu, ← Category.assoc, CartesianMonoidalCategory.lift_fst, SSet.yonedaEquiv_comp,
    SSet.yonedaEquiv_const]

private theorem uliftIntervalProdIso_ι₀ (K : SSet.{u}) :
    SSet.ι₀ ≫ (uliftIntervalProdIso K).hom =
      (SSet.uliftFunctor.{u + 1, u}).map (SSet.ι₀ : K ⟶ K ⊗ Δ[1]) := by
  rw [uliftIntervalProdIso, Iso.trans_hom, asIso_hom, ← Category.assoc]
  rw [← IsIso.eq_comp_inv]
  apply CartesianMonoidalCategory.hom_ext
  · have hfst : inv (Functor.LaxMonoidal.μ SSet.uliftFunctor.{u + 1, u} K Δ[1]) ≫
        fst (SSet.uliftFunctor.{u + 1, u}.obj K) (SSet.uliftFunctor.{u + 1, u}.obj Δ[1]) =
        SSet.uliftFunctor.{u + 1, u}.map (fst K Δ[1]) := by
      rw [IsIso.inv_comp_eq, Functor.Monoidal.μ_fst]
    rw [Category.assoc, Category.assoc, hfst, ← Functor.map_comp]
    simp [SSet.ι₀, tensorIso]
  · have hsnd : inv (Functor.LaxMonoidal.μ SSet.uliftFunctor.{u + 1, u} K Δ[1]) ≫
        snd (SSet.uliftFunctor.{u + 1, u}.obj K) (SSet.uliftFunctor.{u + 1, u}.obj Δ[1]) =
        SSet.uliftFunctor.{u + 1, u}.map (snd K Δ[1]) := by
      rw [IsIso.inv_comp_eq, Functor.Monoidal.μ_snd]
    rw [Category.assoc, Category.assoc, hsnd, ← Functor.map_comp]
    simp only [SSet.ι₀, tensorIso, Iso.refl_hom, Iso.symm_hom,
      CartesianMonoidalCategory.tensorHom_snd, CartesianMonoidalCategory.lift_snd,
      CartesianMonoidalCategory.lift_snd_assoc]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
    apply ULift.ext
    rfl

private theorem uliftIntervalProdIso_ι₁ (K : SSet.{u}) :
    SSet.ι₁ ≫ (uliftIntervalProdIso K).hom =
      (SSet.uliftFunctor.{u + 1, u}).map (SSet.ι₁ : K ⟶ K ⊗ Δ[1]) := by
  rw [uliftIntervalProdIso, Iso.trans_hom, asIso_hom, ← Category.assoc]
  rw [← IsIso.eq_comp_inv]
  apply CartesianMonoidalCategory.hom_ext
  · have hfst : inv (Functor.LaxMonoidal.μ SSet.uliftFunctor.{u + 1, u} K Δ[1]) ≫
        fst (SSet.uliftFunctor.{u + 1, u}.obj K) (SSet.uliftFunctor.{u + 1, u}.obj Δ[1]) =
        SSet.uliftFunctor.{u + 1, u}.map (fst K Δ[1]) := by
      rw [IsIso.inv_comp_eq, Functor.Monoidal.μ_fst]
    rw [Category.assoc, Category.assoc, hfst, ← Functor.map_comp]
    simp [SSet.ι₁, tensorIso]
  · have hsnd : inv (Functor.LaxMonoidal.μ SSet.uliftFunctor.{u + 1, u} K Δ[1]) ≫
        snd (SSet.uliftFunctor.{u + 1, u}.obj K) (SSet.uliftFunctor.{u + 1, u}.obj Δ[1]) =
        SSet.uliftFunctor.{u + 1, u}.map (snd K Δ[1]) := by
      rw [IsIso.inv_comp_eq, Functor.Monoidal.μ_snd]
    rw [Category.assoc, Category.assoc, hsnd, ← Functor.map_comp]
    simp only [SSet.ι₁, tensorIso, Iso.refl_hom, Iso.symm_hom,
      CartesianMonoidalCategory.tensorHom_snd, CartesianMonoidalCategory.lift_snd,
      CartesianMonoidalCategory.lift_snd_assoc]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
    apply ULift.ext
    rfl

private theorem uliftIntervalProdIso_snd (K : SSet.{u}) :
    (uliftIntervalProdIso K).hom ≫
        (SSet.uliftFunctor.{u + 1, u}).map (snd K (Δ[1] : SSet.{u})) ≫
        (uliftStdIso.{u, u + 1} ⦋1⦌).hom =
      snd ((SSet.uliftFunctor.{u + 1, u}).obj K) (Δ[1] : SSet.{u + 1}) := by
  let L := SSet.uliftFunctor.{u + 1, u}
  rw [uliftIntervalProdIso, Iso.trans_hom, asIso_hom, Category.assoc,
    ← Category.assoc (Functor.LaxMonoidal.μ L K Δ[1]), Functor.Monoidal.μ_snd,
    ← Category.assoc, tensorIso_hom, Iso.refl_hom, Iso.symm_hom,
    CartesianMonoidalCategory.tensorHom_snd, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private def uliftLeftExtensionCylinderIso {K K' : SSet.{u}} (δ : K ⟶ K') :
    LeftExtensionCylinder ((SSet.uliftFunctor.{u + 1, u}).map δ) ≅
      (SSet.uliftFunctor.{u + 1, u}).obj (LeftExtensionCylinder δ) := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let : PreservesColimitsOfShape WalkingSpan L := ulift_preserves_walkingSpan
  have hPushL := (LeftExtensionCylinder.isPushout δ).map L
  have hPush' : IsPushout (SSet.ι₁ : L.obj K ⟶ L.obj K ⊗ Δ[1]) (L.map δ)
      ((uliftIntervalProdIso K).hom ≫ L.map (LeftExtensionCylinder.prismIn δ))
      (L.map (LeftExtensionCylinder.targetIn δ)) :=
    hPushL.of_iso (Iso.refl _) (uliftIntervalProdIso K).symm (Iso.refl _) (Iso.refl _)
      (by rw [Iso.refl_hom, Category.id_comp, Iso.symm_hom, Iso.comp_inv_eq]; exact (uliftIntervalProdIso_ι₁ K).symm)
      (by simp) (by simp) (by simp)
  exact (LeftExtensionCylinder.isPushout (L.map δ)).isoIsPushout _ _ hPush'

private theorem uliftLeftExtensionCylinderIso_prismIn {K K' : SSet.{u}} (δ : K ⟶ K') :
    LeftExtensionCylinder.prismIn ((SSet.uliftFunctor.{u + 1, u}).map δ) ≫
        (uliftLeftExtensionCylinderIso δ).hom =
      (uliftIntervalProdIso K).hom ≫
        (SSet.uliftFunctor.{u + 1, u}).map (LeftExtensionCylinder.prismIn δ) := by
  unfold uliftLeftExtensionCylinderIso
  exact IsPushout.inl_isoIsPushout_hom _ _ _ _

private theorem uliftLeftExtensionCylinderIso_targetIn {K K' : SSet.{u}} (δ : K ⟶ K') :
    LeftExtensionCylinder.targetIn ((SSet.uliftFunctor.{u + 1, u}).map δ) ≫
        (uliftLeftExtensionCylinderIso δ).hom =
      (SSet.uliftFunctor.{u + 1, u}).map (LeftExtensionCylinder.targetIn δ) := by
  unfold uliftLeftExtensionCylinderIso
  exact IsPushout.inr_isoIsPushout_hom _ _ _ _

private theorem uliftLeftExtensionCylinderIso_projection {K K' : SSet.{u}} (δ : K ⟶ K') :
    (uliftLeftExtensionCylinderIso δ).hom ≫
        (SSet.uliftFunctor.{u + 1, u}).map (LeftExtensionCylinder.projection δ) ≫
        (uliftStdIso.{u, u + 1} ⦋1⦌).hom =
      LeftExtensionCylinder.projection ((SSet.uliftFunctor.{u + 1, u}).map δ) := by
  let L := SSet.uliftFunctor.{u + 1, u}
  apply (LeftExtensionCylinder.isPushout (L.map δ)).hom_ext
  · rw [← Category.assoc, uliftLeftExtensionCylinderIso_prismIn, Category.assoc,
      ← Category.assoc (L.map _), ← L.map_comp, LeftExtensionCylinder.prismIn_projection,
      uliftIntervalProdIso_snd, LeftExtensionCylinder.prismIn_projection]
  · rw [← Category.assoc, uliftLeftExtensionCylinderIso_targetIn, ← Category.assoc,
      ← L.map_comp, LeftExtensionCylinder.targetIn_projection,
      LeftExtensionCylinder.targetIn_projection]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
    rfl

/-! ### Part 1: Existence of a left adjoint to presheaf restriction -/

set_option backward.isDefEq.respectTransparency false in
/-- Existence of a left adjoint to precomposition `G : P(B) ⟶ P(A)` along any
morphism `f : A ⟶ B` of small simplicial sets (first half of HTT Proposition 5.2.6.3). -/
theorem exists_leftAdjoint_presheafRestriction {A B : SSet.{u}} (f : A ⟶ B) :
    ∃ Pf : printedPresheaves A ⟶ printedPresheaves B,
      IsQuasicategoryLeftAdjoint Pf
        ((pre ((SSet.uliftFunctor.{u + 1, u}).map (opFunctor.map f))).app spaces.{u}) := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let δ₀ : A.op ⟶ B.op := opFunctor.map f
  let δ : L.obj A.op ⟶ L.obj B.op := L.map δ₀
  let fact := MorphismProperty.factorizationData innerAnodyneExtensions.{u} innerFibrations.{u}
    (LeftExtensionCylinder.projection δ₀)
  let Q₀ : SSet.{u} := fact.Z
  let k₀ : LeftExtensionCylinder δ₀ ⟶ Q₀ := fact.i
  let p₀ : Q₀ ⟶ Δ[1] := fact.p
  have hk₀ : innerAnodyneExtensions k₀ := fact.hi
  have hp₀ : innerFibrations p₀ := fact.hp
  have hfac₀ : k₀ ≫ p₀ = LeftExtensionCylinder.projection δ₀ := fact.fac
  let : InnerFibration p₀ := (SSet.innerFibration_iff p₀).2 hp₀
  let : Q₀.Quasicategory := SSet.quasicategory_of_innerFibration p₀
  let Q : SSet.{u + 1} := L.obj Q₀
  let : Q.Quasicategory := (quasicategory_ulift_iff Q₀).2 inferInstance
  let : FunctorToTypes.Small.{u} Q := fun d ↦ Small.mk' (Equiv.ulift.{u + 1, u} (α := Q₀.obj d))
  let p : Q ⟶ Δ[1] := L.map p₀ ≫ (uliftStdIso.{u, u + 1} ⦋1⦌).hom
  let k : LeftExtensionCylinder δ ⟶ Q := (uliftLeftExtensionCylinderIso δ₀).hom ≫ L.map k₀
  have hi : innerAnodyneExtensions k :=
    innerAnodyneExtensions.comp_mem _ _ (innerAnodyneExtensions.of_isIso _)
      (innerAnodyneExtensions_ulift hk₀)
  have hk : k ≫ p = LeftExtensionCylinder.projection δ := by
    dsimp only [k, p]
    rw [Category.assoc, ← Category.assoc (L.map k₀), ← L.map_comp, hfac₀,
      uliftLeftExtensionCylinderIso_projection]
  -- Construct a strict section `l` of `LeftKanExtension.diagramRestriction p spaces.{u} k`.
  let P := LeftKanExtension.zeroVertices p
  let j := (fullSubcategory Q P).ι
  let fTerm := terminal.from spaces.{u}
  let GTerm := terminal.from Q
  let : (⊤_ SSet.{u + 1}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.id_mem _⟩
  have hCatFib : SSet.categoricalFibrations fTerm :=
    (quasicategory_iff_categoricalFibrations_terminal_from spaces.{u}).1 inferInstance
  have hHasExt : PointwiseKanExtension.HasPointwiseExtensions P fTerm GTerm := by
    intro F₀ hF₀
    apply (PointwiseKanExtension.exists_pointwiseRelativeLeftKanExtension_iff P F₀ fTerm GTerm
      hCatFib hF₀).2
    intro x
    let : FunctorToTypes.Small.{u} (PointwiseKanExtension.commaLink P x) :=
      PointwiseKanExtension.small_commaLink P x
    obtain ⟨c, hcBase, hcColim⟩ := exists_colimitDiagram_spaces
      (pullback.snd (simplicialOvercategoryProjection (SSet.yonedaEquiv.symm x)) j ≫ F₀)
    refine ⟨c, hcBase, terminal.hom_ext _ _, ?_⟩
    rw [PointwiseKanExtension.isRelativeColimitDiagram_iff_rlp, ← isRelativeColimitDiagram_iff_shared,
      isRelativeColimitDiagram_terminal_iff]
    exact hcColim
  let e₀ := FullInclusionKanExtension.terminalSectionSpaceIso (D := spaces.{u}) (j ≫ GTerm)
  let e := FullInclusionKanExtension.terminalSectionSpaceIso (D := spaces.{u}) GTerm
  let r := sectionSpaceRestriction j fTerm GTerm
  let q := e₀.hom ≫ (pre (LeftKanExtension.sourceComparison k hk)).app spaces.{u}
  let X := PointwiseKanExtension.pointwiseExtensions P fTerm GTerm
  let m := X.ι ≫ r
  have hq : trivialKanFibrations q :=
    trivialKanFibrations.comp_mem _ _ (trivialKanFibrations.of_isIso e₀.hom)
      (LeftKanExtension.trivial_of_innerAnodyne_pre
        (LeftKanExtension.innerAnodyne_sourceComparison k hk hi))
  have hm : trivialKanFibrations m := by
    change trivialKanFibrations ((PointwiseKanExtension.pointwiseExtensions P fTerm GTerm).ι ≫
      sectionSpaceRestriction (fullSubcategory Q P).ι fTerm GTerm)
    rw [← PointwiseKanExtension.pointwiseRestriction_ι]
    exact trivialKanFibrations.comp_mem _ _
      (PointwiseKanExtension.trivialKanFibrations_pointwiseRestriction P fTerm GTerm hCatFib)
      (trivialKanFibrations.of_isIso (PointwiseKanExtension.commaColimitDiagramsIso P fTerm GTerm hHasExt).hom)
  have hmq : trivialKanFibrations (m ≫ q) := trivialKanFibrations.comp_mem _ _ hm hq
  have hrlp : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp (m ≫ q) := by
    change SSet.modelCategoryQuillen.I.rlp (m ≫ q) at hmq
    rwa [SSet.rlp_monomorphisms]
  obtain ⟨s, _, hs, _, _, _⟩ := SSet.exists_coherentSection_of_rlp_monomorphisms hrlp
  let l : printedPresheaves A ⟶ LeftKanExtension.zeroFiberLeftKanDiagrams p spaces.{u} :=
    Subcomplex.lift (s ≫ X.ι ≫ e.hom) (by
      apply range_le_fullSubcategory_of_vertices
      intro v
      let w := (s ≫ X.ι).app (op ⦋0⦌) v
      have hw : PointwiseKanExtension.pointwiseExtensionObjects P fTerm GTerm
          (SSet.HomotopyCategory.mk w) :=
        (mem_fullSubcategory_obj_zero _ _).1 (s.app (op ⦋0⦌) v).property
      have hev : SSet.functionSpaceVertexEquiv Q spaces.{u}
          (PointwiseKanExtension.strictSectionVertexEquiv fTerm GTerm w).val =
          (s ≫ X.ι ≫ e.hom).app (op ⦋0⦌) v :=
        PointwiseKanExtension.strictSectionVertex_projection fTerm GTerm w
      change LeftKanExtension.IsLeftKanFromZeroFiber p
        ((SSet.functionSpaceVertexEquiv Q spaces.{u}).symm ((s ≫ X.ι ≫ e.hom).app (op ⦋0⦌) v))
      rw [← hev, Equiv.symm_apply_apply]
      exact (LeftKanExtension.isLeftKanFromZeroFiber_iff_pointwise p _).2 hw)
  have hl : l ≫ LeftKanExtension.diagramRestriction p spaces.{u} k = 𝟙 (printedPresheaves A) := by
    have hr : r ≫ e₀.hom = e.hom ≫ (pre j).app spaces.{u} :=
      FullInclusionKanExtension.terminalSectionSpaceIso_restriction j GTerm
    have hquot : r ≫ q = (e.hom ≫ (pre k).app spaces.{u}) ≫
        (pre (LeftExtensionCylinder.sourceIn δ)).app spaces.{u} := by
      dsimp only [q]
      rw [← Category.assoc, hr, Category.assoc, Category.assoc, ← NatTrans.comp_app, ← pre_map,
        LeftKanExtension.sourceComparison_ι, pre_map, NatTrans.comp_app]
    dsimp only [LeftKanExtension.diagramRestriction, LeftKanExtension.cylinderFamily]
    rw [← Category.assoc l, ← Category.assoc l, Subcomplex.lift_ι]
    calc
      ((s ≫ X.ι ≫ e.hom) ≫ (pre k).app spaces.{u}) ≫
          (pre (LeftExtensionCylinder.sourceIn δ)).app spaces.{u}
        = s ≫ X.ι ≫ (e.hom ≫ (pre k).app spaces.{u}) ≫
            (pre (LeftExtensionCylinder.sourceIn δ)).app spaces.{u} := by simp [Category.assoc]
      _ = s ≫ X.ι ≫ r ≫ q := by rw [← hquot]
      _ = s ≫ (m ≫ q) := by simp [m, Category.assoc]
      _ = 𝟙 _ := hs
  exact ⟨(l ≫ LeftKanExtension.cylinderFamily p spaces.{u} k) ≫
      (pre (LeftExtensionCylinder.targetIn δ)).app spaces.{u},
    LeftKanExtension.leftKanExtension_isLeftAdjoint hi hk l hl⟩

/-! ### Part 2: Identification of `printedYonedaEmbedding A ≫ Pf` with `L.map f ≫ printedYonedaEmbedding B` -/

set_option backward.isDefEq.respectTransparency false in
private theorem evalAtVertex_printedYonedaVertex_eq {A : SSet.{u}} (x y : A _⦋0⦌) :
    (evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u}).app (op ⦋0⦌)
        (printedYonedaVertex y) =
      spaces.ofKan ⟨(printedYonedaObject x ⟶[SSet.{u}] printedYonedaObject y),
        rsKan A (printedYonedaObject x) (printedYonedaObject y)⟩ := by
  have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app
    (printedYonedaEmbedding_evaluation x) (op ⦋0⦌))
    (ULift.up y : ((SSet.uliftFunctor.{u + 1, u}).obj A) _⦋0⦌)
  refine h1.trans ?_
  have h0 : ((topUnit A).app (op ⦋0⦌) y).obj ⟨⟨0⟩⟩ = printedYonedaObject y :=
    (coherentNerveVertexEquiv_eval _).symm.trans (printedYonedaObject_unit y)
  apply spaces.vertexEquiv.injective
  rw [spaces.vertexEquiv_ofKan]
  have hEq : ∀ {z : realizationSingularCategory A}, z = printedYonedaObject y →
      (⟨(printedYonedaObject x ⟶[SSet.{u}] z), rsKan A (printedYonedaObject x) z⟩ : KanCat.{u}) =
        ⟨(printedYonedaObject x ⟶[SSet.{u}] printedYonedaObject y),
          rsKan A (printedYonedaObject x) (printedYonedaObject y)⟩ := by
    rintro _ rfl; rfl
  exact hEq h0

/-- The canonical evaluation map `(j_A(a) ⟶ X) → spacesπ₀(X(a))` sending a
morphism of presheaves to the image of the identity `id_a ∈ Hom_{RS(A)}(a, a)`. -/
private def yonedaIdentityEval {A : SSet.{u}} (a : A _⦋0⦌)
    {X : (printedPresheaves A).HomotopyCategory}
    (α : SSet.HomotopyCategory.mk (printedYonedaVertex a) ⟶ X) :
    spacesπ₀.obj ((SSet.mapHomotopyCategory
      (evalAtVertex (printedYonedaEvaluationVertex a) spaces.{u})).obj X) :=
  let a₀ : realizationSingularCategory A := printedYonedaObject a
  let hObj : spacesπ₀.obj (SSet.HomotopyCategory.mk
        (spaces.ofKan ⟨(a₀ ⟶[SSet.{u}] a₀), rsKan A a₀ a₀⟩)) =
      spacesπ₀.obj ((SSet.mapHomotopyCategory
        (evalAtVertex (printedYonedaEvaluationVertex a) spaces.{u})).obj
          (SSet.HomotopyCategory.mk (printedYonedaVertex a))) :=
    congrArg spacesπ₀.obj ((SSet.mapHomotopyCategory_obj_mk _ _).trans
      (congrArg SSet.HomotopyCategory.mk (evalAtVertex_printedYonedaVertex_eq a a))).symm
  let pt : spacesπ₀.obj ((SSet.mapHomotopyCategory
      (evalAtVertex (printedYonedaEvaluationVertex a) spaces.{u})).obj
        (SSet.HomotopyCategory.mk (printedYonedaVertex a))) :=
    cast hObj (π₀.mk ((eId SSet.{u} a₀).app (op ⦋0⦌) PUnit.unit))
  spacesπ₀.map ((SSet.mapHomotopyCategory
    (evalAtVertex (printedYonedaEvaluationVertex a) spaces.{u})).map α) pt

private theorem spacesπ₀_map_eqToHom {X Y : spaces.{u}.HomotopyCategory} (h : X = Y)
    (z : spacesπ₀.obj X) :
    spacesπ₀.map (eqToHom h) z = cast (congrArg spacesπ₀.obj h) z := by
  subst h
  simp

set_option backward.isDefEq.respectTransparency false in
private theorem eId_comp_eHomWhiskerLeft (C : SmallSimplicialCategory.{u})
    (a : C) (f : ForgetEnrichment.of SSet.{u} a ⟶ ForgetEnrichment.of SSet.{u} a) :
    eId SSet.{u} a ≫ eHomWhiskerLeft SSet.{u} (ForgetEnrichment.of SSet.{u} a) f =
      eHomEquiv SSet.{u} f := by
  change eId SSet.{u} a ≫ (ρ_ (a ⟶[SSet.{u}] a)).inv ≫
    ((a ⟶[SSet.{u}] a) ◁ eHomEquiv SSet.{u} f) ≫ eComp SSet.{u} a a a = eHomEquiv SSet.{u} f
  have hlr : (ρ_ (𝟙_ SSet.{u})).inv = (λ_ (𝟙_ SSet.{u})).inv := by
    apply CartesianMonoidalCategory.hom_ext <;>
      exact CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _
  rw [MonoidalCategory.rightUnitor_inv_naturality_assoc, hlr,
    ← MonoidalCategory.whisker_exchange_assoc, ← MonoidalCategory.leftUnitor_inv_naturality_assoc]
  exact (congrArg (eHomEquiv SSet.{u} f ≫ ·)
    (EnrichedCategory.id_comp (V := SSet.{u}) a a)).trans (Category.comp_id _)

set_option backward.isDefEq.respectTransparency false in
private theorem ordinaryToSimplicialNerve_comp_kanFunctor {C : SmallSimplicialCategory.{u}}
    (F : EnrichedFunctor SSet.{u} C KanCat.{u}) {x y : C}
    (g : ForgetEnrichment.of SSet.{u} x ⟶ ForgetEnrichment.of SSet.{u} y)
    (h : F.obj x ⟶ F.obj y)
    (hEq : eHomEquiv SSet.{u} g ≫ F.map x y = eHomEquiv SSet.{u} h) :
    ((ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u} C)).app (op ⦋1⦌)
      (ComposableArrows.mk₁ g)).comp SSet.{u} F =
    (spacesEdgeOfHom h).edge := by
  let s : (SimplicialNerve KanCat.{u}) _⦋1⦌ :=
    ((ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u} C)).app (op ⦋1⦌)
      (ComposableArrows.mk₁ g)).comp SSet.{u} F
  have hs : (ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (simplicialNerveEdgeHom (C := KanCat.{u}) s)) = s :=
    ordinaryToSimplicialNerve_simplicialNerveEdgeHom (C := KanCat.{u}) s
  have hhom : simplicialNerveEdgeHom (C := KanCat.{u}) s = h := by
    apply (eHomEquiv SSet.{u}).injective
    refine Eq.trans ?_ hEq
    change eHomEquiv SSet.{u} (thickeningFunctorHom (C := KanCat.{u}) s thickenedIntervalPath) = _
    rw [eHomEquiv_thickeningFunctorHom]
    change eHomEquiv SSet.{u} thickenedIntervalPath ≫
      ((ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u} C)).app (op ⦋1⦌)
        (ComposableArrows.mk₁ g)).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ ≫ F.map x y = _
    rw [← Category.assoc, ← eHomEquiv_thickeningFunctorHom]
    change eHomEquiv SSet.{u} (simplicialNerveEdgeHom (C := ForgetEnrichment SSet.{u} C)
      ((ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u} C)).app (op ⦋1⦌)
        (ComposableArrows.mk₁ g))) ≫ F.map x y = _
    rw [simplicialNerveEdgeHom_ordinaryToSimplicialNerve]
    rfl
  exact hs.symm.trans (congrArg (fun k ↦ (ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋1⦌)
    (ComposableArrows.mk₁ k)) hhom)

set_option backward.isDefEq.respectTransparency false in
private theorem covHomLabel_map_hom (C : SmallSimplicialCategory.{u})
    (hC : ∀ x y : C, (x ⟶[SSet.{u}] y).KanComplex) (a₀ : C)
    (g : ForgetEnrichment.of SSet.{u} a₀ ⟶ ForgetEnrichment.of SSet.{u} a₀) :
    let F : EnrichedFunctor SSet.{u} C KanCat.{u} :=
      (SimplicialCategoryProduct.pair
        (constantLabel C (NativeCoherentOpposite.O C) (op a₀)) (𝟙 C)).comp SSet.{u}
          (coherentTwoVariableHom C hC)
    let M : KanCat.{u} := ⟨(a₀ ⟶[SSet.{u}] a₀), hC a₀ a₀⟩
    eHomEquiv SSet.{u} g ≫ F.map a₀ a₀ =
      eHomEquiv SSet.{u} (ObjectProperty.homMk
        (eHomWhiskerLeft SSet.{u} (ForgetEnrichment.of SSet.{u} a₀) g) : M ⟶ M) := by
  intro F M
  apply uncurry_injective
  have hRHS : uncurry (eHomEquiv SSet.{u} (ObjectProperty.homMk
      (eHomWhiskerLeft SSet.{u} (ForgetEnrichment.of SSet.{u} a₀) g) : M ⟶ M)) =
      ((a₀ ⟶[SSet.{u}] a₀) ◁ eHomEquiv SSet.{u} g) ≫ eComp SSet.{u} a₀ a₀ a₀ := by
    change uncurry (curry ((ρ_ (a₀ ⟶[SSet.{u}] a₀)).hom ≫
      eHomWhiskerLeft SSet.{u} (ForgetEnrichment.of SSet.{u} a₀) g)) = _
    rw [uncurry_curry]
    unfold eHomWhiskerLeft
    change (ρ_ (ForgetEnrichment.of SSet.{u} a₀ ⟶[SSet.{u}] ForgetEnrichment.of SSet.{u} a₀)).hom ≫
      (ρ_ (ForgetEnrichment.of SSet.{u} a₀ ⟶[SSet.{u}] ForgetEnrichment.of SSet.{u} a₀)).inv ≫ _ = _
    rw [Iso.hom_inv_id_assoc]
    rfl
  rw [hRHS]
  change uncurry ((eHomEquiv SSet.{u} g ≫
    lift (CartesianMonoidalCategory.toUnit _ ≫ eId SSet.{u} a₀) (𝟙 _)) ≫
      curry (homAction (B := C) (op a₀, a₀) (op a₀, a₀))) = _
  rw [uncurry_natural_left, uncurry_curry]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨h, ⟨⟩⟩
  change cmp (idAt a₀ d) (cmp h ((eHomEquiv SSet.{u} g).app d PUnit.unit)) =
    cmp h ((eHomEquiv SSet.{u} g).app d PUnit.unit)
  exact id_cmp _

set_option backward.isDefEq.respectTransparency false in
private theorem ordinaryToSimplicialNerve_comp_covHomLabel (C : SmallSimplicialCategory.{u})
    (hC : ∀ x y : C, (x ⟶[SSet.{u}] y).KanComplex) (a₀ : C)
    {X₀ X₁ : C} (p₀ : X₀ = a₀) (p₁ : X₁ = a₀)
    (g : ForgetEnrichment.of SSet.{u} X₀ ⟶ ForgetEnrichment.of SSet.{u} X₁) :
    let F : EnrichedFunctor SSet.{u} C KanCat.{u} :=
      (SimplicialCategoryProduct.pair
        (constantLabel C (NativeCoherentOpposite.O C) (op a₀)) (𝟙 C)).comp SSet.{u}
          (coherentTwoVariableHom C hC)
    let M : KanCat.{u} := ⟨(a₀ ⟶[SSet.{u}] a₀), hC a₀ a₀⟩
    ((ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u} C)).app (op ⦋1⦌)
      (ComposableArrows.mk₁ g)).comp SSet.{u} F =
    (spacesEdgeOfHom (ObjectProperty.homMk
      (eHomWhiskerLeft SSet.{u} (ForgetEnrichment.of SSet.{u} a₀)
        (eqToHom (congrArg (ForgetEnrichment.of SSet.{u}) p₀.symm) ≫ g ≫
          eqToHom (congrArg (ForgetEnrichment.of SSet.{u}) p₁))) : M ⟶ M)).edge := by
  cases p₀; cases p₁
  intro F M
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  exact ordinaryToSimplicialNerve_comp_kanFunctor F g _ (covHomLabel_map_hom C hC a₀ g)

private theorem edge_map_comp_comp_eq {X Y W Z : SSet.{u}} {f₁ : X ⟶ Y} {f₂ : Y ⟶ Z}
    {g₁ : X ⟶ W} {g₂ : W ⟶ Z} (h : f₁ ≫ f₂ = g₁ ≫ g₂) {x y : X _⦋0⦌} (e : X.Edge x y) :
    ((e.map f₁).map f₂).edge = ((e.map g₁).map g₂).edge :=
  ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋1⦌)) e.edge

private theorem edge_map_comp_eq_single {X Y Z : SSet.{u}} {f₁ : X ⟶ Y} {f₂ : Y ⟶ Z}
    {g : X ⟶ Z} (h : f₁ ≫ f₂ = g) {x y : X _⦋0⦌} (e : X.Edge x y) :
    ((e.map f₁).map f₂).edge = (e.map g).edge :=
  ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋1⦌)) e.edge

private theorem app_zero_comp_eq_single {X Y Z : SSet.{u}} {f₁ : X ⟶ Y} {f₂ : Y ⟶ Z}
    {g : X ⟶ Z} (h : f₁ ≫ f₂ = g) (x : X _⦋0⦌) :
    f₂.app (op ⦋0⦌) (f₁.app (op ⦋0⦌) x) = g.app (op ⦋0⦌) x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) x

private theorem app_zero_comp_comp_eq {X Y W Z : SSet.{u}} {f₁ : X ⟶ Y} {f₂ : Y ⟶ Z}
    {g₁ : X ⟶ W} {g₂ : W ⟶ Z} (h : f₁ ≫ f₂ = g₁ ≫ g₂) (x : X _⦋0⦌) :
    f₂.app (op ⦋0⦌) (f₁.app (op ⦋0⦌) x) = g₂.app (op ⦋0⦌) (g₁.app (op ⦋0⦌) x) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) x

private theorem edge_map_ulift_liftedNerve {X : SSet.{u}} {C : SmallSimplicialCategory.{u}}
    (u : X ⟶ simplicialNerveFunctor.obj C) (F : EnrichedFunctor SSet.{u} C KanCat.{u})
    {x y : X _⦋0⦌} (e : (SSet.uliftFunctor.{u + 1, u}.obj X).Edge (ULift.up x) (ULift.up y)) :
    ((e.map (SSet.uliftFunctor.{u + 1, u}.map u)).map (liftedSimplicialNerveMap F)).edge =
      (u.app (op ⦋1⦌) e.edge.down).comp SSet.{u} F :=
  rfl

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every element of `π₀(Hom_{RS(A)}(a, a))` is the image of `id_a` under
`ev_a(j_A(h))` for some endomorphism `h : a ⟶ a` in `hA`. -/
private theorem exists_endomorphism_yonedaIdentityEval {A : SSet.{u}} [A.Quasicategory]
    (a : A _⦋0⦌)
    (u : spacesπ₀.obj ((SSet.mapHomotopyCategory
      (evalAtVertex (printedYonedaEvaluationVertex a) spaces.{u})).obj
        (SSet.HomotopyCategory.mk (printedYonedaVertex a)))) :
    ∃ h : SSet.HomotopyCategory.mk (X := SSet.uliftFunctor.{u + 1, u}.obj A) (ULift.up a) ⟶
        SSet.HomotopyCategory.mk (X := SSet.uliftFunctor.{u + 1, u}.obj A) (ULift.up a),
      let : (SSet.uliftFunctor.{u + 1, u}.obj A).Quasicategory := (quasicategory_ulift_iff A).2 inferInstance
      let : (printedPresheaves A).Quasicategory := functorSimplicialSet_quasicategory _ _
      yonedaIdentityEval a (mapMkHom (printedYonedaEmbedding A) h) = u := by
  let : (SSet.uliftFunctor.{u + 1, u}.obj A).Quasicategory := (quasicategory_ulift_iff A).2 inferInstance
  let : (printedPresheaves A).Quasicategory := functorSimplicialSet_quasicategory _ _
  let a₀ : realizationSingularCategory A := printedYonedaObject a
  let M : KanCat.{u} := ⟨(a₀ ⟶[SSet.{u}] a₀), rsKan A a₀ a₀⟩
  let eVal : (evalAtVertex (printedYonedaEvaluationVertex a) spaces.{u}).app (op ⦋0⦌)
      (printedYonedaVertex a) = spaces.ofKan M := evalAtVertex_printedYonedaVertex_eq a a
  let eObj : (SSet.mapHomotopyCategory
      (evalAtVertex (printedYonedaEvaluationVertex a) spaces.{u})).obj
        (SSet.HomotopyCategory.mk (printedYonedaVertex a)) =
      SSet.HomotopyCategory.mk (spaces.ofKan M) :=
    (SSet.mapHomotopyCategory_obj_mk _ _).trans (congrArg SSet.HomotopyCategory.mk eVal)
  -- Express `u` as `π₀.mk v` for a 0-simplex `v : (a₀ ⟶[SSet] a₀) _⦋0⦌`.
  let u' : π₀ M.obj := cast (congrArg spacesπ₀.obj eObj) u
  obtain ⟨v, hv⟩ : ∃ v : M.obj _⦋0⦌, π₀.mk v = u' := by
    induction u' with | _ v => exact ⟨v, rfl⟩
  -- Build the ordinary edge in `N(RS(A))` corresponding to `v`.
  let vHom : ForgetEnrichment.of SSet.{u} a₀ ⟶ ForgetEnrichment.of SSet.{u} a₀ :=
    (eHomEquiv SSet.{u}).symm ((SSet.unitHomEquiv _).symm v)
  let N := simplicialNerveFunctor.{u}
  let eRS : (N.obj (realizationSingularCategory A)).Edge
      ((coherentNerveVertexEquiv (realizationSingularCategory A)).symm a₀)
      ((coherentNerveVertexEquiv (realizationSingularCategory A)).symm a₀) :=
    Edge.mk ((ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u}
      (realizationSingularCategory A))).app (op ⦋1⦌) (ComposableArrows.mk₁ vHom))
      ((coherentNerveVertexEquiv _).injective (by simp [coherentNerveVertexEquiv_eval]; rfl))
      ((coherentNerveVertexEquiv _).injective (by simp [coherentNerveVertexEquiv_eval]; rfl))
  -- Lift `eRS` along the categorical equivalence `topUnit A : A ⟶ N(RS(A))`.
  let : (N.obj (realizationSingularCategory A)).Quasicategory :=
    nerve_quasicategory_of_locallyKan _ (rsKan A)
  have : (SSet.mapHomotopyCategory (topUnit A)).IsEquivalence :=
    (topologicalCoherentRealizationUnit_isCategoricalEquivalence A).isEquivalence_mapHomotopyCategory
  let hFull := Functor.FullyFaithful.ofFullyFaithful (SSet.mapHomotopyCategory (topUnit A))
  have haUnit : (topUnit A).app (op ⦋0⦌) a =
      (coherentNerveVertexEquiv (realizationSingularCategory A)).symm a₀ := by
    apply (coherentNerveVertexEquiv _).injective
    rw [Equiv.apply_symm_apply]
    exact printedYonedaObject_unit a
  let eTop : (SSet.mapHomotopyCategory (topUnit A)).obj (SSet.HomotopyCategory.mk a) ⟶
      (SSet.mapHomotopyCategory (topUnit A)).obj (SSet.HomotopyCategory.mk a) :=
    eqToHom (congrArg SSet.HomotopyCategory.mk haUnit) ≫ SSet.HomotopyCategory.homMk eRS ≫
      eqToHom (congrArg SSet.HomotopyCategory.mk haUnit).symm
  let hA : SSet.HomotopyCategory.mk a ⟶ SSet.HomotopyCategory.mk a := hFull.preimage eTop
  let L := SSet.uliftFunctor.{u + 1, u}
  obtain ⟨eA, heA⟩ := exists_edge_of_mk hA
  let eL : (L.obj A).Edge (ULift.up a) (ULift.up a) :=
    Edge.mk (ULift.up eA.edge) (congrArg ULift.up eA.src_eq) (congrArg ULift.up eA.tgt_eq)
  refine ⟨SSet.HomotopyCategory.homMk eL, ?_⟩
  dsimp only
  have hMapEq : (SSet.mapHomotopyCategory (evalAtVertex (printedYonedaEvaluationVertex a) spaces.{u})).map
      (mapMkHom (printedYonedaEmbedding A) (SSet.HomotopyCategory.homMk eL)) =
      eqToHom eObj ≫ SSet.HomotopyCategory.homMk (spacesEdgeOfHom
        (ObjectProperty.homMk (eHomWhiskerLeft SSet.{u} (ForgetEnrichment.of SSet.{u} a₀) vHom) : M ⟶ M)) ≫
      eqToHom eObj.symm := by
    have heA_top : (SSet.mapHomotopyCategory (topUnit A)).map (SSet.HomotopyCategory.homMk eA) = eTop := by
      rw [heA]; exact hFull.map_preimage eTop
    have haL : (L.map (topUnit A)).app (op ⦋0⦌) (ULift.up a) =
        ULift.up ((coherentNerveVertexEquiv (realizationSingularCategory A)).symm a₀) :=
      congrArg ULift.up haUnit
    have hLedge : (SSet.mapHomotopyCategory (L.map (topUnit A))).map (SSet.HomotopyCategory.homMk eL) =
        eqToHom ((SSet.mapHomotopyCategory_obj_mk (L.map (topUnit A)) (ULift.up a)).trans
          (congrArg SSet.HomotopyCategory.mk haL)) ≫
        SSet.HomotopyCategory.homMk (Edge.mk (ULift.up eRS.edge)
          (congrArg ULift.up eRS.src_eq) (congrArg ULift.up eRS.tgt_eq)) ≫
        eqToHom ((SSet.mapHomotopyCategory_obj_mk (L.map (topUnit A)) (ULift.up a)).trans
          (congrArg SSet.HomotopyCategory.mk haL)).symm := by
      let eAtop : (N.obj (realizationSingularCategory A)).Edge
          ((coherentNerveVertexEquiv _).symm a₀) ((coherentNerveVertexEquiv _).symm a₀) :=
        (eA.map (topUnit A)).ofEq haUnit haUnit
      have hEqRS : SSet.HomotopyCategory.homMk eAtop = SSet.HomotopyCategory.homMk eRS := by
        have h1 : SSet.HomotopyCategory.homMk (eA.map (topUnit A)) = eTop := by
          rw [← heA_top, SSet.mapHomotopyCategory_map_homMk]
        dsimp only [eAtop, eTop] at h1 ⊢
        rw [homMk_ofEq, h1]
        simp [Category.assoc]
      have hLiftHom : ∀ {X : SSet.{u}} [X.Quasicategory] {x y : X _⦋0⦌}
          (e₁ e₂ : X.Edge x y), SSet.HomotopyCategory.homMk e₁ = SSet.HomotopyCategory.homMk e₂ →
          SSet.HomotopyCategory.homMk (Edge.mk (X := L.obj X) (ULift.up e₁.edge)
            (congrArg ULift.up e₁.src_eq) (congrArg ULift.up e₁.tgt_eq)) =
          SSet.HomotopyCategory.homMk (Edge.mk (X := L.obj X) (ULift.up e₂.edge)
            (congrArg ULift.up e₂.src_eq) (congrArg ULift.up e₂.tgt_eq)) := by
        intro X _ x y e₁ e₂ hEq
        have hComp' : SSet.HomotopyCategory.homMk e₁ ≫ SSet.HomotopyCategory.homMk (Edge.id y) =
            SSet.HomotopyCategory.homMk e₂ := by
          rw [SSet.HomotopyCategory.homMk_id, Category.comp_id, hEq]
        obtain ⟨c⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hComp'
        let cL : Edge.CompStruct
            (Edge.mk (X := L.obj X) (ULift.up e₁.edge) (congrArg ULift.up e₁.src_eq) (congrArg ULift.up e₁.tgt_eq))
            (Edge.id (X := L.obj X) (ULift.up y))
            (Edge.mk (X := L.obj X) (ULift.up e₂.edge) (congrArg ULift.up e₂.src_eq) (congrArg ULift.up e₂.tgt_eq)) :=
          ⟨ULift.up c.simplex, congrArg ULift.up c.d₂, congrArg ULift.up c.d₀, congrArg ULift.up c.d₁⟩
        rw [← SSet.HomotopyCategory.homMk_comp_homMk cL, SSet.HomotopyCategory.homMk_id, Category.comp_id]
      have h2 := hLiftHom eAtop eRS hEqRS
      rw [SSet.mapHomotopyCategory_map_homMk]
      have h3 : (eL.map (L.map (topUnit A))).ofEq (congrArg ULift.up haUnit) (congrArg ULift.up haUnit) =
          Edge.mk (X := L.obj (N.obj (realizationSingularCategory A))) (ULift.up eAtop.edge)
            (congrArg ULift.up eAtop.src_eq) (congrArg ULift.up eAtop.tgt_eq) :=
        Edge.ext rfl
      rw [← h2, ← h3, homMk_ofEq]
      simp [Category.assoc]
    have hV₀ : (liftedSimplicialNerveMap (printedYonedaEvaluationLabel a)).app (op ⦋0⦌)
        (ULift.up ((coherentNerveVertexEquiv (realizationSingularCategory A)).symm a₀)) =
        spaces.ofKan M := by
      apply spaces.vertexEquiv.injective
      rw [spaces.vertexEquiv_ofKan]
      change (printedYonedaEvaluationLabel a).obj
        (((coherentNerveVertexEquiv (realizationSingularCategory A)).symm a₀).obj ⟨⟨0⟩⟩) = M
      have h0 : ((coherentNerveVertexEquiv (realizationSingularCategory A)).symm a₀).obj ⟨⟨0⟩⟩ = a₀ :=
        (coherentNerveVertexEquiv_eval _).symm.trans (Equiv.apply_symm_apply _ a₀)
      exact congrArg (printedYonedaEvaluationLabel a).obj h0
    have hEdgeEq : ((Edge.mk (X := L.obj (N.obj (realizationSingularCategory A))) (ULift.up eRS.edge)
        (congrArg ULift.up eRS.src_eq) (congrArg ULift.up eRS.tgt_eq)).map
          (liftedSimplicialNerveMap (printedYonedaEvaluationLabel a))).ofEq hV₀ hV₀ =
        spacesEdgeOfHom (ObjectProperty.homMk
          (eHomWhiskerLeft SSet.{u} (ForgetEnrichment.of SSet.{u} a₀) vHom) : M ⟶ M) := by
      apply Edge.ext
      exact ordinaryToSimplicialNerve_comp_kanFunctor (printedYonedaEvaluationLabel a) vHom _
        (covHomLabel_map_hom (realizationSingularCategory A) (rsKan A) a₀ vHom)
    let aL : (L.obj A) _⦋0⦌ := ULift.up a
    have hEvalPt : (evalAtVertex (printedYonedaEvaluationVertex a) spaces.{u}).app (op ⦋0⦌)
        ((printedYonedaEmbedding A).app (op ⦋0⦌) aL) =
        (liftedSimplicialNerveMap (printedYonedaEvaluationLabel a)).app (op ⦋0⦌)
          ((L.map (topUnit A)).app (op ⦋0⦌) aL) :=
      app_zero_comp_comp_eq (printedYonedaEmbedding_evaluation a) aL
    have hEvalEdge : ((eL.map (printedYonedaEmbedding A)).map
        (evalAtVertex (printedYonedaEvaluationVertex a) spaces.{u})).ofEq hEvalPt hEvalPt =
        (eL.map (L.map (topUnit A))).map (liftedSimplicialNerveMap (printedYonedaEvaluationLabel a)) := by
      apply Edge.ext
      exact edge_map_comp_comp_eq (printedYonedaEmbedding_evaluation a) eL
    have hNerveStep : SSet.HomotopyCategory.homMk
        ((eL.map (L.map (topUnit A))).map (liftedSimplicialNerveMap (printedYonedaEvaluationLabel a))) =
        eqToHom (congrArg SSet.HomotopyCategory.mk
          ((congrArg ((liftedSimplicialNerveMap (printedYonedaEvaluationLabel a)).app (op ⦋0⦌)) haL).trans hV₀)) ≫
        SSet.HomotopyCategory.homMk (spacesEdgeOfHom
          (ObjectProperty.homMk (eHomWhiskerLeft SSet.{u} (ForgetEnrichment.of SSet.{u} a₀) vHom) : M ⟶ M)) ≫
        eqToHom (congrArg SSet.HomotopyCategory.mk
          ((congrArg ((liftedSimplicialNerveMap (printedYonedaEvaluationLabel a)).app (op ⦋0⦌)) haL).trans hV₀)).symm := by
      have hApp := congrArg (SSet.mapHomotopyCategory (liftedSimplicialNerveMap (printedYonedaEvaluationLabel a))).map hLedge
      have hEdgeHom := congrArg SSet.HomotopyCategory.homMk hEdgeEq
      rw [homMk_ofEq] at hEdgeHom
      have hEdgeHom' : SSet.HomotopyCategory.homMk ((Edge.mk (X := L.obj (N.obj (realizationSingularCategory A)))
          (ULift.up eRS.edge) (congrArg ULift.up eRS.src_eq) (congrArg ULift.up eRS.tgt_eq)).map
            (liftedSimplicialNerveMap (printedYonedaEvaluationLabel a))) =
          eqToHom (congrArg SSet.HomotopyCategory.mk hV₀) ≫
            SSet.HomotopyCategory.homMk (spacesEdgeOfHom
              (ObjectProperty.homMk (eHomWhiskerLeft SSet.{u} (ForgetEnrichment.of SSet.{u} a₀) vHom) : M ⟶ M)) ≫
            eqToHom (congrArg SSet.HomotopyCategory.mk hV₀).symm := by
        have hC := congrArg (fun k ↦ eqToHom (congrArg SSet.HomotopyCategory.mk hV₀) ≫ k ≫
          eqToHom (congrArg SSet.HomotopyCategory.mk hV₀).symm) hEdgeHom
        simpa only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
          Category.id_comp, Category.comp_id] using hC
      simp only [Functor.map_comp, eqToHom_map, SSet.mapHomotopyCategory_map_homMk, hEdgeHom',
        Category.assoc, eqToHom_trans, eqToHom_trans_assoc] at hApp
      exact hApp
    rw [mapMkHom_homMk, SSet.mapHomotopyCategory_map_homMk]
    have hHomOfEq := congrArg SSet.HomotopyCategory.homMk hEvalEdge
    rw [homMk_ofEq, hNerveStep] at hHomOfEq
    have hIsoCancel := congrArg (fun k ↦
      eqToHom (congrArg SSet.HomotopyCategory.mk hEvalPt) ≫ k ≫
      eqToHom (congrArg SSet.HomotopyCategory.mk hEvalPt).symm) hHomOfEq
    simpa only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp, Category.comp_id] using hIsoCancel
  unfold yonedaIdentityEval
  rw [hMapEq]
  simp only [Functor.map_comp, ConcreteCategory.comp_apply, spacesπ₀_map_eqToHom]
  have hAction : spacesπ₀.map (SSet.HomotopyCategory.homMk (spacesEdgeOfHom
      (ObjectProperty.homMk (eHomWhiskerLeft SSet.{u} (ForgetEnrichment.of SSet.{u} a₀) vHom) : M ⟶ M)))
      (π₀.mk ((eId SSet.{u} a₀).app (op ⦋0⦌) PUnit.unit)) = π₀.mk v := by
    rw [spacesπ₀_map_homMk, spacesHom_spacesEdgeOfHom]
    apply congrArg π₀.mk
    have hComp := ConcreteCategory.congr_hom (NatTrans.congr_app
      (eId_comp_eHomWhiskerLeft (realizationSingularCategory A) a₀ vHom) (op ⦋0⦌)) PUnit.unit
    refine hComp.trans ?_
    dsimp only [vHom]
    rw [Equiv.apply_symm_apply]
    exact Equiv.apply_symm_apply (SSet.unitHomEquiv (a₀ ⟶[SSet.{u}] a₀)) v
  have hCastEq : cast (congrArg spacesπ₀.obj eObj)
      (cast (congrArg spacesπ₀.obj eObj.symm) (π₀.mk ((eId SSet.{u} a₀).app (op ⦋0⦌) PUnit.unit))) =
      π₀.mk ((eId SSet.{u} a₀).app (op ⦋0⦌) PUnit.unit) := by
    simp
  change cast (congrArg spacesπ₀.obj eObj.symm)
      (spacesπ₀.map _ (cast (congrArg spacesπ₀.obj eObj)
        (cast (congrArg spacesπ₀.obj eObj.symm)
          (π₀.mk ((eId SSet.{u} a₀).app (op ⦋0⦌) PUnit.unit))))) = u
  rw [hCastEq, hAction, hv]
  simp [u']

private theorem rightMappingFace (i : Fin 2) :
    AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ i) (𝟙 ⦋0⦌) =
      SimplexCategory.δ i.castSucc := by
  fin_cases i <;> ext k : 3 <;> fin_cases k <;> rfl

private def rightPointEdge {Q : SSet.{u}} {x y : Q _⦋0⦌}
    (f : (Δ[0] : SSet.{u}) ⟶ HigherToposTheory.rightMappingSpace x y) : SSet.Edge x y := by
  let e := rightMappingSpaceStdSimplexEquiv x y 0 f
  refine SSet.Edge.mk (SSet.yonedaEquiv e.val) ?_ ?_
  · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp]
    have hi : AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ (1 : Fin 2) := by
      ext i : 3; fin_cases i; rfl
    change SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ e.val) = _
    rw [← hi, e.property.1, SSet.yonedaEquiv_const]
  · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp]
    have hi : AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ (0 : Fin 2) := by
      ext i : 3; fin_cases i; rfl
    change SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ e.val) = _
    rw [← hi, e.property.2, SSet.yonedaEquiv_const]

private theorem rightPointEdge_compStruct {Q : SSet.{u}} {x y : Q _⦋0⦌}
    (g : (Δ[1] : SSet.{u}) ⟶ HigherToposTheory.rightMappingSpace x y) :
    Nonempty (SSet.Edge.CompStruct (SSet.Edge.id x)
      (rightPointEdge (SSet.stdSimplex.δ (0 : Fin 2) ≫ g))
      (rightPointEdge (SSet.stdSimplex.δ (1 : Fin 2) ≫ g))) := by
  let e := rightMappingSpaceStdSimplexEquiv x y 1 g
  have hr (i : Fin 2) : Q.δ i.castSucc (SSet.yonedaEquiv e.val) =
      (rightPointEdge (SSet.stdSimplex.δ i ≫ g)).edge := by
    have h := rightMappingSpaceStdSimplexEquiv_naturality x y (SimplexCategory.δ i) g
    rw [rightMappingFace] at h
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp]
    exact congrArg SSet.yonedaEquiv h.symm
  refine ⟨SSet.Edge.CompStruct.mk (SSet.yonedaEquiv e.val) ?_ (hr 0) (hr 1)⟩
  rw [← SSet.stdSimplex.yonedaEquiv_δ_comp]
  have hlast : AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌ = SimplexCategory.δ (2 : Fin 3) := by
    ext i : 3; fin_cases i <;> rfl
  change SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫ e.val) = _
  rw [← hlast, e.property.1]
  rw [← SSet.comp_const (SSet.stdSimplex.σ (0 : Fin 1)) x,
    SSet.stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const, SSet.Edge.id_edge]

private def rightMappingComponents {Q : SSet.{u}} {x y : Q _⦋0⦌} :
    π₀ (HigherToposTheory.rightMappingSpace x y) →
      (SSet.HomotopyCategory.mk x ⟶ SSet.HomotopyCategory.mk y) :=
  π₀.lift (fun d ↦ SSet.HomotopyCategory.homMk (rightPointEdge (SSet.yonedaEquiv.symm d)))
    fun _ _ g ↦ by
      let p := SSet.yonedaEquiv.symm g.edge
      obtain ⟨h⟩ := rightPointEdge_compStruct p
      have h' := SSet.HomotopyCategory.homMk_comp_homMk h
      rw [SSet.HomotopyCategory.homMk_id, Category.id_comp] at h'
      rw [g.δ_zero_yonedaEquiv_symm, g.δ_one_yonedaEquiv_symm] at h'
      exact h'.symm

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- `yonedaIdentityEval a` is a bijection for every presheaf `X : hP(A)`. -/
private theorem bijective_yonedaIdentityEval {A : SSet.{u}} [A.Quasicategory] (a : A _⦋0⦌)
    (X : (printedPresheaves A).HomotopyCategory) :
    Function.Bijective (yonedaIdentityEval a (X := X)) := by
  let : (SSet.uliftFunctor.{u + 1, u}.obj A).Quasicategory := (quasicategory_ulift_iff A).2 inferInstance
  let : (printedPresheaves A).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨corep⟩ := nonempty_corepresentableBy_printedYonedaVertex (A := A) a
  let u : spacesπ₀.obj ((SSet.mapHomotopyCategory
      (evalAtVertex (printedYonedaEvaluationVertex a) spaces.{u})).obj
        (SSet.HomotopyCategory.mk (printedYonedaVertex a))) :=
    corep.homEquiv (𝟙 (SSet.HomotopyCategory.mk (printedYonedaVertex a)))
  obtain ⟨h, hh⟩ := exists_endomorphism_yonedaIdentityEval a u
  let γ : SSet.HomotopyCategory.mk (printedYonedaVertex a) ⟶
      SSet.HomotopyCategory.mk (printedYonedaVertex a) :=
    mapMkHom (printedYonedaEmbedding A) h
  have hhγ : yonedaIdentityEval a γ = u := hh
  have hFactor : ∀ (Y : (printedPresheaves A).HomotopyCategory)
      (α : SSet.HomotopyCategory.mk (printedYonedaVertex a) ⟶ Y),
      corep.homEquiv α = yonedaIdentityEval a (γ ≫ α) := by
    intro Y α
    have hNat := corep.homEquiv_comp α (𝟙 (SSet.HomotopyCategory.mk (printedYonedaVertex a)))
    rw [Category.id_comp] at hNat
    rw [hNat]
    change spacesπ₀.map ((SSet.mapHomotopyCategory _).map α) u = _
    rw [← hhγ]
    unfold yonedaIdentityEval
    rw [Functor.map_comp, Functor.map_comp]
    rfl
  let pt : spacesπ₀.obj ((SSet.mapHomotopyCategory
      (evalAtVertex (printedYonedaEvaluationVertex a) spaces.{u})).obj
        (SSet.HomotopyCategory.mk (printedYonedaVertex a))) :=
    yonedaIdentityEval a (𝟙 (SSet.HomotopyCategory.mk (printedYonedaVertex a)))
  let k : SSet.HomotopyCategory.mk (printedYonedaVertex a) ⟶
      SSet.HomotopyCategory.mk (printedYonedaVertex a) := corep.homEquiv.symm pt
  have hγk_eval : yonedaIdentityEval a (γ ≫ k) = pt := by
    rw [← hFactor, Equiv.apply_symm_apply]
  have hkγ : k ≫ γ = 𝟙 _ := by
    apply corep.homEquiv.injective
    rw [hFactor, ← Category.assoc]
    have hcomp : yonedaIdentityEval a ((γ ≫ k) ≫ γ) =
        spacesπ₀.map ((SSet.mapHomotopyCategory
          (evalAtVertex (printedYonedaEvaluationVertex a) spaces.{u})).map γ)
          (yonedaIdentityEval a (γ ≫ k)) := by
      unfold yonedaIdentityEval
      rw [Functor.map_comp, Functor.map_comp]
      rfl
    rw [hcomp, hγk_eval]
    have hγpt : spacesπ₀.map ((SSet.mapHomotopyCategory
        (evalAtVertex (printedYonedaEvaluationVertex a) spaces.{u})).map γ) pt = u := by
      dsimp only [pt]
      rw [← hhγ]
      unfold yonedaIdentityEval
      rw [(SSet.mapHomotopyCategory _).map_id, spacesπ₀.map_id]
      rfl
    exact hγpt
  have hγk : γ ≫ k = 𝟙 _ := by
    obtain ⟨hFF⟩ := (printedYonedaEmbedding_isFullyFaithful A).ordinary
    let eJ := SSet.mapHomotopyCategory_obj_mk (printedYonedaEmbedding A) (ULift.up a)
    let k₀ := hFF.preimage (eqToHom eJ ≫ k ≫ eqToHom eJ.symm)
    have hk₀ : mapMkHom (printedYonedaEmbedding A) k₀ = k := by
      rw [mapMkHom_eq_mapHomotopyCategory, hFF.map_preimage]
      simp
    have hhk : mapMkHom (printedYonedaEmbedding A) (h ≫ k₀) = γ ≫ k := by
      rw [mapMkHom_comp, hk₀]
    have hInj : Function.Injective (fun (m : SSet.HomotopyCategory.mk (X := SSet.uliftFunctor.{u + 1, u}.obj A) (ULift.up a) ⟶
        SSet.HomotopyCategory.mk (X := SSet.uliftFunctor.{u + 1, u}.obj A) (ULift.up a)) ↦
        yonedaIdentityEval a (mapMkHom (printedYonedaEmbedding A) m)) := by
      intro m₁ m₂ hm
      obtain ⟨e₁, he₁⟩ := exists_edge_of_mk m₁
      obtain ⟨e₂, he₂⟩ := exists_edge_of_mk m₂
      let e₁' : A.Edge a a := Edge.mk e₁.edge.down (congrArg ULift.down e₁.src_eq) (congrArg ULift.down e₁.tgt_eq)
      let e₂' : A.Edge a a := Edge.mk e₂.edge.down (congrArg ULift.down e₂.src_eq) (congrArg ULift.down e₂.tgt_eq)
      have hAeq : SSet.HomotopyCategory.homMk e₁' = SSet.HomotopyCategory.homMk e₂' := by
        let N := simplicialNerveFunctor.{u}
        let : (N.obj (realizationSingularCategory A)).Quasicategory :=
          nerve_quasicategory_of_locallyKan _ (rsKan A)
        have : (SSet.mapHomotopyCategory (topUnit A)).IsEquivalence :=
          (topologicalCoherentRealizationUnit_isCategoricalEquivalence A).isEquivalence_mapHomotopyCategory
        let hFullTop := Functor.FullyFaithful.ofFullyFaithful (SSet.mapHomotopyCategory (topUnit A))
        apply hFullTop.map_injective
        let a₀ : realizationSingularCategory A := printedYonedaObject a
        have haUnit : (topUnit A).app (op ⦋0⦌) a =
            (coherentNerveVertexEquiv (realizationSingularCategory A)).symm a₀ := by
          apply (coherentNerveVertexEquiv _).injective
          rw [Equiv.apply_symm_apply]
          exact printedYonedaObject_unit a
        let t₁ := (e₁'.map (topUnit A)).ofEq haUnit haUnit
        let t₂ := (e₂'.map (topUnit A)).ofEq haUnit haUnit
        let mkCE : (t : (N.obj (realizationSingularCategory A)).Edge
            ((coherentNerveVertexEquiv _).symm a₀) ((coherentNerveVertexEquiv _).symm a₀)) →
            CoherentNerveEdge a₀ a₀ := fun t ↦
          ⟨SSet.yonedaEquiv.symm t.edge,
            by
              change (coherentNerveVertexEquiv _) (SSet.yonedaEquiv (SSet.stdSimplex.δ 1 ≫ SSet.yonedaEquiv.symm t.edge)) = a₀
              rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, t.src_eq]
              exact Equiv.apply_symm_apply _ a₀,
            by
              change (coherentNerveVertexEquiv _) (SSet.yonedaEquiv (SSet.stdSimplex.δ 0 ≫ SSet.yonedaEquiv.symm t.edge)) = a₀
              rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, t.tgt_eq]
              exact Equiv.apply_symm_apply _ a₀⟩
        let M : KanCat.{u} := ⟨(a₀ ⟶[SSet.{u}] a₀), rsKan A a₀ a₀⟩
        let ct₁ := mkCE t₁
        let ct₂ := mkCE t₂
        let v₁ : (a₀ ⟶[SSet.{u}] a₀) _⦋0⦌ := coherentNerveEdgeEquiv a₀ a₀ ct₁
        let v₂ : (a₀ ⟶[SSet.{u}] a₀) _⦋0⦌ := coherentNerveEdgeEquiv a₀ a₀ ct₂
        let eObj : (SSet.mapHomotopyCategory (evalAtVertex (printedYonedaEvaluationVertex a) spaces.{u})).obj
            (SSet.HomotopyCategory.mk (printedYonedaVertex a)) =
            SSet.HomotopyCategory.mk (spaces.ofKan M) :=
          (SSet.mapHomotopyCategory_obj_mk _ _).trans
            (congrArg SSet.HomotopyCategory.mk (evalAtVertex_printedYonedaVertex_eq a a))
        have hv12 : π₀.mk (X := (a₀ ⟶[SSet.{u}] a₀)) v₁ = π₀.mk v₂ := by
          have hComp : ∀ (e : (SSet.uliftFunctor.{u + 1, u}.obj A).Edge (ULift.up a) (ULift.up a)),
              let e' : A.Edge a a := Edge.mk e.edge.down (congrArg ULift.down e.src_eq) (congrArg ULift.down e.tgt_eq)
              let t := (e'.map (topUnit A)).ofEq haUnit haUnit
              cast (congrArg spacesπ₀.obj eObj)
                (yonedaIdentityEval a (mapMkHom (printedYonedaEmbedding A)
                  (SSet.HomotopyCategory.homMk e))) =
                π₀.mk (X := (a₀ ⟶[SSet.{u}] a₀)) (coherentNerveEdgeEquiv a₀ a₀ (mkCE t)) := by
            intro e e' t
            let ht0 : t.edge.obj ⟨⟨0⟩⟩ = a₀ :=
              (coherentNerveEdge_source (mkCE t).val).symm.trans (mkCE t).property.1
            let ht1 : t.edge.obj ⟨⟨1⟩⟩ = a₀ :=
              (coherentNerveEdge_target (mkCE t).val).symm.trans (mkCE t).property.2
            let fHom : (ForgetEnrichment.of SSet.{u} a₀ ⟶ ForgetEnrichment.of SSet.{u} a₀) :=
              eqToHom (congrArg (ForgetEnrichment.of SSet.{u}) ht0.symm) ≫
                simplicialNerveEdgeHom (C := ForgetEnrichment SSet.{u} (realizationSingularCategory A)) t.edge ≫
                eqToHom (congrArg (ForgetEnrichment.of SSet.{u}) ht1)
            have hfHom_eq : (eHomEquiv SSet.{u} fHom).app (op ⦋0⦌) PUnit.unit =
                coherentNerveEdgeEquiv a₀ a₀ (mkCE t) := by
              rw [coherentNerveEdgeEquiv_apply]
              change SSet.unitHomEquiv _ (eHomEquiv SSet.{u} fHom) = _
              apply congrArg (SSet.unitHomEquiv _)
              dsimp only [fHom]
              have hTrans : ∀ {X₀ X₁ : realizationSingularCategory A}
                  (p₀ : X₀ = a₀) (p₁ : X₁ = a₀)
                  (g : ForgetEnrichment.of SSet.{u} X₀ ⟶ ForgetEnrichment.of SSet.{u} X₁),
                  eHomEquiv SSet.{u}
                    (eqToHom (congrArg (ForgetEnrichment.of SSet.{u}) p₀.symm) ≫ g ≫
                      eqToHom (congrArg (ForgetEnrichment.of SSet.{u}) p₁)) =
                    eHomEquiv SSet.{u} g ≫ eqToHom (by rw [p₀, p₁]) := by
                rintro X₀ X₁ rfl rfl g
                simp
              rw [hTrans ht0 ht1]
              change eHomEquiv SSet.{u} (thickeningFunctorHom
                (C := ForgetEnrichment SSet.{u} (realizationSingularCategory A)) t.edge thickenedIntervalPath) ≫ _ = _
              rw [eHomEquiv_thickeningFunctorHom, Category.assoc]
              have hPath : eHomEquiv SSet.{u} thickenedIntervalPath =
                  coherentIntervalPathIso.{u}.hom :=
                (CartesianMonoidalCategory.isTerminalTensorUnit.ofIso coherentIntervalPathIso.{u}).hom_ext _ _
              rw [hPath]
              have hY : SSet.yonedaEquiv (mkCE t).val = t.edge :=
                Equiv.apply_symm_apply SSet.yonedaEquiv t.edge
              have hHM : ∀ {s : (N.obj (realizationSingularCategory A)) _⦋1⦌}
                  (hs : s = t.edge) (h0 : s.obj ⟨⟨0⟩⟩ = a₀) (h1 : s.obj ⟨⟨1⟩⟩ = a₀),
                  t.edge.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ ≫ eqToHom (by rw [ht0, ht1]) =
                    RightMappingComparison.homMap s h0 h1 := by
                rintro _ rfl _ _; rfl
              rw [hHM hY _ _]
            have hMap : (SSet.mapHomotopyCategory (evalAtVertex (printedYonedaEvaluationVertex a) spaces.{u})).map
                (mapMkHom (printedYonedaEmbedding A) (SSet.HomotopyCategory.homMk e)) =
                eqToHom eObj ≫
                SSet.HomotopyCategory.homMk (spacesEdgeOfHom (ObjectProperty.homMk
                  (eHomWhiskerLeft SSet.{u} (ForgetEnrichment.of SSet.{u} a₀) fHom) : M ⟶ M)) ≫
                eqToHom eObj.symm := by
              rw [mapMkHom_homMk, SSet.mapHomotopyCategory_map_homMk]
              have hE : ((e.map (printedYonedaEmbedding A)).map
                  (evalAtVertex (printedYonedaEvaluationVertex a) spaces.{u})).ofEq
                  (evalAtVertex_printedYonedaVertex_eq a a) (evalAtVertex_printedYonedaVertex_eq a a) =
                  spacesEdgeOfHom (ObjectProperty.homMk
                    (eHomWhiskerLeft SSet.{u} (ForgetEnrichment.of SSet.{u} a₀) fHom) : M ⟶ M) := by
                apply Edge.ext
                have hCompE : ((e.map (printedYonedaEmbedding A)).map
                    (evalAtVertex (printedYonedaEvaluationVertex a) spaces.{u})).edge =
                    t.edge.comp SSet.{u} (printedYonedaEvaluationLabel a) :=
                  (edge_map_comp_comp_eq (printedYonedaEmbedding_evaluation a) e).trans
                    (edge_map_ulift_liftedNerve (topUnit A) (printedYonedaEvaluationLabel a) e)
                change ((e.map (printedYonedaEmbedding A)).map
                    (evalAtVertex (printedYonedaEvaluationVertex a) spaces.{u})).edge = _
                rw [hCompE]
                have hOrig := ordinaryToSimplicialNerve_simplicialNerveEdgeHom
                  (C := ForgetEnrichment SSet.{u} (realizationSingularCategory A)) t.edge
                rw [← hOrig]
                exact ordinaryToSimplicialNerve_comp_covHomLabel
                  (realizationSingularCategory A) (rsKan A) a₀ ht0 ht1 _
              rw [← hE, homMk_ofEq]
              simp [Category.assoc]
            unfold yonedaIdentityEval
            rw [hMap]
            simp only [Functor.map_comp, ConcreteCategory.comp_apply, spacesπ₀_map_eqToHom]
            have hAct : spacesπ₀.map (SSet.HomotopyCategory.homMk (spacesEdgeOfHom
                (ObjectProperty.homMk (eHomWhiskerLeft SSet.{u} (ForgetEnrichment.of SSet.{u} a₀) fHom) : M ⟶ M)))
                (π₀.mk ((eId SSet.{u} a₀).app (op ⦋0⦌) PUnit.unit)) =
                π₀.mk (coherentNerveEdgeEquiv a₀ a₀ (mkCE t)) := by
              rw [spacesπ₀_map_homMk, spacesHom_spacesEdgeOfHom]
              apply congrArg π₀.mk
              exact (ConcreteCategory.congr_hom (NatTrans.congr_app
                (eId_comp_eHomWhiskerLeft (realizationSingularCategory A) a₀ fHom) (op ⦋0⦌)) PUnit.unit).trans hfHom_eq
            have hCast : cast (congrArg spacesπ₀.obj eObj)
                (cast (congrArg spacesπ₀.obj eObj.symm)
                  (π₀.mk ((eId SSet.{u} a₀).app (op ⦋0⦌) PUnit.unit))) =
                π₀.mk ((eId SSet.{u} a₀).app (op ⦋0⦌) PUnit.unit) := by
              simp
            change cast (congrArg spacesπ₀.obj eObj)
                (cast (congrArg spacesπ₀.obj eObj.symm)
                  (spacesπ₀.map _ (cast (congrArg spacesπ₀.obj eObj)
                    (cast (congrArg spacesπ₀.obj eObj.symm)
                      (π₀.mk ((eId SSet.{u} a₀).app (op ⦋0⦌) PUnit.unit)))))) = _
            rw [hCast, hAct]
            simp
          dsimp only at hm
          rw [← hComp e₁, ← hComp e₂, he₁, he₂, hm]
        have hEqT : SSet.HomotopyCategory.homMk t₁ = SSet.HomotopyCategory.homMk t₂ := by
          have hrc : ∀ (t : (N.obj (realizationSingularCategory A)).Edge
              ((coherentNerveVertexEquiv _).symm a₀) ((coherentNerveVertexEquiv _).symm a₀)),
              rightMappingComponents (mapπ₀ (coherentHomToRightMapping a₀ a₀)
                (π₀.mk (coherentNerveEdgeEquiv a₀ a₀ (mkCE t)))) =
                SSet.HomotopyCategory.homMk t := by
            intro t
            rw [mapπ₀_mk, rightMappingComponents, π₀.lift_mk]
            congr 1
            apply Edge.ext
            have hC : SSet.yonedaEquiv.symm
                ((coherentHomToRightMapping a₀ a₀).app (op ⦋0⦌) (coherentNerveEdgeEquiv a₀ a₀ (mkCE t))) =
                (SSet.const (coherentNerveEdgeEquiv a₀ a₀ (mkCE t)) : (Δ[0] : SSet.{u}) ⟶ _) ≫
                  coherentHomToRightMapping a₀ a₀ := by
              apply SSet.yonedaEquiv.injective
              rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
            change SSet.yonedaEquiv (rightMappingSpaceStdSimplexEquiv _ _ 0 _).val = t.edge
            rw [hC, rightMappingSpaceStdSimplexEquiv_val, ← rightMappingSpaceHomEquiv_val]
            change SSet.yonedaEquiv (edgeOfRightPoint _) = t.edge
            rw [canonicalRightEdge (mkCE t)]
            exact Equiv.apply_symm_apply SSet.yonedaEquiv t.edge
          rw [← hrc t₁, ← hrc t₂, hv12]
        rw [SSet.mapHomotopyCategory_map_homMk, SSet.mapHomotopyCategory_map_homMk]
        dsimp only [t₁, t₂] at hEqT
        rw [homMk_ofEq, homMk_ofEq] at hEqT
        have hCancel := congrArg (fun k ↦ eqToHom (congrArg SSet.HomotopyCategory.mk haUnit) ≫ k ≫
          eqToHom (congrArg SSet.HomotopyCategory.mk haUnit).symm) hEqT
        simpa [Category.assoc] using hCancel
      have hCompA : SSet.HomotopyCategory.homMk e₁' ≫ SSet.HomotopyCategory.homMk (Edge.id a) =
          SSet.HomotopyCategory.homMk e₂' := by
        rw [SSet.HomotopyCategory.homMk_id, Category.comp_id, hAeq]
      obtain ⟨c⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hCompA
      let cL : Edge.CompStruct e₁ (Edge.id (X := SSet.uliftFunctor.{u + 1, u}.obj A) (ULift.up a)) e₂ :=
        ⟨ULift.up c.simplex, congrArg ULift.up c.d₂, congrArg ULift.up c.d₀, congrArg ULift.up c.d₁⟩
      rw [← he₁, ← he₂]
      have hCompL := SSet.HomotopyCategory.homMk_comp_homMk cL
      rwa [SSet.HomotopyCategory.homMk_id, Category.comp_id] at hCompL
    have hEqId : h ≫ k₀ = 𝟙 _ := hInj (by
      dsimp only
      rw [mapMkHom_id, hhk, hγk_eval])
    rw [← hhk, hEqId, mapMkHom_id]
  let γIso : SSet.HomotopyCategory.mk (printedYonedaVertex a) ≅
      SSet.HomotopyCategory.mk (printedYonedaVertex a) := ⟨γ, k, hγk, hkγ⟩
  have hEqFun : yonedaIdentityEval a (X := X) =
      fun α ↦ corep.homEquiv (γIso.inv ≫ α) := by
    funext α
    rw [hFactor, ← Category.assoc, γIso.hom_inv_id, Category.id_comp]
  rw [hEqFun]
  have hPre : Function.Bijective (fun (α : SSet.HomotopyCategory.mk (printedYonedaVertex a) ⟶ X) ↦
      γIso.inv ≫ α) := by
    have heq : (fun (α : SSet.HomotopyCategory.mk (printedYonedaVertex a) ⟶ X) ↦ γIso.inv ≫ α) =
        (γIso.homCongr (Iso.refl X)) := by
      funext α; simp
    rw [heq]
    exact Equiv.bijective _
  exact corep.homEquiv.bijective.comp hPre

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Naturality of `yonedaIdentityEval` with respect to `printedYonedaNaturality f`:
precomposition by `ν_a` after applying `G = pre(L(f.op))` commutes with `yonedaIdentityEval`. -/
private theorem yonedaIdentityEval_naturality {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    (f : A ⟶ B) (a : A _⦋0⦌) (X : (printedPresheaves B) _⦋0⦌)
    (α : SSet.HomotopyCategory.mk (printedYonedaVertex (f.app (op ⦋0⦌) a)) ⟶
      SSet.HomotopyCategory.mk X) :
    let : (printedPresheaves A).Quasicategory := functorSimplicialSet_quasicategory _ _
    let : (printedPresheaves B).Quasicategory := functorSimplicialSet_quasicategory _ _
    let G := (pre ((SSet.uliftFunctor.{u + 1, u}).map (opFunctor.map f))).app spaces.{u}
    let ν := printedYonedaNaturality f
    let νa := Edge.ofSimplicialObjectHomotopy ν.toSimplicialObjectHomotopy (ULift.up a)
    yonedaIdentityEval a (SSet.HomotopyCategory.homMk νa ≫ mapMkHom G α) =
      cast (by
        have hGev : G ≫ evalAtVertex (printedYonedaEvaluationVertex a) spaces.{u} =
            evalAtVertex (printedYonedaEvaluationVertex (f.app (op ⦋0⦌) a)) spaces.{u} := by
          dsimp only [G]
          rw [ParametrizedFatOvercategory.pre_eval]
          rfl
        change spacesπ₀.obj ((SSet.mapHomotopyCategory _).obj (SSet.HomotopyCategory.mk X)) =
          spacesπ₀.obj ((SSet.mapHomotopyCategory _).obj (SSet.HomotopyCategory.mk (G.app (op ⦋0⦌) X)))
        rw [SSet.mapHomotopyCategory_obj_mk, SSet.mapHomotopyCategory_obj_mk]
        exact congrArg (fun z ↦ spacesπ₀.obj (SSet.HomotopyCategory.mk z))
          (ConcreteCategory.congr_hom (NatTrans.congr_app hGev.symm (op ⦋0⦌)) X))
      (yonedaIdentityEval (f.app (op ⦋0⦌) a) α) := by
  intro _ _ G ν νa
  have hGev : G ≫ evalAtVertex (printedYonedaEvaluationVertex a) spaces.{u} =
      evalAtVertex (printedYonedaEvaluationVertex (f.app (op ⦋0⦌) a)) spaces.{u} := by
    dsimp only [G]
    rw [ParametrizedFatOvercategory.pre_eval]
    rfl
  let a₀ : realizationSingularCategory A := printedYonedaObject a
  let b₀ : realizationSingularCategory B := printedYonedaObject (f.app (op ⦋0⦌) a)
  let RSf : realizationSingularCategory A ⟶ realizationSingularCategory B :=
    realizationSingularFunctor f
  have hRSf_obj : RSf.obj a₀ = b₀ := by
    have hNat := (ConcreteCategory.congr_hom (NatTrans.congr_app
      (topologicalCoherentRealizationAdjunction.unit.naturality f) (op ⦋0⦌)) a).symm
    have h1 := printedYonedaObject_unit a
    have h2 := printedYonedaObject_unit (f.app (op ⦋0⦌) a)
    have hNat' := congrArg (coherentNerveVertexEquiv (realizationSingularCategory B)) hNat
    change coherentNerveVertexEquiv (realizationSingularCategory B)
      ((simplicialNerveFunctor.map RSf).app (op ⦋0⦌)
        ((topologicalCoherentRealizationAdjunction.unit.app A).app (op ⦋0⦌) a)) =
      coherentNerveVertexEquiv (realizationSingularCategory B)
        ((topologicalCoherentRealizationAdjunction.unit.app B).app (op ⦋0⦌) (f.app (op ⦋0⦌) a)) at hNat'
    rw [coherentNerveVertexEquiv_naturality] at hNat'
    exact (congrArg RSf.obj h1.symm).trans (hNat'.trans h2)
  have hTarget : (evalAtVertex (printedYonedaEvaluationVertex a) spaces.{u}).app (op ⦋0⦌)
      (G.app (op ⦋0⦌) (printedYonedaVertex (f.app (op ⦋0⦌) a))) =
      spaces.ofKan ⟨(b₀ ⟶[SSet.{u}] b₀), rsKan B b₀ b₀⟩ :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hGev (op ⦋0⦌))
      (printedYonedaVertex (f.app (op ⦋0⦌) a))).trans
      (evalAtVertex_printedYonedaVertex_eq (f.app (op ⦋0⦌) a) (f.app (op ⦋0⦌) a))
  let M_a : KanCat.{u} := ⟨(a₀ ⟶[SSet.{u}] a₀), rsKan A a₀ a₀⟩
  let M_b : KanCat.{u} := ⟨(b₀ ⟶[SSet.{u}] b₀), rsKan B b₀ b₀⟩
  let compHom : M_a ⟶ M_b := ObjectProperty.homMk (RSf.map a₀ a₀ ≫ eqToHom (by rw [hRSf_obj]))
  have hνa_eval : (νa.map (evalAtVertex (printedYonedaEvaluationVertex a) spaces.{u})).ofEq
      (evalAtVertex_printedYonedaVertex_eq a a) hTarget =
      spacesEdgeOfHom compHom := by
    apply Edge.ext
    have hPrism := twoVariableHomPrism_vertical (rsKan A) (rsKan B) RSf (op a₀, a₀)
    have hTwoVarVertex : (twoVarBase A).app (op ⦋0⦌) ((opObjEquiv.symm a, a) : (A.op ⊗ A) _⦋0⦌) =
        (coherentNerveVertexEquiv (SimplicialCategoryProduct.obj
          (NativeCoherentOpposite.O (realizationSingularCategory A))
          (realizationSingularCategory A))).symm (op a₀, a₀) := by
      apply (coherentNerveVertexEquiv _).injective
      rw [Equiv.apply_symm_apply]
      apply Prod.ext
      · have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (twoVarBase_π₁ A) (op ⦋0⦌))
          ((opObjEquiv.symm a, a) : (A.op ⊗ A) _⦋0⦌)
        have h1' := congrArg (coherentNerveVertexEquiv _) h1
        change coherentNerveVertexEquiv _ ((simplicialNerveFunctor.map _).app (op ⦋0⦌)
            ((twoVarBase A).app (op ⦋0⦌) ((opObjEquiv.symm a, a) : (A.op ⊗ A) _⦋0⦌))) = _ at h1'
        rw [coherentNerveVertexEquiv_naturality] at h1'
        refine h1'.trans ?_
        apply Opposite.unop_injective
        have hRev : ∀ (v : (simplicialNerveFunctor.obj (realizationSingularCategory A)) _⦋0⦌),
            coherentNerveVertexEquiv (NativeCoherentOpposite.O (realizationSingularCategory A))
              ((reversedNerveIso (realizationSingularCategory A)).hom.app (op ⦋0⦌)
                (opObjEquiv.symm v)) = op (coherentNerveVertexEquiv (realizationSingularCategory A) v) := by
          intro v
          rw [coherentNerveVertexEquiv_eval]
          exact congrArg op (coherentNerveVertexEquiv_eval v).symm
        change Opposite.unop (coherentNerveVertexEquiv (NativeCoherentOpposite.O (realizationSingularCategory A))
            ((reversedNerveIso (realizationSingularCategory A)).hom.app (op ⦋0⦌)
              (opObjEquiv.symm ((topUnit A).app (op ⦋0⦌) a)))) = a₀
        rw [hRev]
        exact printedYonedaObject_unit a
      · have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app (twoVarBase_π₂ A) (op ⦋0⦌))
          ((opObjEquiv.symm a, a) : (A.op ⊗ A) _⦋0⦌)
        have h2' := congrArg (coherentNerveVertexEquiv _) h2
        change coherentNerveVertexEquiv _ ((simplicialNerveFunctor.map _).app (op ⦋0⦌)
            ((twoVarBase A).app (op ⦋0⦌) ((opObjEquiv.symm a, a) : (A.op ⊗ A) _⦋0⦌))) = _ at h2'
        rw [coherentNerveVertexEquiv_naturality] at h2'
        exact h2'.trans (printedYonedaObject_unit a)
    have hV : (νa.map (evalAtVertex (printedYonedaEvaluationVertex a) spaces.{u})).edge =
        (kanOrdinaryEdge (twoVariableHomComponent (rsKan A) (rsKan B) RSf (op a₀, a₀))).edge := by
      apply SSet.yonedaEquiv.symm.injective
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, simplicialHomotopy_component_yoneda,
        Category.assoc, comp_evalAtVertex]
      have hUn : uncurry ν.h =
          ((α_ ((SSet.uliftFunctor.{u + 1, u}).obj A.op)
              ((SSet.uliftFunctor.{u + 1, u}).obj A) (Δ[1] : SSet.{u + 1})).inv) ≫
            (Functor.LaxMonoidal.μ (SSet.uliftFunctor.{u + 1, u}) A.op A ▷ Δ[1]) ≫
              printedYonedaMapNaturalityPrism f :=
        uncurry_curry _
      rw [hUn]
      have hLift : IntervalCorrespondence.intervalEdge (ULift.up a) ≫
          lift (SSet.const (printedYonedaEvaluationVertex a))
            (𝟙 ((SSet.uliftFunctor.{u + 1, u}).obj A ⊗ Δ[1])) ≫
          (α_ ((SSet.uliftFunctor.{u + 1, u}).obj A.op)
            ((SSet.uliftFunctor.{u + 1, u}).obj A) (Δ[1] : SSet.{u + 1})).inv ≫
          (Functor.LaxMonoidal.μ (SSet.uliftFunctor.{u + 1, u}) A.op A ▷ Δ[1]) ≫
          ((SSet.uliftFunctor.{u + 1, u}).map (twoVarBase A) ▷ Δ[1]) =
          lift (SSet.const (ULift.up ((coherentNerveVertexEquiv _).symm (op a₀, a₀))))
            (𝟙 (Δ[1] : SSet.{u + 1})) := by
        apply CartesianMonoidalCategory.hom_ext
        · have hConst : (SSet.const (ULift.up.{u + 1, u} ((opObjEquiv.symm a, a) : (A.op ⊗ A) _⦋0⦌)) :
              (Δ[1] : SSet.{u + 1}) ⟶ (SSet.uliftFunctor.{u + 1, u}).obj (A.op ⊗ A)) ≫
              (SSet.uliftFunctor.{u + 1, u}).map (twoVarBase A) =
              SSet.const (X := (Δ[1] : SSet.{u + 1}))
                (Y := (SSet.uliftFunctor.{u + 1, u}).obj (simplicialNerveFunctor.obj
                  (SimplicialCategoryProduct.obj (NativeCoherentOpposite.O (realizationSingularCategory A))
                    (realizationSingularCategory A))))
                (ULift.up.{u + 1, u} ((coherentNerveVertexEquiv _).symm (op a₀, a₀))) := by
            rw [SSet.const_comp]
            exact congrArg (fun z ↦ SSet.const (X := (Δ[1] : SSet.{u + 1}))
              (Y := (SSet.uliftFunctor.{u + 1, u}).obj (simplicialNerveFunctor.obj
                (SimplicialCategoryProduct.obj (NativeCoherentOpposite.O (realizationSingularCategory A))
                  (realizationSingularCategory A))))
              (ULift.up.{u + 1, u} z)) hTwoVarVertex
          rw [← hConst, CartesianMonoidalCategory.lift_fst]
          simp only [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
            CartesianMonoidalCategory.whiskerRight_fst_assoc]
          have hBase : IntervalCorrespondence.intervalEdge (K := (SSet.uliftFunctor.{u + 1, u}).obj A) (ULift.up a) ≫
              lift (SSet.const (printedYonedaEvaluationVertex a))
                (𝟙 ((SSet.uliftFunctor.{u + 1, u}).obj A ⊗ Δ[1])) ≫
              (α_ ((SSet.uliftFunctor.{u + 1, u}).obj A.op)
                ((SSet.uliftFunctor.{u + 1, u}).obj A) (Δ[1] : SSet.{u + 1})).inv ≫
              fst ((SSet.uliftFunctor.{u + 1, u}).obj A.op ⊗ (SSet.uliftFunctor.{u + 1, u}).obj A) (Δ[1] : SSet.{u + 1}) ≫
              Functor.LaxMonoidal.μ (SSet.uliftFunctor.{u + 1, u}) A.op A =
              SSet.const (X := (Δ[1] : SSet.{u + 1}))
                (Y := (SSet.uliftFunctor.{u + 1, u}).obj (A.op ⊗ A))
                (ULift.up.{u + 1, u} ((opObjEquiv.symm a, a) : (A.op ⊗ A) _⦋0⦌)) := by
            simp only [← Category.assoc]
            rw [← IsIso.eq_comp_inv]
            apply CartesianMonoidalCategory.hom_ext
            · have hfst : inv (Functor.LaxMonoidal.μ (SSet.uliftFunctor.{u + 1, u}) A.op A) ≫
                  fst ((SSet.uliftFunctor.{u + 1, u}).obj A.op) ((SSet.uliftFunctor.{u + 1, u}).obj A) =
                  (SSet.uliftFunctor.{u + 1, u}).map (fst A.op A) := by
                rw [IsIso.inv_comp_eq, Functor.Monoidal.μ_fst]
              rw [Category.assoc (SSet.const _), hfst, SSet.const_comp]
              apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s; rfl
            · have hsnd : inv (Functor.LaxMonoidal.μ (SSet.uliftFunctor.{u + 1, u}) A.op A) ≫
                  snd ((SSet.uliftFunctor.{u + 1, u}).obj A.op) ((SSet.uliftFunctor.{u + 1, u}).obj A) =
                  (SSet.uliftFunctor.{u + 1, u}).map (snd A.op A) := by
                rw [IsIso.inv_comp_eq, Functor.Monoidal.μ_snd]
              rw [Category.assoc (SSet.const _), hsnd, SSet.const_comp]
              apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s; rfl
          simp only [← Category.assoc] at hBase ⊢
          exact congrArg (· ≫ (SSet.uliftFunctor.{u + 1, u}).map (twoVarBase A)) hBase
        · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
          rfl
      dsimp only [printedYonedaMapNaturalityPrism]
      simp only [← Category.assoc] at hLift ⊢
      rw [hLift, hPrism]
    change (νa.map (evalAtVertex (printedYonedaEvaluationVertex a) spaces.{u})).edge = _
    rw [hV]
    have hEdgeEq : ∀ {y : realizationSingularCategory B} (hy : RSf.obj a₀ = y),
        (kanOrdinaryEdge (twoVariableHomComponent (rsKan A) (rsKan B) RSf (op a₀, a₀))).edge =
          (spacesEdgeOfHom (ObjectProperty.homMk (RSf.map a₀ a₀ ≫ eqToHom (by rw [hy])) :
            M_a ⟶ ⟨(y ⟶[SSet.{u}] y), rsKan B y y⟩)).edge := by
      rintro y rfl; rfl
    exact hEdgeEq hRSf_obj
  let eA : (SSet.mapHomotopyCategory (evalAtVertex (printedYonedaEvaluationVertex a) spaces.{u})).obj
      (SSet.HomotopyCategory.mk (printedYonedaVertex a)) =
      SSet.HomotopyCategory.mk (spaces.ofKan M_a) :=
    (SSet.mapHomotopyCategory_obj_mk _ _).trans
      (congrArg SSet.HomotopyCategory.mk (evalAtVertex_printedYonedaVertex_eq a a))
  let eB : (SSet.mapHomotopyCategory (evalAtVertex (printedYonedaEvaluationVertex a) spaces.{u})).obj
      (SSet.HomotopyCategory.mk (G.app (op ⦋0⦌) (printedYonedaVertex (f.app (op ⦋0⦌) a)))) =
      SSet.HomotopyCategory.mk (spaces.ofKan M_b) :=
    (SSet.mapHomotopyCategory_obj_mk _ _).trans (congrArg SSet.HomotopyCategory.mk hTarget)
  let eB' : (SSet.mapHomotopyCategory (evalAtVertex (printedYonedaEvaluationVertex (f.app (op ⦋0⦌) a)) spaces.{u})).obj
      (SSet.HomotopyCategory.mk (printedYonedaVertex (f.app (op ⦋0⦌) a))) =
      SSet.HomotopyCategory.mk (spaces.ofKan M_b) :=
    (SSet.mapHomotopyCategory_obj_mk _ _).trans
      (congrArg SSet.HomotopyCategory.mk (evalAtVertex_printedYonedaVertex_eq (f.app (op ⦋0⦌) a) (f.app (op ⦋0⦌) a)))
  unfold yonedaIdentityEval
  rw [Functor.map_comp, Functor.map_comp]
  have hMapPt : spacesπ₀.map ((SSet.mapHomotopyCategory
      (evalAtVertex (printedYonedaEvaluationVertex a) spaces.{u})).map
        (SSet.HomotopyCategory.homMk νa))
      (cast (congrArg spacesπ₀.obj eA.symm)
        (π₀.mk ((eId SSet.{u} a₀).app (op ⦋0⦌) PUnit.unit))) =
      cast (congrArg spacesπ₀.obj eB.symm)
        (π₀.mk ((eId SSet.{u} b₀).app (op ⦋0⦌) PUnit.unit)) := by
    rw [SSet.mapHomotopyCategory_map_homMk]
    have hId : compHom.hom.app (op ⦋0⦌) ((eId SSet.{u} a₀).app (op ⦋0⦌) PUnit.unit) =
        (eId SSet.{u} b₀).app (op ⦋0⦌) PUnit.unit := by
      have hIdAux : ∀ {y : realizationSingularCategory B} (hy : RSf.obj a₀ = y),
          (RSf.map a₀ a₀ ≫ eqToHom (by rw [hy])).app (op ⦋0⦌)
            ((eId SSet.{u} a₀).app (op ⦋0⦌) PUnit.unit) =
            (eId SSet.{u} y).app (op ⦋0⦌) PUnit.unit := by
        rintro y rfl
        have hm := ConcreteCategory.congr_hom (NatTrans.congr_app (RSf.map_id a₀) (op ⦋0⦌)) PUnit.unit
        change (RSf.map a₀ a₀).app (op ⦋0⦌) ((eId SSet.{u} a₀).app (op ⦋0⦌) PUnit.unit) =
          (eId SSet.{u} (RSf.obj a₀)).app (op ⦋0⦌) PUnit.unit at hm
        simpa only [eqToHom_refl, Category.comp_id] using hm
      exact hIdAux hRSf_obj
    have hE := congrArg (fun (e : spaces.{u}.Edge (spaces.ofKan M_a) (spaces.ofKan M_b)) ↦
      spacesπ₀.map (SSet.HomotopyCategory.homMk e)
        (π₀.mk ((eId SSet.{u} a₀).app (op ⦋0⦌) PUnit.unit))) hνa_eval
    conv_rhs at hE => rw [spacesπ₀_map_homMk, spacesHom_spacesEdgeOfHom]
    change _ = π₀.mk (compHom.hom.app (op ⦋0⦌)
      ((eId SSet.{u} a₀).app (op ⦋0⦌) PUnit.unit)) at hE
    rw [hId, homMk_ofEq] at hE
    simp only [Functor.map_comp, ConcreteCategory.comp_apply, spacesπ₀_map_eqToHom] at hE
    have h1 := congrArg (cast (congrArg spacesπ₀.obj eB.symm)) hE
    rw [cast_cast, cast_eq] at h1
    exact h1
  simp only [ConcreteCategory.comp_apply]
  refine (congrArg (spacesπ₀.map ((SSet.mapHomotopyCategory
      (evalAtVertex (printedYonedaEvaluationVertex a) spaces.{u})).map (mapMkHom G α))) hMapPt).trans ?_
  obtain ⟨eα, rfl⟩ := exists_edge_of_mk α
  rw [mapMkHom_homMk, SSet.mapHomotopyCategory_map_homMk, SSet.mapHomotopyCategory_map_homMk]
  have hEdgeEq : (eα.map G).map (evalAtVertex (printedYonedaEvaluationVertex a) spaces.{u}) =
      (eα.map (evalAtVertex (printedYonedaEvaluationVertex (f.app (op ⦋0⦌) a)) spaces.{u})).ofEq
        (app_zero_comp_eq_single hGev _).symm
        (app_zero_comp_eq_single hGev _).symm := by
    apply Edge.ext
    exact edge_map_comp_eq_single hGev eα
  rw [hEdgeEq, homMk_ofEq, Functor.map_comp, Functor.map_comp]
  simp only [ConcreteCategory.comp_apply, spacesπ₀_map_eqToHom]
  congr 1
  simp [cast_cast]
  rfl

/-! ### Opposite homotopy-category anti-equivalence and counit homotopy -/

private theorem homMk_opEdge_comp {X : SSet.{u}} [X.Quasicategory] {x y z : X _⦋0⦌}
    (e₁ : X.Edge x y) (e₂ : X.Edge y z) (e₃ : X.Edge x z)
    (h : Edge.CompStruct e₁ e₂ e₃) :
    SSet.HomotopyCategory.homMk (opEdge e₂) ≫ SSet.HomotopyCategory.homMk (opEdge e₁) =
      SSet.HomotopyCategory.homMk (opEdge e₃) := by
  let : X.op.Quasicategory := quasicategory_op
  let hOp : Edge.CompStruct (opEdge e₂) (opEdge e₁) (opEdge e₃) :=
    { simplex := SSet.opObjEquiv.symm h.simplex
      d₂ := by
        change X.op.δ 2 (SSet.opObjEquiv.symm h.simplex) = SSet.opObjEquiv.symm e₂.edge
        rw [SSet.op_δ]
        exact congrArg SSet.opObjEquiv.symm h.d₀
      d₀ := by
        change X.op.δ 0 (SSet.opObjEquiv.symm h.simplex) = SSet.opObjEquiv.symm e₁.edge
        rw [SSet.op_δ]
        exact congrArg SSet.opObjEquiv.symm h.d₂
      d₁ := by
        change X.op.δ 1 (SSet.opObjEquiv.symm h.simplex) = SSet.opObjEquiv.symm e₃.edge
        rw [SSet.op_δ]
        exact congrArg SSet.opObjEquiv.symm h.d₁ }
  exact SSet.HomotopyCategory.homMk_comp_homMk hOp

private theorem homMk_opEdge_eq_iff {X : SSet.{u}} [X.Quasicategory] {x y : X _⦋0⦌}
    (e₁ e₂ : X.Edge x y) :
    SSet.HomotopyCategory.homMk (opEdge e₁) = SSet.HomotopyCategory.homMk (opEdge e₂) ↔
      SSet.HomotopyCategory.homMk e₁ = SSet.HomotopyCategory.homMk e₂ := by
  let : X.op.Quasicategory := quasicategory_op
  constructor
  · intro h
    have hComp : SSet.HomotopyCategory.homMk (opEdge (Edge.id y)) ≫
        SSet.HomotopyCategory.homMk (opEdge e₁) =
        SSet.HomotopyCategory.homMk (opEdge e₂) := by
      have hid : opEdge (Edge.id y) = Edge.id (opObjEquiv.symm y) := by
        apply Edge.ext
        simp [opEdge_edge, Edge.id_edge, SSet.op_σ]
      rw [hid, SSet.HomotopyCategory.homMk_id, Category.id_comp, h]
    obtain ⟨c⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hComp
    let c' : Edge.CompStruct e₁ (Edge.id y) e₂ :=
      { simplex := SSet.opObjEquiv c.simplex
        d₂ := by
          change X.δ 2 (SSet.opObjEquiv c.simplex) = e₁.edge
          have := congrArg SSet.opObjEquiv c.d₀
          rw [SSet.op_δ] at this
          simpa [opEdge_edge] using this
        d₀ := by
          change X.δ 0 (SSet.opObjEquiv c.simplex) = X.σ 0 y
          have := congrArg SSet.opObjEquiv c.d₂
          rw [SSet.op_δ] at this
          simpa [opEdge_edge] using this
        d₁ := by
          change X.δ 1 (SSet.opObjEquiv c.simplex) = e₂.edge
          have := congrArg SSet.opObjEquiv c.d₁
          rw [SSet.op_δ] at this
          simpa [opEdge_edge] using this }
    rw [← SSet.HomotopyCategory.homMk_comp_homMk c', SSet.HomotopyCategory.homMk_id,
      Category.comp_id]
  · intro h
    have hComp : SSet.HomotopyCategory.homMk e₁ ≫ SSet.HomotopyCategory.homMk (Edge.id y) =
        SSet.HomotopyCategory.homMk e₂ := by
      rw [SSet.HomotopyCategory.homMk_id, Category.comp_id, h]
    obtain ⟨c⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hComp
    have hOp := homMk_opEdge_comp e₁ (Edge.id y) e₂ c
    have hid : opEdge (Edge.id y) = Edge.id (opObjEquiv.symm y) := by
      apply Edge.ext
      simp [opEdge_edge, Edge.id_edge, SSet.op_σ]
    rw [hid, SSet.HomotopyCategory.homMk_id, Category.id_comp] at hOp
    exact hOp

/-- Anti-bijection on Hom-sets induced by `opEdge`. -/
private def homOpEquiv {X : SSet.{u}} [X.Quasicategory] (x y : X _⦋0⦌) :
    (SSet.HomotopyCategory.mk x ⟶ SSet.HomotopyCategory.mk y) ≃
      (SSet.HomotopyCategory.mk (opObjEquiv.symm y : X.op _⦋0⦌) ⟶
        SSet.HomotopyCategory.mk (opObjEquiv.symm x : X.op _⦋0⦌)) := by
  let : X.op.Quasicategory := quasicategory_op
  let toFun : (SSet.HomotopyCategory.mk x ⟶ SSet.HomotopyCategory.mk y) →
      (SSet.HomotopyCategory.mk (opObjEquiv.symm y : X.op _⦋0⦌) ⟶
        SSet.HomotopyCategory.mk (opObjEquiv.symm x : X.op _⦋0⦌)) :=
    fun f ↦ SSet.HomotopyCategory.homMk (opEdge (exists_edge_of_mk f).choose)
  have htoFun : ∀ (e : X.Edge x y),
      toFun (SSet.HomotopyCategory.homMk e) = SSet.HomotopyCategory.homMk (opEdge e) := by
    intro e
    exact (homMk_opEdge_eq_iff _ e).2
      (exists_edge_of_mk (SSet.HomotopyCategory.homMk e)).choose_spec
  refine Equiv.ofBijective toFun ⟨?_, ?_⟩
  · intro f g hfg
    obtain ⟨e₁, rfl⟩ := exists_edge_of_mk f
    obtain ⟨e₂, rfl⟩ := exists_edge_of_mk g
    rw [htoFun, htoFun] at hfg
    exact (homMk_opEdge_eq_iff e₁ e₂).1 hfg
  · intro g
    obtain ⟨eOp, rfl⟩ := exists_edge_of_mk g
    let e : X.Edge x y := Edge.mk (SSet.opObjEquiv eOp.edge)
      (by
        have := congrArg SSet.opObjEquiv eOp.tgt_eq
        rw [SSet.op_δ] at this
        simpa using this)
      (by
        have := congrArg SSet.opObjEquiv eOp.src_eq
        rw [SSet.op_δ] at this
        simpa using this)
    refine ⟨SSet.HomotopyCategory.homMk e, ?_⟩
    rw [htoFun]
    exact congrArg SSet.HomotopyCategory.homMk (Edge.ext (Equiv.symm_apply_apply SSet.opObjEquiv eOp.edge))

private theorem homOpEquiv_homMk {X : SSet.{u}} [X.Quasicategory] {x y : X _⦋0⦌}
    (e : X.Edge x y) :
    homOpEquiv x y (SSet.HomotopyCategory.homMk e) = SSet.HomotopyCategory.homMk (opEdge e) := by
  let : X.op.Quasicategory := quasicategory_op
  exact (homMk_opEdge_eq_iff _ e).2
    (exists_edge_of_mk (SSet.HomotopyCategory.homMk e)).choose_spec

private theorem homOpEquiv_comp {X : SSet.{u}} [X.Quasicategory] {x y z : X _⦋0⦌}
    (f : SSet.HomotopyCategory.mk x ⟶ SSet.HomotopyCategory.mk y)
    (g : SSet.HomotopyCategory.mk y ⟶ SSet.HomotopyCategory.mk z) :
    homOpEquiv x z (f ≫ g) = homOpEquiv y z g ≫ homOpEquiv x y f := by
  obtain ⟨e₁, rfl⟩ := exists_edge_of_mk f
  obtain ⟨e₂, rfl⟩ := exists_edge_of_mk g
  obtain ⟨e₃, he₃⟩ := exists_edge_of_mk
    (SSet.HomotopyCategory.homMk e₁ ≫ SSet.HomotopyCategory.homMk e₂)
  obtain ⟨c⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq he₃.symm
  rw [← he₃, homOpEquiv_homMk, homOpEquiv_homMk, homOpEquiv_homMk]
  exact (homMk_opEdge_comp e₁ e₂ e₃ c).symm

set_option backward.isDefEq.respectTransparency false in
private theorem homOpEquiv_map {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (F : X ⟶ Y) {x y : X _⦋0⦌}
    (f : SSet.HomotopyCategory.mk x ⟶ SSet.HomotopyCategory.mk y) :
    let : X.op.Quasicategory := quasicategory_op
    let : Y.op.Quasicategory := quasicategory_op
    homOpEquiv (F.app (op ⦋0⦌) x) (F.app (op ⦋0⦌) y) (mapMkHom F f) =
      mapMkHom (opFunctor.map F) (homOpEquiv x y f) := by
  intro _ _
  obtain ⟨e, rfl⟩ := exists_edge_of_mk f
  rw [mapMkHom_homMk, homOpEquiv_homMk, homOpEquiv_homMk, mapMkHom_homMk]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem opEdge_opCounit_component {C D : SSet.{u}} {L : C ⟶ D} {R : D ⟶ C}
    (ε_op : AdjunctionUnitTransformation (opFunctor.map R) (opFunctor.map L)) (y : D _⦋0⦌) :
    opEdge (Edge.ofSimplicialObjectHomotopy ε_op.opCounit.toSimplicialObjectHomotopy y) =
      ε_op.component (opObjEquiv.symm y) := by
  apply Edge.ext
  have hComponent := congrArg SSet.yonedaEquiv (ε_op.component_yoneda (opObjEquiv.symm y))
  rw [Equiv.apply_symm_apply] at hComponent
  have hYon := congrArg SSet.yonedaEquiv (simplicialHomotopy_component_yoneda ε_op.opCounit y)
  rw [Equiv.apply_symm_apply] at hYon
  rw [opEdge_edge, hComponent, hYon]
  let s : (Δ[1] : SSet.{u}) _⦋1⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
  let c := (SSet.const (opObjEquiv.symm y) : (Δ[1] : SSet.{u}) ⟶ D.op).app (op ⦋1⦌) s
  change opObjEquiv.symm (ε_op.opCounit.h.app (op ⦋1⦌)
      ((SSet.const y : (Δ[1] : SSet.{u}) ⟶ D).app (op ⦋1⦌) s, s)) =
    ε_op.h.app (op ⦋1⦌) (c, s)
  change opObjEquiv.symm (opObjEquiv (ε_op.h.app (op ⦋1⦌)
      (c, opObjEquiv ((stdSimplex.opIso ⦋1⦌).inv.app (op ⦋1⦌) s)))) =
    ε_op.h.app (op ⦋1⦌) (c, s)
  rw [Equiv.symm_apply_apply]
  apply congrArg (fun t : (Δ[1] : SSet.{u}) _⦋1⦌ ↦ ε_op.h.app (op ⦋1⦌) (c, t))
  apply stdSimplex.ext
  intro j
  rw [stdSimplex.opIso_inv_app_hom_apply, stdSimplex.opObjEquiv_opObjEquiv_symm_apply]
  exact Fin.rev_rev j

/-- Given a unit `η` of `L ⊣ R` and a counit `ε = ε_op.opCounit` (obtained from an
opposite unit `ε_op` of `R.op ⊣ L.op`), the composite `σ_y = η_{R y} ≫ R(ε_y)` is a
natural isomorphism on `R` in `C.HomotopyCategory`. -/
private theorem isIso_unit_counit_comp {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {L : C ⟶ D} {R : D ⟶ C}
    (η : AdjunctionUnitTransformation L R) (hη : η.IsUnit)
    (ε_op : AdjunctionUnitTransformation (opFunctor.map R) (opFunctor.map L))
    (hε : let _ : D.op.Quasicategory := quasicategory_op; ε_op.IsUnit) :
    let ε := ε_op.opCounit
    let εEdge (y : D _⦋0⦌) := Edge.ofSimplicialObjectHomotopy ε.toSimplicialObjectHomotopy y
    (∀ y : D _⦋0⦌,
      IsIso (SSet.HomotopyCategory.homMk (η.component (R.app (op ⦋0⦌) y)) ≫
        mapMkHom R (SSet.HomotopyCategory.homMk (εEdge y)))) ∧
    (∀ {y₁ y₂ : D _⦋0⦌} (α : SSet.HomotopyCategory.mk y₁ ⟶ SSet.HomotopyCategory.mk y₂),
      (SSet.HomotopyCategory.homMk (η.component (R.app (op ⦋0⦌) y₁)) ≫
        mapMkHom R (SSet.HomotopyCategory.homMk (εEdge y₁))) ≫
        mapMkHom R α =
      mapMkHom R α ≫
        (SSet.HomotopyCategory.homMk (η.component (R.app (op ⦋0⦌) y₂)) ≫
        mapMkHom R (SSet.HomotopyCategory.homMk (εEdge y₂)))) := by
  intro ε εEdge
  let : C.op.Quasicategory := quasicategory_op
  let : D.op.Quasicategory := quasicategory_op
  let σ (y : D _⦋0⦌) : SSet.HomotopyCategory.mk (R.app (op ⦋0⦌) y) ⟶
      SSet.HomotopyCategory.mk (R.app (op ⦋0⦌) y) :=
    SSet.HomotopyCategory.homMk (η.component (R.app (op ⦋0⦌) y)) ≫
      mapMkHom R (SSet.HomotopyCategory.homMk (εEdge y))
  have hNatη : ∀ {x₁ x₂ : C _⦋0⦌} (β : SSet.HomotopyCategory.mk x₁ ⟶ SSet.HomotopyCategory.mk x₂),
      β ≫ SSet.HomotopyCategory.homMk (η.component x₂) =
        SSet.HomotopyCategory.homMk (η.component x₁) ≫
          mapMkHom R (mapMkHom L β) := by
    intro x₁ x₂ β
    obtain ⟨e, rfl⟩ := exists_edge_of_mk β
    rw [mapMkHom_homMk, mapMkHom_homMk]
    exact (SSet.HomotopyCategory.homMk_comp_homMk
      (Edge.CompStruct.ofSimplicialObjectHomotopy η.toSimplicialObjectHomotopy e)).trans
      (SSet.HomotopyCategory.homMk_comp_homMk
        (Edge.CompStruct.ofSimplicialObjectHomotopy' η.toSimplicialObjectHomotopy e)).symm
  have hNatε : ∀ {y₁ y₂ : D _⦋0⦌} (α : SSet.HomotopyCategory.mk y₁ ⟶ SSet.HomotopyCategory.mk y₂),
      mapMkHom L (mapMkHom R α) ≫ SSet.HomotopyCategory.homMk (εEdge y₂) =
      SSet.HomotopyCategory.homMk (εEdge y₁) ≫ α := by
    intro y₁ y₂ α
    obtain ⟨e, rfl⟩ := exists_edge_of_mk α
    rw [mapMkHom_homMk, mapMkHom_homMk]
    exact (SSet.HomotopyCategory.homMk_comp_homMk
      (Edge.CompStruct.ofSimplicialObjectHomotopy ε.toSimplicialObjectHomotopy e)).trans
      (SSet.HomotopyCategory.homMk_comp_homMk
        (Edge.CompStruct.ofSimplicialObjectHomotopy' ε.toSimplicialObjectHomotopy e)).symm
  constructor
  · intro y
    have hBij : ∀ x : C _⦋0⦌, Function.Bijective (fun (α : SSet.HomotopyCategory.mk x ⟶
        SSet.HomotopyCategory.mk (R.app (op ⦋0⦌) y)) ↦ α ≫ σ y) := by
      intro x
      let Φ₁ : (SSet.HomotopyCategory.mk (L.app (op ⦋0⦌) x) ⟶ SSet.HomotopyCategory.mk y) →
          (SSet.HomotopyCategory.mk x ⟶ SSet.HomotopyCategory.mk (R.app (op ⦋0⦌) y)) :=
        fun β ↦ SSet.HomotopyCategory.homMk (η.component x) ≫ mapMkHom R β
      have hΦ₁ : Function.Bijective Φ₁ := bijective_unit_mapMkHom η hη x y
      let Φ₂ : (SSet.HomotopyCategory.mk x ⟶ SSet.HomotopyCategory.mk (R.app (op ⦋0⦌) y)) →
          (SSet.HomotopyCategory.mk (L.app (op ⦋0⦌) x) ⟶ SSet.HomotopyCategory.mk y) :=
        fun α ↦ mapMkHom L α ≫ SSet.HomotopyCategory.homMk (εEdge y)
      have hΦ₂ : Function.Bijective Φ₂ := by
        have hb := bijective_unit_mapMkHom ε_op hε (opObjEquiv.symm y) (opObjEquiv.symm x)
        have hEq : (fun α ↦ homOpEquiv (L.app (op ⦋0⦌) x) y (Φ₂ α)) =
            fun α ↦ SSet.HomotopyCategory.homMk (ε_op.component (opObjEquiv.symm y)) ≫
              mapMkHom (opFunctor.map L) (homOpEquiv x (R.app (op ⦋0⦌) y) α) := by
          funext α
          dsimp only [Φ₂]
          rw [homOpEquiv_comp, homOpEquiv_homMk, opEdge_opCounit_component, homOpEquiv_map]
          rfl
        have hCompBij : Function.Bijective (fun α ↦ homOpEquiv (L.app (op ⦋0⦌) x) y (Φ₂ α)) := by
          rw [hEq]
          exact hb.comp (homOpEquiv x (R.app (op ⦋0⦌) y)).bijective
        exact (Function.Bijective.of_comp_iff' (homOpEquiv (L.app (op ⦋0⦌) x) y).bijective Φ₂).1
          (show Function.Bijective (_ ∘ Φ₂) from hCompBij)
      have hComp : (fun α ↦ Φ₁ (Φ₂ α)) = fun α ↦ α ≫ σ y := by
        funext α
        dsimp only [Φ₁, Φ₂, σ]
        rw [mapMkHom_comp, ← Category.assoc, ← hNatη α, Category.assoc]
      rw [← hComp]
      exact hΦ₁.comp hΦ₂
    obtain ⟨τ, hτ⟩ := (hBij (R.app (op ⦋0⦌) y)).2 (𝟙 _)
    dsimp only at hτ
    have hτ' : σ y ≫ τ = 𝟙 _ := (hBij (R.app (op ⦋0⦌) y)).1 (by
      dsimp only
      rw [Category.assoc, hτ, Category.comp_id, Category.id_comp])
    exact ⟨⟨τ, hτ', hτ⟩⟩
  · intro y₁ y₂ α
    rw [Category.assoc, ← mapMkHom_comp, ← hNatε α, mapMkHom_comp,
      ← Category.assoc, ← hNatη (mapMkHom R α), Category.assoc]

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Any left adjoint `Pf` to `G = pre(L(f.op))` satisfies
`printedYonedaEmbedding A ≫ Pf ≃ L.map f ≫ printedYonedaEmbedding B`
(second half of HTT Proposition 5.2.6.3). -/
theorem areHomotopic_yoneda_comp_leftAdjoint {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    (f : A ⟶ B) {Pf : printedPresheaves A ⟶ printedPresheaves B}
    (hAdj : IsQuasicategoryLeftAdjoint Pf
      ((pre ((SSet.uliftFunctor.{u + 1, u}).map (opFunctor.map f))).app spaces.{u})) :
    AreHomotopic (printedYonedaEmbedding A ≫ Pf)
      ((SSet.uliftFunctor.{u + 1, u}).map f ≫ printedYonedaEmbedding B) := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let G := (pre (L.map (opFunctor.map f))).app spaces.{u}
  let : (printedPresheaves A).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (printedPresheaves B).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation Pf G).1 hAdj
  let : (printedPresheaves A).op.Quasicategory := quasicategory_op
  let : (printedPresheaves B).op.Quasicategory := quasicategory_op
  obtain ⟨ε_op, hε⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation
    (opFunctor.map G) (opFunctor.map Pf)).1 hAdj.op
  let ε := ε_op.opCounit
  let ν := printedYonedaNaturality f
  -- Whisker `ν` by `Pf` on the right and `ε` by `L.map f ≫ j_B` on the left to obtain two
  -- composable edges in `functorSimplicialSet (L.obj A) (printedPresheaves B)`.
  let h₁ : SSet.Homotopy (printedYonedaEmbedding A ≫ Pf)
      (L.map f ≫ printedYonedaEmbedding B ≫ G ≫ Pf) :=
    LeanFormalizations.Quasicategories.simplicialHomotopyOfCylinder (ν.h ≫ Pf)
      (by rw [← Category.assoc, ν.h₀])
      (by rw [← Category.assoc, ν.h₁, Category.assoc, Category.assoc])
  let h₂ : SSet.Homotopy (L.map f ≫ printedYonedaEmbedding B ≫ G ≫ Pf)
      (L.map f ≫ printedYonedaEmbedding B) :=
    LeanFormalizations.Quasicategories.simplicialHomotopyOfCylinder
      (((L.map f ≫ printedYonedaEmbedding B) ▷ Δ[1]) ≫ ε.h)
      (by rw [← Category.assoc, ι₀_whiskerRight, Category.assoc, ε.h₀, Category.assoc])
      (by rw [← Category.assoc, ι₁_whiskerRight, Category.assoc, ε.h₁, Category.comp_id])
  let e₁ := (functorSimplicialSetEdgeEquiv _ _).symm h₁
  let e₂ := (functorSimplicialSetEdgeEquiv _ _).symm h₂
  let : (functorSimplicialSet (L.obj A) (printedPresheaves B)).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  obtain ⟨θ, hθ⟩ := exists_edge_of_homotopyCategory_hom
    (SSet.HomotopyCategory.homMk e₁ ≫ SSet.HomotopyCategory.homMk e₂)
  obtain ⟨cθ⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hθ.symm
  -- Apply `areHomotopic_of_pointwise_isIso` to `θ`: check `IsIso (homMk (θ_a))` for every `a : A _⦋0⦌`.
  let hθHom : SSet.Homotopy (printedYonedaEmbedding A ≫ Pf)
      (L.map f ≫ printedYonedaEmbedding B) :=
    functorSimplicialSetEdgeEquiv _ _ θ
  refine areHomotopic_of_pointwise_isIso hθHom.h hθHom.h₀ hθHom.h₁ (fun x ↦ ?_)
  let a : A _⦋0⦌ := x.down
  -- Evaluating `cθ` at `x = ULift.up a` gives `homMk (θ_a) = Pf(homMk ν_a) ≫ homMk (ε_{j_B(f a)})`!
  let νa := Edge.ofSimplicialObjectHomotopy ν.toSimplicialObjectHomotopy x
  let εa := Edge.ofSimplicialObjectHomotopy ε.toSimplicialObjectHomotopy
    (printedYonedaVertex (f.app (op ⦋0⦌) a))
  let θa := Edge.ofSimplicialObjectHomotopy hθHom.toSimplicialObjectHomotopy x
  suffices hIsoθa : IsIso (SSet.HomotopyCategory.homMk θa) by
    have hYon := congrArg SSet.yonedaEquiv (simplicialHomotopy_component_yoneda hθHom x)
    rw [Equiv.apply_symm_apply] at hYon
    have hSrc : (printedPresheaves B).δ 1
        (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ hθHom.h)) =
        (printedYonedaEmbedding A ≫ Pf).app (op ⦋0⦌) x := by
      rw [← hYon]
      exact θa.src_eq
    have hTgt : (printedPresheaves B).δ 0
        (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ hθHom.h)) =
        (L.map f ≫ printedYonedaEmbedding B).app (op ⦋0⦌) x := by
      rw [← hYon]
      exact θa.tgt_eq
    have heq : Edge.mk' (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ hθHom.h)) =
        θa.ofEq hSrc.symm hTgt.symm :=
      Edge.ext hYon.symm
    rw [heq, homMk_ofEq]
    infer_instance
  have hθa_eq : SSet.HomotopyCategory.homMk θa =
      mapMkHom Pf (SSet.HomotopyCategory.homMk νa) ≫ SSet.HomotopyCategory.homMk εa := by
    let ev := evalAtVertex x (printedPresheaves B)
    have hCompEv := congrArg (SSet.mapHomotopyCategory ev).map
      (SSet.HomotopyCategory.homMk_comp_homMk cθ)
    rw [Functor.map_comp, SSet.mapHomotopyCategory_map_homMk, SSet.mapHomotopyCategory_map_homMk,
      SSet.mapHomotopyCategory_map_homMk] at hCompEv
    have hEvalEdge : ∀ {F₁ F₂ : L.obj A ⟶ printedPresheaves B}
        (h : SSet.Homotopy F₁ F₂),
        ((functorSimplicialSetEdgeEquiv F₁ F₂).symm h).map ev =
          (Edge.ofSimplicialObjectHomotopy h.toSimplicialObjectHomotopy x).ofEq
            (by rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]; exact (evalAtVertex_functionSpaceVertexEquiv F₁ x).symm)
            (by rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]; exact (evalAtVertex_functionSpaceVertexEquiv F₂ x).symm) := by
      intro F₁ F₂ h
      apply Edge.ext
      apply SSet.yonedaEquiv.symm.injective
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
      change SSet.yonedaEquiv.symm _ ≫ ev =
        SSet.yonedaEquiv.symm (Edge.ofSimplicialObjectHomotopy h.toSimplicialObjectHomotopy x).edge
      rw [simplicialHomotopy_component_yoneda, comp_evalAtVertex]
      have hu : uncurry (SSet.yonedaEquiv.symm
          ((functorSimplicialSetEdgeEquiv F₁ F₂).symm h).edge) = h.h := by
        exact uncurry_curry h.h
      rw [hu]
    have hE1 : (e₁.map ev).ofEq
        (by rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]; exact evalAtVertex_functionSpaceVertexEquiv _ x)
        (by rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]; exact evalAtVertex_functionSpaceVertexEquiv _ x) =
        νa.map Pf := by
      rw [hEvalEdge h₁]
      apply Edge.ext
      apply SSet.yonedaEquiv.symm.injective
      change SSet.yonedaEquiv.symm (Edge.ofSimplicialObjectHomotopy h₁.toSimplicialObjectHomotopy x).edge =
        SSet.yonedaEquiv.symm (νa.map Pf).edge
      rw [simplicialHomotopy_component_yoneda, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp,
        simplicialHomotopy_component_yoneda]
      exact (Category.assoc _ _ _).symm
    have hE2 : (e₂.map ev).ofEq
        (by rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]; exact evalAtVertex_functionSpaceVertexEquiv _ x)
        (by rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]; exact evalAtVertex_functionSpaceVertexEquiv _ x) =
        εa := by
      rw [hEvalEdge h₂]
      apply Edge.ext
      apply SSet.yonedaEquiv.symm.injective
      change SSet.yonedaEquiv.symm (Edge.ofSimplicialObjectHomotopy h₂.toSimplicialObjectHomotopy x).edge =
        SSet.yonedaEquiv.symm εa.edge
      rw [simplicialHomotopy_component_yoneda, simplicialHomotopy_component_yoneda]
      change IntervalCorrespondence.intervalEdge x ≫
        ((L.map f ≫ printedYonedaEmbedding B) ▷ Δ[1]) ≫ ε.h = _
      rw [← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · simp [IntervalCorrespondence.intervalEdge, SSet.const_comp]
        rfl
      · dsimp only [IntervalCorrespondence.intervalEdge]
        rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
          CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd]
    have hEθ : (θ.map ev).ofEq
        (by rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]; exact evalAtVertex_functionSpaceVertexEquiv _ x)
        (by rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]; exact evalAtVertex_functionSpaceVertexEquiv _ x) =
        θa := by
      have hθ' : θ = (functorSimplicialSetEdgeEquiv _ _).symm hθHom :=
        (Equiv.symm_apply_apply _ _).symm
      rw [hθ', hEvalEdge hθHom]
      apply Edge.ext; rfl
    rw [← hEθ, ← hE2, mapMkHom_homMk, ← hE1]
    simp only [homMk_ofEq]
    rw [← hCompEv]
    simp [Category.assoc]
  -- Show precomposition by `homMk θa` is a bijection `(mk (j_B(f a)) ⟶ X) → (mk (Pf(j_A a)) ⟶ X)` for every `X`!
  have hPreBij : ∀ X : (printedPresheaves B).HomotopyCategory,
      Function.Bijective (fun (α : SSet.HomotopyCategory.mk (printedYonedaVertex (f.app (op ⦋0⦌) a)) ⟶ X) ↦
        SSet.HomotopyCategory.homMk θa ≫ α) := by
    intro X
    induction X using SSet.HomotopyCategory.rec with
    | mk X =>
      obtain ⟨hσIso, hσNat⟩ := isIso_unit_counit_comp η hη ε_op hε
      let σ (y : (printedPresheaves B) _⦋0⦌) :
          SSet.HomotopyCategory.mk (G.app (op ⦋0⦌) y) ⟶
          SSet.HomotopyCategory.mk (G.app (op ⦋0⦌) y) :=
        SSet.HomotopyCategory.homMk (η.component (G.app (op ⦋0⦌) y)) ≫
          mapMkHom G (SSet.HomotopyCategory.homMk
            (Edge.ofSimplicialObjectHomotopy ε.toSimplicialObjectHomotopy y))
      let : IsIso (σ X) := hσIso X
      let Φ₁ : (SSet.HomotopyCategory.mk (Pf.app (op ⦋0⦌) (printedYonedaVertex a)) ⟶
            SSet.HomotopyCategory.mk X) →
          (SSet.HomotopyCategory.mk (printedYonedaVertex a) ⟶
            SSet.HomotopyCategory.mk (G.app (op ⦋0⦌) X)) :=
        fun β ↦ SSet.HomotopyCategory.homMk (η.component (printedYonedaVertex a)) ≫ mapMkHom G β
      have hΦ₁ : Function.Bijective Φ₁ := bijective_unit_mapMkHom η hη (printedYonedaVertex a) X
      have hNatη_νa : SSet.HomotopyCategory.homMk νa ≫
          SSet.HomotopyCategory.homMk (η.component (G.app (op ⦋0⦌) (printedYonedaVertex (f.app (op ⦋0⦌) a)))) =
          SSet.HomotopyCategory.homMk (η.component (printedYonedaVertex a)) ≫
            mapMkHom G (mapMkHom Pf (SSet.HomotopyCategory.homMk νa)) := by
        rw [mapMkHom_homMk, mapMkHom_homMk]
        exact (SSet.HomotopyCategory.homMk_comp_homMk
          (Edge.CompStruct.ofSimplicialObjectHomotopy η.toSimplicialObjectHomotopy νa)).trans
          (SSet.HomotopyCategory.homMk_comp_homMk
            (Edge.CompStruct.ofSimplicialObjectHomotopy' η.toSimplicialObjectHomotopy νa)).symm
      have hFactor : (fun α ↦ Φ₁ (SSet.HomotopyCategory.homMk θa ≫ α)) =
          fun α ↦ (SSet.HomotopyCategory.homMk νa ≫ mapMkHom G α) ≫ σ X := by
        funext α
        dsimp only [Φ₁, σ]
        rw [hθa_eq, mapMkHom_comp, mapMkHom_comp, ← Category.assoc, ← Category.assoc,
          ← hNatη_νa, Category.assoc, Category.assoc]
        have hStep : (SSet.HomotopyCategory.homMk (η.component (G.app (op ⦋0⦌)
              (printedYonedaVertex (f.app (op ⦋0⦌) a)))) ≫
            mapMkHom G (SSet.HomotopyCategory.homMk εa)) ≫ mapMkHom G α =
            mapMkHom G α ≫ σ X := hσNat α
        have hStep' : SSet.HomotopyCategory.homMk (η.component (G.app (op ⦋0⦌)
              (printedYonedaVertex (f.app (op ⦋0⦌) a)))) ≫
            mapMkHom G (SSet.HomotopyCategory.homMk εa) ≫ mapMkHom G α =
            mapMkHom G α ≫ σ X :=
          (Category.assoc _ _ _).symm.trans hStep
        exact congrArg (SSet.HomotopyCategory.homMk νa ≫ ·) hStep'
      have hνGBij : Function.Bijective (fun (α : SSet.HomotopyCategory.mk (printedYonedaVertex (f.app (op ⦋0⦌) a)) ⟶
            SSet.HomotopyCategory.mk X) ↦
          SSet.HomotopyCategory.homMk νa ≫ mapMkHom G α) := by
        have hEq : (fun (α : SSet.HomotopyCategory.mk (printedYonedaVertex (f.app (op ⦋0⦌) a)) ⟶
              SSet.HomotopyCategory.mk X) ↦ yonedaIdentityEval a
            (SSet.HomotopyCategory.homMk νa ≫ mapMkHom G α)) =
            fun (α : SSet.HomotopyCategory.mk (printedYonedaVertex (f.app (op ⦋0⦌) a)) ⟶
              SSet.HomotopyCategory.mk X) ↦ cast (by
              have hGev : G ≫ evalAtVertex (printedYonedaEvaluationVertex a) spaces.{u} =
                  evalAtVertex (printedYonedaEvaluationVertex (f.app (op ⦋0⦌) a)) spaces.{u} := by
                dsimp only [G]
                rw [ParametrizedFatOvercategory.pre_eval]
                rfl
              change spacesπ₀.obj ((SSet.mapHomotopyCategory _).obj (SSet.HomotopyCategory.mk X)) =
                spacesπ₀.obj ((SSet.mapHomotopyCategory _).obj (SSet.HomotopyCategory.mk (G.app (op ⦋0⦌) X)))
              rw [SSet.mapHomotopyCategory_obj_mk, SSet.mapHomotopyCategory_obj_mk]
              exact congrArg (fun z ↦ spacesπ₀.obj (SSet.HomotopyCategory.mk z))
                (ConcreteCategory.congr_hom (NatTrans.congr_app hGev.symm (op ⦋0⦌)) X))
              (yonedaIdentityEval (f.app (op ⦋0⦌) a) α) := by
          funext α
          exact yonedaIdentityEval_naturality f a X α
        have hRight : Function.Bijective (fun (α : SSet.HomotopyCategory.mk (printedYonedaVertex (f.app (op ⦋0⦌) a)) ⟶
              SSet.HomotopyCategory.mk X) ↦ yonedaIdentityEval a
            (SSet.HomotopyCategory.homMk νa ≫ mapMkHom G α)) := by
          rw [hEq]
          exact (Equiv.cast _).bijective.comp (bijective_yonedaIdentityEval (f.app (op ⦋0⦌) a) _)
        exact (Function.Bijective.of_comp_iff' (bijective_yonedaIdentityEval a _) _).1
          (show Function.Bijective (_ ∘ _) from hRight)
      have hCompBij : Function.Bijective (fun α ↦ Φ₁ (SSet.HomotopyCategory.homMk θa ≫ α)) := by
        rw [hFactor]
        have hPostσ : Function.Bijective (fun (k : SSet.HomotopyCategory.mk (printedYonedaVertex a) ⟶
            SSet.HomotopyCategory.mk (G.app (op ⦋0⦌) X)) ↦ k ≫ σ X) := by
          have heq : (fun (k : SSet.HomotopyCategory.mk (printedYonedaVertex a) ⟶
              SSet.HomotopyCategory.mk (G.app (op ⦋0⦌) X)) ↦ k ≫ σ X) =
              ((Iso.refl _).homCongr (asIso (σ X))) := by
            funext k; simp
          rw [heq]
          exact Equiv.bijective _
        exact hPostσ.comp hνGBij
      exact (Function.Bijective.of_comp_iff' hΦ₁ _).1 (show Function.Bijective (Φ₁ ∘ _) from hCompBij)
  -- By Yoneda in `(printedPresheaves B).HomotopyCategory`, `homMk θa` is an isomorphism!
  obtain ⟨invθ, hinvθ⟩ := (hPreBij (SSet.HomotopyCategory.mk (Pf.app (op ⦋0⦌) (printedYonedaVertex a)))).2 (𝟙 _)
  dsimp only at hinvθ
  have hinvθ' : invθ ≫ SSet.HomotopyCategory.homMk θa = 𝟙 _ :=
    (hPreBij (SSet.HomotopyCategory.mk (printedYonedaVertex (f.app (op ⦋0⦌) a)))).1 (by
      dsimp only
      rw [← Category.assoc, hinvθ, Category.id_comp]
      exact (Category.comp_id (SSet.HomotopyCategory.homMk θa)).symm)
  exact ⟨⟨invθ, hinvθ, hinvθ'⟩⟩

/-! ### Part 3: Full HTT Proposition 5.2.6.3 -/

/-- **HTT Proposition 5.2.6.3.** For any functor `f : A ⟶ B` between small
quasicategories, the restriction functor `G = pre(L(f.op)) : P(B) ⟶ P(A)`
admits a left adjoint `Pf : P(A) ⟶ P(B)` which preserves small colimits and
satisfies `printedYonedaEmbedding A ≫ Pf ≃ L.map f ≫ printedYonedaEmbedding B`. -/
theorem exists_presheafRestriction_leftAdjoint {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    (f : A ⟶ B) :
    ∃ Pf : printedPresheaves A ⟶ printedPresheaves B,
      IsQuasicategoryLeftAdjoint Pf
        ((pre ((SSet.uliftFunctor.{u + 1, u}).map (opFunctor.map f))).app spaces.{u}) ∧
      PresheafUniversalProperty.PreservesSmallColimits Pf ∧
      AreHomotopic (printedYonedaEmbedding A ≫ Pf)
        ((SSet.uliftFunctor.{u + 1, u}).map f ≫ printedYonedaEmbedding B) := by
  let : (printedPresheaves A).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (printedPresheaves B).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨Pf, hAdj⟩ := exists_leftAdjoint_presheafRestriction f
  refine ⟨Pf, hAdj, ?_, areHomotopic_yoneda_comp_leftAdjoint f hAdj⟩
  intro K _ c hc
  exact hAdj.isColimitDiagram_comp c hc

/-- Any small-colimit-preserving functor `P' : P(A) ⟶ P(B)` whose restriction
along `printedYonedaEmbedding A` is homotopic to `L.map f ≫ printedYonedaEmbedding B`
is left adjoint to presheaf restriction `pre(L(f.op))`. -/
theorem isQuasicategoryLeftAdjoint_presheafPushforward {A B : SSet.{u}}
    [A.Quasicategory] [B.Quasicategory] (f : A ⟶ B)
    {P' : printedPresheaves A ⟶ printedPresheaves B}
    (hPres : PresheafUniversalProperty.PreservesSmallColimits P')
    (hYon : AreHomotopic (printedYonedaEmbedding A ≫ P')
      ((SSet.uliftFunctor.{u + 1, u}).map f ≫ printedYonedaEmbedding B)) :
    IsQuasicategoryLeftAdjoint P'
      ((pre ((SSet.uliftFunctor.{u + 1, u}).map (opFunctor.map f))).app spaces.{u}) := by
  let : (printedPresheaves A).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (printedPresheaves B).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨Pf, hAdj, hPfPres, hPfYon⟩ := exists_presheafRestriction_leftAdjoint f
  have hColimB : PresheafUniversalProperty.AdmitsSmallColimits (printedPresheaves B) :=
    fun {K} _ d ↦ (exists_limitAndColimitDiagrams_presheaves d).2
  have hEquiv := PresheafUniversalProperty.categoricalEquivalences_yonedaRestriction A hColimB
  let colimSub := PresheafUniversalProperty.colimitPreservingFunctors A (printedPresheaves B)
  let : (colimSub : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let : ((ihom ((SSet.uliftFunctor.{u + 1, u}).obj A)).obj (printedPresheaves B)).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let Pcolim : ObjectProperty ((ihom (printedPresheaves A)).obj (printedPresheaves B)).HomotopyCategory :=
    fun v ↦ PresheafUniversalProperty.PreservesSmallColimits
      ((SSet.functionSpaceVertexEquiv (printedPresheaves A) (printedPresheaves B)).symm
        (SSet.HomotopyCategory.objEquiv v))
  let v₁ : (colimSub : SSet.{u + 1}) _⦋0⦌ :=
    ⟨SSet.functionSpaceVertexEquiv _ _ Pf,
      (mem_fullSubcategory_obj_zero Pcolim _).2 (by
        change PresheafUniversalProperty.PreservesSmallColimits
          ((SSet.functionSpaceVertexEquiv (printedPresheaves A) (printedPresheaves B)).symm
            (SSet.functionSpaceVertexEquiv (printedPresheaves A) (printedPresheaves B) Pf))
        rwa [Equiv.symm_apply_apply])⟩
  let v₂ : (colimSub : SSet.{u + 1}) _⦋0⦌ :=
    ⟨SSet.functionSpaceVertexEquiv _ _ P',
      (mem_fullSubcategory_obj_zero Pcolim _).2 (by
        change PresheafUniversalProperty.PreservesSmallColimits
          ((SSet.functionSpaceVertexEquiv (printedPresheaves A) (printedPresheaves B)).symm
            (SSet.functionSpaceVertexEquiv (printedPresheaves A) (printedPresheaves B) P'))
        rwa [Equiv.symm_apply_apply])⟩
  obtain ⟨hFull⟩ := (fullyFaithful_of_categorical _ hEquiv).ordinary
  have hRestr : AreHomotopic (printedYonedaEmbedding A ≫ Pf) (printedYonedaEmbedding A ≫ P') :=
    hPfYon.trans hYon.symm
  rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv] at hRestr
  obtain ⟨iso⟩ := hRestr
  have hv1 : (SSet.mapHomotopyCategory (PresheafUniversalProperty.yonedaRestriction A (printedPresheaves B))).obj
      (SSet.HomotopyCategory.mk v₁) =
      SSet.HomotopyCategory.mk (SSet.functionSpaceVertexEquiv _ _ (printedYonedaEmbedding A ≫ Pf)) := by
    rw [SSet.mapHomotopyCategory_obj_mk]
    change SSet.HomotopyCategory.mk (((pre (printedYonedaEmbedding A)).app (printedPresheaves B)).app
      (op ⦋0⦌) (SSet.functionSpaceVertexEquiv _ _ Pf)) = _
    exact congrArg SSet.HomotopyCategory.mk (functionSpaceVertexEquiv_pre _ _)
  have hv2 : (SSet.mapHomotopyCategory (PresheafUniversalProperty.yonedaRestriction A (printedPresheaves B))).obj
      (SSet.HomotopyCategory.mk v₂) =
      SSet.HomotopyCategory.mk (SSet.functionSpaceVertexEquiv _ _ (printedYonedaEmbedding A ≫ P')) := by
    rw [SSet.mapHomotopyCategory_obj_mk]
    change SSet.HomotopyCategory.mk (((pre (printedYonedaEmbedding A)).app (printedPresheaves B)).app
      (op ⦋0⦌) (SSet.functionSpaceVertexEquiv _ _ P')) = _
    exact congrArg SSet.HomotopyCategory.mk (functionSpaceVertexEquiv_pre _ _)
  let isoSub : SSet.HomotopyCategory.mk v₁ ≅ SSet.HomotopyCategory.mk v₂ :=
    hFull.preimageIso (eqToIso hv1 ≪≫ iso ≪≫ eqToIso hv2.symm)
  have hHom : AreHomotopic Pf P' := by
    rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
    exact ⟨eqToIso (SSet.mapHomotopyCategory_obj_mk colimSub.ι v₁).symm ≪≫
      (SSet.mapHomotopyCategory colimSub.ι).mapIso isoSub ≪≫
      eqToIso (SSet.mapHomotopyCategory_obj_mk colimSub.ι v₂)⟩
  exact hAdj.of_areHomotopic_left hHom

end

end HigherToposTheory
