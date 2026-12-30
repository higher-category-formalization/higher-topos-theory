module

public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SlicePresentability

import HigherToposTheory.Chapter2.UndercategoryFiberFullFaithfulness
import HigherToposTheory.Chapter4.CofinalCategoricalEquivalences
import HigherToposTheory.Chapter4.CofinalityColimitCharacterization
import HigherToposTheory.Chapter4.GeneralLeftKanExtensionAdjunction
import HigherToposTheory.Chapter4.SmallSubcomplexColimitAssembly
import HigherToposTheory.Chapter5.AdjunctionIntervalMappingProjection
import HigherToposTheory.Chapter5.AdjunctionTriangleComponents
import HigherToposTheory.Chapter5.CompactArrowObjects
import HigherToposTheory.Chapter5.CompactDiagramInterleaving
import HigherToposTheory.Chapter5.FilteredCofinalPoset.StageCompatibleMap
import HigherToposTheory.Chapter5.LocallySmallFunctorQuasicategories
import HigherToposTheory.Chapter5.PointwiseColimitDiagrams
import HigherToposTheory.Chapter5.PresheafColimitAdjunction
import HigherToposTheory.Chapter5.SiftedColimitProducts
import HigherToposTheory.Chapter5.StronglySaturatedEquivalences
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactLimitStability
import HigherToposTheory.Chapter6.MappingSpaceBoundaryCriterion
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import LeanFormalizations.Quasicategories.InitialVertexLeftAnodyne
import LeanFormalizations.Quasicategories.SimplicialSquareGluing
import LeanFormalizations.Quasicategories.StandardSimplexVertexRestriction

/-!
# Accessibility and presentability of strongly saturated arrow categories

**HTT Lemma 5.5.4.14** (April 9, 2017 edition, PDF pp. 498–500 / printed pp. 480–482).
Given a presentable quasicategory `C : SSet.{u + 1}` and a strongly saturated edge set
`S : Set ((Δ[1] : SSet.{u + 1}) ⟶ C)`, the arrow subcomplex `D = saturatedArrowSubcategory S`
inside `Fun(Δ[1], C)` satisfies three equivalent properties:

1. `IsAccessibleQuasicategory.{u, u + 1} D`;
2. `IsPresentableQuasicategory.{u, u + 1} D`;
3. `IsSmallGeneratedStronglySaturated.{u + 1, u} S`.

Scope note: `IsAccessibleQuasicategory` and `IsPresentableQuasicategory` (`SlicePresentability.lean`)
use the compact-generation accessibility characterization of HTT Proposition 5.4.2.2(3) (with local
smallness). `Chapter5/StronglySaturatedLiteralPresentability` states the lemma with the `Ind_κ`
accessibility of HTT Definition 5.4.2.1.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial Cardinal

universe u v w

namespace HigherToposTheory

noncomputable section

private abbrev Lift := SSet.uliftFunctor.{v + 1, v}

local instance : PreservesLimitsOfSize.{0, 0} SSet.uliftFunctor.{v + 1, v} where
  preservesLimitsOfShape {J} _ := by
    unfold SSet.uliftFunctor SimplicialObject.whiskering
    infer_instance

/-! ### Section 1: Full subcategory of a strongly saturated class, (1) ⇒ (2), and (2) ⇒ (3) -/

/-- The object property on the homotopy category of `Fun(Δ[1], C)` picking out the morphisms
belonging to an edge class `S`. -/
@[expose] def saturatedArrowProperty {C : SSet.{v}}
    (S : Set ((Δ[1] : SSet.{v}) ⟶ C)) :
    ObjectProperty ((ihom (Δ[1] : SSet.{v})).obj C).HomotopyCategory :=
  StronglySaturatedClasses.arrowObjectProperty S

/-- Full arrow subcomplex inside `Fun(Δ[1], C)` cut out by an edge set `S`. -/
@[expose] def saturatedArrowSubcategory {C : SSet.{v}}
    (S : Set ((Δ[1] : SSet.{v}) ⟶ C)) :
    ((ihom (Δ[1] : SSet.{v})).obj C).Subcomplex :=
  StronglySaturatedClasses.arrowFullSubcategory S

@[simp]
theorem mem_saturatedArrowSubcategory_vertex {C : SSet.{v}}
    (S : Set ((Δ[1] : SSet.{v}) ⟶ C)) (x : ((ihom (Δ[1] : SSet.{v})).obj C) _⦋0⦌) :
    x ∈ (saturatedArrowSubcategory S).obj (op ⦋0⦌) ↔ edgeOfArrowVertex x ∈ S := by
  exact StronglySaturatedClasses.mem_arrowFullSubcategory_obj_zero S x

private theorem isEquivalenceEdge_postcomp {C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory]
    {e : (Δ[1] : SSet.{v}) ⟶ C} (he : IsEquivalenceEdge e) (F : C ⟶ D) :
    IsEquivalenceEdge (e ≫ F) := by
  let a := Edge.mk' (SSet.yonedaEquiv e)
  let b := Edge.mk' (SSet.yonedaEquiv (e ≫ F))
  have hb : (a.map F).edge = b.edge := by
    change F.app (op ⦋1⦌) (SSet.yonedaEquiv e) = SSet.yonedaEquiv (e ≫ F)
    rw [SSet.yonedaEquiv_comp]
  have : IsIso (SSet.HomotopyCategory.homMk a) := he
  exact isIso_homMk_of_edge_eq (a.map F) b hb
    ((SSet.mapHomotopyCategory F).map_isIso (SSet.HomotopyCategory.homMk a))

/-- A strongly saturated class of morphisms is stable under isomorphism in `Fun(Δ[1], C)`. -/
theorem LocalEquivalences.IsStronglySaturated.mem_of_arrowIso {C : SSet.{v}} [C.Quasicategory]
    (hInit : HasInitialObject C)
    {S : Set ((Δ[1] : SSet.{v}) ⟶ C)} (hS : LocalEquivalences.IsStronglySaturated.{v, w} S)
    {x y : ((ihom (Δ[1] : SSet.{v})).obj C) _⦋0⦌}
    (e : SSet.HomotopyCategory.mk x ≅ SSet.HomotopyCategory.mk y)
    (hx : edgeOfArrowVertex x ∈ S) :
    edgeOfArrowVertex y ∈ S := by
  let A := (ihom (Δ[1] : SSet.{v})).obj C
  let : A.Quasicategory := quasicategory_ihom _ _
  obtain ⟨α, hα⟩ := exists_edge_of_homotopyCategory_hom e.hom
  let s : (Δ[1] : SSet.{v}) ⟶ A := SSet.yonedaEquiv.symm α.edge
  have hδ1 : stdSimplex.δ (1 : Fin 2) ≫ s = SSet.yonedaEquiv.symm x := by
    rw [α.δ_one_yonedaEquiv_symm]
    rfl
  have hδ0 : stdSimplex.δ (0 : Fin 2) ≫ s = SSet.yonedaEquiv.symm y := by
    rw [α.δ_zero_yonedaEquiv_symm]
    rfl
  have hsEquiv : IsEquivalenceEdge s := by
    change IsIso (SSet.HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv s)))
    have heq : (Edge.mk' (SSet.yonedaEquiv s)).edge = α.edge := Equiv.apply_symm_apply _ _
    have heIso : IsIso e.hom := Iso.isIso_hom e
    have : IsIso (SSet.HomotopyCategory.homMk α) := hα.symm ▸ heIso
    exact isIso_homMk_of_edge_eq α (Edge.mk' (SSet.yonedaEquiv s)) heq.symm inferInstance
  let sq : (Δ[1] : SSet.{v}) ⊗ (Δ[1] : SSet.{v}) ⟶ C := uncurry s
  let f01 : ⦋2⦌ ⟶ ⦋1⦌ := SimplexCategory.Hom.mk ⟨fun i ↦ if i.val ≤ 1 then 0 else 1, by decide⟩
  let g01 : ⦋2⦌ ⟶ ⦋1⦌ := SimplexCategory.Hom.mk ⟨fun i ↦ if i.val = 0 then 0 else 1, by decide⟩
  let σ₀ : (Δ[2] : SSet.{v}) ⟶ C := lift (stdSimplex.map g01) (stdSimplex.map f01) ≫ sq
  let σ₁ : (Δ[2] : SSet.{v}) ⟶ C := lift (stdSimplex.map f01) (stdSimplex.map g01) ≫ sq
  have hEqDiag : stdSimplex.δ (1 : Fin 3) ≫ σ₀ = stdSimplex.δ (1 : Fin 3) ≫ σ₁ := by
    dsimp only [σ₀, σ₁]
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst]
      change stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫ stdSimplex.map g01 =
        stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫ stdSimplex.map f01
      rw [← stdSimplex.map_comp, ← stdSimplex.map_comp]
      congr 1; ext i; fin_cases i <;> rfl
    · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd]
      change stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫ stdSimplex.map f01 =
        stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫ stdSimplex.map g01
      rw [← stdSimplex.map_comp, ← stdSimplex.map_comp]
      congr 1; ext i; fin_cases i <;> rfl
  have hLeft0 : stdSimplex.δ (2 : Fin 3) ≫ σ₀ = edgeOfArrowVertex x := by
    dsimp only [σ₀, sq]
    have h1 : stdSimplex.δ (2 : Fin 3) ≫ lift (stdSimplex.map g01) (stdSimplex.map f01) =
        lift (𝟙 (Δ[1] : SSet.{v})) (stdSimplex.isTerminalObj₀.from Δ[1] ≫ stdSimplex.δ (1 : Fin 2)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst]
        change stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫ stdSimplex.map g01 = 𝟙 Δ[1]
        rw [← stdSimplex.map_comp,
          show SimplexCategory.δ (2 : Fin 3) ≫ g01 = 𝟙 ⦋1⦌ by ext i; fin_cases i <;> rfl]
        exact CategoryTheory.Functor.map_id SSet.stdSimplex ⦋1⦌
      · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd]
        change stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫ stdSimplex.map f01 =
          stdSimplex.isTerminalObj₀.from Δ[1] ≫ stdSimplex.map (SimplexCategory.δ (1 : Fin 2))
        rw [← stdSimplex.map_comp,
          show SimplexCategory.δ (2 : Fin 3) ≫ f01 =
            SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.δ (1 : Fin 2) by
              ext i; fin_cases i <;> rfl,
          stdSimplex.map_comp]
        exact congrArg (· ≫ stdSimplex.map (SimplexCategory.δ (1 : Fin 2)))
          (stdSimplex.isTerminalObj₀.hom_ext _ _)
    have h2 : lift (𝟙 (Δ[1] : SSet.{v}))
          (stdSimplex.isTerminalObj₀.from Δ[1] ≫ stdSimplex.δ (1 : Fin 2)) ≫ uncurry s =
        lift (𝟙 (Δ[1] : SSet.{v})) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
          uncurry (stdSimplex.δ (1 : Fin 2) ≫ s) := by
      rw [uncurry_natural_left, ← Category.assoc]
      congr 1
    rw [← Category.assoc, h1, h2, hδ1]
    rfl
  have hRight1 : stdSimplex.δ (0 : Fin 3) ≫ σ₁ = edgeOfArrowVertex y := by
    dsimp only [σ₁, sq]
    have h1 : stdSimplex.δ (0 : Fin 3) ≫ lift (stdSimplex.map f01) (stdSimplex.map g01) =
        lift (𝟙 (Δ[1] : SSet.{v})) (stdSimplex.isTerminalObj₀.from Δ[1] ≫ stdSimplex.δ (0 : Fin 2)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst]
        change stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫ stdSimplex.map f01 = 𝟙 Δ[1]
        rw [← stdSimplex.map_comp,
          show SimplexCategory.δ (0 : Fin 3) ≫ f01 = 𝟙 ⦋1⦌ by ext i; fin_cases i <;> rfl]
        exact CategoryTheory.Functor.map_id SSet.stdSimplex ⦋1⦌
      · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd]
        change stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫ stdSimplex.map g01 =
          stdSimplex.isTerminalObj₀.from Δ[1] ≫ stdSimplex.map (SimplexCategory.δ (0 : Fin 2))
        rw [← stdSimplex.map_comp,
          show SimplexCategory.δ (0 : Fin 3) ≫ g01 =
            SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.δ (0 : Fin 2) by
              ext i; fin_cases i <;> rfl,
          stdSimplex.map_comp]
        exact congrArg (· ≫ stdSimplex.map (SimplexCategory.δ (0 : Fin 2)))
          (stdSimplex.isTerminalObj₀.hom_ext _ _)
    have h2 : lift (𝟙 (Δ[1] : SSet.{v}))
          (stdSimplex.isTerminalObj₀.from Δ[1] ≫ stdSimplex.δ (0 : Fin 2)) ≫ uncurry s =
        lift (𝟙 (Δ[1] : SSet.{v})) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
          uncurry (stdSimplex.δ (0 : Fin 2) ≫ s) := by
      rw [uncurry_natural_left, ← Category.assoc]
      congr 1
    rw [← Category.assoc, h1, h2, hδ0]
    rfl
  have hTop0 : stdSimplex.δ (0 : Fin 3) ≫ σ₀ = s ≫ arrowEndpoint C 1 := by
    dsimp only [σ₀, sq]
    rw [← MonoidalClosed.curry_uncurry s, curry_arrowEndpoint]
    rw [← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst]
      change stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫ stdSimplex.map g01 =
        stdSimplex.isTerminalObj₀.from Δ[1] ≫ stdSimplex.map (SimplexCategory.δ (0 : Fin 2))
      rw [← stdSimplex.map_comp,
        show SimplexCategory.δ (0 : Fin 3) ≫ g01 =
          SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.δ (0 : Fin 2) by
            ext i; fin_cases i <;> rfl,
        stdSimplex.map_comp]
      exact congrArg (· ≫ stdSimplex.map (SimplexCategory.δ (0 : Fin 2)))
        (stdSimplex.isTerminalObj₀.hom_ext _ _)
    · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd]
      change stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫ stdSimplex.map f01 = 𝟙 Δ[1]
      rw [← stdSimplex.map_comp,
        show SimplexCategory.δ (0 : Fin 3) ≫ f01 = 𝟙 ⦋1⦌ by ext i; fin_cases i <;> rfl]
      exact CategoryTheory.Functor.map_id SSet.stdSimplex ⦋1⦌
  have hBot1 : stdSimplex.δ (2 : Fin 3) ≫ σ₁ = s ≫ arrowEndpoint C 0 := by
    dsimp only [σ₁, sq]
    rw [← MonoidalClosed.curry_uncurry s, curry_arrowEndpoint]
    rw [← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst]
      change stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫ stdSimplex.map f01 =
        stdSimplex.isTerminalObj₀.from Δ[1] ≫ stdSimplex.map (SimplexCategory.δ (1 : Fin 2))
      rw [← stdSimplex.map_comp,
        show SimplexCategory.δ (2 : Fin 3) ≫ f01 =
          SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.δ (1 : Fin 2) by
            ext i; fin_cases i <;> rfl,
        stdSimplex.map_comp]
      exact congrArg (· ≫ stdSimplex.map (SimplexCategory.δ (1 : Fin 2)))
        (stdSimplex.isTerminalObj₀.hom_ext _ _)
    · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd]
      change stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫ stdSimplex.map g01 = 𝟙 Δ[1]
      rw [← stdSimplex.map_comp,
        show SimplexCategory.δ (2 : Fin 3) ≫ g01 = 𝟙 ⦋1⦌ by ext i; fin_cases i <;> rfl]
      exact CategoryTheory.Functor.map_id SSet.stdSimplex ⦋1⦌
  have hTopMem : stdSimplex.δ (0 : Fin 3) ≫ σ₀ ∈ S := by
    rw [hTop0]
    exact hS.mem_of_isEquivalenceEdge hInit
      (isEquivalenceEdge_postcomp hsEquiv (arrowEndpoint C 1))
  have hBotMem : stdSimplex.δ (2 : Fin 3) ≫ σ₁ ∈ S := by
    rw [hBot1]
    exact hS.mem_of_isEquivalenceEdge hInit
      (isEquivalenceEdge_postcomp hsEquiv (arrowEndpoint C 0))
  have hDiagMem : stdSimplex.δ (1 : Fin 3) ≫ σ₁ ∈ S := by
    rw [← hEqDiag]
    exact (hS.twoOfThree σ₀).1 (hLeft0.symm ▸ hx) hTopMem
  exact hRight1 ▸ (hS.twoOfThree σ₁).2.1 hBotMem hDiagMem

private theorem simplicialRightConePoint_zero {K : SSet.{v}} :
    (simplicialRightConePoint.app K).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      simplicialRightConeVertex K := by
  have hId : (𝟙 (Δ[0] : SSet.{v})) = SSet.const (stdSimplex.obj₀Equiv.symm 0) :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  have h1 := congrArg (fun m : (Δ[0] : SSet.{v}) ⟶ Δ[0] ↦
    SSet.yonedaEquiv (m ≫ simplicialRightConePoint.app K)) hId
  rw [Category.id_comp, SSet.const_comp, SSet.yonedaEquiv_const] at h1
  exact h1.symm

/-- If `C` admits `u`-small colimits and `S` is strongly saturated, then the full subcategory
`saturatedArrowSubcategory S ⊆ Fun(Δ[1], C)` admits all `u`-small colimits. -/
theorem LocalEquivalences.IsStronglySaturated.admitsSmallColimits_saturatedArrowSubcategory
    {C : SSet.{v}} [C.Quasicategory]
    (hCol : PresheafAmbient.AdmitsSmallColimits.{u, v} C)
    {S : Set ((Δ[1] : SSet.{v}) ⟶ C)} (hS : LocalEquivalences.IsStronglySaturated.{v, u} S) :
    PresheafAmbient.AdmitsSmallColimits.{u, v} (saturatedArrowSubcategory S : SSet.{v}) := by
  let A := (ihom (Δ[1] : SSet.{v})).obj C
  let D := saturatedArrowSubcategory S
  let : A.Quasicategory := quasicategory_ihom _ _
  intro K hSmallK d
  obtain ⟨q0, hqBase0, hqCol0⟩ :=
    exists_colimitDiagram_functorSimplicialSet (d ≫ D.ι) (fun _ ↦ hCol _)
  let q : simplicialRightCone K ⟶ A := q0
  have hqBase : simplicialRightConeDiagram.app K ≫ q = d ≫ D.ι := hqBase0
  have hqCol : IsColimitDiagram q := hqCol0
  have hApexMem : edgeOfArrowVertex (q.app (op ⦋0⦌) (simplicialRightConeVertex K)) ∈ S := by
    refine hS.colimit hSmallK hqCol fun x ↦ ?_
    rw [hqBase]
    exact (mem_saturatedArrowSubcategory_vertex S _).1 ((d.app (op ⦋0⦌) x).property)
  have hRange : SSet.Subcomplex.range q ≤ D := by
    apply simplicialJoin_range_le_fullSubcategory (saturatedArrowProperty S) q
    · have hBaseInl : simplicialJoinInl K (Δ[0] : SSet.{v}) ≫ q = d ≫ D.ι := hqBase
      change SSet.Subcomplex.range (simplicialJoinInl K (Δ[0] : SSet.{v}) ≫ q) ≤ D
      rw [hBaseInl]
      exact (Subfunctor.range_comp_le d D.ι).trans (by rw [Subfunctor.range_ι])
    · apply range_le_fullSubcategory_of_vertices
      intro v
      have hv : v = stdSimplex.obj₀Equiv.symm 0 := stdSimplex.obj₀Equiv.injective (Fin.eq_zero _)
      subst hv
      change edgeOfArrowVertex ((simplicialRightConePoint.app K ≫ q).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0)) ∈ S
      rw [NatTrans.comp_app_apply, simplicialRightConePoint_zero]
      exact hApexMem
  let qD : simplicialRightCone K ⟶ (D : SSet.{v}) := SSet.Subcomplex.lift q hRange
  have hqD_ι : qD ≫ D.ι = q := SSet.Subcomplex.lift_ι q hRange
  refine ⟨qD, (cancel_mono D.ι).1 (by rw [Category.assoc, hqD_ι, hqBase]),
    isColimitDiagram_of_fullSubcategory (saturatedArrowProperty S) qD (hqD_ι.symm ▸ hqCol)⟩

/-- **HTT Lemma 5.5.4.14, `(1) ⇒ (2)`.** When `C` has `u`-small colimits and `S` is strongly
saturated, accessibility of `saturatedArrowSubcategory S` upgrades to presentability. -/
theorem LocalEquivalences.IsStronglySaturated.isPresentable_of_isAccessible
    {C : SSet.{v}} [C.Quasicategory]
    (hCol : PresheafAmbient.AdmitsSmallColimits.{u, v} C)
    {S : Set ((Δ[1] : SSet.{v}) ⟶ C)} (hS : LocalEquivalences.IsStronglySaturated.{v, u} S)
    (hAcc : IsAccessibleQuasicategory.{u, v} (saturatedArrowSubcategory S : SSet.{v})) :
    IsPresentableQuasicategory.{u, v} (saturatedArrowSubcategory S : SSet.{v}) :=
  ⟨hAcc, hS.admitsSmallColimits_saturatedArrowSubcategory hCol⟩

/-- **HTT Lemma 5.5.4.14, `(1) ⇒ (3)`.** When `C` has `u`-small colimits and
`saturatedArrowSubcategory S` is `u`-accessible, `S` is `u`-small-generated under strong
saturation. -/
theorem LocalEquivalences.IsStronglySaturated.isSmallGenerated_of_isAccessible
    {C : SSet.{v}} [C.Quasicategory]
    (hCol : PresheafAmbient.AdmitsSmallColimits.{u, v} C)
    {S : Set ((Δ[1] : SSet.{v}) ⟶ C)} (hS : LocalEquivalences.IsStronglySaturated.{v, u} S)
    (hAcc : IsAccessibleQuasicategory.{u, v} (saturatedArrowSubcategory S : SSet.{v})) :
    IsSmallGeneratedStronglySaturated.{v, u} S := by
  let A := (ihom (Δ[1] : SSet.{v})).obj C
  let D := saturatedArrowSubcategory S
  let : ((ihom (Δ[1] : SSet.{v})).obj C).Quasicategory := quasicategory_ihom _ _
  let : (D : SSet.{v}).Quasicategory :=
    (inferInstance : (fullSubcategory A (saturatedArrowProperty S) : SSet.{v}).Quasicategory)
  obtain ⟨_, κ, _, B, _, hSmallB, f, _, _, hGen⟩ := hAcc
  let T : Set ((Δ[1] : SSet.{v}) ⟶ C) :=
    Set.range fun b : B _⦋0⦌ ↦ edgeOfArrowVertex ((f ≫ D.ι).app (op ⦋0⦌) b)
  have hSmallT : Small.{u} T := by
    let : Small.{u} (B _⦋0⦌) := hSmallB (op ⦋0⦌)
    exact small_of_surjective Set.rangeFactorization_surjective
  have hTS : T ⊆ S := by
    rintro _ ⟨b, rfl⟩
    exact (mem_saturatedArrowSubcategory_vertex S _).1 ((f.app (op ⦋0⦌) b).property)
  refine ⟨T, hSmallT, hTS, Set.Subset.antisymm ((stronglySaturatedClosure_subset_iff hS).2 hTS) ?_⟩
  intro g hg
  let x : (D : SSet.{v}) _⦋0⦌ :=
    ⟨arrowVertex g, (mem_saturatedArrowSubcategory_vertex S _).2 (by simpa using hg)⟩
  obtain ⟨K, hSmallK, _, d, c, hcd, hc, ⟨e⟩⟩ := hGen x
  -- Construct a colimit `q` of `d ≫ f ≫ D.ι` in `A`; it lands in `D`, so its apex is iso to `c`'s apex!
  obtain ⟨q0, hqBase0, hqCol0⟩ :=
    exists_colimitDiagram_functorSimplicialSet (d ≫ f ≫ D.ι) (fun _ ↦ hCol _)
  let q : simplicialRightCone K ⟶ A := q0
  have hqBase : simplicialRightConeDiagram.app K ≫ q = d ≫ f ≫ D.ι := hqBase0
  have hqCol : IsColimitDiagram q := hqCol0
  have hApexS : edgeOfArrowVertex (q.app (op ⦋0⦌) (simplicialRightConeVertex K)) ∈ S := by
    refine hS.colimit hSmallK hqCol fun k ↦ ?_
    rw [hqBase]
    exact (mem_saturatedArrowSubcategory_vertex S _).1 (((d ≫ f).app (op ⦋0⦌) k).property)
  have hApexT : edgeOfArrowVertex (q.app (op ⦋0⦌) (simplicialRightConeVertex K)) ∈
      stronglySaturatedClosure.{v, u} T := by
    refine (isStronglySaturated_stronglySaturatedClosure T).colimit hSmallK hqCol fun k ↦ ?_
    rw [hqBase]
    exact subset_stronglySaturatedClosure T ⟨d.app (op ⦋0⦌) k, rfl⟩
  have hRange : SSet.Subcomplex.range q ≤ D := by
    apply simplicialJoin_range_le_fullSubcategory (saturatedArrowProperty S) q
    · have hBaseInl : simplicialJoinInl K (Δ[0] : SSet.{v}) ≫ q = (d ≫ f) ≫ D.ι :=
        hqBase.trans (Category.assoc _ _ _).symm
      change SSet.Subcomplex.range (simplicialJoinInl K (Δ[0] : SSet.{v}) ≫ q) ≤ D
      rw [hBaseInl]
      exact (Subfunctor.range_comp_le (d ≫ f) D.ι).trans (by rw [Subfunctor.range_ι])
    · apply range_le_fullSubcategory_of_vertices
      intro v
      have hv : v = stdSimplex.obj₀Equiv.symm 0 := stdSimplex.obj₀Equiv.injective (Fin.eq_zero _)
      subst hv
      change edgeOfArrowVertex ((simplicialRightConePoint.app K ≫ q).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0)) ∈ S
      rw [NatTrans.comp_app_apply, simplicialRightConePoint_zero]
      exact hApexS
  let qD : simplicialRightCone K ⟶ (D : SSet.{v}) := SSet.Subcomplex.lift q hRange
  have hqD_ι : qD ≫ D.ι = q := SSet.Subcomplex.lift_ι q hRange
  have hqD_base : simplicialRightConeDiagram.app K ≫ qD = d ≫ f :=
    (cancel_mono D.ι).1 (by rw [Category.assoc, hqD_ι, hqBase, Category.assoc])
  have hqD_col : IsColimitDiagram qD :=
    isColimitDiagram_of_fullSubcategory (saturatedArrowProperty S) qD (hqD_ι.symm ▸ hqCol)
  -- Two colimit cones `qD` and `c` in `D` on the same base `d ≫ f` have isomorphic apexes!
  let uq := (simplicialUndercategoryVertexEquiv (d ≫ f)).symm ⟨qD, hqD_base⟩
  let uc := (simplicialUndercategoryVertexEquiv (d ≫ f)).symm ⟨c, hcd⟩
  have huq : SimplicialMap.IsHInitial uq :=
    (isInfinityColimit_iff_isHInitial (d ≫ f) uq).1
      ((isInfinityColimit_iff_isColimitDiagram (d ≫ f) uq).2 (by simpa [uq] using hqD_col))
  have huc : SimplicialMap.IsHInitial uc :=
    (isInfinityColimit_iff_isHInitial (d ≫ f) uc).1
      ((isInfinityColimit_iff_isColimitDiagram (d ≫ f) uc).2 (by simpa [uc] using hc))
  have hIsoUnder : SSet.HomotopyCategory.mk uq ≅ SSet.HomotopyCategory.mk uc :=
    huq.isInitial_homotopyCategory.some.uniqueUpToIso huc.isInitial_homotopyCategory.some
  have hProj (z : simplicialRightCone K ⟶ (D : SSet.{v}))
      (hz : simplicialRightConeDiagram.app K ≫ z = d ≫ f) :
      (simplicialUndercategoryProjection (d ≫ f)).app (op ⦋0⦌)
        ((simplicialUndercategoryVertexEquiv (d ≫ f)).symm ⟨z, hz⟩) =
        z.app (op ⦋0⦌) (simplicialRightConeVertex K) := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.yonedaEquiv_symm_comp, simplicialUndercategoryProjection_homEquiv,
      ← simplicialUndercategoryVertexEquiv_apply_val, Equiv.apply_symm_apply]
    change simplicialJoinInr K (Δ[0] : SSet.{v}) ≫ z =
      SSet.yonedaEquiv.symm (z.app (op ⦋0⦌) (simplicialRightConeVertex K))
    rw [← SSet.yonedaEquiv_symm_comp (simplicialRightConeVertex K) z]
    exact congrArg (· ≫ z)
      (Equiv.symm_apply_apply SSet.yonedaEquiv (simplicialJoinInr K (Δ[0] : SSet.{v}))).symm
  have hIsoD : SSet.HomotopyCategory.mk (qD.app (op ⦋0⦌) (simplicialRightConeVertex K)) ≅
      SSet.HomotopyCategory.mk (c.app (op ⦋0⦌) (simplicialRightConeVertex K)) :=
    eqToIso (congrArg SSet.HomotopyCategory.mk (hProj qD hqD_base).symm) ≪≫
      (SSet.mapHomotopyCategory (simplicialUndercategoryProjection (d ≫ f))).mapIso hIsoUnder ≪≫
      eqToIso (congrArg SSet.HomotopyCategory.mk (hProj c hcd))
  have hIsoA : SSet.HomotopyCategory.mk (q.app (op ⦋0⦌) (simplicialRightConeVertex K)) ≅
      SSet.HomotopyCategory.mk (arrowVertex g) :=
    eqToIso (congrArg (fun m : simplicialRightCone K ⟶ A ↦
        SSet.HomotopyCategory.mk (m.app (op ⦋0⦌) (simplicialRightConeVertex K))) hqD_ι.symm) ≪≫
      (SSet.mapHomotopyCategory D.ι).mapIso (hIsoD ≪≫ e)
  have hgT := (isStronglySaturated_stronglySaturatedClosure T).mem_of_arrowIso
    (hasInitialObject_of_admitsSmallColimits hCol) hIsoA hApexT
  simpa using hgT

/-! ### Section 2: Compact double-slice density (Fact A) and Yoneda colimit-closure -/

private def foldPointJoin (A : SSet.{v}) :
    simplicialJoin (simplicialJoin A (Δ[0] : SSet.{v})) Δ[0] ⟶ simplicialJoin A Δ[0] :=
  (simplicialJoinAssociator A Δ[0] Δ[0]).hom ≫
    simplicialJoinBifunctor.map (𝟙 A ×ₘ SSet.stdSimplex.isTerminalObj₀.from _)

set_option backward.isDefEq.respectTransparency false in
private theorem foldPointJoin_left (A : SSet.{v}) :
    simplicialJoinBifunctor.map (simplicialJoinInl A Δ[0] ×ₘ 𝟙 Δ[0]) ≫ foldPointJoin A = 𝟙 _ := by
  rw [foldPointJoin, ← Category.assoc]
  erw [simplicialJoinMapInl_comp_associator A Δ[0] Δ[0], ← Functor.map_comp, prod_comp,
    Category.id_comp, SSet.stdSimplex.isTerminalObj₀.hom_ext
      (simplicialJoinInr Δ[0] Δ[0] ≫ SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 Δ[0])]
  exact CategoryTheory.Functor.map_id _ _

set_option backward.isDefEq.respectTransparency false in
private theorem foldPointJoin_right (A : SSet.{v}) :
    simplicialJoinBifunctor.map (simplicialJoinInr A Δ[0] ×ₘ 𝟙 Δ[0]) ≫ foldPointJoin A =
      SSet.stdSimplex.isTerminalObj₀.from _ ≫ simplicialJoinInr A Δ[0] := by
  rw [foldPointJoin, ← Category.assoc]
  erw [simplicialJoinMapInr_comp_associator A Δ[0] Δ[0], simplicialJoinInr_naturality]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem foldPointJoin_apex (A : SSet.{v}) :
    simplicialJoinInr (simplicialJoin A (Δ[0] : SSet.{v})) Δ[0] ≫ foldPointJoin A =
      simplicialJoinInr A Δ[0] := by
  have h := congrArg (simplicialJoinInr (Δ[0] : SSet.{v}) Δ[0] ≫ ·) (foldPointJoin_right A)
  rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp] at h
  rw [← Category.assoc, SSet.stdSimplex.isTerminalObj₀.hom_ext
      (simplicialJoinInr Δ[0] Δ[0] ≫ SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 Δ[0]),
    Category.id_comp] at h
  exact h

private abbrev pointSlice {S : SSet.{v}} (y : S _⦋0⦌) :=
  simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{v}) ⟶ S)

private abbrev pointSliceProjection {S : SSet.{v}} (y : S _⦋0⦌) :=
  simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{v}) ⟶ S)

private abbrev universalJoinMap {S : SSet.{v}} (y : S _⦋0⦌) :=
  (simplicialOvercategoryHomEquiv (SSet.const y : (Δ[0] : SSet.{v}) ⟶ S) _ (𝟙 (pointSlice y))).val

set_option backward.isDefEq.respectTransparency false in
private def pointOvercategoryCone {S : SSet.{v}} (y : S _⦋0⦌) :
    simplicialJoin (pointSlice y) (Δ[0] : SSet.{v}) ⟶ pointSlice y :=
  (simplicialOvercategoryHomEquiv (SSet.const y : (Δ[0] : SSet.{v}) ⟶ S) _).symm
    ⟨foldPointJoin (pointSlice y) ≫ universalJoinMap y, by
      rw [← Category.assoc, foldPointJoin_apex]
      exact (simplicialOvercategoryHomEquiv (SSet.const y : (Δ[0] : SSet.{v}) ⟶ S) _
        (𝟙 (pointSlice y))).property⟩

set_option backward.isDefEq.respectTransparency false in
private theorem pointOvercategoryCone_zero {S : SSet.{v}} (y : S _⦋0⦌) :
    simplicialJoinInl (pointSlice y) Δ[0] ≫ pointOvercategoryCone y = 𝟙 (pointSlice y) := by
  apply (simplicialOvercategoryHomEquiv (SSet.const y : (Δ[0] : SSet.{v}) ⟶ S) _).injective
  apply Subtype.ext
  rw [simplicialOvercategoryHomEquiv_naturality, pointOvercategoryCone, Equiv.apply_symm_apply,
    ← Category.assoc, foldPointJoin_left, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem pointOvercategoryCone_one {S : SSet.{v}} (y : S _⦋0⦌) :
    simplicialJoinInr (pointSlice y) Δ[0] ≫ pointOvercategoryCone y =
      actualPointOvercategoryIdentity y := by
  apply (simplicialOvercategoryHomEquiv (SSet.const y : (Δ[0] : SSet.{v}) ⟶ S) _).injective
  apply Subtype.ext
  rw [simplicialOvercategoryHomEquiv_naturality, pointOvercategoryCone, Equiv.apply_symm_apply,
    ← Category.assoc, foldPointJoin_right, Category.assoc, actualPointOvercategoryIdentity_evaluation]
  have h := (simplicialOvercategoryHomEquiv (SSet.const y : (Δ[0] : SSet.{v}) ⟶ S) _
    (𝟙 (pointSlice y))).property
  change simplicialJoinInr (pointSlice y) Δ[0] ≫ universalJoinMap y = SSet.const y at h
  rw [h, SSet.comp_const]

set_option backward.isDefEq.respectTransparency false in
private theorem pointOvercategoryCone_projection {S : SSet.{v}} (y : S _⦋0⦌) :
    pointOvercategoryCone y ≫ pointSliceProjection y = universalJoinMap y := by
  rw [simplicialOvercategoryProjection_homEquiv, pointOvercategoryCone, Equiv.apply_symm_apply,
    ← Category.assoc]
  have h : simplicialJoinInl (simplicialJoin (pointSlice y) (Δ[0] : SSet.{v})) Δ[0] ≫
      foldPointJoin (pointSlice y) = 𝟙 _ := by
    rw [foldPointJoin, ← Category.assoc]
    have h1 := simplicialJoinInl_comp_associator (pointSlice y) (Δ[0] : SSet.{v}) Δ[0]
    erw [h1, ← Functor.map_comp, prod_comp, Category.id_comp,
      SSet.stdSimplex.isTerminalObj₀.hom_ext
        (simplicialJoinInl Δ[0] Δ[0] ≫ SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 Δ[0])]
    exact CategoryTheory.Functor.map_id _ _
  change (simplicialJoinInl (simplicialJoin (pointSlice y) (Δ[0] : SSet.{v})) Δ[0] ≫
    foldPointJoin (pointSlice y)) ≫ universalJoinMap y = universalJoinMap y
  rw [h, Category.id_comp]

private def extendToSlice {S K : SSet.{v}} {y : S _⦋0⦌} (a : K ⟶ pointSlice y) :
    simplicialRightCone K ⟶ pointSlice y :=
  simplicialJoinBifunctor.map (a ×ₘ 𝟙 (Δ[0] : SSet.{v})) ≫ pointOvercategoryCone y

set_option backward.isDefEq.respectTransparency false in
private theorem extendToSlice_base {S K : SSet.{v}} {y : S _⦋0⦌} (a : K ⟶ pointSlice y) :
    simplicialRightConeDiagram.app K ≫ extendToSlice a = a := by
  change simplicialJoinInl K Δ[0] ≫ _ = _
  rw [extendToSlice, ← Category.assoc, simplicialJoinInl_naturality, Category.assoc,
    pointOvercategoryCone_zero, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private theorem extendToSlice_apex {S K : SSet.{v}} {y : S _⦋0⦌} (a : K ⟶ pointSlice y) :
    simplicialRightConePoint.app K ≫ extendToSlice a = actualPointOvercategoryIdentity y := by
  change simplicialJoinInr K Δ[0] ≫ _ = _
  rw [extendToSlice, ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp,
    pointOvercategoryCone_one]

set_option backward.isDefEq.respectTransparency false in
private theorem extendToSlice_projection {S K : SSet.{v}} {y : S _⦋0⦌} (a : K ⟶ pointSlice y) :
    extendToSlice a ≫ pointSliceProjection y =
      (simplicialOvercategoryHomEquiv (SSet.const y : (Δ[0] : SSet.{v}) ⟶ S) K a).val := by
  rw [extendToSlice, Category.assoc, pointOvercategoryCone_projection]
  have h := simplicialOvercategoryHomEquiv_naturality (SSet.const y : (Δ[0] : SSet.{v}) ⟶ S)
    a (𝟙 (pointSlice y))
  rw [Category.comp_id] at h
  exact h.symm

private theorem extendToSlice_cofinal {S K : SSet.{v}} [S.Quasicategory] {y : S _⦋0⦌}
    (a : K ⟶ pointSlice y) : IsCofinal (extendToSlice a) := by
  apply (isCofinal_comp_iff_of_isRightAnodyne (isRightAnodyne_simplicialRightConePoint K) _).1
  rw [extendToSlice_apex]
  apply isCofinal_of_isRightAnodyne
  let e := simplicialOvercategoryIsoShared (SSet.const y : (Δ[0] : SSet.{v}) ⟶ S)
  have hEq : actualPointOvercategoryIdentity y =
      SSet.const (pointOvercategoryIdentity y) ≫ e.inv :=
    ((Iso.comp_inv_eq e).2 (actualPointOvercategoryIdentity_shared y).symm).symm
  have hp := (LeanFormalizations.Quasicategories.isFinal_pointOvercategoryIdentity y).rightAnodyneExtensions_point
  apply (isRightAnodyne_iff_rightAnodyneExtensions _).2
  rw [hEq]
  exact rightFibrations.llp.comp_mem _ _ hp (rightFibrations.llp.of_isIso e.inv)

private def pointUnderProj {C : SSet.{v}} (x : C _⦋0⦌) :
    simplicialUndercategory (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C) ⟶ C :=
  simplicialUndercategoryProjection (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)

set_option backward.isDefEq.respectTransparency false in
private theorem isInitial_pullback_fullSubcategory {E : SSet.{v}}
    (P : ObjectProperty E.HomotopyCategory) {B : SSet.{v}} (p : B ⟶ E)
    {b : B _⦋0⦌} (hb : LeanFormalizations.Quasicategories.IsInitial B b)
    (z : (fullSubcategory E P : SSet.{v}) _⦋0⦌)
    (hpz : p.app (op ⦋0⦌) b = (fullSubcategory E P).ι.app (op ⦋0⦌) z) :
    let i := (fullSubcategory E P).ι
    let d : (Δ[0] : SSet.{v}) ⟶ pullback p i :=
      pullback.lift (SSet.const b) (SSet.const z) (by rw [SSet.const_comp, SSet.const_comp, hpz])
    LeanFormalizations.Quasicategories.IsInitial (pullback p i) (SSet.yonedaEquiv d) := by
  dsimp only
  let i := (fullSubcategory E P).ι
  let d : (Δ[0] : SSet.{v}) ⟶ pullback p i :=
    pullback.lift (SSet.const b) (SSet.const z) (by rw [SSet.const_comp, SSet.const_comp, hpz])
  rw [LeanFormalizations.Quasicategories.isInitial_iff_boundary]
  intro n f hf
  have hfb : (f ≫ pullback.fst p i).app (op ⦋0⦌) (boundaryFirstVertex n) = b := by
    rw [NatTrans.comp_app_apply, hf]
    have h1 : d ≫ pullback.fst p i = SSet.const b := pullback.lift_fst _ _ _
    have h2 := congrArg SSet.yonedaEquiv h1
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h2
    exact h2
  obtain ⟨g, hg⟩ := (LeanFormalizations.Quasicategories.isInitial_iff_boundary.1 hb) n
    (f ≫ pullback.fst p i) hfb
  have hRange : SSet.Subcomplex.range (g ≫ p) ≤ fullSubcategory E P := by
    apply range_le_fullSubcategory_of_vertices
    intro v
    have hvMem : v ∈ (SSet.boundary (n + 1) : SSet.Subcomplex Δ[n + 1]).obj (op ⦋0⦌) := by
      rw [SSet.mem_boundary_iff_notMem_range]
      by_cases h0 : v 0 = 0
      · refine ⟨1, ?_⟩
        rintro ⟨j, hj⟩
        rw [Fin.eq_zero j, h0] at hj
        exact Fin.zero_ne_one hj
      · refine ⟨0, ?_⟩
        rintro ⟨j, hj⟩
        rw [Fin.eq_zero j] at hj
        exact h0 hj
    let v' : (∂Δ[n + 1] : SSet.{v}) _⦋0⦌ := ⟨v, hvMem⟩
    have hvEq : (∂Δ[n + 1].ι).app (op ⦋0⦌) v' = v := rfl
    have hEq : (g ≫ p).app (op ⦋0⦌) v = i.app (op ⦋0⦌) ((f ≫ pullback.snd p i).app (op ⦋0⦌) v') := by
      rw [← hvEq, ← NatTrans.comp_app_apply, ← Category.assoc, hg, Category.assoc,
        pullback.condition, ← Category.assoc, NatTrans.comp_app_apply]
    rw [hEq]
    exact (mem_fullSubcategory_obj_zero P _).1 ((f ≫ pullback.snd p i).app (op ⦋0⦌) v').property
  let g' : (Δ[n + 1] : SSet.{v}) ⟶ (fullSubcategory E P : SSet.{v}) :=
    SSet.Subcomplex.lift (g ≫ p) hRange
  have hg' : g' ≫ i = g ≫ p := SSet.Subcomplex.lift_ι (g ≫ p) hRange
  refine ⟨pullback.lift g g' hg'.symm, pullback.hom_ext ?_ ?_⟩
  · rw [Category.assoc, pullback.lift_fst, hg]
  · apply (cancel_mono i).1
    rw [Category.assoc, Category.assoc, ← Category.assoc (pullback.lift g g' _), pullback.lift_snd,
      hg', ← Category.assoc, hg, Category.assoc, pullback.condition, Category.assoc]

private theorem geometric_pullbackMap_of_initial_points {B E L : SSet.{v}}
    {p : E ⟶ B} (hp : rightFibrations p) (f : L ⟶ B)
    (t : (Δ[0] : SSet.{v}) ⟶ L)
    (ht : leftAnodyneExtensions t) (htf : leftAnodyneExtensions (t ≫ f)) :
    simplicialGeometricWeakEquivalences (pullback.fst p f) := by
  let a : Over.mk (t ≫ f) ⟶ Over.mk f := Over.homMk t rfl
  let b : Over.mk f ⟶ Over.mk (𝟙 B) := Over.homMk f (Category.comp_id _)
  have hp' : smoothMaps (SSet.opFunctor.map p) := (isProper_iff_smoothMaps_op _).1
    (isProper_of_isRightFibration ((isRightFibration_iff_rightFibrations _).2 hp))
  have ha := simplicialGeometricWeakEquivalences_of_anodyneExtensions
    (leftAnodyneExtensions_le_anodyneExtensions _
      ((smoothMaps_op_iff_preserves_leftAnodyne p).1 hp' a ht))
  have hab := simplicialGeometricWeakEquivalences_of_anodyneExtensions
    (leftAnodyneExtensions_le_anodyneExtensions _
      ((smoothMaps_op_iff_preserves_leftAnodyne p).1 hp' (a ≫ b) htf))
  let : simplicialGeometricWeakEquivalences.{v}.HasTwoOutOfThreeProperty := by
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  have hb : simplicialGeometricWeakEquivalences (((Over.pullback p).map b).left) := by
    apply (simplicialGeometricWeakEquivalences.precomp_iff _ _ ha).1
    rw [← Over.comp_left, ← Functor.map_comp]
    exact hab
  let e : Arrow.mk (((Over.pullback p).map b).left) ≅ Arrow.mk (pullback.fst p f) :=
    Arrow.isoMk (pullbackSymmetry f p) (asIso (pullback.snd (𝟙 _) p)) (by
      change (pullbackSymmetry f p).hom ≫ pullback.fst p f =
        ((Over.pullback p).map b).left ≫ pullback.snd (𝟙 _) p
      rw [pullbackSymmetry_hom_comp_fst]
      exact (pullback.lift_snd _ _ _).symm)
  exact (simplicialGeometricWeakEquivalences.arrow_mk_iso_iff e).1 hb

private theorem geometric_pullbackMap_of_cofinal {E S : SSet.{v}} (p : E ⟶ S)
    (hp : leftFibrations p) {A B : Over S} (f : A ⟶ B) (hf : IsCofinal f.left) :
    simplicialGeometricWeakEquivalences ((Over.pullback p).map f).left := by
  let q := pullback.fst B.hom p
  have hq : leftFibrations q := leftFibrations.of_isPullback
    (IsPullback.of_hasPullback B.hom p).flip hp
  exact simplicialGeometricWeakEquivalences_of_isCofinal
    (hf.of_isPullback_isSmooth (isPullback_overPullbackMap p f).flip
      (isSmooth_of_isLeftFibration ((isLeftFibration_iff_leftFibrations q).2 hq)))

set_option backward.isDefEq.respectTransparency false in
/-- **Fact A (Compact double-slice density).** For any quasicategory `E`, full subcategory `P`,
vertex `y : E _⦋0⦌`, and vertex `z ∈ P`, the canonical tautological cone over `P/y` with apex `y`
becomes a colimit diagram of spaces under `compactTestCone z`. -/
private theorem isColimitDiagram_compactTestCone_fullSubcategorySlice {E : SSet.{v}}
    [E.Quasicategory] (P : ObjectProperty E.HomotopyCategory) (y : E _⦋0⦌)
    (z : (fullSubcategory E P : SSet.{v}) _⦋0⦌) :
    let i := (fullSubcategory E P).ι
    let K := pullback (pointSliceProjection y) i
    let a : K ⟶ pointSlice y := pullback.fst (pointSliceProjection y) i
    let c : simplicialRightCone K ⟶ E :=
      (simplicialOvercategoryHomEquiv (SSet.const y : (Δ[0] : SSet.{v}) ⟶ E) K a).val
    IsColimitDiagram (compactTestCone (i.app (op ⦋0⦌) z) c) := by
  dsimp only
  let i := (fullSubcategory E P).ι
  let t := pointSliceProjection y
  let K := pullback t i
  let a : K ⟶ pointSlice y := pullback.fst t i
  let b : K ⟶ (fullSubcategory E P : SSet.{v}) := pullback.snd t i
  let c : simplicialRightCone K ⟶ E :=
    (simplicialOvercategoryHomEquiv (SSet.const y : (Δ[0] : SSet.{v}) ⟶ E) K a).val
  let z' := i.app (op ⦋0⦌) z
  let p := pointUnderProj z'
  have hp : leftFibrations p :=
    (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _)
  have ht : rightFibrations t :=
    (isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _)
  -- Step 1: Double-slice geometric equivalence `((Over.pullback p).map J).left`.
  let J : Over.mk (b ≫ i) ⟶ Over.mk t := Over.homMk a pullback.condition
  have hDouble : simplicialGeometricWeakEquivalences (((Over.pullback p).map J).left) := by
    let F := ((Over.pullback p).map J).left
    let o := pullback.fst (b ≫ i) p
    let w := pullback.snd (b ≫ i) p
    let e := pullback.fst p i
    let g := pullback.snd p i
    let j := pullback.lift w (o ≫ b)
      ((pullback.condition : o ≫ (b ≫ i) = w ≫ p).symm.trans (Category.assoc _ _ _).symm)
    have hje : j ≫ e = w := pullback.lift_fst _ _ _
    have hjg : j ≫ g = o ≫ b := pullback.lift_snd _ _ _
    have hA : IsPullback j o g b := by
      apply IsPullback.of_right (h₁₂ := e) (v₁₃ := p) (h₂₂ := i)
      · rw [hje]; exact (IsPullback.of_hasPullback (b ≫ i) p).flip
      · exact hjg
      · exact IsPullback.of_hasPullback p i
    have hOuter := hA.flip.paste_horiz (IsPullback.of_hasPullback t i)
    have hF₀ : F ≫ pullback.fst t p = o ≫ a := pullback.lift_fst _ _ _
    have hF₁ : F ≫ pullback.snd t p = w := pullback.lift_snd _ _ _
    have hSq : IsPullback F j (pullback.snd t p) e := by
      apply IsPullback.of_right (h₁₂ := pullback.fst t p) (v₁₃ := t) (h₂₂ := p)
      · rw [hF₀]
        have heq : g ≫ i = e ≫ p := pullback.condition.symm
        exact (congrArg (IsPullback (o ≫ a) j t ·) heq).mp hOuter
      · rw [hF₁, hje]
      · exact IsPullback.of_hasPullback t p
    have hPb : rightFibrations (pullback.snd t p) :=
      rightFibrations.of_isPullback (IsPullback.of_hasPullback t p) ht
    have hpz : p.app (op ⦋0⦌) (simplicialUndercategoryIdVertex z') = i.app (op ⦋0⦌) z :=
      simplicialUndercategoryProjection_app_idVertex z'
    let d : (Δ[0] : SSet.{v}) ⟶ pullback p i :=
      pullback.lift (SSet.const (simplicialUndercategoryIdVertex z')) (SSet.const z)
        (by rw [SSet.const_comp, SSet.const_comp, hpz])
    have hdInit := isInitial_pullback_fullSubcategory P p
      (isInitial_simplicialUndercategoryIdVertex z') z hpz
    have hgLf : leftFibrations g :=
      leftFibrations.of_isPullback (IsPullback.of_hasPullback p i) hp
    have : (pullback p i).Quasicategory := by
      have hterm : g ≫ terminal.from (fullSubcategory E P : SSet.{v}) =
          terminal.from (pullback p i) := terminal.hom_ext _ _
      have hInn : innerFibrations (terminal.from (pullback p i)) :=
        hterm ▸ innerFibrations.comp_mem g (terminal.from _)
          (leftFibrations_le_innerFibrations _ hgLf)
          (SSet.mem_innerFibrations (terminal.from _))
      refine ⟨fun n j σ hj0 hjn ↦ ?_⟩
      have sq : CommSq σ (SSet.horn (n + 2) j).ι (terminal.from (pullback p i))
          (terminal.from Δ[n + 2]) := ⟨terminal.hom_ext _ _⟩
      have := hInn _ (SSet.innerHornInclusions.intro j hj0 hjn)
      exact ⟨sq.lift, sq.fac_left.symm⟩
    have hd : leftAnodyneExtensions d := by
      have hdEq : SSet.const (SSet.yonedaEquiv d) = d :=
        (SSet.yonedaEquiv_symm_zero _).symm.trans (Equiv.symm_apply_apply _ d)
      exact hdEq ▸ hdInit.leftAnodyneExtensions_point
    have hde : d ≫ e = SSet.const (simplicialUndercategoryIdVertex z') :=
      pullback.lift_fst _ _ _
    have he : leftAnodyneExtensions (d ≫ e) :=
      hde.symm ▸ (isInitial_simplicialUndercategoryIdVertex z').leftAnodyneExtensions_point
    have hGeom := geometric_pullbackMap_of_initial_points hPb e d hd he
    change simplicialGeometricWeakEquivalences F
    rw [← simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso hSq.isoPullback.inv,
      hSq.isoPullback_inv_fst]
    exact hGeom
  -- Step 2: Cone restriction from double slice via cofinality of `extendToSlice a`.
  let j := simplicialRightConeDiagram.app K
  have hbase : j ≫ c = a ≫ t := (simplicialOvercategoryProjection_homEquiv ..).symm
  let inc : Over.mk (j ≫ c) ⟶ Over.mk c := Over.homMk j rfl
  let extM : Over.mk c ⟶ Over.mk t := Over.homMk (extendToSlice a) (extendToSlice_projection a)
  let r : Over.mk (j ≫ c) ⟶ Over.mk t := Over.homMk a hbase.symm
  have hr : inc ≫ extM = r := Over.OverMorphism.ext (extendToSlice_base a)
  have he := geometric_pullbackMap_of_cofinal p hp extM (extendToSlice_cofinal a)
  have hR : simplicialGeometricWeakEquivalences (((Over.pullback p).map r).left) := by
    let eIso : Over.mk (j ≫ c) ≅ Over.mk (b ≫ i) :=
      Over.isoMk (Iso.refl K) ((Category.id_comp _).trans (hbase.trans pullback.condition).symm)
    have hEq : eIso.hom ≫ J = r := Over.OverMorphism.ext (Category.id_comp _)
    rw [← hEq, Functor.map_comp, Over.comp_left,
      simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso]
    exact hDouble
  let : simplicialGeometricWeakEquivalences.{v}.HasTwoOutOfThreeProperty := by
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  rw [isColimitDiagram_compactTestCone_iff]
  apply (geometric_rightConePullbackBaseInclusion_iff p c).2
  change simplicialGeometricWeakEquivalences (((Over.pullback p).map inc).left)
  apply (simplicialGeometricWeakEquivalences.postcomp_iff _ _ he).1
  rw [← Over.comp_left, ← Functor.map_comp, hr]
  exact hR

/-! ### Micro-lemma A: Yoneda colimit closure of compactly generated objects -/

private theorem edgeOp_edgeOp_local {C : SSet.{v}} (f : (Δ[1] : SSet.{v}) ⟶ C) :
    edgeOp (edgeOp f) ≫ (opFunctorCompOpFunctorIso.app C).hom = f := by
  dsimp only [edgeOp]
  rw [Functor.map_comp, Category.assoc, Category.assoc]
  have h1 : (stdSimplex.opIso.{v} ⦋1⦌).inv ≫ opFunctor.map (stdSimplex.opIso.{v} ⦋1⦌).inv =
      (opFunctorCompOpFunctorIso.app Δ[1]).inv := by
    apply SSet.yonedaEquiv.injective
    apply SSet.opObjEquiv.injective
    apply SSet.opObjEquiv.injective
    ext i
    fin_cases i <;> rfl
  rw [← Category.assoc ((stdSimplex.opIso.{v} ⦋1⦌).inv), h1]
  have hnat := (opFunctorCompOpFunctorIso.{v}).inv.naturality f
  change (opFunctorCompOpFunctorIso.app Δ[1]).inv ≫ opFunctor.map (opFunctor.map f) =
    f ≫ (opFunctorCompOpFunctorIso.app C).inv at hnat
  rw [← Category.assoc, hnat, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem rightOrthogonal_univ_iff_local {C : SSet.{v}} [C.Quasicategory]
    (f : (Δ[1] : SSet.{v}) ⟶ C) :
    f ∈ rightOrthogonal Set.univ ↔ IsEquivalenceEdge f := by
  let : C.op.Quasicategory := quasicategory_op
  refine ⟨fun hf ↦ (isEquivalenceEdge_op_iff).1 ?_, mem_rightOrthogonal_of_isEquivalenceEdge⟩
  change edgeOp f ∈ Set.ofPred IsEquivalenceEdge
  rw [(trivialFactorizationSystem C.op).left_eq_leftOrthogonal]
  intro g _
  let g' := edgeOp g ≫ (opFunctorCompOpFunctorIso.app C).hom
  have hg : edgeOp g' = g := by
    have hh : edgeOp (edgeOp g ≫ (opFunctorCompOpFunctorIso.app C).hom) =
        edgeOp (edgeOp g) ≫ (opFunctorCompOpFunctorIso.app C.op).hom := by
      rw [edgeOp, Functor.map_comp, ← Category.assoc]
      rfl
    dsimp only [g']
    rw [hh, edgeOp_edgeOp_local]
  rw [← hg]
  exact (isOrthogonal_op_iff).2 (hf g' (Set.mem_univ _))

private theorem isEquivalenceEdge_of_arrowIso {C : SSet.{v}} [C.Quasicategory]
    {x y : ((ihom (Δ[1] : SSet.{v})).obj C) _⦋0⦌}
    (e : SSet.HomotopyCategory.mk x ≅ SSet.HomotopyCategory.mk y)
    (hx : IsEquivalenceEdge (edgeOfArrowVertex x)) :
    IsEquivalenceEdge (edgeOfArrowVertex y) := by
  let A := (ihom (Δ[1] : SSet.{v})).obj C
  let : A.Quasicategory := quasicategory_ihom _ _
  obtain ⟨α, hα⟩ := exists_edge_of_homotopyCategory_hom e.hom
  let s : (Δ[1] : SSet.{v}) ⟶ A := SSet.yonedaEquiv.symm α.edge
  have hδ1 : stdSimplex.δ (1 : Fin 2) ≫ s = SSet.yonedaEquiv.symm x := by
    rw [α.δ_one_yonedaEquiv_symm]; rfl
  have hδ0 : stdSimplex.δ (0 : Fin 2) ≫ s = SSet.yonedaEquiv.symm y := by
    rw [α.δ_zero_yonedaEquiv_symm]; rfl
  have hsEquiv : IsEquivalenceEdge s := by
    change IsIso (SSet.HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv s)))
    have heq : (Edge.mk' (SSet.yonedaEquiv s)).edge = α.edge := Equiv.apply_symm_apply _ _
    have : IsIso (SSet.HomotopyCategory.homMk α) := hα.symm ▸ Iso.isIso_hom e
    exact isIso_homMk_of_edge_eq α (Edge.mk' (SSet.yonedaEquiv s)) heq.symm inferInstance
  let sq : (Δ[1] : SSet.{v}) ⊗ (Δ[1] : SSet.{v}) ⟶ C := uncurry s
  let f01 : ⦋2⦌ ⟶ ⦋1⦌ := SimplexCategory.Hom.mk ⟨fun i ↦ if i.val ≤ 1 then 0 else 1, by decide⟩
  let g01 : ⦋2⦌ ⟶ ⦋1⦌ := SimplexCategory.Hom.mk ⟨fun i ↦ if i.val = 0 then 0 else 1, by decide⟩
  let σ₀ : (Δ[2] : SSet.{v}) ⟶ C := lift (stdSimplex.map g01) (stdSimplex.map f01) ≫ sq
  let σ₁ : (Δ[2] : SSet.{v}) ⟶ C := lift (stdSimplex.map f01) (stdSimplex.map g01) ≫ sq
  have hEqDiag : stdSimplex.δ (1 : Fin 3) ≫ σ₀ = stdSimplex.δ (1 : Fin 3) ≫ σ₁ := by
    dsimp only [σ₀, σ₁]
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.lift_fst,
        CartesianMonoidalCategory.lift_fst]
      change stdSimplex.map (SimplexCategory.δ 1) ≫ stdSimplex.map g01 =
        stdSimplex.map (SimplexCategory.δ 1) ≫ stdSimplex.map f01
      rw [← Functor.map_comp, ← Functor.map_comp]
      congr 1; ext i; fin_cases i <;> rfl
    · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.lift_snd,
        CartesianMonoidalCategory.lift_snd]
      change stdSimplex.map (SimplexCategory.δ 1) ≫ stdSimplex.map f01 =
        stdSimplex.map (SimplexCategory.δ 1) ≫ stdSimplex.map g01
      rw [← Functor.map_comp, ← Functor.map_comp]
      congr 1; ext i; fin_cases i <;> rfl
  have hEvalFace (d : ⦋1⦌ ⟶ ⦋1⦌) (t : ⦋1⦌ ⟶ ⦋1⦌) (i : Fin 2)
      (hd : d = SimplexCategory.const ⦋1⦌ ⦋1⦌ i) (ht : t = 𝟙 ⦋1⦌) :
      lift (stdSimplex.map d) (stdSimplex.map t) ≫ sq = s ≫ arrowEndpoint C i := by
    subst hd; subst ht
    rw [CategoryTheory.Functor.map_id SSet.stdSimplex ⦋1⦌]
    dsimp only [sq, arrowEndpoint]
    rw [← Category.assoc, uncurry_eq]
    have hcomp : lift (stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ i)) (𝟙 (Δ[1] : SSet.{v})) ≫
        ((Δ[1] : SSet.{v}) ◁ s) =
        s ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 A) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst,
          CartesianMonoidalCategory.lift_fst]
        apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro z; rfl
      · simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
          CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd_assoc,
          Category.id_comp, Category.comp_id]
    rw [← Category.assoc, hcomp, Category.assoc]
    rfl
  have hEvalVert (t : ⦋1⦌ ⟶ ⦋1⦌) (d : ⦋1⦌ ⟶ ⦋1⦌) (i : Fin 2)
      (ht : t = SimplexCategory.const ⦋1⦌ ⦋1⦌ i) (hd : d = 𝟙 ⦋1⦌) :
      lift (stdSimplex.map d) (stdSimplex.map t) ≫ sq =
        edgeOfArrowVertex (SSet.yonedaEquiv (stdSimplex.δ i.rev ≫ s)) := by
    subst ht; subst hd
    rw [CategoryTheory.Functor.map_id SSet.stdSimplex ⦋1⦌]
    have hpt : stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ i) =
        SSet.stdSimplex.isTerminalObj₀.from Δ[1] ≫ stdSimplex.δ i.rev := by
      apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro z
      apply SSet.stdSimplex.objEquiv.injective
      ext j; fin_cases i <;> rfl
    have hunc : uncurry (stdSimplex.δ i.rev ≫ s) =
        fst (Δ[1] : SSet.{v}) Δ[0] ≫
          edgeOfArrowVertex (SSet.yonedaEquiv (stdSimplex.δ i.rev ≫ s)) := by
      have h := uncurry_functionSpaceDiagramPoint
        (edgeOfArrowVertex (SSet.yonedaEquiv (stdSimplex.δ i.rev ≫ s))) (Δ[0] : SSet.{v})
      rw [show (SSet.const (X := (Δ[0] : SSet.{v})) (stdSimplex.obj₀Equiv.symm 0)) = 𝟙 _ from
        SSet.stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp] at h
      have heq : functionSpaceDiagramPoint
          (edgeOfArrowVertex (SSet.yonedaEquiv (stdSimplex.δ i.rev ≫ s))) =
          stdSimplex.δ i.rev ≫ s := by
        change SSet.yonedaEquiv.symm (arrowVertex (edgeOfArrowVertex
          (SSet.yonedaEquiv (stdSimplex.δ i.rev ≫ s)))) = _
        rw [arrowVertex_edgeOfArrowVertex, Equiv.symm_apply_apply]
      rwa [heq] at h
    have hlift : lift (𝟙 (Δ[1] : SSet.{v})) (stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ i)) =
        lift (𝟙 (Δ[1] : SSet.{v})) (SSet.stdSimplex.isTerminalObj₀.from Δ[1]) ≫
          ((Δ[1] : SSet.{v}) ◁ stdSimplex.δ i.rev) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
          CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd_assoc, hpt]
    dsimp only [sq]
    rw [hlift, Category.assoc, ← uncurry_natural_left, hunc, ← Category.assoc,
      CartesianMonoidalCategory.lift_fst, Category.id_comp]
  have hσ₀_δ2 : stdSimplex.δ (2 : Fin 3) ≫ σ₀ = edgeOfArrowVertex x := by
    dsimp only [σ₀]
    rw [← Category.assoc, CartesianMonoidalCategory.comp_lift]
    change lift (stdSimplex.map (SimplexCategory.δ 2) ≫ stdSimplex.map g01)
      (stdSimplex.map (SimplexCategory.δ 2) ≫ stdSimplex.map f01) ≫ sq = _
    rw [← Functor.map_comp, ← Functor.map_comp]
    rw [hEvalVert (SimplexCategory.δ (2 : Fin 3) ≫ f01) (SimplexCategory.δ (2 : Fin 3) ≫ g01) 0
      (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)]
    change edgeOfArrowVertex (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ s)) = edgeOfArrowVertex x
    rw [hδ1, Equiv.apply_symm_apply]
  have hσ₀_δ0 : stdSimplex.δ (0 : Fin 3) ≫ σ₀ = s ≫ arrowEndpoint C 1 := by
    dsimp only [σ₀]
    rw [← Category.assoc, CartesianMonoidalCategory.comp_lift]
    change lift (stdSimplex.map (SimplexCategory.δ 0) ≫ stdSimplex.map g01)
      (stdSimplex.map (SimplexCategory.δ 0) ≫ stdSimplex.map f01) ≫ sq = _
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact hEvalFace (SimplexCategory.δ (0 : Fin 3) ≫ g01) (SimplexCategory.δ (0 : Fin 3) ≫ f01) 1
      (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
  have hσ₁_δ2 : stdSimplex.δ (2 : Fin 3) ≫ σ₁ = s ≫ arrowEndpoint C 0 := by
    dsimp only [σ₁]
    rw [← Category.assoc, CartesianMonoidalCategory.comp_lift]
    change lift (stdSimplex.map (SimplexCategory.δ 2) ≫ stdSimplex.map f01)
      (stdSimplex.map (SimplexCategory.δ 2) ≫ stdSimplex.map g01) ≫ sq = _
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact hEvalFace (SimplexCategory.δ (2 : Fin 3) ≫ f01) (SimplexCategory.δ (2 : Fin 3) ≫ g01) 0
      (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
  have hσ₁_δ0 : stdSimplex.δ (0 : Fin 3) ≫ σ₁ = edgeOfArrowVertex y := by
    dsimp only [σ₁]
    rw [← Category.assoc, CartesianMonoidalCategory.comp_lift]
    change lift (stdSimplex.map (SimplexCategory.δ 0) ≫ stdSimplex.map f01)
      (stdSimplex.map (SimplexCategory.δ 0) ≫ stdSimplex.map g01) ≫ sq = _
    rw [← Functor.map_comp, ← Functor.map_comp]
    rw [hEvalVert (SimplexCategory.δ (0 : Fin 3) ≫ g01) (SimplexCategory.δ (0 : Fin 3) ≫ f01) 1
      (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)]
    change edgeOfArrowVertex (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ s)) = edgeOfArrowVertex y
    rw [hδ0, Equiv.apply_symm_apply]
  have hEquivComp {X Y : SSet.{v}} [X.Quasicategory] [Y.Quasicategory]
      {f : (Δ[1] : SSet.{v}) ⟶ X} (hf : IsEquivalenceEdge f) (F : X ⟶ Y) :
      IsEquivalenceEdge (f ≫ F) := by
    let : IsIso (SSet.HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv f))) := hf
    have hMap : IsIso (SSet.HomotopyCategory.homMk ((Edge.mk' (SSet.yonedaEquiv f)).map F)) := by
      rw [← SSet.mapHomotopyCategory_map_homMk]
      exact Functor.map_isIso (SSet.mapHomotopyCategory F) _
    have heq : ((Edge.mk' (SSet.yonedaEquiv f)).map F).edge =
        (Edge.mk' (SSet.yonedaEquiv (f ≫ F))).edge := (SSet.yonedaEquiv_comp f F).symm
    exact isIso_homMk_of_edge_eq _ _ heq hMap
  have hEnd0 : IsEquivalenceEdge (s ≫ arrowEndpoint C 0) := hEquivComp hsEquiv (arrowEndpoint C 0)
  have hEnd1 : IsEquivalenceEdge (s ≫ arrowEndpoint C 1) := hEquivComp hsEquiv (arrowEndpoint C 1)
  have hSrc0 (σ : (Δ[2] : SSet.{v}) ⟶ C) :
      C.δ 1 (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ σ)) =
        C.δ 0 (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ σ)) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp,
      ← Category.assoc, ← Category.assoc]
    have hface : (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) :
        (Δ[0] : SSet.{v}) ⟶ Δ[2]) = stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) :=
      (Functor.map_comp _ _ _).symm.trans
        ((congrArg stdSimplex.map (by decide)).trans (Functor.map_comp _ _ _))
    exact congrArg (fun g ↦ SSet.yonedaEquiv (g ≫ σ)) hface
  have hSrc1 (σ : (Δ[2] : SSet.{v}) ⟶ C) :
      C.δ 1 (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ)) =
        C.δ 1 (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ σ)) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp,
      ← Category.assoc, ← Category.assoc]
    have hface : (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) :
        (Δ[0] : SSet.{v}) ⟶ Δ[2]) = stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) :=
      (Functor.map_comp _ _ _).symm.trans
        ((congrArg stdSimplex.map (by decide)).trans (Functor.map_comp _ _ _))
    exact congrArg (fun g ↦ SSet.yonedaEquiv (g ≫ σ)) hface
  have hTgt1 (σ : (Δ[2] : SSet.{v}) ⟶ C) :
      C.δ 0 (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ)) =
        C.δ 0 (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ σ)) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp,
      ← Category.assoc, ← Category.assoc]
    have hface : (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) :
        (Δ[0] : SSet.{v}) ⟶ Δ[2]) = stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) :=
      (Functor.map_comp _ _ _).symm.trans
        ((congrArg stdSimplex.map (by decide)).trans (Functor.map_comp _ _ _))
    exact congrArg (fun g ↦ SSet.yonedaEquiv (g ≫ σ)) hface
  have hComp2 {σ : (Δ[2] : SSet.{v}) ⟶ C} :
      SSet.HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ σ))) ≫
        SSet.HomotopyCategory.homMk
          ((Edge.mk' (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ σ))).ofEq (hSrc0 σ) rfl) =
      SSet.HomotopyCategory.homMk
        ((Edge.mk' (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ))).ofEq (hSrc1 σ) (hTgt1 σ)) :=
    SSet.HomotopyCategory.homMk_comp_homMk
      (Edge.CompStruct.mk (SSet.yonedaEquiv σ)
        (stdSimplex.yonedaEquiv_δ_comp σ (2 : Fin 3)).symm
        (stdSimplex.yonedaEquiv_δ_comp σ (0 : Fin 3)).symm
        (stdSimplex.yonedaEquiv_δ_comp σ (1 : Fin 3)).symm)
  have hDiag : IsEquivalenceEdge (stdSimplex.δ (1 : Fin 3) ≫ σ₀) := by
    let : IsIso (SSet.HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ σ₀)))) :=
      hσ₀_δ2.symm ▸ hx
    let : IsIso (SSet.HomotopyCategory.homMk
        ((Edge.mk' (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ σ₀))).ofEq (hSrc0 σ₀) rfl)) :=
      isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ σ₀))) _
        rfl (hσ₀_δ0.symm ▸ hEnd1)
    have hIso1 : IsIso (SSet.HomotopyCategory.homMk
        ((Edge.mk' (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ₀))).ofEq (hSrc1 σ₀) (hTgt1 σ₀))) :=
      hComp2 (σ := σ₀) ▸ inferInstance
    exact isIso_homMk_of_edge_eq
      ((Edge.mk' (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ₀))).ofEq (hSrc1 σ₀) (hTgt1 σ₀))
      (Edge.mk' (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ₀))) rfl hIso1
  have hFinal : IsEquivalenceEdge (stdSimplex.δ (0 : Fin 3) ≫ σ₁) := by
    let : IsIso (SSet.HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ σ₁)))) :=
      hσ₁_δ2.symm ▸ hEnd0
    let : IsIso (SSet.HomotopyCategory.homMk
        ((Edge.mk' (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ₁))).ofEq (hSrc1 σ₁) (hTgt1 σ₁))) :=
      isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ₁))) _
        rfl (hEqDiag ▸ hDiag)
    have hCompIso : IsIso (SSet.HomotopyCategory.homMk
          (Edge.mk' (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ σ₁))) ≫
        SSet.HomotopyCategory.homMk
          ((Edge.mk' (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ σ₁))).ofEq (hSrc0 σ₁) rfl)) :=
      hComp2 (σ := σ₁) ▸ inferInstance
    have hIso0 : IsIso (SSet.HomotopyCategory.homMk
        ((Edge.mk' (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ σ₁))).ofEq (hSrc0 σ₁) rfl)) :=
      IsIso.of_isIso_comp_left
        (SSet.HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ σ₁)))) _
    exact isIso_homMk_of_edge_eq
      ((Edge.mk' (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ σ₁))).ofEq (hSrc0 σ₁) rfl)
      (Edge.mk' (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ σ₁))) rfl hIso0
  exact hσ₁_δ0 ▸ hFinal

set_option backward.isDefEq.respectTransparency false in
/-- Uniqueness companion to `exists_homMk_comp_eq_of_isIso_nativePrecomposition`: if precomposition
with `f : α ⟶ β` on mapping spaces into `w` is an equivalence, then `homMk f ≫ -` is injective
on `HomotopyCategory.mk β ⟶ HomotopyCategory.mk w`. -/
private theorem eq_of_homMk_comp_eq_of_isIso_nativePrecomposition {D : SSet.{v}} [D.Quasicategory]
    {w α β : D _⦋0⦌} (f : Edge α β)
    (h : IsIso (LocalEquivalences.nativePrecomposition w (SSet.yonedaEquiv.symm f.edge)))
    {v₁ v₂ : SSet.HomotopyCategory.mk β ⟶ SSet.HomotopyCategory.mk w}
    (hv : SSet.HomotopyCategory.homMk f ≫ v₁ = SSet.HomotopyCategory.homMk f ≫ v₂) :
    v₁ = v₂ := by
  rw [isIso_nativePrecomposition_iff_undercategoryFiberRestrict] at h
  obtain ⟨e₁, rfl⟩ := exists_edge_of_homotopyCategory_hom v₁
  obtain ⟨e₂, rfl⟩ := exists_edge_of_homotopyCategory_hom v₂
  obtain ⟨u, hu⟩ := exists_edge_of_homotopyCategory_hom (SSet.HomotopyCategory.homMk f ≫
    SSet.HomotopyCategory.homMk e₁)
  obtain ⟨cs₁⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hu.symm
  obtain ⟨cs₂⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq (hv.symm.trans hu.symm)
  let F : (Δ[1] : SSet.{v}) ⟶ D := SSet.yonedaEquiv.symm f.edge
  let z : (Δ[0] : SSet.{v}) ⟶ D := SSet.const w
  let r := simplicialUndercategoryFiberRestrict F (stdSimplex.δ (1 : Fin 2)) z
  have := kanComplex_simplicialUndercategoryFiber F z
  have := fibration_simplicialUndercategoryFiberRestrict F (stdSimplex.δ (1 : Fin 2)) z
  obtain ⟨inv, ⟨H⟩, ⟨K⟩⟩ := h
  have hrlp := rlp_monomorphisms_of_fibration_of_homotopyInverse r inv H K
  let fiberEquiv {K : SSet.{v}} (p : K ⟶ D) (T : SSet.{v}) :
      (T ⟶ simplicialUndercategoryFiber p z) ≃
        { a : simplicialJoin K T ⟶ D //
          simplicialJoinInl K T ≫ a = p ∧
          simplicialJoinInr K T ≫ a = stdSimplex.isTerminalObj₀.from T ≫ z } :=
    { toFun := fun m ↦ ⟨(simplicialUndercategoryHomEquiv p T (m ≫ pullback.fst _ z)).val,
        (simplicialUndercategoryHomEquiv p T _).property, by
        rw [← simplicialUndercategoryProjection_homEquiv, Category.assoc, pullback.condition,
          ← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext (m ≫ pullback.snd _ z)
            (stdSimplex.isTerminalObj₀.from T)]⟩
      invFun := fun a ↦ pullback.lift
        ((simplicialUndercategoryHomEquiv p T).symm ⟨a.val, a.property.1⟩)
        (stdSimplex.isTerminalObj₀.from T) (by
          rw [simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply]
          exact a.property.2)
      left_inv := fun m ↦ by
        apply pullback.hom_ext
        · rw [pullback.lift_fst, Equiv.symm_apply_apply]
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      right_inv := fun a ↦ by
        apply Subtype.ext
        dsimp only
        rw [pullback.lift_fst, Equiv.apply_symm_apply] }
  let mkFiber {e : Edge β w} (cs : Edge.CompStruct f e u) :
      (Δ[0] : SSet.{v}) ⟶ simplicialUndercategoryFiber F z :=
    (fiberEquiv F Δ[0]).symm
      ⟨(HigherToposTheory.simplicialJoinStdIso.{v} 1 0).hom ≫ SSet.yonedaEquiv.symm cs.simplex,
        by
          rw [← Category.assoc, HigherToposTheory.simplicialJoinStdIso_inl,
            show AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌ = SimplexCategory.δ (2 : Fin 3) by decide]
          exact cs.δ_two_yonedaEquiv_symm,
        by
          rw [← Category.assoc, HigherToposTheory.simplicialJoinStdIso_inr,
            show AugmentedSimplexCategory.inr' ⦋1⦌ ⦋0⦌ =
              SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) by decide,
            Functor.map_comp, Category.assoc]
          change stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫
            SSet.yonedaEquiv.symm cs.simplex = stdSimplex.isTerminalObj₀.from Δ[0] ≫ z
          rw [cs.δ_zero_yonedaEquiv_symm, e.δ_zero_yonedaEquiv_symm,
            SSet.stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from Δ[0]) (𝟙 Δ[0]),
            Category.id_comp]
          exact SSet.yonedaEquiv_symm_zero w⟩
  let t₁ := mkFiber cs₁
  let t₂ := mkFiber cs₂
  have hRestrictVal {T : SSet.{v}} (m : T ⟶ simplicialUndercategoryFiber F z) :
      (fiberEquiv (stdSimplex.δ (1 : Fin 2) ≫ F) T (m ≫ r)).val =
        simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 T) ≫
          (fiberEquiv F T m).val := by
    change (simplicialUndercategoryHomEquiv (stdSimplex.δ (1 : Fin 2) ≫ F) T
      ((m ≫ r) ≫ pullback.fst _ z)).val = _
    rw [Category.assoc]
    have hFst : r ≫ pullback.fst (simplicialUndercategoryProjection (stdSimplex.δ (1 : Fin 2) ≫ F)) z =
        pullback.fst (simplicialUndercategoryProjection F) z ≫
          simplicialUndercategoryChange F (stdSimplex.δ (1 : Fin 2)) (𝟙 D) (by simp) :=
      simplicialUndercategoryFiberChange_fst F (stdSimplex.δ (1 : Fin 2)) (𝟙 D) (by simp) z
        (Category.comp_id z)
    rw [hFst, ← Category.assoc]
    have hCh := simplicialUndercategoryHomEquiv_change
      (p := F) (r := stdSimplex.δ (1 : Fin 2) ≫ F) (i := stdSimplex.δ (1 : Fin 2)) (q := 𝟙 D)
      (by simp) (m ≫ pullback.fst _ z)
    exact hCh.trans (by rw [Category.comp_id]; rfl)
  have hSame (cs : Edge.CompStruct f e₁ u) (cs' : Edge.CompStruct f e₂ u) :
      mkFiber cs ≫ r = mkFiber cs' ≫ r := by
    apply (fiberEquiv (stdSimplex.δ (1 : Fin 2) ≫ F) Δ[0]).injective
    apply Subtype.ext
    rw [hRestrictVal, hRestrictVal,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply, ← Category.assoc, ← Category.assoc]
    have hnat : simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{v})) ≫
        (HigherToposTheory.simplicialJoinStdIso.{v} 1 0).hom =
        (HigherToposTheory.simplicialJoinStdIso.{v} 0 0).hom ≫ stdSimplex.δ (1 : Fin 3) := by
      have h := HigherToposTheory.simplicialJoinStdIso_naturality.{v}
        (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋0⦌)
      rw [CategoryTheory.Functor.map_id] at h
      have h1 : AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋0⦌) =
          SimplexCategory.δ (1 : Fin 3) := by decide
      rw [h1] at h
      exact h
    rw [hnat, Category.assoc, Category.assoc, cs.δ_one_yonedaEquiv_symm, cs'.δ_one_yonedaEquiv_symm]
  have htEq : t₁ ≫ r = t₂ ≫ r := hSame cs₁ cs₂
  let s₀ : (Δ[0] : SSet.{v}) ⟶ simplicialUndercategoryFiber (stdSimplex.δ (1 : Fin 2) ≫ F) z :=
    t₁ ≫ r
  let s : (Δ[1] : SSet.{v}) ⟶ simplicialUndercategoryFiber (stdSimplex.δ (1 : Fin 2) ≫ F) z :=
    SSet.stdSimplex.isTerminalObj₀.from Δ[1] ≫ s₀
  -- Build `∂Δ[1] ⟶ simplicialUndercategoryFiber F z` sending `0 ↦ t₁` and `1 ↦ t₂`.
  have hConstBoundary : ∀ {d : SimplexCategoryᵒᵖ} (σ : (∂Δ[1] : SSet.{v}).obj d)
      (i : Fin (d.unop.len + 1)), SSet.stdSimplex.asOrderHom σ.val i =
        SSet.stdSimplex.asOrderHom σ.val 0 := by
    intro d σ i
    have hnot := (SSet.mem_boundary_iff_notMem_range σ.val).1 σ.property
    rcases hnot with ⟨j, hj⟩
    fin_cases j
    · have h1 (k : Fin (d.unop.len + 1)) : SSet.stdSimplex.asOrderHom σ.val k = 1 := by
        generalize hv : SSet.stdSimplex.asOrderHom σ.val k = v
        fin_cases v
        · exact (hj ⟨k, hv⟩).elim
        · rfl
      rw [h1 i, h1 0]
    · have h0 (k : Fin (d.unop.len + 1)) : SSet.stdSimplex.asOrderHom σ.val k = 0 := by
        generalize hv : SSet.stdSimplex.asOrderHom σ.val k = v
        fin_cases v
        · rfl
        · exact (hj ⟨k, hv⟩).elim
      rw [h0 i, h0 0]
  let b : (∂Δ[1] : SSet.{v}) ⟶ simplicialUndercategoryFiber F z :=
    { app := fun d ↦ TypeCat.ofHom fun σ ↦
        if SSet.stdSimplex.asOrderHom σ.val 0 = 0 then (SSet.const (SSet.yonedaEquiv t₁)).app d σ
        else (SSet.const (SSet.yonedaEquiv t₂)).app d σ
      naturality := fun {d₁ d₂} φ ↦ by
        apply ConcreteCategory.hom_ext
        intro σ
        change (if SSet.stdSimplex.asOrderHom σ.val (φ.unop.toOrderHom 0) = 0 then
            (SSet.const (SSet.yonedaEquiv t₁)).app d₂ ((∂Δ[1] : SSet.{v}).map φ σ)
          else (SSet.const (SSet.yonedaEquiv t₂)).app d₂ ((∂Δ[1] : SSet.{v}).map φ σ)) =
          (simplicialUndercategoryFiber F z).map φ
            (if SSet.stdSimplex.asOrderHom σ.val 0 = 0 then (SSet.const (SSet.yonedaEquiv t₁)).app d₁ σ
            else (SSet.const (SSet.yonedaEquiv t₂)).app d₁ σ)
        rw [hConstBoundary σ (φ.unop.toOrderHom 0)]
        split_ifs
        · exact ConcreteCategory.congr_hom ((SSet.const (SSet.yonedaEquiv t₁)).naturality φ) σ
        · exact ConcreteCategory.congr_hom ((SSet.const (SSet.yonedaEquiv t₂)).naturality φ) σ }
  have hb₁ : (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{v}) ⟶ Δ[1]) =
      (SSet.Subcomplex.lift (stdSimplex.δ (1 : Fin 2)) (by
        rintro d _ ⟨σ, rfl⟩
        rw [SSet.mem_boundary_iff_notMem_range]
        refine ⟨1, ?_⟩
        rintro ⟨k, hk⟩
        change (SimplexCategory.δ (1 : Fin 2)).toOrderHom (SSet.stdSimplex.asOrderHom σ k) = 1 at hk
        rw [Fin.eq_zero (SSet.stdSimplex.asOrderHom σ k)] at hk
        exact Fin.zero_ne_one hk)) ≫ (SSet.boundary 1).ι :=
    (SSet.Subcomplex.lift_ι _ _).symm
  have hb₀ : (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{v}) ⟶ Δ[1]) =
      (SSet.Subcomplex.lift (stdSimplex.δ (0 : Fin 2)) (by
        rintro d _ ⟨σ, rfl⟩
        rw [SSet.mem_boundary_iff_notMem_range]
        refine ⟨0, ?_⟩
        rintro ⟨k, hk⟩
        change (SimplexCategory.δ (0 : Fin 2)).toOrderHom (SSet.stdSimplex.asOrderHom σ k) = 0 at hk
        rw [Fin.eq_zero (SSet.stdSimplex.asOrderHom σ k)] at hk
        exact Fin.zero_ne_one hk.symm)) ≫ (SSet.boundary 1).ι :=
    (SSet.Subcomplex.lift_ι _ _).symm
  have hComm : b ≫ r = (SSet.boundary 1).ι ≫ s := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro σ
    have hconst_r (t : (Δ[0] : SSet.{v}) ⟶ simplicialUndercategoryFiber F z) :
        (SSet.const (SSet.yonedaEquiv t) ≫ r).app d σ =
          (SSet.const (SSet.yonedaEquiv (t ≫ r))).app d σ := by
      rw [SSet.const_comp, SSet.yonedaEquiv_comp]
    change r.app d (if SSet.stdSimplex.asOrderHom σ.val 0 = 0 then (SSet.const (SSet.yonedaEquiv t₁)).app d σ
        else (SSet.const (SSet.yonedaEquiv t₂)).app d σ) = _
    have hsEq : ((SSet.boundary 1).ι ≫ s).app d σ =
        (SSet.const (SSet.yonedaEquiv (t₁ ≫ r))).app d σ := by
      have hsConst : s = SSet.const (SSet.yonedaEquiv (t₁ ≫ r)) := by
        have htConst : t₁ ≫ r = SSet.const (SSet.yonedaEquiv (t₁ ≫ r)) :=
          (Equiv.symm_apply_apply SSet.yonedaEquiv (t₁ ≫ r)).symm.trans
            (SSet.yonedaEquiv_symm_zero _)
        exact (congrArg (stdSimplex.isTerminalObj₀.from Δ[1] ≫ ·) htConst).trans
          (SSet.comp_const _ _)
      rw [hsConst, SSet.comp_const]
    rw [hsEq]
    split_ifs
    · exact hconst_r t₁
    · rw [htEq]; exact hconst_r t₂
  have := hrlp _ (MorphismProperty.monomorphisms.infer_property (SSet.boundary 1).ι)
  have sq : CommSq b (SSet.boundary 1).ι r s := ⟨hComm⟩
  let H := (fiberEquiv F Δ[1] sq.lift).val
  -- Restrict `H : Δ[1] ★ Δ[1] ⟶ D` along `δ 0 × 𝟙 : Δ[0] ★ Δ[1] ⟶ Δ[1] ★ Δ[1]` to get a
  -- 2-simplex witnessing `homMk e₁ ≫ 𝟙 (mk w) = homMk e₂`.
  let τ : (Δ[2] : SSet.{v}) ⟶ D :=
    (HigherToposTheory.simplicialJoinStdIso.{v} 0 1).inv ≫
      simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[1] : SSet.{v})) ≫ H
  have hLiftFace (i : Fin 2) (t : (Δ[0] : SSet.{v}) ⟶ simplicialUndercategoryFiber F z)
      (ht : stdSimplex.δ i ≫ sq.lift = t) :
      simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{v}) ×ₘ stdSimplex.δ i) ≫ H =
        (fiberEquiv F Δ[0] t).val := by
    have h1 := congrArg (fun k ↦ (fiberEquiv F Δ[0] k).val) ht
    dsimp only [fiberEquiv, H, Equiv.coe_fn_mk] at h1 ⊢
    rw [Category.assoc, simplicialUndercategoryHomEquiv_naturality] at h1
    exact h1
  have ht₁ : stdSimplex.δ (1 : Fin 2) ≫ sq.lift = t₁ := by
    have hfac : stdSimplex.δ (1 : Fin 2) ≫ sq.lift =
        SSet.Subcomplex.lift (stdSimplex.δ (1 : Fin 2)) (by
          rintro d _ ⟨σ, rfl⟩
          rw [SSet.mem_boundary_iff_notMem_range]
          refine ⟨1, ?_⟩
          rintro ⟨k, hk⟩
          change (SimplexCategory.δ (1 : Fin 2)).toOrderHom (SSet.stdSimplex.asOrderHom σ k) = 1 at hk
          rw [Fin.eq_zero (SSet.stdSimplex.asOrderHom σ k)] at hk
          exact Fin.zero_ne_one hk) ≫ b := by
      calc stdSimplex.δ (1 : Fin 2) ≫ sq.lift
          = (SSet.Subcomplex.lift (stdSimplex.δ (1 : Fin 2)) _ ≫ (SSet.boundary 1).ι) ≫ sq.lift :=
            congrArg (· ≫ sq.lift) hb₁
        _ = _ := by rw [Category.assoc, sq.fac_left]
    rw [hfac]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp]
    set v := SSet.yonedaEquiv (SSet.Subcomplex.lift (stdSimplex.δ (1 : Fin 2)) (by
          rintro d _ ⟨σ, rfl⟩
          rw [SSet.mem_boundary_iff_notMem_range]
          refine ⟨1, ?_⟩
          rintro ⟨k, hk⟩
          change (SimplexCategory.δ (1 : Fin 2)).toOrderHom (SSet.stdSimplex.asOrderHom σ k) = 1 at hk
          rw [Fin.eq_zero (SSet.stdSimplex.asOrderHom σ k)] at hk
          exact Fin.zero_ne_one hk))
    have hval : SSet.stdSimplex.asOrderHom v.val 0 = 0 := rfl
    change (if SSet.stdSimplex.asOrderHom v.val 0 = 0 then
        (SSet.const (SSet.yonedaEquiv t₁)).app (op ⦋0⦌) v
      else (SSet.const (SSet.yonedaEquiv t₂)).app (op ⦋0⦌) v) = SSet.yonedaEquiv t₁
    rw [hval]
    simp only [↓reduceIte]
    simp [SSet.const]
  have ht₂ : stdSimplex.δ (0 : Fin 2) ≫ sq.lift = t₂ := by
    have hfac : stdSimplex.δ (0 : Fin 2) ≫ sq.lift =
        SSet.Subcomplex.lift (stdSimplex.δ (0 : Fin 2)) (by
          rintro d _ ⟨σ, rfl⟩
          rw [SSet.mem_boundary_iff_notMem_range]
          refine ⟨0, ?_⟩
          rintro ⟨k, hk⟩
          change (SimplexCategory.δ (0 : Fin 2)).toOrderHom (SSet.stdSimplex.asOrderHom σ k) = 0 at hk
          rw [Fin.eq_zero (SSet.stdSimplex.asOrderHom σ k)] at hk
          exact Fin.zero_ne_one hk.symm) ≫ b := by
      calc stdSimplex.δ (0 : Fin 2) ≫ sq.lift
          = (SSet.Subcomplex.lift (stdSimplex.δ (0 : Fin 2)) _ ≫ (SSet.boundary 1).ι) ≫ sq.lift :=
            congrArg (· ≫ sq.lift) hb₀
        _ = _ := by rw [Category.assoc, sq.fac_left]
    rw [hfac]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp]
    set v := SSet.yonedaEquiv (SSet.Subcomplex.lift (stdSimplex.δ (0 : Fin 2)) (by
          rintro d _ ⟨σ, rfl⟩
          rw [SSet.mem_boundary_iff_notMem_range]
          refine ⟨0, ?_⟩
          rintro ⟨k, hk⟩
          change (SimplexCategory.δ (0 : Fin 2)).toOrderHom (SSet.stdSimplex.asOrderHom σ k) = 0 at hk
          rw [Fin.eq_zero (SSet.stdSimplex.asOrderHom σ k)] at hk
          exact Fin.zero_ne_one hk.symm))
    have hval : SSet.stdSimplex.asOrderHom v.val 0 = 1 := rfl
    change (if SSet.stdSimplex.asOrderHom v.val 0 = 0 then
        (SSet.const (SSet.yonedaEquiv t₁)).app (op ⦋0⦌) v
      else (SSet.const (SSet.yonedaEquiv t₂)).app (op ⦋0⦌) v) = SSet.yonedaEquiv t₂
    rw [hval]
    simp only [Fin.isValue, one_ne_zero, ↓reduceIte]
    simp [SSet.const]
  have hFace (i : Fin 2) :
      stdSimplex.δ i.succ ≫ (HigherToposTheory.simplicialJoinStdIso.{v} 0 1).inv =
        (HigherToposTheory.simplicialJoinStdIso.{v} 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ stdSimplex.δ i) := by
    apply (cancel_mono (HigherToposTheory.simplicialJoinStdIso.{v} 0 1).hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc]
    have h := HigherToposTheory.simplicialJoinStdIso_naturality.{v} (𝟙 ⦋0⦌) (SimplexCategory.δ i)
    rw [CategoryTheory.Functor.map_id] at h
    have hi : AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ i) =
        SimplexCategory.δ i.succ := by fin_cases i <;> decide
    rw [hi] at h
    exact ((congrArg ((HigherToposTheory.simplicialJoinStdIso.{v} 0 0).inv ≫ ·) h).trans
      (by rw [Iso.inv_hom_id_assoc]; rfl)).symm
  have hFace₀ : stdSimplex.δ (0 : Fin 3) ≫ τ = SSet.const w := by
    have h0 : stdSimplex.δ (0 : Fin 3) ≫ (HigherToposTheory.simplicialJoinStdIso.{v} 0 1).inv =
        simplicialJoinInr (Δ[0] : SSet.{v}) Δ[1] := by
      apply (cancel_mono (HigherToposTheory.simplicialJoinStdIso.{v} 0 1).hom).1
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id,
        HigherToposTheory.simplicialJoinStdIso_inr]
      exact congrArg stdSimplex.map (by decide)
    dsimp only [τ]
    rw [← Category.assoc, h0, ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]
    exact (fiberEquiv F Δ[1] sq.lift).property.2.trans (SSet.comp_const _ _)
  have hFaceEdge (i : Fin 2) {e : Edge β w} (cs : Edge.CompStruct f e u)
      (ht : stdSimplex.δ i ≫ sq.lift = mkFiber cs) :
      stdSimplex.δ i.succ ≫ τ = SSet.yonedaEquiv.symm e.edge := by
    dsimp only [τ]
    rw [← Category.assoc, hFace i, Category.assoc, ← Category.assoc (simplicialJoinBifunctor.map _),
      ← Functor.map_comp, prod_comp, Category.id_comp, Category.comp_id]
    have hsplit : stdSimplex.δ (0 : Fin 2) ×ₘ stdSimplex.δ i =
        (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{v})) ≫
          (𝟙 (Δ[1] : SSet.{v}) ×ₘ stdSimplex.δ i) := by
      rw [prod_comp, Category.comp_id, Category.id_comp]
    rw [hsplit, Functor.map_comp, Category.assoc, hLiftFace i (mkFiber cs) ht]
    dsimp only [mkFiber]
    rw [Equiv.apply_symm_apply, ← Category.assoc]
    have hnat : simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{v})) ≫
        (HigherToposTheory.simplicialJoinStdIso.{v} 1 0).hom =
        (HigherToposTheory.simplicialJoinStdIso.{v} 0 0).hom ≫ stdSimplex.δ (0 : Fin 3) := by
      have h := HigherToposTheory.simplicialJoinStdIso_naturality.{v}
        (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌)
      rw [CategoryTheory.Functor.map_id] at h
      have h0 : AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌) =
          SimplexCategory.δ (0 : Fin 3) := by decide
      rw [h0] at h
      exact h
    dsimp only
    rw [Category.assoc, ← Category.assoc (simplicialJoinBifunctor.map _), hnat, ← Category.assoc,
      Iso.inv_hom_id_assoc]
    exact cs.δ_zero_yonedaEquiv_symm
  have hComp : SSet.HomotopyCategory.homMk e₁ ≫ SSet.HomotopyCategory.homMk (Edge.id w) =
      SSet.HomotopyCategory.homMk e₂ := by
    refine SSet.HomotopyCategory.homMk_comp_homMk
      (Edge.CompStruct.mk (SSet.yonedaEquiv τ) ?_ ?_ ?_)
    · rw [← stdSimplex.yonedaEquiv_δ_comp, show (2 : Fin 3) = Fin.succ 1 from rfl,
        hFaceEdge 1 cs₁ ht₁, Equiv.apply_symm_apply]
    · rw [← stdSimplex.yonedaEquiv_δ_comp, hFace₀]
      change D.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op w =
        D.map (SimplexCategory.σ (0 : Fin 1)).op w
      exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ ↦ D.map φ.op w) (by decide)
    · rw [← stdSimplex.yonedaEquiv_δ_comp, show (1 : Fin 3) = Fin.succ 0 from rfl,
        hFaceEdge 0 cs₂ ht₂, Equiv.apply_symm_apply]
  have hid : SSet.HomotopyCategory.homMk (Edge.id w) = 𝟙 (SSet.HomotopyCategory.mk w) :=
    SSet.HomotopyCategory.homMk_id w
  rw [hid] at hComp
  change SSet.HomotopyCategory.homMk e₁ ≫ 𝟙 _ = SSet.HomotopyCategory.homMk e₂ at hComp
  rw [Category.comp_id] at hComp
  exact hComp

/-- **Two-endpoint Yoneda equivalence test.** An edge `α : x ⟶ y` in a quasicategory `E` is an
equivalence as soon as `α_* : Map_E(z, x) ⟶ Map_E(z, y)` is an equivalence for `z = x` and
`z = y`. -/
private theorem isEquivalenceEdge_of_nativePrecomposition_endpoints {E : SSet.{v}} [E.Quasicategory]
    [E.op.Quasicategory]
    {α : (Δ[1] : SSet.{v}) ⟶ E}
    (hSrc : IsIso (LocalEquivalences.nativePrecomposition
      (SSet.opObjEquiv.symm (E.δ 1 (SSet.yonedaEquiv α))) (edgeOp α)))
    (hTgt : IsIso (LocalEquivalences.nativePrecomposition
      (SSet.opObjEquiv.symm (E.δ 0 (SSet.yonedaEquiv α))) (edgeOp α))) :
    IsEquivalenceEdge α := by
  apply (isEquivalenceEdge_op_iff).1
  let g := edgeOp α
  let e : Edge (E.op.δ 1 (SSet.yonedaEquiv g)) (E.op.δ 0 (SSet.yonedaEquiv g)) :=
    Edge.mk' (SSet.yonedaEquiv g)
  have hge : SSet.yonedaEquiv.symm e.edge = g := Equiv.symm_apply_apply _ g
  have hSrcOp : E.op.δ 1 (SSet.yonedaEquiv g) = SSet.opObjEquiv.symm (E.δ 0 (SSet.yonedaEquiv α)) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    change SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ (stdSimplex.opIso.{v} ⦋1⦌).inv ≫
      opFunctor.map α) = _
    have hrev : SimplexCategory.rev.map (SimplexCategory.δ (1 : Fin 2)) =
        SimplexCategory.δ (0 : Fin 2) := by decide
    have hn : stdSimplex.δ.{v} (1 : Fin 2) ≫ (stdSimplex.opIso.{v} ⦋1⦌).inv =
        (stdSimplex.opIso.{v} ⦋0⦌).inv ≫ opFunctor.map (stdSimplex.δ.{v} (0 : Fin 2)) := by
      have h := stdSimplex_opIso_inv_naturality.{v} (SimplexCategory.δ (1 : Fin 2))
      rw [hrev] at h
      exact h
    rw [← Category.assoc, hn, Category.assoc, ← Functor.map_comp, ← stdSimplex.yonedaEquiv_δ_comp,
      yonedaEquiv_map_op]
  have hTgtOp : E.op.δ 0 (SSet.yonedaEquiv g) = SSet.opObjEquiv.symm (E.δ 1 (SSet.yonedaEquiv α)) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    change SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ (stdSimplex.opIso.{v} ⦋1⦌).inv ≫
      opFunctor.map α) = _
    have hrev : SimplexCategory.rev.map (SimplexCategory.δ (0 : Fin 2)) =
        SimplexCategory.δ (1 : Fin 2) := by decide
    have hn : stdSimplex.δ.{v} (0 : Fin 2) ≫ (stdSimplex.opIso.{v} ⦋1⦌).inv =
        (stdSimplex.opIso.{v} ⦋0⦌).inv ≫ opFunctor.map (stdSimplex.δ.{v} (1 : Fin 2)) := by
      have h := stdSimplex_opIso_inv_naturality.{v} (SimplexCategory.δ (0 : Fin 2))
      rw [hrev] at h
      exact h
    rw [← Category.assoc, hn, Category.assoc, ← Functor.map_comp, ← stdSimplex.yonedaEquiv_δ_comp,
      yonedaEquiv_map_op]
  have h1 : IsIso (LocalEquivalences.nativePrecomposition
      (E.op.δ 1 (SSet.yonedaEquiv g)) (SSet.yonedaEquiv.symm e.edge)) := by
    rw [hge, hSrcOp]; exact hTgt
  have h0 : IsIso (LocalEquivalences.nativePrecomposition
      (E.op.δ 0 (SSet.yonedaEquiv g)) (SSet.yonedaEquiv.symm e.edge)) := by
    rw [hge, hTgtOp]; exact hSrc
  obtain ⟨r, hr⟩ := exists_homMk_comp_eq_of_isIso_nativePrecomposition e h1 (𝟙 _)
  have hlr : r ≫ SSet.HomotopyCategory.homMk e = 𝟙 _ := by
    apply eq_of_homMk_comp_eq_of_isIso_nativePrecomposition e h0
    rw [← Category.assoc, hr, Category.id_comp, Category.comp_id]
  exact ⟨⟨r, hr, hlr⟩⟩

private theorem isLimitDiagram_postcomp_iso {K X Y : SSet.{v}} (e : X ≅ Y)
    {q : simplicialLeftCone K ⟶ X} (hq : IsLimitDiagram q) :
    IsLimitDiagram (q ≫ e.hom) := by
  let p := simplicialLeftConeDiagram.app K ≫ q
  let c := (simplicialOvercategoryVertexEquiv p).symm ⟨q, rfl⟩
  have hc : IsFinal (simplicialOvercategory p) c :=
    (isInfinityLimit_iff_isLimitDiagram p c).2 (by simpa [c] using hq)
  let post (a : X ⟶ Y) : simplicialOvercategory p ⟶ simplicialOvercategory (p ≫ a) :=
    (simplicialOvercategoryHomEquiv (p ≫ a) _).symm
      ⟨(simplicialOvercategoryHomEquiv p _ (𝟙 _)).val ≫ a, by
        rw [← Category.assoc, (simplicialOvercategoryHomEquiv p _ (𝟙 _)).property]⟩
  let eOver : simplicialOvercategory p ≅ simplicialOvercategory (p ≫ e.hom) :=
    { hom := post e.hom
      inv := (simplicialOvercategoryHomEquiv p _).symm
        ⟨(simplicialOvercategoryHomEquiv (p ≫ e.hom) _ (𝟙 _)).val ≫ e.inv, by
          rw [← Category.assoc, (simplicialOvercategoryHomEquiv (p ≫ e.hom) _ (𝟙 _)).property,
            Category.assoc, Iso.hom_inv_id, Category.comp_id]⟩
      hom_inv_id := by
        apply (simplicialOvercategoryHomEquiv p _).injective
        apply Subtype.ext
        rw [simplicialOvercategoryHomEquiv_naturality, Equiv.apply_symm_apply, ← Category.assoc,
          ← simplicialOvercategoryHomEquiv_naturality, Category.comp_id]
        dsimp only [post]
        rw [Equiv.apply_symm_apply, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      inv_hom_id := by
        apply (simplicialOvercategoryHomEquiv (p ≫ e.hom) _).injective
        apply Subtype.ext
        rw [simplicialOvercategoryHomEquiv_naturality]
        dsimp only [post]
        rw [Equiv.apply_symm_apply, ← Category.assoc, ← simplicialOvercategoryHomEquiv_naturality,
          Category.comp_id, Equiv.apply_symm_apply]
        change ((simplicialOvercategoryHomEquiv (p ≫ e.hom) _ (𝟙 _)).val ≫ e.inv) ≫ e.hom = _
        rw [Category.assoc _ e.inv e.hom, Iso.inv_hom_id, Category.comp_id] }
  have hFinal : IsFinal (simplicialOvercategory (p ≫ e.hom)) (eOver.hom.app (op ⦋0⦌) c) :=
    IsFinal.map_iso hc eOver
  have hVal : (simplicialOvercategoryVertexEquiv (p ≫ e.hom) (eOver.hom.app (op ⦋0⦌) c)).val =
      q ≫ e.hom := by
    rw [simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
      simplicialOvercategoryHomEquiv_naturality, Equiv.apply_symm_apply, ← Category.assoc,
      ← simplicialOvercategoryHomEquiv_naturality, Category.comp_id,
      ← simplicialOvercategoryVertexEquiv_apply_val]
    exact congrArg (· ≫ e.hom) (congrArg Subtype.val (Equiv.apply_symm_apply _ _))
  have hLim := (isInfinityLimit_iff_isLimitDiagram (p ≫ e.hom) (eOver.hom.app (op ⦋0⦌) c)).1 hFinal
  exact hVal ▸ hLim

set_option backward.isDefEq.respectTransparency false in
/-- **Colimit closure of Yoneda test objects.** For any fixed edge `α : f₀ ⟶ f` in a
quasicategory `E`, the class of objects `z` for which `α_* : Map_E(z, f₀) ⟶ Map_E(z, f)` is an
equivalence is closed under all colimits in `E`. -/
private theorem isIso_nativePrecomposition_op_of_colimit {E K : SSet.{v}} [E.Quasicategory]
    [E.op.Quasicategory]
    (α : (Δ[1] : SSet.{v}) ⟶ E) {c : simplicialRightCone K ⟶ E} (hc : IsColimitDiagram c)
    (hBase : ∀ k : K _⦋0⦌,
      IsIso (LocalEquivalences.nativePrecomposition
        (SSet.opObjEquiv.symm ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k))
        (edgeOp α))) :
    IsIso (LocalEquivalences.nativePrecomposition
      (SSet.opObjEquiv.symm (colimitConeApex c)) (edgeOp α)) := by
  let : E.op.op.Quasicategory := quasicategory_op
  let : E.op.op.op.Quasicategory := quasicategory_op
  let g := edgeOp α
  let cOp : simplicialLeftCone K.op ⟶ E.op := oppositeCoconeDiagram c
  have hcOp : IsLimitDiagram cOp := (isColimitDiagram_iff_isLimitDiagram_opposite c).1 hc
  let L := SSet.uliftFunctor.{v + 1, v}
  let qLift : simplicialLeftCone (L.obj K.op) ⟶ L.obj E.op.op.op :=
    (printedYonedaLiftedConeIso K.op).inv ≫
      L.map (cOp ≫ (opFunctorCompOpFunctorIso.app E.op).inv)
  have hqLift : IsLimitDiagram qLift :=
    isLimitDiagram_printedYonedaLiftedCone _
      (isLimitDiagram_postcomp_iso (opFunctorCompOpFunctorIso.app E.op).symm hcOp)
  -- Transpose `L(edgeOp g) ≫ printedYonedaEmbedding E.op.op` into `L(E.op.op.op) ⟶ Fun(Δ[1], spaces)`.
  let fLift : (Δ[1] : SSet.{v + 1}) ⟶ (ihom (L.obj E.op.op.op)).obj spaces.{v} :=
    (uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫ L.map (edgeOp g) ≫ printedYonedaEmbedding E.op.op
  let Φ : L.obj E.op.op.op ⟶ (ihom (Δ[1] : SSet.{v + 1})).obj spaces.{v} :=
    curry ((β_ (Δ[1] : SSet.{v + 1}) (L.obj E.op.op.op)).hom ≫ uncurry fLift)
  have hΦ_eval (i : (Δ[1] : SSet.{v + 1}) _⦋0⦌) :
      Φ ≫ evalAtVertex i spaces.{v} =
        printedYonedaPresheaf
          (SSet.yonedaEquiv (SSet.yonedaEquiv.symm i ≫ (uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫
            L.map (edgeOp g))).down := by
    let v0 := (SSet.yonedaEquiv (SSet.yonedaEquiv.symm i ≫ (uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫
      L.map (edgeOp g))).down
    have hv : SSet.yonedaEquiv.symm i ≫ (uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫ L.map (edgeOp g) =
        SSet.const (ULift.up v0) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const]
      rfl
    have hf0 : SSet.yonedaEquiv.symm i ≫ fLift =
        SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv _ _ (printedYonedaPresheaf v0)) := by
      dsimp only [fLift]
      rw [← Category.assoc, ← Category.assoc, Category.assoc (SSet.yonedaEquiv.symm i),
        hv, SSet.const_comp, ← printedYonedaPresheaf_asVertex v0, SSet.yonedaEquiv_symm_zero]
    have hUnc : uncurry (SSet.yonedaEquiv.symm
        (SSet.functionSpaceVertexEquiv (L.obj E.op.op.op) spaces.{v} (printedYonedaPresheaf v0))) =
        fst (L.obj E.op.op.op) Δ[0] ≫ printedYonedaPresheaf v0 := by
      have h := uncurry_functionSpaceDiagramPoint (printedYonedaPresheaf v0) (Δ[0] : SSet.{v + 1})
      rw [show (SSet.const (X := (Δ[0] : SSet.{v + 1})) (stdSimplex.obj₀Equiv.symm 0)) = 𝟙 _ from
        stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp] at h
      exact h
    change Φ ≫ evalAtVertex i spaces.{v} = printedYonedaPresheaf v0
    rw [comp_evalAtVertex]
    dsimp only [Φ]
    rw [uncurry_curry]
    have hstep : lift (SSet.const i) (𝟙 (L.obj E.op.op.op)) ≫
        (β_ (Δ[1] : SSet.{v + 1}) (L.obj E.op.op.op)).hom =
        lift (𝟙 (L.obj E.op.op.op)) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
          (L.obj E.op.op.op ◁ SSet.yonedaEquiv.symm i) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
    rw [← Category.assoc, hstep, Category.assoc, ← uncurry_natural_left, hf0, hUnc,
      ← Category.assoc, CartesianMonoidalCategory.lift_fst, Category.id_comp]
  have hΦ_vertex (z : E.op _⦋0⦌) :
      edgeOfArrowVertex (Φ.app (op ⦋0⦌) (printedYonedaEvaluationVertex (SSet.opObjEquiv.symm z))) =
        LocalEquivalences.representedEdge z g := by
    let x := printedYonedaEvaluationVertex (SSet.opObjEquiv.symm z)
    have hRep : LocalEquivalences.representedEdge z g = fLift ≫ evalAtVertex x spaces.{v} := by
      rw [LocalEquivalences.representedEdge_enrichedAction, ← printedYonedaEmbedding_evaluation]
      simp only [fLift, x, Category.assoc]
      rfl
    rw [hRep, comp_evalAtVertex]
    have h1 : SSet.yonedaEquiv.symm (Φ.app (op ⦋0⦌) x) = SSet.const x ≫ Φ := by
      rw [SSet.const_comp, SSet.yonedaEquiv_symm_zero]
    have h2 : uncurry (SSet.yonedaEquiv.symm (Φ.app (op ⦋0⦌) x)) =
        fst (Δ[1] : SSet.{v + 1}) Δ[0] ≫ edgeOfArrowVertex (Φ.app (op ⦋0⦌) x) := by
      have h := uncurry_functionSpaceDiagramPoint (edgeOfArrowVertex (Φ.app (op ⦋0⦌) x))
        (Δ[0] : SSet.{v + 1})
      rw [show (SSet.const (X := (Δ[0] : SSet.{v + 1})) (stdSimplex.obj₀Equiv.symm 0)) = 𝟙 _ from
        stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp] at h
      have heq : functionSpaceDiagramPoint (edgeOfArrowVertex (Φ.app (op ⦋0⦌) x)) =
          SSet.yonedaEquiv.symm (Φ.app (op ⦋0⦌) x) := by
        change SSet.yonedaEquiv.symm (arrowVertex (edgeOfArrowVertex (Φ.app (op ⦋0⦌) x))) = _
        rw [arrowVertex_edgeOfArrowVertex]
      rwa [heq] at h
    have h3 : lift (𝟙 (Δ[1] : SSet.{v + 1})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
        uncurry (SSet.yonedaEquiv.symm (Φ.app (op ⦋0⦌) x)) =
        edgeOfArrowVertex (Φ.app (op ⦋0⦌) x) := by
      rw [h2, ← Category.assoc, CartesianMonoidalCategory.lift_fst, Category.id_comp]
    rw [← h3, h1, uncurry_natural_left]
    dsimp only [Φ]
    rw [uncurry_curry, ← Category.assoc, ← Category.assoc]
    congr 1
  -- Hence `qLift ≫ Φ` is a limit diagram in `Fun(Δ[1], spaces)`.
  have hqΦ : IsLimitDiagram (qLift ≫ Φ) := by
    apply isLimitDiagram_functor_of_pointwise
    intro i
    rw [Category.assoc, hΦ_eval i]
    exact isLimitDiagram_printedYonedaPresheaf qLift hqLift _
  have hSmallL : FunctorToTypes.Small.{v} (L.obj K.op) := fun d ↦
    small_of_injective (f := ULift.down) ULift.down_injective
  have hLimSpaces : ∀ p : L.obj K.op ⟶ spaces.{v},
      ∃ q : simplicialLeftCone (L.obj K.op) ⟶ spaces.{v},
        simplicialLeftConeDiagram.app (L.obj K.op) ≫ q = p ∧ IsLimitDiagram q := fun p ↦ by
    obtain ⟨q, hq, _, hlim⟩ := exists_limitDiagram_spaces p
    exact ⟨q, hq, hlim⟩
  have hRes := mem_rightOrthogonal_of_isLimitDiagram hLimSpaces hqΦ (S := Set.univ) (fun m ↦ by
    let k : K _⦋0⦌ := SSet.opObjEquiv m.down
    have hm : m = ULift.up (SSet.opObjEquiv.symm k) := ULift.ext (Equiv.symm_apply_apply _ _).symm
    change edgeOfArrowVertex ((simplicialLeftConeDiagram.app (L.obj K.op) ≫ qLift ≫ Φ).app (op ⦋0⦌) m)
      ∈ rightOrthogonal Set.univ
    rw [rightOrthogonal_univ_iff_local]
    have hBasePt : (simplicialLeftConeDiagram.app (L.obj K.op) ≫ qLift).app (op ⦋0⦌) m =
        printedYonedaEvaluationVertex (SSet.opObjEquiv.symm
          (SSet.opObjEquiv.symm ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k))) := by
      dsimp only [qLift]
      rw [← Category.assoc, printedYonedaLiftedConeIso_diagram, ← Functor.map_comp,
        ← Category.assoc]
      have hrc : simplicialLeftConeDiagram.app K.op ≫ cOp =
          opFunctor.map (simplicialRightConeDiagram.app K ≫ c) :=
        oppositeCoconeDiagram_restrict c
      rw [hrc, hm]
      rfl
    rw [← Category.assoc, NatTrans.comp_app_apply, hBasePt, hΦ_vertex]
    exact (LocalEquivalences.isIso_nativePrecomposition_iff_representedEdge _ _).1 (hBase k))
  -- Identify the vertex `(printedYonedaLiftedConeIso K.op).inv (coneVertex)` by bijectivity on 0-simplices.
  have hLiftVertex : (printedYonedaLiftedConeIso K.op).inv.app (op ⦋0⦌)
      ((simplicialJoinInl (Δ[0] : SSet.{v + 1}) (L.obj K.op)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) =
      ULift.up ((simplicialJoinInl (Δ[0] : SSet.{v}) K.op).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) := by
    let w := ((printedYonedaLiftedConeIso K.op).inv.app (op ⦋0⦌)
      ((simplicialJoinInl (Δ[0] : SSet.{v + 1}) (L.obj K.op)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))).down
    rcases simplicialJoin_vertex_mem_range (Δ[0] : SSet.{v}) K.op w with ⟨a, ha⟩ | ⟨t, ht⟩
    · have ha0 : a = stdSimplex.obj₀Equiv.symm 0 := stdSimplex.obj₀Equiv.injective (Fin.eq_zero _)
      subst ha0
      exact ULift.ext ha.symm
    · exfalso
      have hInj := (ConcreteCategory.bijective_of_isIso
        ((printedYonedaLiftedConeIso K.op).inv.app (op ⦋0⦌))).1
      have hIm : (printedYonedaLiftedConeIso K.op).inv.app (op ⦋0⦌)
          ((simplicialLeftConeDiagram.app (L.obj K.op)).app (op ⦋0⦌) (ULift.up t)) =
          ULift.up w := by
        rw [← NatTrans.comp_app_apply, printedYonedaLiftedConeIso_diagram]
        exact ULift.ext ht
      have hEq := hInj hIm.symm
      -- Separate the cone vertex from base vertices via a constant map to `Δ[1]`.
      let sep : simplicialLeftCone (L.obj K.op) ⟶ (Δ[1] : SSet.{v + 1}) :=
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v + 1}) ×ₘ
          SSet.stdSimplex.isTerminalObj₀.from (L.obj K.op)) ≫
          (HigherToposTheory.simplicialJoinStdIso.{v + 1} 0 0).hom
      have hSepInl : (simplicialJoinInl (Δ[0] : SSet.{v + 1}) (L.obj K.op) ≫ sep).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0) = stdSimplex.obj₀Equiv.symm 0 := by
        dsimp only [sep]
        rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp,
          HigherToposTheory.simplicialJoinStdIso_inl]
        rfl
      have hSepInr : (simplicialLeftConeDiagram.app (L.obj K.op) ≫ sep).app (op ⦋0⦌) (ULift.up t) =
          stdSimplex.obj₀Equiv.symm 1 := by
        dsimp only [sep]
        change (simplicialJoinInr Δ[0] (L.obj K.op) ≫
          simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ SSet.stdSimplex.isTerminalObj₀.from (L.obj K.op)) ≫
          (HigherToposTheory.simplicialJoinStdIso.{v + 1} 0 0).hom).app (op ⦋0⦌) (ULift.up t) = _
        rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc,
          HigherToposTheory.simplicialJoinStdIso_inr]
        rfl
      have h01 : (simplicialJoinInl (Δ[0] : SSet.{v + 1}) (L.obj K.op) ≫ sep).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm 0) =
          (simplicialLeftConeDiagram.app (L.obj K.op) ≫ sep).app (op ⦋0⦌) (ULift.up t) :=
        congrArg (sep.app (op ⦋0⦌)) hEq
      rw [hSepInl, hSepInr] at h01
      exact Fin.zero_ne_one (stdSimplex.obj₀Equiv.symm.injective h01)
  have hApexPt : qLift.app (op ⦋0⦌)
      ((simplicialJoinInl (Δ[0] : SSet.{v + 1}) (L.obj K.op)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) =
      printedYonedaEvaluationVertex (SSet.opObjEquiv.symm
        (SSet.opObjEquiv.symm (colimitConeApex c))) := by
    dsimp only [qLift]
    rw [NatTrans.comp_app_apply, hLiftVertex]
    have h2 : simplicialLeftConePoint.app K.op ≫ cOp =
        (stdSimplex.opIso.{v} ⦋0⦌).inv ≫ opFunctor.map (simplicialRightConePoint.app K ≫ c) := by
      change LeanFormalizations.Quasicategories.simplicialJoinInl Δ[0] K.op ≫
        ((oppositeUnderJoinSimplexIso K ⦋0⦌).inv ≫ opFunctor.map c) =
        (stdSimplex.opIso.{v} ⦋0⦌).inv ≫
          opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinInr K Δ[0] ≫ c)
      have ha := congrArg (· ≫ (oppositeUnderJoinSimplexIso K ⦋0⦌).inv)
        (oppositeUnderJoinSimplexIso_free K ⦋0⦌)
      rw [Category.assoc, Iso.hom_inv_id, Category.comp_id] at ha
      have hb := congrArg ((stdSimplex.opIso.{v} ⦋0⦌).inv ≫ ·) ha
      rw [← Category.assoc, Iso.inv_hom_id_assoc] at hb
      rw [← Category.assoc, ← hb, Category.assoc, ← Functor.map_comp]
    have hrc : simplicialRightConePoint.app K ≫ c = SSet.const (colimitConeApex c) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]; rfl
    have hpt2 : cOp.app (op ⦋0⦌)
        ((simplicialJoinInl (Δ[0] : SSet.{v}) K.op).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) =
        SSet.opObjEquiv.symm (colimitConeApex c) := by
      have h := congrArg SSet.yonedaEquiv h2
      rw [SSet.yonedaEquiv_comp, hrc, yonedaEquiv_map_op, SSet.yonedaEquiv_const] at h
      have hv0 : SSet.yonedaEquiv (simplicialLeftConePoint.app K.op) =
          (simplicialJoinInl (Δ[0] : SSet.{v}) K.op).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) :=
        congrArg ((simplicialJoinInl (Δ[0] : SSet.{v}) K.op).app (op ⦋0⦌))
          (stdSimplex.obj₀Equiv.injective (Fin.eq_zero _))
      exact (congrArg (cOp.app (op ⦋0⦌)) hv0.symm).trans h
    change ULift.up ((opFunctorCompOpFunctorIso.app E.op).inv.app (op ⦋0⦌)
      (cOp.app (op ⦋0⦌) ((simplicialJoinInl (Δ[0] : SSet.{v}) K.op).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0)))) = _
    rw [hpt2]
    rfl
  rw [LocalEquivalences.isIso_nativePrecomposition_iff_representedEdge]
  rw [rightOrthogonal_univ_iff_local] at hRes
  change IsEquivalenceEdge (edgeOfArrowVertex ((qLift ≫ Φ).app (op ⦋0⦌)
    ((simplicialJoinInl (Δ[0] : SSet.{v + 1}) (L.obj K.op)).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0)))) at hRes
  rw [NatTrans.comp_app_apply, hApexPt, hΦ_vertex] at hRes
  exact hRes

set_option backward.isDefEq.respectTransparency false in
/-- Invariance of `IsIso (nativePrecomposition (op x) (edgeOp α))` under isomorphism in `hE`. -/
private theorem isIso_nativePrecomposition_op_of_iso {E : SSet.{v}} [E.Quasicategory]
    [E.op.Quasicategory] (α : (Δ[1] : SSet.{v}) ⟶ E) {x₁ x₂ : E _⦋0⦌}
    (iso : SSet.HomotopyCategory.mk x₁ ≅ SSet.HomotopyCategory.mk x₂)
    (hx₁ : IsIso (LocalEquivalences.nativePrecomposition (SSet.opObjEquiv.symm x₁) (edgeOp α))) :
    IsIso (LocalEquivalences.nativePrecomposition (SSet.opObjEquiv.symm x₂) (edgeOp α)) := by
  let : E.op.op.Quasicategory := quasicategory_op
  let : E.op.op.op.Quasicategory := quasicategory_op
  let L := SSet.uliftFunctor.{v + 1, v}
  let g := edgeOp α
  let fLift : (Δ[1] : SSet.{v + 1}) ⟶ (ihom (L.obj E.op.op.op)).obj spaces.{v} :=
    (uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫ L.map (edgeOp g) ≫ printedYonedaEmbedding E.op.op
  let Φ : L.obj E.op.op.op ⟶ (ihom (Δ[1] : SSet.{v + 1})).obj spaces.{v} :=
    curry ((β_ (Δ[1] : SSet.{v + 1}) (L.obj E.op.op.op)).hom ≫ uncurry fLift)
  have hΦ_vertex (z : E.op _⦋0⦌) :
      edgeOfArrowVertex (Φ.app (op ⦋0⦌) (printedYonedaEvaluationVertex (SSet.opObjEquiv.symm z))) =
        LocalEquivalences.representedEdge z g := by
    let x := printedYonedaEvaluationVertex (SSet.opObjEquiv.symm z)
    have hRep : LocalEquivalences.representedEdge z g = fLift ≫ evalAtVertex x spaces.{v} := by
      rw [LocalEquivalences.representedEdge_enrichedAction, ← printedYonedaEmbedding_evaluation]
      simp only [fLift, x, Category.assoc]
      rfl
    rw [hRep, comp_evalAtVertex]
    have h1 : SSet.yonedaEquiv.symm (Φ.app (op ⦋0⦌) x) = SSet.const x ≫ Φ := by
      rw [SSet.const_comp, SSet.yonedaEquiv_symm_zero]
    have h2 : uncurry (SSet.yonedaEquiv.symm (Φ.app (op ⦋0⦌) x)) =
        fst (Δ[1] : SSet.{v + 1}) Δ[0] ≫ edgeOfArrowVertex (Φ.app (op ⦋0⦌) x) := by
      have h := uncurry_functionSpaceDiagramPoint (edgeOfArrowVertex (Φ.app (op ⦋0⦌) x))
        (Δ[0] : SSet.{v + 1})
      rw [show (SSet.const (X := (Δ[0] : SSet.{v + 1})) (stdSimplex.obj₀Equiv.symm 0)) = 𝟙 _ from
        stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp] at h
      have heq : functionSpaceDiagramPoint (edgeOfArrowVertex (Φ.app (op ⦋0⦌) x)) =
          SSet.yonedaEquiv.symm (Φ.app (op ⦋0⦌) x) := by
        change SSet.yonedaEquiv.symm (arrowVertex (edgeOfArrowVertex (Φ.app (op ⦋0⦌) x))) = _
        rw [arrowVertex_edgeOfArrowVertex]
      rwa [heq] at h
    have h3 : lift (𝟙 (Δ[1] : SSet.{v + 1})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
        uncurry (SSet.yonedaEquiv.symm (Φ.app (op ⦋0⦌) x)) =
        edgeOfArrowVertex (Φ.app (op ⦋0⦌) x) := by
      rw [h2, ← Category.assoc, CartesianMonoidalCategory.lift_fst, Category.id_comp]
    rw [← h3, h1, uncurry_natural_left]
    dsimp only [Φ]
    rw [uncurry_curry, ← Category.assoc, ← Category.assoc]
    congr 1
  -- Carry `iso` along `op`, `(opFunctorCompOpFunctorIso.app E.op).inv`, `L`, and `Φ`.
  obtain ⟨β, hβ⟩ := exists_edge_of_homotopyCategory_hom iso.hom
  let s : (Δ[1] : SSet.{v}) ⟶ E := SSet.yonedaEquiv.symm β.edge
  have hsEquiv : IsEquivalenceEdge s := by
    change IsIso (SSet.HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv s)))
    have heq : (Edge.mk' (SSet.yonedaEquiv s)).edge = β.edge := Equiv.apply_symm_apply _ _
    have : IsIso (SSet.HomotopyCategory.homMk β) := hβ.symm ▸ Iso.isIso_hom iso
    exact isIso_homMk_of_edge_eq β (Edge.mk' (SSet.yonedaEquiv s)) heq.symm inferInstance
  have hsOpEquiv : IsEquivalenceEdge (edgeOp s) := (isEquivalenceEdge_op_iff).2 hsEquiv
  let sLift : (Δ[1] : SSet.{v + 1}) ⟶ L.obj E.op.op.op :=
    (uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫ L.map (edgeOp s ≫ (opFunctorCompOpFunctorIso.app E.op).inv)
  let : (L.obj E.op.op.op).Quasicategory := (quasicategory_ulift_iff E.op.op.op).2 inferInstance
  let : ((opFunctor ⋙ opFunctor).obj E.op).Quasicategory := quasicategory_op
  have hEquivComp {X Y : SSet.{v}} [X.Quasicategory] [Y.Quasicategory]
      {f : (Δ[1] : SSet.{v}) ⟶ X} (hf : IsEquivalenceEdge f) (F : X ⟶ Y) :
      IsEquivalenceEdge (f ≫ F) := by
    let : IsIso (SSet.HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv f))) := hf
    have hMap : IsIso (SSet.HomotopyCategory.homMk ((Edge.mk' (SSet.yonedaEquiv f)).map F)) := by
      rw [← SSet.mapHomotopyCategory_map_homMk]
      exact Functor.map_isIso (SSet.mapHomotopyCategory F) _
    have heq : ((Edge.mk' (SSet.yonedaEquiv f)).map F).edge =
        (Edge.mk' (SSet.yonedaEquiv (f ≫ F))).edge := (SSet.yonedaEquiv_comp f F).symm
    exact isIso_homMk_of_edge_eq _ _ heq hMap
  have hUliftNat {k₁ k₂ : SimplexCategory} (φ : k₁ ⟶ k₂) :
      stdSimplex.map φ ≫ (uliftStdIso.{v, v + 1} k₂).inv =
        (uliftStdIso.{v, v + 1} k₁).inv ≫ L.map (stdSimplex.map φ) := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro σ; rfl
  have hsLiftEquiv : IsEquivalenceEdge (sLift ≫ Φ) := by
    have h1 : IsEquivalenceEdge (edgeOp s ≫ (opFunctorCompOpFunctorIso.app E.op).inv) :=
      hEquivComp hsOpEquiv _
    have h2 : IsEquivalenceEdge sLift := by
      let f0 : (Δ[1] : SSet.{v}) ⟶ E.op.op.op := edgeOp s ≫ (opFunctorCompOpFunctorIso.app E.op).inv
      let : IsIso (SSet.HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv f0))) := h1
      obtain ⟨r, hr1, hr2⟩ := this
      obtain ⟨γ, hγ⟩ := exists_edge_of_homotopyCategory_hom r
      obtain ⟨cs1⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq
        ((hγ ▸ hr1).trans (SSet.HomotopyCategory.homMk_id _).symm)
      obtain ⟨cs2⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq
        ((hγ ▸ hr2).trans (SSet.HomotopyCategory.homMk_id _).symm)
      -- Lift the two composition triangles via `uliftStdIso` + `L.map`.
      let liftMap (k : ℕ) (m : (Δ[k] : SSet.{v}) ⟶ E.op.op.op) :
          (Δ[k] : SSet.{v + 1}) ⟶ L.obj E.op.op.op :=
        (uliftStdIso.{v, v + 1} ⦋k⦌).inv ≫ L.map m
      have hLiftδ {k : ℕ} (j : Fin (k + 2)) (m : (Δ[k + 1] : SSet.{v}) ⟶ E.op.op.op) :
          stdSimplex.δ j ≫ liftMap (k + 1) m = liftMap k (stdSimplex.δ j ≫ m) := by
        dsimp only [liftMap]
        rw [← Category.assoc]
        change (stdSimplex.map (SimplexCategory.δ j) ≫ (uliftStdIso.{v, v + 1} ⦋k + 1⦌).inv) ≫ _ = _
        rw [hUliftNat (SimplexCategory.δ j), Category.assoc, ← Functor.map_comp]
        rfl
      have hLiftδ₁ (j : Fin 2) (f : (Δ[1] : SSet.{v}) ⟶ E.op.op.op) :
          stdSimplex.δ j ≫ liftMap 1 f = liftMap 0 (stdSimplex.δ j ≫ f) := hLiftδ j f
      have hLiftδ₂ (j : Fin 3) (f : (Δ[2] : SSet.{v}) ⟶ E.op.op.op) :
          stdSimplex.δ j ≫ liftMap 2 f = liftMap 1 (stdSimplex.δ j ≫ f) := hLiftδ j f
      have hConstOne {X : SSet.{v + 1}} (x : X _⦋0⦌) :
          SSet.yonedaEquiv (SSet.const x : (Δ[1] : SSet.{v + 1}) ⟶ X) = (Edge.id x).edge := by
        change X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x =
          X.map (SimplexCategory.σ (0 : Fin 1)).op x
        exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ ↦ X.map φ.op x) (by decide)
      have hConstOneV {X : SSet.{v}} (x : X _⦋0⦌) :
          SSet.yonedaEquiv (SSet.const x : (Δ[1] : SSet.{v}) ⟶ X) = (Edge.id x).edge := by
        change X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x =
          X.map (SimplexCategory.σ (0 : Fin 1)).op x
        exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ ↦ X.map φ.op x) (by decide)
      have hLiftId (x : E.op.op.op _⦋0⦌) :
          SSet.yonedaEquiv (liftMap 1 (SSet.const x)) = (Edge.id (ULift.up x : (L.obj E.op.op.op) _⦋0⦌)).edge := by
        apply SSet.yonedaEquiv.symm.injective
        rw [Equiv.symm_apply_apply]
        have hidEdge : SSet.yonedaEquiv.symm (Edge.id (ULift.up x : (L.obj E.op.op.op) _⦋0⦌)).edge =
            (SSet.const (ULift.up x : (L.obj E.op.op.op) _⦋0⦌) : (Δ[1] : SSet.{v + 1}) ⟶ L.obj E.op.op.op) := by
          apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply, hConstOne]
        rw [hidEdge]
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro σ; rfl
      let eLift := Edge.mk' (SSet.yonedaEquiv sLift)
      let gLift := Edge.mk' (SSet.yonedaEquiv (liftMap 1 (SSet.yonedaEquiv.symm γ.edge)))
      have hgSrc : (L.obj E.op.op.op).δ 1 (SSet.yonedaEquiv (liftMap 1 (SSet.yonedaEquiv.symm γ.edge))) =
          (L.obj E.op.op.op).δ 0 (SSet.yonedaEquiv sLift) := by
        have hL := (stdSimplex.yonedaEquiv_δ_comp (liftMap 1 (SSet.yonedaEquiv.symm γ.edge)) (1 : Fin 2)).symm
        have hR := (stdSimplex.yonedaEquiv_δ_comp sLift (0 : Fin 2)).symm
        rw [hL, hR]
        dsimp only [sLift]
        change SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ liftMap 1 (SSet.yonedaEquiv.symm γ.edge)) =
          SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ liftMap 1 f0)
        rw [hLiftδ₁ 1, hLiftδ₁ 0]
        erw [γ.δ_one_yonedaEquiv_symm]
        have h0 : stdSimplex.δ (0 : Fin 2) ≫ f0 = SSet.const (E.op.op.op.δ 0 (SSet.yonedaEquiv f0)) := by
          apply SSet.yonedaEquiv.injective
          rw [stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_const]
        rw [h0, SSet.yonedaEquiv_symm_zero]; rfl
      have hgTgt : (L.obj E.op.op.op).δ 0 (SSet.yonedaEquiv (liftMap 1 (SSet.yonedaEquiv.symm γ.edge))) =
          (L.obj E.op.op.op).δ 1 (SSet.yonedaEquiv sLift) := by
        have hL := (stdSimplex.yonedaEquiv_δ_comp (liftMap 1 (SSet.yonedaEquiv.symm γ.edge)) (0 : Fin 2)).symm
        have hR := (stdSimplex.yonedaEquiv_δ_comp sLift (1 : Fin 2)).symm
        rw [hL, hR]
        dsimp only [sLift]
        change SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ liftMap 1 (SSet.yonedaEquiv.symm γ.edge)) =
          SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ liftMap 1 f0)
        rw [hLiftδ₁ 0, hLiftδ₁ 1]
        erw [γ.δ_zero_yonedaEquiv_symm]
        have h1' : stdSimplex.δ (1 : Fin 2) ≫ f0 = SSet.const (E.op.op.op.δ 1 (SSet.yonedaEquiv f0)) := by
          apply SSet.yonedaEquiv.injective
          rw [stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_const]
        rw [h1', SSet.yonedaEquiv_symm_zero]; rfl
      have hComp1 : SSet.HomotopyCategory.homMk eLift ≫
          SSet.HomotopyCategory.homMk (gLift.ofEq hgSrc hgTgt) = 𝟙 _ := by
        rw [← SSet.HomotopyCategory.homMk_id]
        refine SSet.HomotopyCategory.homMk_comp_homMk
          (Edge.CompStruct.mk (SSet.yonedaEquiv (liftMap 2 (SSet.yonedaEquiv.symm cs1.simplex)))
            ?_ ?_ ?_)
        · rw [← stdSimplex.yonedaEquiv_δ_comp, hLiftδ₂ 2]
          erw [cs1.δ_two_yonedaEquiv_symm]
          exact congrArg SSet.yonedaEquiv (congrArg (liftMap 1) (Equiv.symm_apply_apply _ f0))
        · rw [← stdSimplex.yonedaEquiv_δ_comp, hLiftδ₂ 0]
          erw [cs1.δ_zero_yonedaEquiv_symm]; rfl
        · rw [← stdSimplex.yonedaEquiv_δ_comp, hLiftδ₂ 1]
          erw [cs1.δ_one_yonedaEquiv_symm]
          have hid : SSet.yonedaEquiv.symm (Edge.id (E.op.op.op.δ 1 (SSet.yonedaEquiv f0))).edge =
              SSet.const (E.op.op.op.δ 1 (SSet.yonedaEquiv f0)) := by
            apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply, hConstOneV]
          rw [hid, hLiftId]
          congr 1
      have hComp2 : SSet.HomotopyCategory.homMk (gLift.ofEq hgSrc hgTgt) ≫
          SSet.HomotopyCategory.homMk eLift = 𝟙 _ := by
        rw [← SSet.HomotopyCategory.homMk_id]
        refine SSet.HomotopyCategory.homMk_comp_homMk
          (Edge.CompStruct.mk (SSet.yonedaEquiv (liftMap 2 (SSet.yonedaEquiv.symm cs2.simplex)))
            ?_ ?_ ?_)
        · rw [← stdSimplex.yonedaEquiv_δ_comp, hLiftδ₂ 2]
          erw [cs2.δ_two_yonedaEquiv_symm]; rfl
        · rw [← stdSimplex.yonedaEquiv_δ_comp, hLiftδ₂ 0]
          erw [cs2.δ_zero_yonedaEquiv_symm]
          exact congrArg SSet.yonedaEquiv (congrArg (liftMap 1) (Equiv.symm_apply_apply _ f0))
        · rw [← stdSimplex.yonedaEquiv_δ_comp, hLiftδ₂ 1]
          erw [cs2.δ_one_yonedaEquiv_symm]
          have hid : SSet.yonedaEquiv.symm (Edge.id (E.op.op.op.δ 0 (SSet.yonedaEquiv f0))).edge =
              SSet.const (E.op.op.op.δ 0 (SSet.yonedaEquiv f0)) := by
            apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply, hConstOneV]
          rw [hid, hLiftId]
          congr 1
      exact ⟨⟨SSet.HomotopyCategory.homMk (gLift.ofEq hgSrc hgTgt), hComp1, hComp2⟩⟩
    let : ((ihom (Δ[1] : SSet.{v + 1})).obj spaces.{v}).Quasicategory := quasicategory_ihom _ _
    let : IsIso (SSet.HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv sLift))) := h2
    have hMap : IsIso (SSet.HomotopyCategory.homMk ((Edge.mk' (SSet.yonedaEquiv sLift)).map Φ)) := by
      rw [← SSet.mapHomotopyCategory_map_homMk]
      exact Functor.map_isIso (SSet.mapHomotopyCategory Φ) _
    have heq : ((Edge.mk' (SSet.yonedaEquiv sLift)).map Φ).edge =
        (Edge.mk' (SSet.yonedaEquiv (sLift ≫ Φ))).edge := (SSet.yonedaEquiv_comp sLift Φ).symm
    exact isIso_homMk_of_edge_eq _ _ heq hMap
  let : ((ihom (Δ[1] : SSet.{v + 1})).obj spaces.{v}).Quasicategory := quasicategory_ihom _ _
  have hLiftConst (x : E.op.op.op _⦋0⦌) :
      (uliftStdIso.{v, v + 1} ⦋0⦌).inv ≫ L.map (SSet.const x) = SSet.const (ULift.up x) := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro σ; rfl
  have h1 : stdSimplex.δ (1 : Fin 2) ≫ sLift =
      SSet.const (printedYonedaEvaluationVertex (SSet.opObjEquiv.symm (SSet.opObjEquiv.symm x₂))) := by
    dsimp only [sLift]
    have hrev : SimplexCategory.rev.map (SimplexCategory.δ (1 : Fin 2)) =
        SimplexCategory.δ (0 : Fin 2) := by decide
    have hn : stdSimplex.δ.{v} (1 : Fin 2) ≫ (stdSimplex.opIso.{v} ⦋1⦌).inv =
        (stdSimplex.opIso.{v} ⦋0⦌).inv ≫ opFunctor.map (stdSimplex.δ.{v} (0 : Fin 2)) := by
      have h := stdSimplex_opIso_inv_naturality.{v} (SimplexCategory.δ (1 : Fin 2))
      rw [hrev] at h; exact h
    have h0 : stdSimplex.δ (1 : Fin 2) ≫ edgeOp s = SSet.const (SSet.opObjEquiv.symm x₂) := by
      dsimp only [edgeOp]
      rw [← Category.assoc, hn, Category.assoc, ← Functor.map_comp, β.δ_zero_yonedaEquiv_symm]
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_map_op, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
      rfl
    rw [← Category.assoc]
    change (stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ (uliftStdIso.{v, v + 1} ⦋1⦌).inv) ≫ _ = _
    rw [hUliftNat (SimplexCategory.δ (1 : Fin 2)), Category.assoc,
      ← Functor.map_comp, ← Category.assoc]
    change (uliftStdIso.{v, v + 1} ⦋0⦌).inv ≫ L.map ((stdSimplex.δ (1 : Fin 2) ≫ edgeOp s) ≫ _) = _
    rw [h0, SSet.const_comp, hLiftConst]
    rfl
  have h0 : stdSimplex.δ (0 : Fin 2) ≫ sLift =
      SSet.const (printedYonedaEvaluationVertex (SSet.opObjEquiv.symm (SSet.opObjEquiv.symm x₁))) := by
    dsimp only [sLift]
    have hrev : SimplexCategory.rev.map (SimplexCategory.δ (0 : Fin 2)) =
        SimplexCategory.δ (1 : Fin 2) := by decide
    have hn : stdSimplex.δ.{v} (0 : Fin 2) ≫ (stdSimplex.opIso.{v} ⦋1⦌).inv =
        (stdSimplex.opIso.{v} ⦋0⦌).inv ≫ opFunctor.map (stdSimplex.δ.{v} (1 : Fin 2)) := by
      have h := stdSimplex_opIso_inv_naturality.{v} (SimplexCategory.δ (0 : Fin 2))
      rw [hrev] at h; exact h
    have h0' : stdSimplex.δ (0 : Fin 2) ≫ edgeOp s = SSet.const (SSet.opObjEquiv.symm x₁) := by
      dsimp only [edgeOp]
      rw [← Category.assoc, hn, Category.assoc, ← Functor.map_comp, β.δ_one_yonedaEquiv_symm]
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_map_op, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
      rfl
    rw [← Category.assoc]
    change (stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ (uliftStdIso.{v, v + 1} ⦋1⦌).inv) ≫ _ = _
    rw [hUliftNat (SimplexCategory.δ (0 : Fin 2)), Category.assoc,
      ← Functor.map_comp, ← Category.assoc]
    change (uliftStdIso.{v, v + 1} ⦋0⦌).inv ≫ L.map ((stdSimplex.δ (0 : Fin 2) ≫ edgeOp s) ≫ _) = _
    rw [h0', SSet.const_comp, hLiftConst]
    rfl
  let : IsIso (SSet.HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv (sLift ≫ Φ)))) := hsLiftEquiv
  have hSrc : ((ihom (Δ[1] : SSet.{v + 1})).obj spaces.{v}).δ 1 (SSet.yonedaEquiv (sLift ≫ Φ)) =
      Φ.app (op ⦋0⦌) (printedYonedaEvaluationVertex (SSet.opObjEquiv.symm (SSet.opObjEquiv.symm x₂))) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, h1, SSet.const_comp, SSet.yonedaEquiv_const]
  have hTgt : ((ihom (Δ[1] : SSet.{v + 1})).obj spaces.{v}).δ 0 (SSet.yonedaEquiv (sLift ≫ Φ)) =
      Φ.app (op ⦋0⦌) (printedYonedaEvaluationVertex (SSet.opObjEquiv.symm (SSet.opObjEquiv.symm x₁))) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, h0, SSet.const_comp, SSet.yonedaEquiv_const]
  have hIsoΦ : SSet.HomotopyCategory.mk
      (Φ.app (op ⦋0⦌) (printedYonedaEvaluationVertex (SSet.opObjEquiv.symm (SSet.opObjEquiv.symm x₁)))) ≅
      SSet.HomotopyCategory.mk
      (Φ.app (op ⦋0⦌) (printedYonedaEvaluationVertex (SSet.opObjEquiv.symm (SSet.opObjEquiv.symm x₂)))) :=
    (eqToIso (congrArg SSet.HomotopyCategory.mk hSrc.symm) ≪≫
      asIso (SSet.HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv (sLift ≫ Φ)))) ≪≫
      eqToIso (congrArg SSet.HomotopyCategory.mk hTgt)).symm
  rw [LocalEquivalences.isIso_nativePrecomposition_iff_representedEdge] at hx₁ ⊢
  rw [← hΦ_vertex] at hx₁ ⊢
  exact isEquivalenceEdge_of_arrowIso hIsoΦ hx₁

set_option backward.isDefEq.respectTransparency false in
/-- **Cone-comparison Yoneda test.** Given two cones `c, q : K^▷ ⟶ E` on the same base `p : K ⟶ E`
with `q` a colimit cone, there exists a comparison edge `α : colimitConeApex q ⟶ colimitConeApex c`
such that for every object `z : E _⦋0⦌`, if both `compactTestCone z c` and `compactTestCone z q`
are colimit diagrams, then `α_* : Map_E(z, colimitConeApex q) ⟶ Map_E(z, colimitConeApex c)` is
an equivalence. -/
private theorem exists_comparisonEdge_of_colimitCone {E K : SSet.{v}} [E.Quasicategory]
    [E.op.Quasicategory]
    {p : K ⟶ E} {q c : simplicialRightCone K ⟶ E}
    (hqBase : simplicialRightConeDiagram.app K ≫ q = p)
    (hcBase : simplicialRightConeDiagram.app K ≫ c = p)
    (hq : IsColimitDiagram q) :
    ∃ α : (Δ[1] : SSet.{v}) ⟶ E,
      stdSimplex.δ (1 : Fin 2) ≫ α = SSet.const (colimitConeApex q) ∧
      stdSimplex.δ (0 : Fin 2) ≫ α = SSet.const (colimitConeApex c) ∧
      (IsEquivalenceEdge α → IsColimitDiagram c) ∧
      ∀ z : E _⦋0⦌,
        IsColimitDiagram (compactTestCone z q) →
        IsColimitDiagram (compactTestCone z c) →
        IsIso (LocalEquivalences.nativePrecomposition (SSet.opObjEquiv.symm z) (edgeOp α)) := by
  let uq := (simplicialUndercategoryVertexEquiv p).symm ⟨q, hqBase⟩
  let uc := (simplicialUndercategoryVertexEquiv p).symm ⟨c, hcBase⟩
  have huq : LeanFormalizations.Quasicategories.IsInitial (simplicialUndercategory p) uq :=
    (isInfinityColimit_iff_isColimitDiagram p uq).2 (by simpa [uq] using hq)
  obtain ⟨e, he1, he0⟩ := huq.exists_hom uc
  let eMap : (Δ[1] : SSet.{v}) ⟶ simplicialUndercategory p := SSet.yonedaEquiv.symm e
  let H : simplicialJoin K (Δ[1] : SSet.{v}) ⟶ E := (simplicialUndercategoryHomEquiv p Δ[1] eMap).val
  let α : (Δ[1] : SSet.{v}) ⟶ E := simplicialJoinInr K Δ[1] ≫ H
  have hH_base : simplicialJoinInl K Δ[1] ≫ H = p :=
    (simplicialUndercategoryHomEquiv p Δ[1] eMap).property
  have hH_face (i : Fin 2) (u : (simplicialUndercategory p) _⦋0⦌)
      (hface : (simplicialUndercategory p).δ i e = u) :
      simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ i) ≫ H =
        (simplicialUndercategoryVertexEquiv p u).val := by
    have h1 : stdSimplex.δ i ≫ eMap = SSet.yonedaEquiv.symm u := by
      rw [← hface, stdSimplex.δ_comp_yonedaEquiv_symm]
    rw [← simplicialUndercategoryHomEquiv_naturality, h1, ← simplicialUndercategoryVertexEquiv_apply_val]
  have hH_1 : simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ H = q := by
    rw [hH_face 1 uq he1]; exact congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hH_0 : simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (0 : Fin 2)) ≫ H = c := by
    rw [hH_face 0 uc he0]; exact congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hα1 : stdSimplex.δ (1 : Fin 2) ≫ α = SSet.const (colimitConeApex q) := by
    dsimp only [α]
    rw [← Category.assoc, ← simplicialJoinInr_naturality (𝟙 K) (stdSimplex.δ (1 : Fin 2)),
      Category.assoc, hH_1]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    rfl
  have hα0 : stdSimplex.δ (0 : Fin 2) ≫ α = SSet.const (colimitConeApex c) := by
    dsimp only [α]
    rw [← Category.assoc, ← simplicialJoinInr_naturality (𝟙 K) (stdSimplex.δ (0 : Fin 2)),
      Category.assoc, hH_0]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    rfl
  have hColOfEquiv : IsEquivalenceEdge α → IsColimitDiagram c := by
    intro hα
    let : (simplicialUndercategory p).Quasicategory := quasicategory_simplicialUndercategory p
    have hαEq : eMap ≫ simplicialUndercategoryProjection p = α :=
      simplicialUndercategoryProjection_homEquiv p eMap
    have hMapIso : IsIso (SSet.HomotopyCategory.homMk
        ((Edge.mk' e).map (simplicialUndercategoryProjection p))) := by
      have heq : ((Edge.mk' e).map (simplicialUndercategoryProjection p)).edge =
          (Edge.mk' (SSet.yonedaEquiv α)).edge := by
        rw [← hαEq, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl
      exact isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv α)) _ heq.symm hα
    have heIso : IsIso (SSet.HomotopyCategory.homMk (Edge.mk' e)) :=
      isIso_homMk_of_isLeftFibration (simplicialUndercategoryProjection p)
        (isLeftFibration_simplicialUndercategoryProjection p) (Edge.mk' e) hMapIso
    have hIsoU : SSet.HomotopyCategory.mk uq ≅ SSet.HomotopyCategory.mk uc :=
      eqToIso (congrArg SSet.HomotopyCategory.mk he1.symm) ≪≫
        asIso (SSet.HomotopyCategory.homMk (Edge.mk' e)) ≪≫
        eqToIso (congrArg SSet.HomotopyCategory.mk he0)
    have huqH : SimplicialMap.IsHInitial uq := (isInfinityColimit_iff_isHInitial p uq).1 huq
    have hucH : SimplicialMap.IsHInitial uc :=
      (SimplicialMap.isHInitial_iff_of_homotopyCategoryIso hIsoU).1 huqH
    have hucCol := (isInfinityColimit_iff_isColimitDiagram p uc).1
      ((isInfinityColimit_iff_isHInitial p uc).2 hucH)
    simpa [uc] using hucCol
  refine ⟨α, hα1, hα0, hColOfEquiv, fun z hzq hzc ↦ ?_⟩
  let pz := pointUnderProj z
  have hpz : leftFibrations pz :=
    (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _)
  let : simplicialGeometricWeakEquivalences.{v}.HasTwoOutOfThreeProperty := by
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  -- Define the morphisms in `Over E` for the 10-step 2-out-of-3 argument.
  let mK : Over.mk p ⟶ Over.mk H := Over.homMk (simplicialJoinInl K Δ[1]) hH_base
  let m0 : Over.mk q ⟶ Over.mk H :=
    Over.homMk (simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (1 : Fin 2))) hH_1
  let m1 : Over.mk c ⟶ Over.mk H :=
    Over.homMk (simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (0 : Fin 2))) hH_0
  let i0 : Over.mk p ⟶ Over.mk q := Over.homMk (simplicialRightConeDiagram.app K) hqBase
  let i1 : Over.mk p ⟶ Over.mk c := Over.homMk (simplicialRightConeDiagram.app K) hcBase
  let pt0_q : Over.mk (stdSimplex.δ (1 : Fin 2) ≫ α) ⟶ Over.mk q :=
    Over.homMk (simplicialRightConePoint.app K) (by
      change simplicialJoinInr K Δ[0] ≫ q = stdSimplex.δ (1 : Fin 2) ≫ α
      rw [← hH_1, ← Category.assoc, simplicialJoinInr_naturality, Category.assoc])
  let pt1_c : Over.mk (stdSimplex.δ (0 : Fin 2) ≫ α) ⟶ Over.mk c :=
    Over.homMk (simplicialRightConePoint.app K) (by
      change simplicialJoinInr K Δ[0] ≫ c = stdSimplex.δ (0 : Fin 2) ≫ α
      rw [← hH_0, ← Category.assoc, simplicialJoinInr_naturality, Category.assoc])
  let d1_H : Over.mk α ⟶ Over.mk H := Over.homMk (simplicialJoinInr K Δ[1]) rfl
  let pt0_d1 : Over.mk (stdSimplex.δ (1 : Fin 2) ≫ α) ⟶ Over.mk α :=
    Over.homMk (stdSimplex.δ (1 : Fin 2)) rfl
  let pt1_d1 : Over.mk (stdSimplex.δ (0 : Fin 2) ≫ α) ⟶ Over.mk α :=
    Over.homMk (stdSimplex.δ (0 : Fin 2)) rfl
  -- Step 1 & 2: base inclusions into `q` and `c` are geometric equivalences under `Over.pullback pz`.
  have hi0 : simplicialGeometricWeakEquivalences (((Over.pullback pz).map i0).left) := by
    let e0 : Over.mk p ≅ Over.mk (simplicialRightConeDiagram.app K ≫ q) :=
      Over.isoMk (Iso.refl K) ((Category.id_comp _).trans hqBase)
    let inc0 : Over.mk (simplicialRightConeDiagram.app K ≫ q) ⟶ Over.mk q :=
      Over.homMk (simplicialRightConeDiagram.app K) rfl
    have hEq : e0.hom ≫ inc0 = i0 := Over.OverMorphism.ext (Category.id_comp _)
    rw [← hEq, Functor.map_comp, Over.comp_left,
      simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso]
    exact (geometric_rightConePullbackBaseInclusion_iff pz q).1
      ((isColimitDiagram_compactTestCone_iff z q).1 hzq)
  have hi1 : simplicialGeometricWeakEquivalences (((Over.pullback pz).map i1).left) := by
    let e1 : Over.mk p ≅ Over.mk (simplicialRightConeDiagram.app K ≫ c) :=
      Over.isoMk (Iso.refl K) ((Category.id_comp _).trans hcBase)
    let inc1 : Over.mk (simplicialRightConeDiagram.app K ≫ c) ⟶ Over.mk c :=
      Over.homMk (simplicialRightConeDiagram.app K) rfl
    have hEq : e1.hom ≫ inc1 = i1 := Over.OverMorphism.ext (Category.id_comp _)
    rw [← hEq, Functor.map_comp, Over.comp_left,
      simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso]
    exact (geometric_rightConePullbackBaseInclusion_iff pz c).1
      ((isColimitDiagram_compactTestCone_iff z c).1 hzc)
  -- Cofinal inclusions: `pt0_q`, `pt1_c`, `pt1_d1`, and `pt1_c ≫ m1 = pt1_d1 ≫ d1_H`!
  have hpt0_q : simplicialGeometricWeakEquivalences (((Over.pullback pz).map pt0_q).left) :=
    geometric_pullbackMap_of_cofinal pz hpz pt0_q
      (isCofinal_of_isRightAnodyne (isRightAnodyne_simplicialRightConePoint K))
  have hpt1_c : simplicialGeometricWeakEquivalences (((Over.pullback pz).map pt1_c).left) :=
    geometric_pullbackMap_of_cofinal pz hpz pt1_c
      (isCofinal_of_isRightAnodyne (isRightAnodyne_simplicialRightConePoint K))
  have hδ0_ra : IsRightAnodyne (stdSimplex.δ.{v} (0 : Fin 2)) := by
    apply (isRightAnodyne_iff_rightAnodyneExtensions _).2
    have hIso : (HigherToposTheory.simplicialJoinStdIso.{v} 0 0).hom ≫ 𝟙 Δ[1] =
        (HigherToposTheory.simplicialJoinStdIso.{v} 0 0).hom := Category.comp_id _
    have hEq : stdSimplex.δ.{v} (0 : Fin 2) =
        simplicialRightConePoint.app (Δ[0] : SSet.{v}) ≫
          (HigherToposTheory.simplicialJoinStdIso.{v} 0 0).hom := by
      change stdSimplex.δ (0 : Fin 2) =
        simplicialJoinInr Δ[0] Δ[0] ≫ (HigherToposTheory.simplicialJoinStdIso.{v} 0 0).hom
      rw [HigherToposTheory.simplicialJoinStdIso_inr]
      exact congrArg stdSimplex.map (by decide)
    rw [hEq]
    exact rightFibrations.llp.comp_mem _ _
      ((isRightAnodyne_iff_rightAnodyneExtensions _).1 (isRightAnodyne_simplicialRightConePoint Δ[0]))
      (rightFibrations.llp.of_isIso _)
  have hpt1_d1 : simplicialGeometricWeakEquivalences (((Over.pullback pz).map pt1_d1).left) :=
    geometric_pullbackMap_of_cofinal pz hpz pt1_d1 (isCofinal_of_isRightAnodyne hδ0_ra)
  have hpt1_H : simplicialGeometricWeakEquivalences (((Over.pullback pz).map (pt1_d1 ≫ d1_H)).left) := by
    apply geometric_pullbackMap_of_cofinal pz hpz (pt1_d1 ≫ d1_H)
    apply isCofinal_of_isRightAnodyne
    let eH : simplicialJoin (simplicialJoin K (Δ[0] : SSet.{v})) Δ[0] ≅
        simplicialJoin K (Δ[1] : SSet.{v}) :=
      simplicialJoinAssociator K Δ[0] Δ[0] ≪≫
        simplicialJoinBifunctor.mapIso ((Iso.refl K).prod (HigherToposTheory.simplicialJoinStdIso.{v} 0 0))
    have hEq : (pt1_d1 ≫ d1_H).left =
        simplicialRightConePoint.app (simplicialJoin K (Δ[0] : SSet.{v})) ≫ eH.hom := by
      change stdSimplex.δ (0 : Fin 2) ≫ simplicialJoinInr K Δ[1] =
        simplicialJoinInr (simplicialJoin K Δ[0]) Δ[0] ≫
          (simplicialJoinAssociator K Δ[0] Δ[0]).hom ≫
          simplicialJoinBifunctor.map (𝟙 K ×ₘ (HigherToposTheory.simplicialJoinStdIso.{v} 0 0).hom)
      have h1 : simplicialJoinInr (simplicialJoin K (Δ[0] : SSet.{v})) Δ[0] ≫
          (simplicialJoinAssociator K Δ[0] Δ[0]).hom =
          simplicialJoinInr Δ[0] Δ[0] ≫ simplicialJoinInr K (simplicialJoin Δ[0] Δ[0]) := by
        have h := simplicialJoinMapInr_comp_associator K (Δ[0] : SSet.{v}) Δ[0]
        have h' := congrArg (simplicialJoinInr (Δ[0] : SSet.{v}) Δ[0] ≫ ·) h
        erw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp] at h'
        exact h'
      rw [← Category.assoc, h1, Category.assoc, simplicialJoinInr_naturality, ← Category.assoc,
        HigherToposTheory.simplicialJoinStdIso_inr]
      congr 1
      exact congrArg stdSimplex.map (by decide)
    apply (isRightAnodyne_iff_rightAnodyneExtensions _).2
    rw [hEq]
    exact rightFibrations.llp.comp_mem _ _
      ((isRightAnodyne_iff_rightAnodyneExtensions _).1
        (isRightAnodyne_simplicialRightConePoint (simplicialJoin K Δ[0])))
      (rightFibrations.llp.of_isIso eH.hom)
  -- Commutativity relations in `Over E`.
  have hm0_comp : i0 ≫ m0 = mK := by
    apply Over.OverMorphism.ext
    change simplicialJoinInl K Δ[0] ≫ simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (1 : Fin 2)) =
      simplicialJoinInl K Δ[1]
    rw [simplicialJoinInl_naturality, Category.id_comp]
  have hm1_comp : i1 ≫ m1 = mK := by
    apply Over.OverMorphism.ext
    change simplicialJoinInl K Δ[0] ≫ simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (0 : Fin 2)) =
      simplicialJoinInl K Δ[1]
    rw [simplicialJoinInl_naturality, Category.id_comp]
  have hpt0_comp : pt0_q ≫ m0 = pt0_d1 ≫ d1_H := by
    apply Over.OverMorphism.ext
    change simplicialJoinInr K Δ[0] ≫ simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (1 : Fin 2)) =
      stdSimplex.δ (1 : Fin 2) ≫ simplicialJoinInr K Δ[1]
    exact simplicialJoinInr_naturality (𝟙 K) (stdSimplex.δ (1 : Fin 2))
  have hpt1_comp : pt1_c ≫ m1 = pt1_d1 ≫ d1_H := by
    apply Over.OverMorphism.ext
    change simplicialJoinInr K Δ[0] ≫ simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (0 : Fin 2)) =
      stdSimplex.δ (0 : Fin 2) ≫ simplicialJoinInr K Δ[1]
    exact simplicialJoinInr_naturality (𝟙 K) (stdSimplex.δ (0 : Fin 2))
  -- 2-out-of-3 chain!
  have hm1 : simplicialGeometricWeakEquivalences (((Over.pullback pz).map m1).left) := by
    apply (simplicialGeometricWeakEquivalences.precomp_iff _ _ hpt1_c).1
    rw [← Over.comp_left, ← Functor.map_comp, hpt1_comp]
    exact hpt1_H
  have hmK : simplicialGeometricWeakEquivalences (((Over.pullback pz).map mK).left) := by
    rw [← hm1_comp, Functor.map_comp, Over.comp_left]
    exact simplicialGeometricWeakEquivalences.comp_mem _ _ hi1 hm1
  have hm0 : simplicialGeometricWeakEquivalences (((Over.pullback pz).map m0).left) := by
    apply (simplicialGeometricWeakEquivalences.precomp_iff _ _ hi0).1
    rw [← Over.comp_left, ← Functor.map_comp, hm0_comp]
    exact hmK
  have hpt0_H : simplicialGeometricWeakEquivalences (((Over.pullback pz).map (pt0_d1 ≫ d1_H)).left) := by
    rw [← hpt0_comp, Functor.map_comp, Over.comp_left]
    exact simplicialGeometricWeakEquivalences.comp_mem _ _ hpt0_q hm0
  have hd1_H : simplicialGeometricWeakEquivalences (((Over.pullback pz).map d1_H).left) := by
    apply (simplicialGeometricWeakEquivalences.precomp_iff _ _ hpt1_d1).1
    rw [← Over.comp_left, ← Functor.map_comp]
    exact hpt1_H
  have hpt0_d1 : simplicialGeometricWeakEquivalences (((Over.pullback pz).map pt0_d1).left) := by
    apply (simplicialGeometricWeakEquivalences.postcomp_iff _ _ hd1_H).1
    rw [← Over.comp_left, ← Functor.map_comp]
    exact hpt0_H
  -- Translate `hpt0_d1` to `E.op` and `IsIso (nativePrecomposition (op z) (edgeOp α))`.
  let : E.op.Quasicategory := quasicategory_op
  let p0 : (Δ[0] : SSet.{v}) ⟶ E := SSet.const z
  let pOp := leftJoinExtensionsProjection (SSet.const (SSet.opObjEquiv.symm z) : (Δ[0] : SSet.{v}) ⟶ E.op)
  have hpOp : rightFibrations pOp := rightFibrations_leftJoinExtensionsProjection _
  let k0 := (stdSimplex.opIso.{v} ⦋0⦌).inv
  have hk0 : k0 ≫ opFunctor.map p0 = SSet.const (SSet.opObjEquiv.symm z) := by
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_map_op, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const]
  have := isIso_leftJoinExtensionsRestrict k0 (opFunctor.map p0)
  let eSlice : (simplicialUndercategory p0).op ≅
      leftJoinExtensions (SSet.const (SSet.opObjEquiv.symm z) : (Δ[0] : SSet.{v}) ⟶ E.op) :=
    simplicialUndercategoryOpIso p0 ≪≫ simplicialOvercategoryIsoShared (opFunctor.map p0) ≪≫
      asIso (leftJoinExtensionsRestrict k0 (opFunctor.map p0)) ≪≫
      eqToIso (congrArg leftJoinExtensions hk0)
  have ht : eqToHom (congrArg leftJoinExtensions hk0) ≫ pOp =
      leftJoinExtensionsProjection (k0 ≫ opFunctor.map p0) := by
    have hgen {f g : (Δ[0] : SSet.{v}) ⟶ E.op} (h : f = g) :
        eqToHom (congrArg leftJoinExtensions h) ≫ leftJoinExtensionsProjection g =
          leftJoinExtensionsProjection f := by
      subst h; simp
    exact hgen hk0
  have heSlice : eSlice.hom ≫ pOp = opFunctor.map pz := by
    simp only [eSlice, Iso.trans_hom, asIso_hom, eqToIso.hom, Category.assoc, ht]
    rw [leftJoinExtensionsRestrict_projection, simplicialOvercategoryIsoShared_projection]
    rw [simplicialUndercategoryOpIso, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Category.assoc,
      Category.assoc, ← simplicialOvercategoryIsoShared_projection (opFunctor.map p0),
      Iso.inv_hom_id_assoc, joinExtensionsOpIso_projection]
    change opFunctor.map (simplicialUndercategoryIsoShared p0).hom ≫
      opFunctor.map (joinExtensionsProjection p0) = _
    rw [← opFunctor.map_comp, simplicialUndercategoryIsoShared_projection]
    rfl
  -- Compare `opFunctor.map (((Over.pullback pz).map pt0_d1).left)` with
  -- `edgeVertexFiberInclusion pOp (edgeOp α) 0`.
  have hOpGeom : simplicialGeometricWeakEquivalences
      (opFunctor.map (((Over.pullback pz).map pt0_d1).left)) :=
    (simplicialGeometricWeakEquivalences_opFunctor_map_iff _).2 hpt0_d1
  have hδ : stdSimplex.δ (0 : Fin 2) ≫ (stdSimplex.opIso.{v} ⦋1⦌).inv =
      (stdSimplex.opIso.{v} ⦋0⦌).inv ≫ opFunctor.map (stdSimplex.δ (1 : Fin 2)) := by
    have hrev : SimplexCategory.rev.map (SimplexCategory.δ (0 : Fin 2)) =
        SimplexCategory.δ (1 : Fin 2) := by decide
    have hn := stdSimplex_opIso_inv_naturality.{v} (SimplexCategory.δ (0 : Fin 2))
    rw [hrev] at hn
    exact hn
  have hEdge0 : stdSimplex.δ (0 : Fin 2) ≫ edgeOp α =
      (stdSimplex.opIso.{v} ⦋0⦌).inv ≫ opFunctor.map (stdSimplex.δ (1 : Fin 2) ≫ α) := by
    dsimp only [edgeOp]
    rw [← Category.assoc, hδ, Category.assoc, ← Functor.map_comp]
  -- Cleanly build the arrow isomorphism between `edgeVertexFiberInclusion pOp (edgeOp α) 0` and
  -- `opFunctor.map (((Over.pullback pz).map pt0_d1).left)` using `IsPullback.isoIsPullback`.
  have hIso1 : IsPullback (pullback.snd pOp (edgeOp α) ≫ (stdSimplex.opIso.{v} ⦋1⦌).inv)
      (pullback.fst pOp (edgeOp α) ≫ eSlice.inv) (opFunctor.map α) (opFunctor.map pz) := by
    refine IsPullback.mk' ?_ ?_ ?_
    · rw [Category.assoc, Category.assoc, ← heSlice, Iso.inv_hom_id_assoc]
      exact (pullback.condition (f := pOp) (g := edgeOp α)).symm
    · intro T f g h1 h2
      apply pullback.hom_ext
      · apply (cancel_mono eSlice.inv).1; rw [Category.assoc, Category.assoc]; exact h2
      · apply (cancel_mono (stdSimplex.opIso.{v} ⦋1⦌).inv).1; rw [Category.assoc, Category.assoc]; exact h1
    · intro T f g hfg
      refine ⟨pullback.lift (g ≫ eSlice.hom) (f ≫ (stdSimplex.opIso.{v} ⦋1⦌).hom) ?_, ?_, ?_⟩
      · rw [Category.assoc, heSlice, Category.assoc]
        dsimp only [edgeOp]
        rw [Iso.hom_inv_id_assoc, hfg]
      · rw [← Category.assoc, pullback.lift_snd, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      · rw [← Category.assoc, pullback.lift_fst, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hIso0 : IsPullback (pullback.snd pOp (stdSimplex.δ (0 : Fin 2) ≫ edgeOp α) ≫
        (stdSimplex.opIso.{v} ⦋0⦌).inv)
      (pullback.fst pOp (stdSimplex.δ (0 : Fin 2) ≫ edgeOp α) ≫ eSlice.inv)
      (opFunctor.map (stdSimplex.δ (1 : Fin 2) ≫ α)) (opFunctor.map pz) := by
    refine IsPullback.mk' ?_ ?_ ?_
    · rw [Category.assoc, Category.assoc, ← heSlice, Iso.inv_hom_id_assoc, ← hEdge0]
      exact (pullback.condition (f := pOp) (g := stdSimplex.δ (0 : Fin 2) ≫ edgeOp α)).symm
    · intro T f g h1 h2
      apply pullback.hom_ext
      · apply (cancel_mono eSlice.inv).1; rw [Category.assoc, Category.assoc]; exact h2
      · apply (cancel_mono (stdSimplex.opIso.{v} ⦋0⦌).inv).1; rw [Category.assoc, Category.assoc]; exact h1
    · intro T f g hfg
      refine ⟨pullback.lift (g ≫ eSlice.hom) (f ≫ (stdSimplex.opIso.{v} ⦋0⦌).hom) ?_, ?_, ?_⟩
      · rw [Category.assoc, heSlice, Category.assoc, hEdge0, Iso.hom_inv_id_assoc, hfg]
      · rw [← Category.assoc, pullback.lift_snd, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      · rw [← Category.assoc, pullback.lift_fst, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hOpPres : PreservesLimitsOfSize.{0, 0} SSet.opFunctor.{v} :=
    CategoryTheory.Adjunction.rightAdjoint_preservesLimits SSet.opEquivalence.symm.toAdjunction
  have hPb1Op : IsPullback (opFunctor.map (pullback.fst α pz)) (opFunctor.map (pullback.snd α pz))
      (opFunctor.map α) (opFunctor.map pz) :=
    (IsPullback.of_hasPullback α pz).map opFunctor
  have hPb0Op : IsPullback (opFunctor.map (pullback.fst (stdSimplex.δ (1 : Fin 2) ≫ α) pz))
      (opFunctor.map (pullback.snd (stdSimplex.δ (1 : Fin 2) ≫ α) pz))
      (opFunctor.map (stdSimplex.δ (1 : Fin 2) ≫ α)) (opFunctor.map pz) :=
    (IsPullback.of_hasPullback (stdSimplex.δ (1 : Fin 2) ≫ α) pz).map opFunctor
  let iso1 := IsPullback.isoIsPullback _ _ hIso1 hPb1Op
  let iso0 := IsPullback.isoIsPullback _ _ hIso0 hPb0Op
  have hArrSq : iso0.hom ≫ opFunctor.map (((Over.pullback pz).map pt0_d1).left) =
      edgeVertexFiberInclusion pOp (edgeOp α) 0 ≫ iso1.hom := by
    apply hPb1Op.hom_ext
    · rw [Category.assoc, Category.assoc, IsPullback.isoIsPullback_hom_fst, ← Functor.map_comp]
      have hl : ((Over.pullback pz).map pt0_d1).left ≫ pullback.fst α pz =
          pullback.fst (stdSimplex.δ (1 : Fin 2) ≫ α) pz ≫ stdSimplex.δ (1 : Fin 2) :=
        pullback.lift_fst _ _ _
      rw [hl, Functor.map_comp, ← Category.assoc, IsPullback.isoIsPullback_hom_fst,
        Category.assoc, ← hδ, ← Category.assoc, ← Category.assoc]
      congr 1
      exact (edgeVertexFiberInclusion_snd pOp (edgeOp α) 0).symm
    · rw [Category.assoc, Category.assoc, IsPullback.isoIsPullback_hom_snd, ← Functor.map_comp]
      have hr : ((Over.pullback pz).map pt0_d1).left ≫ pullback.snd α pz =
          pullback.snd (stdSimplex.δ (1 : Fin 2) ≫ α) pz := pullback.lift_snd _ _ _
      rw [hr, IsPullback.isoIsPullback_hom_snd, ← Category.assoc]
      congr 1
      exact (edgeVertexFiberInclusion_fst pOp (edgeOp α) 0).symm
  have hFibGeom : simplicialGeometricWeakEquivalences (edgeVertexFiberInclusion pOp (edgeOp α) 0) :=
    (simplicialGeometricWeakEquivalences.arrow_mk_iso_iff (Arrow.isoMk iso0 iso1 hArrSq)).2 hOpGeom
  -- Apply `isIso_localizedEdgeVertexInclusion_terminal_iff`!
  let A := KanHomotopyCategory.rightVertexFiber pOp hpOp (stdSimplex.δ (0 : Fin 2) ≫ edgeOp α)
  let T := LeanFormalizations.Quasicategories.replacementClassObj A.obj
  let : A.obj.KanComplex := A.isKan
  let hUnit : IsIso (KanHomotopyCategory.classOf (X := A) (Y := T)
      (kanReplacementUnit.app A.obj)) :=
    (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse _).2
      (hasSimplicialHomotopyInverse_kanReplacementUnit A.obj)
  change IsIso (KanHomotopyCategory.reverseEdgeTransport pOp hpOp (edgeOp α))
  rw [← KanHomotopyCategory.isIso_localizedEdgeVertexInclusion_terminal_iff,
    KanHomotopyCategory.localizedEdgeVertexInclusion_eq_map]
  change IsIso (KanHomotopyCategory.classOf (X := A) (Y := T) (kanReplacementUnit.app A.obj) ≫
      LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
        (edgeVertexFiberInclusion pOp (edgeOp α) 0))
  rw [isIso_comp_left_iff, ← simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map]
  exact hFibGeom

/-! ### Micro-lemma A: Compactly generated `κ`-filtered colimit closure -/

set_option backward.isDefEq.respectTransparency false in
/-- If a full subcategory `P ⊆ E` is closed under `κ`-small colimits in `E`, then for every object
`y : E _⦋0⦌`, the slice `P/y = pullback (pointSliceProjection y) (fullSubcategory E P).ι` is
`κ`-filtered. -/
private theorem isKappaFiltered_fullSubcategorySlice {E : SSet.{u + 1}} [E.Quasicategory]
    (hCol : PresheafAmbient.AdmitsSmallColimits.{u, u + 1} E)
    {κ : Cardinal.{u}} (hκ : κ.IsRegular) (P : ObjectProperty E.HomotopyCategory)
    (hPCol : ∀ {L : SSet.{u + 1}} [FunctorToTypes.Small.{u} L],
      HasCardinalLT L.N κ → ∀ (q : simplicialRightCone L ⟶ E), IsColimitDiagram q →
        (∀ l : L _⦋0⦌, P (SSet.HomotopyCategory.mk ((simplicialRightConeDiagram.app L ≫ q).app (op ⦋0⦌) l))) →
        P (SSet.HomotopyCategory.mk (colimitConeApex q)))
    (y : E _⦋0⦌) :
    IsKappaFiltered (pullback (pointSliceProjection y) (fullSubcategory E P).ι) κ := by
  let i := (fullSubcategory E P).ι
  have hSlRight : rightFibrations (pullback.snd (pointSliceProjection y) i) :=
    rightFibrations.of_isPullback (IsPullback.of_hasPullback (pointSliceProjection y) i)
      ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _))
  have hSlQuasi : (pullback (pointSliceProjection y) i).Quasicategory := by
    have hterm : pullback.snd (pointSliceProjection y) i ≫
        terminal.from (fullSubcategory E P : SSet.{u + 1}) =
        terminal.from (pullback (pointSliceProjection y) i) := terminal.hom_ext _ _
    have hInn : innerFibrations (terminal.from (pullback (pointSliceProjection y) i)) :=
      hterm ▸ innerFibrations.comp_mem _ (terminal.from _)
        (rightFibrations_le_innerFibrations _ hSlRight)
        (SSet.mem_innerFibrations (terminal.from _))
    refine ⟨fun n j σ hj0 hjn ↦ ?_⟩
    have sq : CommSq σ (SSet.horn (n + 2) j).ι (terminal.from _) (terminal.from Δ[n + 2]) :=
      ⟨terminal.hom_ext _ _⟩
    have := hInn _ (SSet.innerHornInclusions.intro j hj0 hjn)
    exact ⟨sq.lift, sq.fac_left.symm⟩
  refine ⟨hSlQuasi, hκ, fun L hL f ↦ ?_⟩
  let : FunctorToTypes.Small.{u} L := small_simplicialSet_of_hasCardinalLT hL
  let base : L ⟶ E := f ≫ pullback.snd (pointSliceProjection y) i ≫ i
  obtain ⟨q, hqBase, hqCol⟩ := hCol base
  have hqApexP : P (SSet.HomotopyCategory.mk (colimitConeApex q)) :=
    hPCol hL q hqCol fun l ↦ by
      rw [hqBase]
      exact (mem_fullSubcategory_obj_zero P _).1
        ((f ≫ pullback.snd (pointSliceProjection y) i).app (op ⦋0⦌) l).property
  have hqRange : SSet.Subcomplex.range q ≤ fullSubcategory E P := by
    apply simplicialJoin_range_le_fullSubcategory P q
    · have hBaseInl : simplicialJoinInl L (Δ[0] : SSet.{u + 1}) ≫ q =
          (f ≫ pullback.snd (pointSliceProjection y) i) ≫ i :=
        hqBase.trans (Category.assoc _ _ _).symm
      change SSet.Subcomplex.range (simplicialJoinInl L (Δ[0] : SSet.{u + 1}) ≫ q) ≤ _
      rw [hBaseInl]
      exact (Subfunctor.range_comp_le _ i).trans (by rw [Subfunctor.range_ι])
    · apply range_le_fullSubcategory_of_vertices
      intro v
      have hv : v = stdSimplex.obj₀Equiv.symm 0 := stdSimplex.obj₀Equiv.injective (Fin.eq_zero _)
      subst hv
      change P (SSet.HomotopyCategory.mk ((simplicialRightConePoint.app L ≫ q).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0)))
      rw [NatTrans.comp_app_apply, simplicialRightConePoint_zero]
      exact hqApexP
  let q₀ : simplicialRightCone L ⟶ (fullSubcategory E P : SSet.{u + 1}) :=
    SSet.Subcomplex.lift q hqRange
  have hq₀_ι : q₀ ≫ i = q := SSet.Subcomplex.lift_ι q hqRange
  -- Build the comparison map `L ★ Δ[1] ⟶ E` from `q` to the cone induced by `f ≫ fst`.
  let cy : simplicialRightCone L ⟶ E :=
    (simplicialOvercategoryHomEquiv (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ E) L
      (f ≫ pullback.fst (pointSliceProjection y) i)).val
  have hcyBase : simplicialRightConeDiagram.app L ≫ cy = base := by
    change simplicialJoinInl L Δ[0] ≫ cy = base
    rw [← simplicialOvercategoryProjection_homEquiv, Category.assoc, pullback.condition]
  let uq := (simplicialUndercategoryVertexEquiv base).symm ⟨q, hqBase⟩
  let uc := (simplicialUndercategoryVertexEquiv base).symm ⟨cy, hcyBase⟩
  have huq : LeanFormalizations.Quasicategories.IsInitial (simplicialUndercategory base) uq :=
    (isInfinityColimit_iff_isColimitDiagram base uq).2 (by simpa [uq] using hqCol)
  obtain ⟨e, he1, he0⟩ := huq.exists_hom uc
  let H : simplicialJoin L (Δ[1] : SSet.{u + 1}) ⟶ E :=
    (simplicialUndercategoryHomEquiv base Δ[1] (SSet.yonedaEquiv.symm e)).val
  -- Reassociate `L ★ Δ[1] ≅ (L ★ Δ[0]) ★ Δ[0]` to get `r : L^▷ ⟶ pointSlice y`.
  let eJ : simplicialJoin (simplicialRightCone L) (Δ[0] : SSet.{u + 1}) ≅
      simplicialJoin L (Δ[1] : SSet.{u + 1}) :=
    simplicialJoinAssociator L Δ[0] Δ[0] ≪≫
      simplicialJoinBifunctor.mapIso ((Iso.refl L).prod (HigherToposTheory.simplicialJoinStdIso.{u + 1} 0 0))
  have hH_face (j : Fin 2) (u : (simplicialUndercategory base) _⦋0⦌)
      (hface : (simplicialUndercategory base).δ j e = u) :
      simplicialJoinBifunctor.map (𝟙 L ×ₘ stdSimplex.δ j) ≫ H =
        (simplicialUndercategoryVertexEquiv base u).val := by
    have h1 : stdSimplex.δ j ≫ SSet.yonedaEquiv.symm e = SSet.yonedaEquiv.symm u := by
      rw [← hface, stdSimplex.δ_comp_yonedaEquiv_symm]
    rw [← simplicialUndercategoryHomEquiv_naturality, h1, ← simplicialUndercategoryVertexEquiv_apply_val]
  have hH_1 : simplicialJoinBifunctor.map (𝟙 L ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ H = q := by
    rw [hH_face 1 uq he1]; exact congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hH_0 : simplicialJoinBifunctor.map (𝟙 L ×ₘ stdSimplex.δ (0 : Fin 2)) ≫ H = cy := by
    rw [hH_face 0 uc he0]; exact congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hrApex : simplicialJoinInr (simplicialRightCone L) (Δ[0] : SSet.{u + 1}) ≫ eJ.hom ≫ H =
      SSet.const y := by
    have h1 : simplicialJoinInr (simplicialRightCone L) (Δ[0] : SSet.{u + 1}) ≫ eJ.hom =
        simplicialJoinInr L Δ[0] ≫ simplicialJoinBifunctor.map (𝟙 L ×ₘ stdSimplex.δ (0 : Fin 2)) := by
      dsimp only [eJ]
      rw [Iso.trans_hom, ← Category.assoc]
      have ha : simplicialJoinInr (simplicialJoin L (Δ[0] : SSet.{u + 1})) Δ[0] ≫
          (simplicialJoinAssociator L Δ[0] Δ[0]).hom =
          simplicialJoinInr Δ[0] Δ[0] ≫ simplicialJoinInr L (simplicialJoin Δ[0] Δ[0]) := by
        have h := simplicialJoinMapInr_comp_associator L (Δ[0] : SSet.{u + 1}) Δ[0]
        have h' := congrArg (simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[0] ≫ ·) h
        erw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp] at h'
        exact h'
      change (simplicialJoinInr (simplicialJoin L Δ[0]) Δ[0] ≫
          (simplicialJoinAssociator L Δ[0] Δ[0]).hom) ≫ _ = _
      rw [ha, Category.assoc]
      have hnat : simplicialJoinInr L (simplicialJoin (Δ[0] : SSet.{u + 1}) Δ[0]) ≫
          (simplicialJoinBifunctor.mapIso ((Iso.refl L).prod (HigherToposTheory.simplicialJoinStdIso.{u + 1} 0 0))).hom =
          (HigherToposTheory.simplicialJoinStdIso.{u + 1} 0 0).hom ≫ simplicialJoinInr L (Δ[1] : SSet.{u + 1}) :=
        simplicialJoinInr_naturality (𝟙 L) (HigherToposTheory.simplicialJoinStdIso.{u + 1} 0 0).hom
      rw [hnat, ← Category.assoc, HigherToposTheory.simplicialJoinStdIso_inr,
        show AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ (0 : Fin 2) by decide]
      exact (simplicialJoinInr_naturality (𝟙 L) (stdSimplex.δ (0 : Fin 2))).symm
    rw [← Category.assoc, h1, Category.assoc, hH_0]
    exact (simplicialOvercategoryHomEquiv (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ E) L
      (f ≫ pullback.fst (pointSliceProjection y) i)).property
  let r : simplicialRightCone L ⟶ pointSlice y :=
    (simplicialOvercategoryHomEquiv (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ E) _).symm
      ⟨eJ.hom ≫ H, hrApex⟩
  have hrProj : r ≫ pointSliceProjection y = q := by
    rw [simplicialOvercategoryProjection_homEquiv, Equiv.apply_symm_apply, ← Category.assoc]
    have h1 : simplicialJoinInl (simplicialRightCone L) (Δ[0] : SSet.{u + 1}) ≫ eJ.hom =
        simplicialJoinBifunctor.map (𝟙 L ×ₘ stdSimplex.δ (1 : Fin 2)) := by
      dsimp only [eJ]
      rw [Iso.trans_hom, ← Category.assoc]
      erw [simplicialJoinInl_comp_associator L (Δ[0] : SSet.{u + 1}) Δ[0], ← Functor.map_comp,
        prod_comp, Category.id_comp, HigherToposTheory.simplicialJoinStdIso_inl]
      congr 2
      exact congrArg stdSimplex.map (by decide)
    rw [h1, hH_1]
  have hrBase : simplicialRightConeDiagram.app L ≫ r = f ≫ pullback.fst (pointSliceProjection y) i := by
    apply (simplicialOvercategoryHomEquiv (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ E) L).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_naturality, Equiv.apply_symm_apply, ← Category.assoc]
    have h1 : simplicialJoinBifunctor.map (simplicialRightConeDiagram.app L ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
        eJ.hom = simplicialJoinBifunctor.map (𝟙 L ×ₘ stdSimplex.δ (0 : Fin 2)) := by
      dsimp only [eJ]
      rw [Iso.trans_hom, ← Category.assoc]
      erw [simplicialJoinMapInl_comp_associator L (Δ[0] : SSet.{u + 1}) Δ[0], ← Functor.map_comp,
        prod_comp, Category.id_comp, HigherToposTheory.simplicialJoinStdIso_inr]
      congr 2
      exact congrArg stdSimplex.map (by decide)
    rw [h1, hH_0]
  refine ⟨pullback.lift r q₀ (hrProj.trans hq₀_ι.symm), pullback.hom_ext ?_ ?_⟩
  · rw [Category.assoc, pullback.lift_fst, hrBase]
  · apply (cancel_mono i).1
    rw [Category.assoc, Category.assoc, pullback.lift_snd_assoc, hq₀_ι, hqBase]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- **Micro-lemma A (Colimit closure of compactly generated objects).**
Let `E : SSet.{u + 1}` be a locally `u`-small quasicategory admitting `u`-small colimits,
`κ : Cardinal.{u}` regular, and `P ⊆ E` a full subcategory that is essentially `u`-small,
consists of `κ`-compact objects in `E`, and is closed under `κ`-small colimits in `E`.
Then the class `IndP` of objects equivalent in `hE` to a `u`-small `κ`-filtered colimit of
objects in `P` is closed under ALL `u`-small colimits in `E`. -/
private theorem colimit_closure_of_compact_generators {E : SSet.{u + 1}} [E.Quasicategory]
    (hLoc : IsLocallySmallQuasicategory.{u, u + 1} E)
    (hCol : PresheafAmbient.AdmitsSmallColimits.{u, u + 1} E)
    {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (P : ObjectProperty E.HomotopyCategory)
    (hSmallP : IsEssentiallySmallQuasicategory.{u, u + 1} (fullSubcategory E P : SSet.{u + 1}))
    (hCompP : ∀ z : (fullSubcategory E P : SSet.{u + 1}) _⦋0⦌,
      IsKappaCompactObject.{u + 1, u, u} κ ((fullSubcategory E P).ι.app (op ⦋0⦌) z))
    (hPCol : ∀ {L : SSet.{u + 1}} [FunctorToTypes.Small.{u} L],
      HasCardinalLT L.N κ → ∀ (q : simplicialRightCone L ⟶ E), IsColimitDiagram q →
        (∀ l : L _⦋0⦌, P (SSet.HomotopyCategory.mk ((simplicialRightConeDiagram.app L ≫ q).app (op ⦋0⦌) l))) →
        P (SSet.HomotopyCategory.mk (colimitConeApex q)))
    {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (cy : simplicialRightCone K ⟶ E) (hcy : IsColimitDiagram cy)
    (hBase : ∀ k : K _⦋0⦌,
      ∃ (I : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} I), IsKappaFiltered I κ ∧
        ∃ (d : I ⟶ (fullSubcategory E P : SSet.{u + 1})) (q : simplicialRightCone I ⟶ E),
          simplicialRightConeDiagram.app I ≫ q = d ≫ (fullSubcategory E P).ι ∧
          IsColimitDiagram q ∧
          Nonempty (SSet.HomotopyCategory.mk (colimitConeApex q) ≅
            SSet.HomotopyCategory.mk ((simplicialRightConeDiagram.app K ≫ cy).app (op ⦋0⦌) k))) :
    ∃ (I : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} I), IsKappaFiltered I κ ∧
      ∃ (d : I ⟶ (fullSubcategory E P : SSet.{u + 1})) (q : simplicialRightCone I ⟶ E),
        simplicialRightConeDiagram.app I ≫ q = d ≫ (fullSubcategory E P).ι ∧
        IsColimitDiagram q ∧
        Nonempty (SSet.HomotopyCategory.mk (colimitConeApex q) ≅
          SSet.HomotopyCategory.mk (colimitConeApex cy)) := by
  let i := (fullSubcategory E P).ι
  let y := colimitConeApex cy
  let Sl := pullback (pointSliceProjection y) i
  have hSlFilt : IsKappaFiltered Sl κ := isKappaFiltered_fullSubcategorySlice hCol hκ P hPCol y
  have hSlRight : IsRightFibration (pullback.snd (pointSliceProjection y) i) :=
    (isRightFibration_iff_rightFibrations _).2
      (rightFibrations.of_isPullback (IsPullback.of_hasPullback (pointSliceProjection y) i)
        ((isRightFibration_iff_rightFibrations _).1
          (isRightFibration_simplicialOvercategoryProjection _)))
  let : E.op.Quasicategory := quasicategory_op
  -- `Sl` is essentially `u`-small (right fibration over `E₀`, whose fibers are mapping spaces in `E`).
  have hSlSmall : IsEssentiallySmallQuasicategory.{u, u + 1} Sl := by
    refine isEssentiallySmallQuasicategory_of_rightFibration hSlRight hSmallP (fun z ↦ ?_)
    let a : (Δ[0] : SSet.{u + 1}) ⟶ (fullSubcategory E P : SSet.{u + 1}) := SSet.const z
    have pb := ((IsPullback.of_hasPullback (pullback.snd (pointSliceProjection y) i) a).flip.paste_vert
      (IsPullback.of_hasPullback (pointSliceProjection y) i).flip).flip
    have eq : a ≫ i = SSet.const (i.app (op ⦋0⦌) z) := SSet.const_comp z i
    rw [eq] at pb
    have hMapSmall : IsEssentiallySmallSpace.{u, u + 1}
        (pullback (pointSliceProjection y) (SSet.const (i.app (op ⦋0⦌) z))) :=
      hLoc (i.app (op ⦋0⦌) z) y
    obtain ⟨K₀, hK₀s, hK₀k, g₀, hg₀⟩ := hMapSmall
    refine ⟨K₀, hK₀s, hK₀k, g₀ ≫ pb.isoPullback.inv, ?_⟩
    exact simplicialGeometricWeakEquivalences.comp_mem _ _ hg₀
      (simplicialGeometricWeakEquivalences.of_isIso pb.isoPullback.inv)
  obtain ⟨I, hISmall, hIQuasi, eI, heI⟩ := hSlSmall
  let : I.Quasicategory := hIQuasi
  let : FunctorToTypes.Small.{u} I := hISmall
  have hSlQuasi : Sl.Quasicategory := by
    have hterm : pullback.snd (pointSliceProjection y) i ≫
        terminal.from (fullSubcategory E P : SSet.{u + 1}) = terminal.from Sl :=
      terminal.hom_ext _ _
    have hInn : innerFibrations (terminal.from Sl) :=
      hterm ▸ innerFibrations.comp_mem _ (terminal.from _)
        (rightFibrations_le_innerFibrations _ ((isRightFibration_iff_rightFibrations _).1 hSlRight))
        (SSet.mem_innerFibrations (terminal.from _))
    refine ⟨fun n j σ hj0 hjn ↦ ?_⟩
    have sq : CommSq σ (SSet.horn (n + 2) j).ι (terminal.from Sl) (terminal.from Δ[n + 2]) :=
      ⟨terminal.hom_ext _ _⟩
    have := hInn _ (SSet.innerHornInclusions.intro j hj0 hjn)
    exact ⟨sq.lift, sq.fac_left.symm⟩
  have hIFilt : IsKappaFiltered I κ :=
    (isKappaFiltered_iff_of_categoricalEquivalence heI).2 hSlFilt
  let d : I ⟶ (fullSubcategory E P : SSet.{u + 1}) := eI ≫ pullback.snd (pointSliceProjection y) i
  -- Pull back the tautological cone `cSl : Sl^▷ ⟶ E` along `eI : I ⟶ Sl` (cofinal since cat equiv!).
  let cSl : simplicialRightCone Sl ⟶ E :=
    (simplicialOvercategoryHomEquiv (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ E) Sl
      (pullback.fst (pointSliceProjection y) i)).val
  let cI : simplicialRightCone I ⟶ E := simplicialRightConeFunctor.map eI ≫ cSl
  have hcIBase : simplicialRightConeDiagram.app I ≫ cI = d ≫ i := by
    dsimp only [cI, d]
    rw [← Category.assoc, ← simplicialRightConeDiagram.naturality eI, Category.assoc]
    change eI ≫ simplicialJoinInl Sl Δ[0] ≫ cSl = _
    rw [← simplicialOvercategoryProjection_homEquiv, pullback.condition, Category.assoc]
  have hcIApex : colimitConeApex cI = y := by
    have h1 : simplicialRightConePoint.app I ≫ cI = SSet.const y := by
      dsimp only [cI]
      rw [← Category.assoc, ← simplicialRightConePoint.naturality eI]
      change (𝟙 (Δ[0] : SSet.{u + 1}) ≫ simplicialRightConePoint.app Sl) ≫ cSl = SSet.const y
      rw [Category.id_comp]
      exact (simplicialOvercategoryHomEquiv (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ E) Sl
        (pullback.fst (pointSliceProjection y) i)).property
    have h2 := congrArg SSet.yonedaEquiv h1
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h2
    exact h2
  -- Take a colimit cone `qI : I^▷ ⟶ E` on the same base `d ≫ i`.
  obtain ⟨qI, hqIBase, hqICol⟩ := hCol (d ≫ i)
  -- Get comparison edge `α : colimitConeApex qI ⟶ y` from `exists_comparisonEdge_of_colimitCone`.
  obtain ⟨α, hα1, hα0, _, hαTest⟩ := exists_comparisonEdge_of_colimitCone hqIBase hcIBase hqICol
  -- Every `z ∈ P` satisfies `IsIso (nativePrecomposition (op z) (edgeOp α))`.
  have hTestP (z : (fullSubcategory E P : SSet.{u + 1}) _⦋0⦌) :
      IsIso (LocalEquivalences.nativePrecomposition
        (SSet.opObjEquiv.symm (i.app (op ⦋0⦌) z)) (edgeOp α)) := by
    apply hαTest (i.app (op ⦋0⦌) z)
    · exact (hCompP z).2 hIFilt qI hqICol
    · -- `compactTestCone (i z) cI` is a colimit diagram by cofinality of `eI` + Fact A!
      have hFactA := isColimitDiagram_compactTestCone_fullSubcategorySlice P y z
      have heICof : IsCofinal eI :=
        isCofinal_of_isCategoricalEquivalence
          (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences eI heI)
      have hConeCof : IsCofinal (simplicialRightConeFunctor.map eI) := by
        apply (isCofinal_comp_iff_of_isRightAnodyne (isRightAnodyne_simplicialRightConePoint I) _).1
        have hEq : simplicialRightConePoint.app I ≫ simplicialRightConeFunctor.map eI =
            simplicialRightConePoint.app Sl := by
          rw [← simplicialRightConePoint.naturality eI]; exact Category.id_comp _
        rw [hEq]
        exact isCofinal_of_isRightAnodyne (isRightAnodyne_simplicialRightConePoint Sl)
      let pz := pointUnderProj (i.app (op ⦋0⦌) z)
      have hpz : leftFibrations pz :=
        (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _)
      let : simplicialGeometricWeakEquivalences.{u + 1}.HasTwoOutOfThreeProperty := by
        rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]; infer_instance
      let jI : Over.mk (simplicialRightConeDiagram.app I ≫ cI) ⟶ Over.mk cI :=
        Over.homMk (simplicialRightConeDiagram.app I) rfl
      let jSl : Over.mk (simplicialRightConeDiagram.app Sl ≫ cSl) ⟶ Over.mk cSl :=
        Over.homMk (simplicialRightConeDiagram.app Sl) rfl
      let mBase : Over.mk (simplicialRightConeDiagram.app I ≫ cI) ⟶
          Over.mk (simplicialRightConeDiagram.app Sl ≫ cSl) :=
        Over.homMk eI (by
          dsimp only [cI]
          change eI ≫ simplicialRightConeDiagram.app Sl ≫ cSl =
            simplicialRightConeDiagram.app I ≫ simplicialRightConeFunctor.map eI ≫ cSl
          rw [← Category.assoc, ← Category.assoc]
          exact congrArg (· ≫ cSl) (simplicialRightConeDiagram.naturality eI))
      let mCone : Over.mk cI ⟶ Over.mk cSl := Over.homMk (simplicialRightConeFunctor.map eI) rfl
      have hSq : jI ≫ mCone = mBase ≫ jSl :=
        Over.OverMorphism.ext (simplicialRightConeDiagram.naturality eI).symm
      have hmBase := geometric_pullbackMap_of_cofinal pz hpz mBase heICof
      have hmCone := geometric_pullbackMap_of_cofinal pz hpz mCone hConeCof
      have hjSl : simplicialGeometricWeakEquivalences (((Over.pullback pz).map jSl).left) :=
        (geometric_rightConePullbackBaseInclusion_iff pz cSl).1
          ((isColimitDiagram_compactTestCone_iff (i.app (op ⦋0⦌) z) cSl).1 hFactA)
      rw [isColimitDiagram_compactTestCone_iff]
      apply (geometric_rightConePullbackBaseInclusion_iff pz cI).2
      apply (simplicialGeometricWeakEquivalences.postcomp_iff _ _ hmCone).1
      rw [← Over.comp_left, ← Functor.map_comp, hSq, Functor.map_comp, Over.comp_left]
      exact simplicialGeometricWeakEquivalences.comp_mem _ _ hmBase hjSl
  -- Both `colimitConeApex qI` and `y = colimitConeApex cy` lie in the Yoneda test class `W(α)`!
  have hTestSrc : IsIso (LocalEquivalences.nativePrecomposition
      (SSet.opObjEquiv.symm (E.δ 1 (SSet.yonedaEquiv α))) (edgeOp α)) := by
    have hEq : E.δ 1 (SSet.yonedaEquiv α) = colimitConeApex qI := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, hα1, SSet.yonedaEquiv_const]
    rw [hEq]
    apply isIso_nativePrecomposition_op_of_colimit α hqICol
    intro j
    rw [hqIBase]
    exact hTestP (d.app (op ⦋0⦌) j)
  have hTestTgt : IsIso (LocalEquivalences.nativePrecomposition
      (SSet.opObjEquiv.symm (E.δ 0 (SSet.yonedaEquiv α))) (edgeOp α)) := by
    have hEq : E.δ 0 (SSet.yonedaEquiv α) = colimitConeApex cy := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, hα0, SSet.yonedaEquiv_const, hcIApex]
    rw [hEq]
    apply isIso_nativePrecomposition_op_of_colimit α hcy
    intro k
    obtain ⟨J, _, _, dJ, qJ, hqJBase, hqJCol, ⟨isoJ⟩⟩ := hBase k
    apply isIso_nativePrecomposition_op_of_iso α isoJ
    apply isIso_nativePrecomposition_op_of_colimit α hqJCol
    intro j
    rw [hqJBase]
    exact hTestP (dJ.app (op ⦋0⦌) j)
  have hαEquiv : IsEquivalenceEdge α :=
    isEquivalenceEdge_of_nativePrecomposition_endpoints hTestSrc hTestTgt
  have hIsoFinal : SSet.HomotopyCategory.mk (colimitConeApex qI) ≅
      SSet.HomotopyCategory.mk (colimitConeApex cy) := by
    have hsrc : E.δ 1 (SSet.yonedaEquiv α) = colimitConeApex qI := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, hα1, SSet.yonedaEquiv_const]
    have htgt : E.δ 0 (SSet.yonedaEquiv α) = colimitConeApex cy := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, hα0, SSet.yonedaEquiv_const, hcIApex]
    let : IsIso (SSet.HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv α))) := hαEquiv
    exact eqToIso (congrArg SSet.HomotopyCategory.mk hsrc.symm) ≪≫
      asIso (SSet.HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv α))) ≪≫
      eqToIso (congrArg SSet.HomotopyCategory.mk htgt)
  exact ⟨I, hISmall, hIFilt, d, qI, hqIBase, hqICol, ⟨hIsoFinal⟩⟩

/-! ### Section 3: Finite-diagram compact poset presentations (Micro-lemma B) -/

private abbrev sliceRestrictionLocal {K X S : SSet.{v}} (p : K ⟶ X) (b : S ⟶ X) : Over S :=
  Over.mk (pullback.snd (simplicialUndercategoryProjection p) b)

private theorem leftFibrations_sliceRestrictionLocal {K X S : SSet.{v}} [X.Quasicategory]
    (p : K ⟶ X) (b : S ⟶ X) : leftFibrations (sliceRestrictionLocal p b).hom :=
  leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
    ((isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection p))

set_option backward.isDefEq.respectTransparency false in
private def sliceRestrictionMapLocal {K L X Y S : SSet.{v}} (p : K ⟶ X) (b : S ⟶ X)
    (q : X ⟶ Y) (i : L ⟶ K) {r : L ⟶ Y} (hr : i ≫ p ≫ q = r)
    {b' : S ⟶ Y} (hb : b ≫ q = b') :
    sliceRestrictionLocal p b ⟶ sliceRestrictionLocal r b' :=
  Over.homMk (pullback.lift
    (pullback.fst _ _ ≫ simplicialUndercategoryChange p i q hr)
    (pullback.snd _ _) (by
      rw [Category.assoc, simplicialUndercategoryChange_projection, ← Category.assoc,
        pullback.condition, Category.assoc, hb])) (pullback.lift_snd ..)

set_option backward.isDefEq.respectTransparency false in
private def sliceRestrictionFiberIsoLocal {K X S : SSet.{v}} (p : K ⟶ X) (b : S ⟶ X)
    (v : (Δ[0] : SSet.{v}) ⟶ S) :
    ((Over.pullback v).obj (sliceRestrictionLocal p b)).left ≅
      simplicialUndercategoryFiber p (v ≫ b) := by
  let π := simplicialUndercategoryProjection p
  exact ((IsPullback.of_hasPullback (pullback.snd π b) v).paste_horiz
    (IsPullback.of_hasPullback π b)).isoPullback

set_option backward.isDefEq.respectTransparency false in
private theorem sliceRestrictionFiberIsoLocal_naturality {K L X Y S : SSet.{v}}
    (p : K ⟶ X) (b : S ⟶ X) (q : X ⟶ Y) (i : L ⟶ K)
    {r : L ⟶ Y} (hr : i ≫ p ≫ q = r) {b' : S ⟶ Y} (hb : b ≫ q = b')
    (v : (Δ[0] : SSet.{v}) ⟶ S) :
    ((Over.pullback v).map (sliceRestrictionMapLocal p b q i hr hb)).left ≫
        (sliceRestrictionFiberIsoLocal r b' v).hom =
      (sliceRestrictionFiberIsoLocal p b v).hom ≫
        simplicialUndercategoryFiberChange p i q hr (v ≫ b) (by rw [Category.assoc, hb]) := by
  apply pullback.hom_ext
  · simp [sliceRestrictionFiberIsoLocal, sliceRestrictionMapLocal, sliceRestrictionLocal,
      Category.assoc, simplicialUndercategoryFiberChange_fst]
  · simp [sliceRestrictionFiberIsoLocal, sliceRestrictionMapLocal, sliceRestrictionLocal,
      Category.assoc, simplicialUndercategoryFiberChange_snd]

private theorem sliceRestriction_zigzag_local {K L X Y S : SSet.{v}} [X.Quasicategory] [Y.Quasicategory]
    (p : K ⟶ X) (b : S ⟶ X) (q : X ⟶ Y) (i : L ⟶ K)
    {r : L ⟶ Y} (hr : i ≫ p ≫ q = r) {b' : S ⟶ Y} (hb : b ≫ q = b')
    (h : ∀ v : (Δ[0] : SSet.{v}) ⟶ S, simplicialGeometricWeakEquivalences
      (simplicialUndercategoryFiberChange p i q hr (v ≫ b) (by rw [Category.assoc, hb]))) :
    LeftFibrationCovariantZigzag (sliceRestrictionLocal p b) (sliceRestrictionLocal r b') := by
  apply LeftFibrationCovariantZigzag.of_vertexFibres (sliceRestrictionMapLocal p b q i hr hb)
    (leftFibrations_sliceRestrictionLocal p b) (leftFibrations_sliceRestrictionLocal r b')
  intro v
  let W := simplicialGeometricWeakEquivalences.{v}
  change W _
  exact (W.cancel_right_of_respectsIso _ (sliceRestrictionFiberIsoLocal r b' v).hom).mp (by
    rw [sliceRestrictionFiberIsoLocal_naturality, W.cancel_left_of_respectsIso]
    exact h v)

private theorem pointSliceRestriction_zigzag_local {X Y S : SSet.{v}} [X.Quasicategory] [Y.Quasicategory]
    (x : X _⦋0⦌) (b : S ⟶ X) (q : X ⟶ Y) {b' : S ⟶ Y} (hb : b ≫ q = b')
    (h : ∀ y : (Δ[0] : SSet.{v}) ⟶ S, HasSimplicialHomotopyInverse
      (leftMappingSpaceMap q x (SSet.yonedaEquiv (y ≫ b)))) :
    LeftFibrationCovariantZigzag (sliceRestrictionLocal (SSet.const (X := Δ[0]) x) b)
      (sliceRestrictionLocal (SSet.const (X := Δ[0]) (q.app (op ⦋0⦌) x)) b') := by
  apply sliceRestriction_zigzag_local (q := q) (i := 𝟙 _) (hr := by rw [Category.id_comp, SSet.const_comp])
    (hb := hb)
  intro y
  apply simplicialGeometricWeakEquivalences_of_homotopyInverse
  rw [hasSimplicialHomotopyInverse_simplicialUndercategoryPointFiberChange_iff,
    leftMappingSpacePostcomp_eq_leftMappingSpaceMap, SSet.yonedaEquiv_const]
  exact h y

private theorem baseJoin_ext_local {A B : SSet.{v}} {f g : simplicialJoin A B ⟶ (Δ[1] : SSet.{v})}
    (ha : simplicialJoinInl A B ≫ f = simplicialJoinInl A B ≫ g)
    (hb : simplicialJoinInr A B ≫ f = simplicialJoinInr A B ≫ g) : f = g := by
  apply stdSimplex_hom_ext_on_vertices
  intro a
  rcases simplicialJoin_vertex_mem_range A B a with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app ha _) x
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app hb _) x

set_option backward.isDefEq.respectTransparency false in
private def baseJoinConeLocal (B : SSet.{v}) :
    {f : simplicialJoin (Δ[1] : SSet.{v}) B ⟶ Δ[1] //
      simplicialJoinInl Δ[1] B ≫ f = 𝟙 _ ∧
      simplicialJoinInr Δ[1] B ≫ f = stdSimplex.isTerminalObj₀.from B ≫ stdSimplex.δ (0 : Fin 2)} := by
  let t := stdSimplex.isTerminalObj₀.from B
  let k := simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{v}) ×ₘ t)
  let σ := stdSimplex.σ (1 : Fin 2)
  refine ⟨k ≫ (HigherToposTheory.simplicialJoinStdIso.{v} 1 0).hom ≫ σ, ?_, ?_⟩
  · rw [← Category.assoc, ← Category.assoc, simplicialJoinInl_naturality, Category.id_comp,
      HigherToposTheory.simplicialJoinStdIso_inl]
    change stdSimplex.map _ ≫ stdSimplex.map _ = 𝟙 _
    rw [← Functor.map_comp]
    exact (congrArg stdSimplex.map (show AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌ ≫
      SimplexCategory.σ 1 = 𝟙 _ by ext i; fin_cases i <;> rfl)).trans (CategoryTheory.Functor.map_id _ _)
  · rw [← Category.assoc, ← Category.assoc, simplicialJoinInr_naturality]
    simp only [Category.assoc]
    congr 1
    rw [← Category.assoc, HigherToposTheory.simplicialJoinStdIso_inr]
    change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _
    rw [← Functor.map_comp]
    congr 1; ext i; fin_cases i; rfl

set_option backward.isDefEq.respectTransparency false in
private theorem rlp_cocartesianFiberInitial_local {X : SSet.{v}} (p : X ⟶ Δ[1])
    (e : (Δ[1] : SSet.{v}) ⟶ X) (hp : e ≫ p = 𝟙 _) (he : IsCocartesianEdge p e)
    (z : (Δ[0] : SSet.{v}) ⟶ X) (hz : z ≫ p = stdSimplex.δ (0 : Fin 2)) :
    (monomorphisms SSet.{v}).rlp
      (simplicialUndercategoryFiberChange (r := stdSimplex.δ (1 : Fin 2) ≫ e) e
        (stdSimplex.δ (1 : Fin 2)) (𝟙 X) (by rw [Category.comp_id]) z (Category.comp_id z)) := by
  let i : (Δ[0] : SSet.{v}) ⟶ Δ[1] := stdSimplex.δ (1 : Fin 2)
  let E := simplicialUndercategory e
  let A := simplicialUndercategory (i ≫ e)
  let V := relativeSimplicialUndercategory i e p
  let R : E ⟶ V := simplicialUndercategoryRelativeComparison i e p
  let a : E ⟶ A := simplicialUndercategoryChange e i (𝟙 X) (by simp)
  let b := simplicialUndercategoryChange (i ≫ e) (𝟙 (Δ[0] : SSet.{v})) p (r := i ≫ e ≫ p) (by simp)
  let d := simplicialUndercategoryChange (e ≫ p) i (𝟙 (Δ[1] : SSet.{v})) (r := i ≫ e ≫ p) (by simp)
  have hR₁ : R ≫ pullback.fst b d = a := simplicialUndercategoryRelativeComparison_fst i e p
  have hR₂ : R ≫ pullback.snd b d =
      simplicialUndercategoryChange e (𝟙 _) p (r := e ≫ p) (by simp) :=
    simplicialUndercategoryRelativeComparison_snd i e p
  have hR : (monomorphisms SSet.{v}).rlp R := by
    rw [← trivialKanFibrations_eq_rlp_monomorphisms,
      trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_shared]
    exact (isCocartesianEdge_iff_shared p e).1 he
  intro J K m hm
  constructor
  intro u v sq
  let U := simplicialUndercategoryFiber e z
  let W := simplicialUndercategoryFiber (i ≫ e) z
  let ρ : U ⟶ W := simplicialUndercategoryFiberChange e i (𝟙 X) (by simp) z (by simp)
  let j := pullback.fst (simplicialUndercategoryProjection e) z
  let k := pullback.fst (simplicialUndercategoryProjection (i ≫ e)) z
  have hρ : ρ ≫ k = j ≫ a := simplicialUndercategoryFiberChange_fst ..
  have huv : u ≫ j ≫ a = m ≫ v ≫ k := by rw [← hρ, ← Category.assoc, sq.w, Category.assoc]
  let w : K ⟶ simplicialUndercategory (e ≫ p) :=
    (simplicialUndercategoryHomEquiv (e ≫ p) K).symm
      ⟨(baseJoinConeLocal K).val, (baseJoinConeLocal K).property.1.trans hp.symm⟩
  have hw : w ≫ simplicialUndercategoryProjection (e ≫ p) =
      stdSimplex.isTerminalObj₀.from K ≫ stdSimplex.δ (0 : Fin 2) := by
    rw [simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply]
    exact (baseJoinConeLocal K).property.2
  have hterminal {T : SSet.{v}} (l : T ⟶ (Δ[0] : SSet.{v})) :
      l = stdSimplex.isTerminalObj₀.from T := stdSimplex.isTerminalObj₀.hom_ext _ _
  have hwcomp : (v ≫ k) ≫ b = w ≫ d := by
    apply (simplicialUndercategoryHomEquiv (i ≫ e ≫ p) K).injective
    apply Subtype.ext
    apply baseJoin_ext_local
    · exact ((simplicialUndercategoryHomEquiv _ _ _).property).trans
        ((simplicialUndercategoryHomEquiv _ _ _).property).symm
    · have hb₀ : b ≫ simplicialUndercategoryProjection (i ≫ e ≫ p) =
          simplicialUndercategoryProjection (i ≫ e) ≫ p :=
        simplicialUndercategoryChange_projection _ _ _ _
      have hd₀ : d ≫ simplicialUndercategoryProjection (i ≫ e ≫ p) =
          simplicialUndercategoryProjection (e ≫ p) := by
        rw [show d ≫ simplicialUndercategoryProjection (i ≫ e ≫ p) =
          simplicialUndercategoryProjection (e ≫ p) ≫ 𝟙 _ from simplicialUndercategoryChange_projection _ _ _ _,
          Category.comp_id]
      rw [← simplicialUndercategoryProjection_homEquiv, ← simplicialUndercategoryProjection_homEquiv,
        Category.assoc (v ≫ k), Category.assoc w, hb₀, hd₀, hw]
      change (v ≫ k) ≫ simplicialUndercategoryProjection (i ≫ e) ≫ p = _
      rw [Category.assoc, ← Category.assoc k, pullback.condition]
      simp only [Category.assoc, hz]
      exact congrArg (· ≫ stdSimplex.δ (0 : Fin 2)) (hterminal (v ≫ pullback.snd _ _))
  let bot : K ⟶ V := pullback.lift (v ≫ k) w hwcomp
  have hs : (u ≫ j) ≫ R = m ≫ bot := by
    apply pullback.hom_ext
    · change (u ≫ j) ≫ R ≫ pullback.fst b d = m ≫ bot ≫ pullback.fst b d
      rw [hR₁, show bot ≫ pullback.fst b d = v ≫ k from pullback.lift_fst .., Category.assoc]
      exact huv
    · change (u ≫ j) ≫ R ≫ pullback.snd b d = m ≫ bot ≫ pullback.snd b d
      rw [hR₂, show bot ≫ pullback.snd b d = w from pullback.lift_snd ..]
      apply (simplicialUndercategoryHomEquiv (e ≫ p) J).injective
      apply Subtype.ext
      apply baseJoin_ext_local
      · exact ((simplicialUndercategoryHomEquiv _ _ _).property).trans
          ((simplicialUndercategoryHomEquiv _ _ _).property).symm
      · rw [← simplicialUndercategoryProjection_homEquiv, ← simplicialUndercategoryProjection_homEquiv]
        have hpost : simplicialUndercategoryChange e (𝟙 _) p
              (r := e ≫ p) (by simp) ≫ simplicialUndercategoryProjection (e ≫ p) =
            simplicialUndercategoryProjection e ≫ p :=
          simplicialUndercategoryChange_projection _ _ _ _
        simp only [Category.assoc] at ⊢
        rw [hpost, ← Category.assoc j, pullback.condition, hw]
        simp only [Category.assoc, hz]
        have ht : u ≫ pullback.snd (simplicialUndercategoryProjection e) z =
            m ≫ stdSimplex.isTerminalObj₀.from K := stdSimplex.isTerminalObj₀.hom_ext _ _
        exact congrArg (· ≫ stdSimplex.δ (0 : Fin 2)) ht
  obtain ⟨lift⟩ := (hR m hm).sq_hasLift (CommSq.mk hs) |>.exists_lift
  have hl : lift.l ≫ a = v ≫ k := by
    simpa only [R, bot, Category.assoc, pullback.lift_fst,
      simplicialUndercategoryRelativeComparison_fst] using
      congrArg (· ≫ pullback.fst _ _) lift.fac_right
  have hlp : lift.l ≫ simplicialUndercategoryProjection e = v ≫ pullback.snd _ _ ≫ z := by
    have h := congrArg (· ≫ simplicialUndercategoryProjection (i ≫ e)) hl
    rw [Category.assoc, simplicialUndercategoryChange_projection, Category.comp_id,
      Category.assoc, pullback.condition] at h
    exact h
  let k' : K ⟶ U := pullback.lift lift.l (v ≫ pullback.snd _ _) (by rw [hlp, Category.assoc])
  refine CommSq.HasLift.mk' ⟨k', ?_, ?_⟩
  · apply pullback.hom_ext
    · simpa only [k', Category.assoc, pullback.lift_fst] using lift.fac_left
    · simp only [k', Category.assoc, pullback.lift_snd]
      exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · apply pullback.hom_ext
    · simp only [Category.assoc, simplicialUndercategoryFiberChange_fst, k', pullback.lift_fst_assoc]
      exact hl
    · simp only [Category.assoc, simplicialUndercategoryFiberChange_snd, k', pullback.lift_snd]

private def cylinderHomotopyLocal {C D K : SSet.{v}} {M : IntervalCorrespondence C D}
    {l r : K ⟶ M.total} (F : M.Cylinder l r) : SSet.Homotopy l r where
  h := F.hom
  h₀ := F.atSource
  h₁ := F.atTarget
  rel := ((SSet.Subcomplex.isInitialBot (X := K)).isInitialObj (tensorRight (Δ[1] : SSet.{v}))).hom_ext _ _

private def cylinderComponentLocal {C D K : SSet.{v}} {M : IntervalCorrespondence C D}
    {l r : K ⟶ M.total} (F : M.Cylinder l r) (x : K _⦋0⦌) :
    SSet.Edge (l.app (op ⦋0⦌) x) (r.app (op ⦋0⦌) x) :=
  SSet.Edge.ofSimplicialObjectHomotopy (cylinderHomotopyLocal F).toSimplicialObjectHomotopy x

private theorem cylinderComponentLocal_yoneda {C D K : SSet.{v}} {M : IntervalCorrespondence C D}
    {l r : K ⟶ M.total} (F : M.Cylinder l r) (x : K _⦋0⦌) :
    SSet.yonedaEquiv.symm (cylinderComponentLocal F x).edge =
      IntervalCorrespondence.intervalEdge x ≫ F.hom :=
  simplicialHomotopy_component_yoneda (cylinderHomotopyLocal F) x

set_option backward.isDefEq.respectTransparency false in
/-- A left adjoint transfers the space-valued compact-test cone of any cocone via a covariant
zigzag of left fibrations, hence preserves and reflects whether `compactTestCone` is a colimit
diagram of spaces. -/
private theorem isColimitDiagram_compactTestCone_leftAdjoint_iff
    {C D K : SSet.{v}} [C.Quasicategory] [D.Quasicategory]
    {F : C ⟶ D} {G : D ⟶ C} (hAdj : IsQuasicategoryLeftAdjoint F G)
    (x : C _⦋0⦌) (c : simplicialRightCone K ⟶ D) :
    IsColimitDiagram (compactTestCone (F.app (op ⦋0⦌) x) c) ↔
      IsColimitDiagram (compactTestCone x (c ≫ G)) := by
  let N := CartesianIntervalCorrespondence.correspondence G
  let I := N.targetInclusion
  let J := N.sourceInclusion
  let β := c ≫ I
  let Q := toKanHomotopyCategory.{v}
  let : InnerFibration N.projection :=
    (CartesianIntervalCorrespondence.isCartesianFibration_correspondence G).innerFibration
  let : N.total.Quasicategory := quasicategory_of_innerFibration N.projection
  obtain ⟨H, hH⟩ := isAssociatedLeft_correspondence_of_isQuasicategoryLeftAdjoint hAdj
  let e := SSet.yonedaEquiv.symm (cylinderComponentLocal H x).edge
  have hE : e = IntervalCorrespondence.intervalEdge x ≫ H.hom :=
    cylinderComponentLocal_yoneda H x
  have hp : e ≫ N.projection = 𝟙 _ := by rw [hE, Category.assoc]; exact H.edge_over x
  have he : IsCocartesianEdge N.projection e := hE.symm ▸ hH x
  have h₀ : stdSimplex.δ (1 : Fin 2) ≫ e = SSet.const (J.app (op ⦋0⦌) x) :=
    (cylinderComponentLocal H x).δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _)
  have h₁ : stdSimplex.δ (0 : Fin 2) ≫ e = SSet.const (I.app (op ⦋0⦌) (F.app (op ⦋0⦌) x)) :=
    (cylinderComponentLocal H x).δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _)
  have htarget : ∀ z : (Δ[0] : SSet.{v}) ⟶ simplicialRightCone K,
      (z ≫ β) ≫ N.projection = stdSimplex.δ (0 : Fin 2) := by
    intro z
    have hi : I ≫ N.projection = stdSimplex.isTerminalObj₀.from D ≫ stdSimplex.δ (0 : Fin 2) := by
      change (N.target ≫ pullback.fst _ _) ≫ N.projection = _
      rw [Category.assoc, pullback.condition, ← Category.assoc]
      exact congrArg₂ (· ≫ ·) (stdSimplex.isTerminalObj₀.hom_ext _ _) stdSimplex.δ_zero_eq_const.symm
    rw [Category.assoc, show β = c ≫ I from rfl, Category.assoc, hi,
      ← Category.assoc c, ← Category.assoc,
      show z ≫ c ≫ stdSimplex.isTerminalObj₀.from D = 𝟙 _ from stdSimplex.isTerminalObj₀.hom_ext _ _,
      Category.id_comp]
  have hD : LeftFibrationCovariantZigzag (sliceRestrictionLocal (SSet.const (X := Δ[0]) (F.app (op ⦋0⦌) x)) c)
      (sliceRestrictionLocal (stdSimplex.δ (0 : Fin 2) ≫ e) β) := by
    rw [h₁]
    apply pointSliceRestriction_zigzag_local _ c I rfl
    intro y
    apply (hasSimplicialHomotopyInverse_leftMappingSpaceMap_iff_rightMappingSpaceMap I _ _).2
    let a := F.app (op ⦋0⦌) x
    let w := SSet.yonedaEquiv (y ≫ c)
    let : (LeanFormalizations.Quasicategories.rightMappingSpace a w).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex a w
    let : (LeanFormalizations.Quasicategories.rightMappingSpace
        (I.app (op ⦋0⦌) a) (I.app (op ⦋0⦌) w)).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
    have hTargetIso : IsIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap I a w) := by
      let P1 : ObjectProperty N.total.HomotopyCategory :=
        fun u ↦ N.projection.app (op ⦋0⦌) (SSet.HomotopyCategory.objEquiv u) =
          stdSimplex.obj₀Equiv.symm (1 : Fin 2)
      let eFib : correspondenceFiber N.projection (1 : Fin 2) ≅ (fullSubcategory N.total P1).toSSet :=
        { hom := SSet.Subcomplex.lift (pullback.fst N.projection _) (by
            apply range_le_fullSubcategory_of_vertices
            intro u
            have h := congrArg (fun f : correspondenceFiber N.projection 1 ⟶ Δ[1] ↦ f.app (op ⦋0⦌) u)
              (pullback.condition (f := N.projection) (g := SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))))
            exact h)
          inv := pullback.lift (fullSubcategory N.total P1).ι (stdSimplex.isTerminalObj₀.from _) (by
            apply SSet.hom_ext; rintro ⟨d⟩; induction d using SimplexCategory.rec with | _ n =>
            apply ConcreteCategory.hom_ext; intro σ; apply SSet.stdSimplex.ext; intro j
            have h := (mem_fullSubcategory_obj P1 σ.val).1 σ.property (SimplexCategory.const ⦋0⦌ ⦋n⦌ j)
            change N.projection.app (op ⦋0⦌) (N.total.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op σ.val) = _ at h
            rw [N.projection.naturality_apply] at h
            exact (congrArg SSet.stdSimplex.obj₀Equiv h).trans (Equiv.apply_symm_apply _ _))
          hom_inv_id := by
            apply pullback.hom_ext
            · simp
            · exact stdSimplex.isTerminalObj₀.hom_ext _ _
          inv_hom_id := by apply (cancel_mono (fullSubcategory N.total P1).ι).1; simp }
      have hIFac : I = (N.target ≫ eFib.hom) ≫ (fullSubcategory N.total P1).ι := by
        change N.target ≫ pullback.fst _ _ = _
        rw [Category.assoc, SSet.Subcomplex.lift_ι]
      change IsIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap I a w)
      rw [hIFac, rightMappingSpaceMap_comp]
      have : IsIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap (N.target ≫ eFib.hom) a w) := by
        let fIso := asIso N.target ≪≫ eFib
        rw [NatTrans.isIso_iff_isIso_app]
        intro ⟨d⟩
        induction d using SimplexCategory.rec with | _ n =>
        rw [isIso_iff_bijective]
        constructor
        · intro x₁ x₂ hx
          have hY : SSet.yonedaEquiv.symm x₁ ≫
              LeanFormalizations.Quasicategories.rightMappingSpaceMap fIso.hom a w =
              SSet.yonedaEquiv.symm x₂ ≫
              LeanFormalizations.Quasicategories.rightMappingSpaceMap fIso.hom a w := by
            apply SSet.yonedaEquiv.injective
            rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp,
              Equiv.apply_symm_apply, Equiv.apply_symm_apply]
            exact hx
          have hVal := congrArg (fun g ↦ (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv
            Δ[n] (fIso.hom.app (op ⦋0⦌) a) (fIso.hom.app (op ⦋0⦌) w) g).val) hY
          rw [LeanFormalizations.Quasicategories.rightMappingSpaceMap_homEquiv,
            LeanFormalizations.Quasicategories.rightMappingSpaceMap_homEquiv] at hVal
          exact SSet.yonedaEquiv.symm.injective
            ((LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv Δ[n] a w).injective
              (Subtype.ext ((cancel_mono fIso.hom).1 hVal)))
        · intro y
          let g := LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv
            Δ[n] (fIso.hom.app (op ⦋0⦌) a) (fIso.hom.app (op ⦋0⦌) w) (SSet.yonedaEquiv.symm y)
          have hA : fIso.inv.app (op ⦋0⦌) (fIso.hom.app (op ⦋0⦌) a) = a :=
            ConcreteCategory.congr_hom (NatTrans.congr_app fIso.hom_inv_id (op ⦋0⦌)) a
          have hW : fIso.inv.app (op ⦋0⦌) (fIso.hom.app (op ⦋0⦌) w) = w :=
            ConcreteCategory.congr_hom (NatTrans.congr_app fIso.hom_inv_id (op ⦋0⦌)) w
          let g' : { h : LeanFormalizations.Quasicategories.simplicialJoin Δ[n] Δ[0] ⟶ D //
              LeanFormalizations.Quasicategories.simplicialJoinInl Δ[n] Δ[0] ≫ h = SSet.const a ∧
              LeanFormalizations.Quasicategories.simplicialJoinInr Δ[n] Δ[0] ≫ h = SSet.const w } :=
            ⟨g.val ≫ fIso.inv,
              by rw [← Category.assoc, g.property.1, SSet.const_comp, hA],
              by rw [← Category.assoc, g.property.2, SSet.const_comp, hW]⟩
          refine ⟨SSet.yonedaEquiv
            ((LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv Δ[n] a w).symm g'), ?_⟩
          refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
          apply SSet.yonedaEquiv.symm.injective
          rw [Equiv.symm_apply_apply]
          apply (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv
            Δ[n] (fIso.hom.app (op ⦋0⦌) a) (fIso.hom.app (op ⦋0⦌) w)).injective
          apply Subtype.ext
          change (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv Δ[n]
            (fIso.hom.app (op ⦋0⦌) a) (fIso.hom.app (op ⦋0⦌) w)
            ((LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv Δ[n] a w).symm g' ≫
              LeanFormalizations.Quasicategories.rightMappingSpaceMap fIso.hom a w)).val = g.val
          rw [LeanFormalizations.Quasicategories.rightMappingSpaceMap_homEquiv,
            Equiv.apply_symm_apply]
          change (g.val ≫ fIso.inv) ≫ fIso.hom = g.val
          rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      have : IsIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap
          (fullSubcategory N.total P1).ι
          ((N.target ≫ eFib.hom).app (op ⦋0⦌) a)
          ((N.target ≫ eFib.hom).app (op ⦋0⦌) w)) :=
        isIso_rightMappingSpaceMap_fullSubcategory_ι P1 _ _
      infer_instance
    exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).1 (Q.map_isIso _)
  have hLast : LeftFibrationCovariantZigzag (sliceRestrictionLocal e β)
      (sliceRestrictionLocal (stdSimplex.δ (0 : Fin 2) ≫ e) β) := by
    apply sliceRestriction_zigzag_local e β (𝟙 N.total) (stdSimplex.δ (0 : Fin 2))
      (by rw [Category.comp_id]) (Category.comp_id _)
    intro v
    apply simplicialGeometricWeakEquivalences_of_homotopyInverse
    apply hasSimplicialHomotopyInverse_of_rlp_monomorphisms
    rw [SSet.rlp_monomorphisms]
    exact trivialKanFibrations_simplicialUndercategoryFiberRestrict e (stdSimplex.δ (0 : Fin 2))
      ((isCofinal_iff_isRightAnodyne_of_mono (stdSimplex.δ (0 : Fin 2))).1 isCofinal_terminalEndpoint)
      (v ≫ β)
  have hFirst : LeftFibrationCovariantZigzag (sliceRestrictionLocal e β)
      (sliceRestrictionLocal (stdSimplex.δ (1 : Fin 2) ≫ e) β) := by
    apply sliceRestriction_zigzag_local e β (𝟙 N.total) (stdSimplex.δ (1 : Fin 2))
      (by rw [Category.comp_id]) (Category.comp_id _)
    intro v
    exact simplicialGeometricWeakEquivalences_of_homotopyInverse
      (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
        (rlp_cocartesianFiberInitial_local N.projection e hp he (v ≫ β) (htarget v)))
  have hx : (CartesianIntervalCorrespondence.sourceCoordinate G).app (op ⦋0⦌) (J.app (op ⦋0⦌) x) = x :=
    ConcreteCategory.congr_hom
      (NatTrans.congr_app (CartesianIntervalCorrespondence.sourceInclusion_sourceCoordinate G) _) x
  have hC : LeftFibrationCovariantZigzag (sliceRestrictionLocal (stdSimplex.δ (1 : Fin 2) ≫ e) β)
      (sliceRestrictionLocal (SSet.const (X := Δ[0]) x) (c ≫ G)) := by
    have hpC : β ≫ CartesianIntervalCorrespondence.sourceCoordinate G = c ≫ G := by
      rw [show β = c ≫ N.targetInclusion from rfl, Category.assoc,
        CartesianIntervalCorrespondence.targetInclusion_sourceCoordinate]
    have hc := pointSliceRestriction_zigzag_local (J.app (op ⦋0⦌) x) β
      (CartesianIntervalCorrespondence.sourceCoordinate G) hpC (fun v ↦ by
        rw [show β = c ≫ I from rfl, ← Category.assoc, SSet.yonedaEquiv_comp]
        let q := CartesianIntervalCorrespondence.sourceCoordinate G
        let x' := J.app (op ⦋0⦌) x
        let y' := I.app (op ⦋0⦌) (SSet.yonedaEquiv (v ≫ c))
        let : (leftMappingSpace x' y').KanComplex := leftMappingSpace_kanComplex x' y'
        let : (cylinderMappingFiber x' y').KanComplex := cylinderMappingFiber_kanComplex x' y'
        let : (leftMappingSpace (q.app (op ⦋0⦌) x') (q.app (op ⦋0⦌) y')).KanComplex :=
          leftMappingSpace_kanComplex _ _
        let : (cylinderMappingFiber (q.app (op ⦋0⦌) x') (q.app (op ⦋0⦌) y')).KanComplex :=
          cylinderMappingFiber_kanComplex _ _
        have hi := CartesianIntervalCorrespondence.isIso_cylinderMappingFiberMap_sourceCoordinate G x
          (SSet.yonedaEquiv (v ≫ c))
        have hNat := congrArg Q.map (leftMappingSpaceToCylinderFiber_naturality q x' y')
        simp only [Functor.map_comp] at hNat
        let : IsIso (Q.map (leftMappingSpaceToCylinderFiber x' y')) :=
          (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
            (hasSimplicialHomotopyInverse_leftMappingSpaceToCylinderFiber x' y')
        let : IsIso (Q.map (leftMappingSpaceToCylinderFiber (q.app (op ⦋0⦌) x') (q.app (op ⦋0⦌) y'))) :=
          (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
            (hasSimplicialHomotopyInverse_leftMappingSpaceToCylinderFiber _ _)
        let : IsIso (Q.map (cylinderMappingFiberMap q x' y')) := Q.map_isIso _
        let : IsIso (Q.map (leftMappingSpaceMap q x' y') ≫
            Q.map (leftMappingSpaceToCylinderFiber (q.app (op ⦋0⦌) x') (q.app (op ⦋0⦌) y'))) :=
          hNat ▸ inferInstance
        have hIsoQ : IsIso (Q.map (leftMappingSpaceMap q x' y')) :=
          IsIso.of_isIso_comp_right (Q.map (leftMappingSpaceMap q x' y'))
            (Q.map (leftMappingSpaceToCylinderFiber (q.app (op ⦋0⦌) x') (q.app (op ⦋0⦌) y')))
        exact (isIso_toKanHomotopyCategory_map_iff_of_kan (leftMappingSpaceMap q x' y')).1 hIsoQ)
    rw [hx] at hc
    rwa [h₀]
  have hZig : LeftFibrationCovariantZigzag (sliceRestrictionLocal (SSet.const (X := Δ[0]) (F.app (op ⦋0⦌) x)) c)
      (sliceRestrictionLocal (SSet.const (X := Δ[0]) x) (c ≫ G)) :=
    Relation.EqvGen.trans _ _ _ hD (Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.symm _ _ hLast) (Relation.EqvGen.trans _ _ _ hFirst hC))
  rw [isColimitDiagram_compactTestCone_iff, isColimitDiagram_compactTestCone_iff]
  exact LeftFibrationCovariantZigzag.geometric_restriction_iff hZig
    (simplicialRightConeDiagram.app K)

/-- The canonical isomorphism `(ihom Δ[0]).obj X ≅ X` given by evaluation at the unique vertex. -/
private def ihomPointIso (X : SSet.{v}) : (ihom (Δ[0] : SSet.{v})).obj X ≅ X where
  hom := evalAtVertex (stdSimplex.obj₀Equiv.symm 0) X
  inv := curry (snd (Δ[0] : SSet.{v}) X)
  hom_inv_id := by
    apply (ihom.adjunction (Δ[0] : SSet.{v})).homEquiv _ _ |>.symm.injective
    change uncurry (evalAtVertex (stdSimplex.obj₀Equiv.symm 0) X ≫ curry (snd Δ[0] X)) =
      uncurry (𝟙 ((ihom (Δ[0] : SSet.{v})).obj X))
    rw [uncurry_natural_left, uncurry_curry, uncurry_id_eq_ev,
      CartesianMonoidalCategory.whiskerLeft_snd, ← Category.id_comp (evalAtVertex _ X),
      comp_evalAtVertex, uncurry_id_eq_ev, ← Category.assoc]
    have hId : snd (Δ[0] : SSet.{v}) ((ihom (Δ[0] : SSet.{v})).obj X) ≫
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) = 𝟙 _ := by
      apply CartesianMonoidalCategory.hom_ext
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp
    rw [hId, Category.id_comp]
  inv_hom_id := by
    rw [comp_evalAtVertex, uncurry_curry, CartesianMonoidalCategory.lift_snd]

private theorem pre_const_comp_ihomPointIso (K X : SSet.{v}) (k : K _⦋0⦌) :
    (pre (SSet.const k : (Δ[0] : SSet.{v}) ⟶ K)).app X ≫ (ihomPointIso X).hom =
      evalAtVertex k X := by
  change (pre (SSet.const k)).app X ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) X =
    𝟙 _ ≫ evalAtVertex k X
  rw [comp_evalAtVertex, comp_evalAtVertex]
  have hpre : uncurry ((pre (SSet.const k : (Δ[0] : SSet.{v}) ⟶ K)).app X) =
      (SSet.const k ▷ (ihom K).obj X) ≫ (ihom.ev K).app X := by
    change ((ihom.adjunction (Δ[0] : SSet.{v})).homEquiv _ _).symm
      (curry ((SSet.const k ▷ (ihom K).obj X) ≫ (ihom.ev K).app X)) = _
    exact uncurry_curry _
  rw [hpre, uncurry_id_eq_ev, ← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight,
    SSet.comp_const]

private theorem small_commaLink_local {Q : SSet.{u + 1}} [hQ : FunctorToTypes.Small.{u} Q]
    (P : ObjectProperty Q.HomotopyCategory) (x : Q _⦋0⦌) :
    FunctorToTypes.Small.{u} (PointwiseKanExtension.commaLink P x) := by
  rintro ⟨d⟩
  induction d using SimplexCategory.rec with
  | _ n =>
    let i := (fullSubcategory Q P).ι
    let σ := SSet.yonedaEquiv.symm x
    let p := simplicialOvercategoryProjection σ
    let e := simplicialOvercategoryHomEquiv σ (Δ[n] : SSet.{u + 1})
    let j := HigherToposTheory.simplicialJoinStdIso.{u + 1} n 0
    let : Small.{u} (Q _⦋n⦌) := hQ _
    let : Small.{u} ((fullSubcategory Q P : SSet.{u + 1}) _⦋n⦌) :=
      small_of_injective Subtype.val_injective
    let : Small.{u} (Q _⦋n + 0 + 1⦌) := hQ _
    refine small_of_injective (f := fun (z : (PointwiseKanExtension.commaLink P x) _⦋n⦌) ↦
      (SSet.yonedaEquiv (j.inv ≫ (e (SSet.yonedaEquiv.symm z ≫ pullback.fst p i)).val),
        (pullback.snd p i).app (op ⦋n⦌) z)) ?_
    intro a b h
    apply SSet.yonedaEquiv.symm.injective
    apply pullback.hom_ext
    · apply e.injective
      apply Subtype.ext
      exact (cancel_epi j.inv).1 (SSet.yonedaEquiv.injective (congrArg Prod.fst h))
    · apply SSet.yonedaEquiv.injective
      simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using congrArg Prod.snd h

private theorem small_cylinder_local {A B : SSet.{u + 1}} [hA : FunctorToTypes.Small.{u} A]
    [hB : FunctorToTypes.Small.{u} B] (δ : A ⟶ B) :
    FunctorToTypes.Small.{u} (LeftExtensionCylinder δ) := by
  intro d
  let L := LeftExtensionCylinder δ
  let : Small.{u} (A.obj d) := hA d
  let : Small.{u} ((Δ[1] : SSet.{u + 1}).obj d) := by
    let : Finite ((Δ[1] : SSet.{u + 1}).obj d) :=
      Finite.of_injective _ SSet.stdSimplex.objEquiv.injective
    infer_instance
  let : Small.{u} ((A ⊗ (Δ[1] : SSet.{u + 1})).obj d) :=
    inferInstanceAs (Small.{u} (A.obj d × (Δ[1] : SSet.{u + 1}).obj d))
  let : Small.{u} (B.obj d) := hB d
  let f : (A ⊗ (Δ[1] : SSet.{u + 1})).obj d ⊕ B.obj d → L.obj d :=
    Sum.elim ((LeftExtensionCylinder.prismIn δ).app d) ((LeftExtensionCylinder.targetIn δ).app d)
  apply small_of_surjective (f := f)
  intro x
  obtain ⟨y, hy⟩ | ⟨y, hy⟩ :=
    Types.eq_or_eq_of_isPushout ((LeftExtensionCylinder.isPushout δ).map ((evaluation _ _).obj d)) x
  · exact ⟨Sum.inl y, hy⟩
  · exact ⟨Sum.inr y, hy⟩

private theorem innerAnodyneExtensions_ulift_local {A B : SSet.{u}} {f : A ⟶ B}
    (hf : SSet.innerAnodyneExtensions f) :
    SSet.innerAnodyneExtensions ((SSet.uliftFunctor.{u + 1, u}).map f) := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let W := SSet.innerAnodyneExtensions.{u + 1}.inverseImage L
  have hI : SSet.innerHornInclusions.{u} ≤ W := by
    intro _ _ g hg
    simp only [SSet.innerHornInclusions_eq_iSup, iSup_iff] at hg
    obtain ⟨n, ⟨i, hi, hj⟩⟩ := hg
    let e : Arrow.mk (L.map (SSet.horn.{u} (n + 2) i).ι) ≅
        Arrow.mk (SSet.horn.{u + 1} (n + 2) i).ι :=
      Arrow.isoMk (uliftHornIso.{u, u + 1} (n + 2) i) (uliftStdIso.{u, u + 1} ⦋n + 2⦌)
        (uliftHornIso_ι (n + 2) i).symm
    exact (SSet.innerAnodyneExtensions.arrow_mk_iso_iff e).2 (SSet.innerAnodyneExtensions.horn_ι hi hj)
  let : PreservesColimitsOfSize.{u, u} L := by
    unfold L SSet.uliftFunctor; infer_instance
  let : PreservesColimitsOfSize.{0, 0} L := by
    unfold L SSet.uliftFunctor; infer_instance
  let : IsWeaklySaturated.{u} W :=
    { of_isPushout := fun sq h ↦ SSet.innerAnodyneExtensions.of_isPushout (sq.map L) h
      isStableUnderTransfiniteCompositionOfShape := fun J _ _ _ _ ↦ by
        let : PreservesWellOrderContinuousOfShape J L := ⟨fun _ _ ↦ inferInstance⟩
        rw [isStableUnderTransfiniteCompositionOfShape_iff]
        intro _ _ g hg
        exact SSet.innerAnodyneExtensions.transfiniteCompositionsOfShape_le J _
          (transfiniteCompositionsOfShape_map_of_preserves J L g hg)
      of_retract := fun h hg ↦ SSet.innerAnodyneExtensions.of_retract (h.map L) hg
      isStableUnderCoproductsOfShape := fun J ↦ by
        constructor
        intro X Y c₁ c₂ h₁ h₂ g hg φ hφ
        exact IsStableUnderColimitsOfShape.condition (W := SSet.innerAnodyneExtensions.{u + 1})
          (X ⋙ L) (Y ⋙ L) (L.mapCocone c₁) (L.mapCocone c₂) (isColimitOfPreserves L h₁)
          (isColimitOfPreserves L h₂) (Functor.whiskerRight g L) (fun j ↦ hg j) (L.map φ)
          (fun j ↦ by
            simp only [Functor.mapCocone_ι_app, Functor.whiskerRight_app, ← L.map_comp, hφ]) }
  have h : SSet.innerAnodyneExtensions.{u} ≤ W := by
    rw [SSet.innerAnodyneExtensions_eq_retracts_transfiniteCompositions]
    exact retracts_le_iff.mpr (transfiniteCompositions_le_iff.mpr
      (pushouts_le_iff.mpr (coproducts_le_iff.mpr hI)))
  exact h f hf

private theorem exists_small_kanShape_local {A B : SSet.{u + 1}} [FunctorToTypes.Small.{u} A]
    [FunctorToTypes.Small.{u} B] (δ : A ⟶ B) :
    ∃ (Q : SSet.{u + 1}) (_ : Q.Quasicategory) (_ : FunctorToTypes.Small.{u} Q)
      (p : Q ⟶ Δ[1]) (k : LeftExtensionCylinder δ ⟶ Q),
      SSet.innerAnodyneExtensions k ∧ k ≫ p = LeftExtensionCylinder.projection δ := by
  let L := LeftExtensionCylinder δ
  let : FunctorToTypes.Small.{u} L := small_cylinder_local δ
  let S := FunctorToTypes.shrink.{u} L
  let e := IndAmbient.shrinkLiftIso.{u, u + 1} L
  let Q₀ := quasicategoryReplacement.obj S
  let Q := (SSet.uliftFunctor.{u + 1, u}).obj Q₀
  let k : L ⟶ Q := e.inv ≫ (SSet.uliftFunctor.{u + 1, u}).map (quasicategoryReplacementUnit.app S)
  have hk : SSet.innerAnodyneExtensions k :=
    SSet.innerAnodyneExtensions.comp_mem _ _ (SSet.innerAnodyneExtensions.of_isIso e.inv)
      (innerAnodyneExtensions_ulift_local (innerAnodyneExtensions_quasicategoryReplacementUnit S))
  let : Q.Quasicategory := (quasicategory_ulift_iff Q₀).2 inferInstance
  let : (Δ[1] : SSet.{u + 1}).Quasicategory := quasicategory_stdSimplex 1
  let sq : CommSq (LeftExtensionCylinder.projection δ) k
      (terminal.from (Δ[1] : SSet.{u + 1})) (terminal.from Q) := ⟨terminal.hom_ext _ _⟩
  let : HasLiftingProperty k (terminal.from (Δ[1] : SSet.{u + 1})) :=
    hk _ (mem_innerFibrations _)
  exact ⟨Q, inferInstance, fun d ↦ Small.mk' Equiv.ulift, sq.lift, k, hk, sq.fac_left⟩

private theorem hasPointwiseExtensions_of_smallColimits_local {Q D : SSet.{u + 1}}
    [Q.Quasicategory] [D.Quasicategory] [FunctorToTypes.Small.{u} Q]
    (P : ObjectProperty Q.HomotopyCategory)
    (hD : PresheafAmbient.AdmitsSmallColimits.{u, u + 1} D) :
    PointwiseKanExtension.HasPointwiseExtensions P (terminal.from D) (terminal.from Q) := by
  let : (⊤_ SSet.{u + 1}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.id_mem _⟩
  intro F hF
  apply (PointwiseKanExtension.exists_pointwiseRelativeLeftKanExtension_iff P F (terminal.from D)
    (terminal.from Q) ((quasicategory_iff_categoricalFibrations_terminal_from D).1 inferInstance)
    hF).2
  intro x
  let : FunctorToTypes.Small.{u} (PointwiseKanExtension.commaLink P x) := small_commaLink_local P x
  obtain ⟨q, hq, hcol⟩ := hD
    (PointwiseKanExtension.linkProjection (fullSubcategory Q P).ι (SSet.yonedaEquiv.symm x) ≫ F)
  let q' : simplicialJoin (PointwiseKanExtension.commaLink P x) (Δ[0] : SSet.{u + 1}) ⟶ D := q
  refine ⟨q', hq, terminal.hom_ext _ _, ?_⟩
  rw [PointwiseKanExtension.isRelativeColimitDiagram_iff_rlp,
    ← isRelativeColimitDiagram_iff_shared, isRelativeColimitDiagram_terminal_iff]
  exact hcol

private def sourceComparisonLocal {A B Q : SSet.{u + 1}} {δ : A ⟶ B} {p : Q ⟶ Δ[1]}
    (k : LeftExtensionCylinder δ ⟶ Q) (hk : k ≫ p = LeftExtensionCylinder.projection δ) :
    A ⟶ (fullSubcategory Q (LeftKanExtension.zeroVertices p) : SSet.{u + 1}) :=
  (LeftKanExtension.isPullback_cylinder_source δ).isoPullback.hom ≫
    ((Over.pullback LeftKanExtension.zeroEndpoint.{u + 1}).map (Over.homMk k hk :
      Over.mk (LeftExtensionCylinder.projection δ) ⟶ Over.mk p)).left ≫
    (LeftKanExtension.zeroFiberIsoFullSubcategory p).hom

private theorem sourceComparisonLocal_ι {A B Q : SSet.{u + 1}} {δ : A ⟶ B} {p : Q ⟶ Δ[1]}
    (k : LeftExtensionCylinder δ ⟶ Q) (hk : k ≫ p = LeftExtensionCylinder.projection δ) :
    sourceComparisonLocal k hk ≫ (fullSubcategory Q (LeftKanExtension.zeroVertices p)).ι =
      LeftExtensionCylinder.sourceIn δ ≫ k := by
  unfold sourceComparisonLocal
  simp only [Category.assoc, LeftKanExtension.zeroFiberIsoFullSubcategory_hom_ι,
    Over.pullback_map_left, Over.mk_hom, Over.homMk_left]
  change (LeftKanExtension.isPullback_cylinder_source δ).isoPullback.hom ≫
    pullback.lift _ _ _ ≫ pullback.fst p LeftKanExtension.zeroEndpoint = _
  rw [pullback.lift_fst, ← Category.assoc, IsPullback.isoPullback_hom_fst,
    LeftExtensionCylinder.sourceIn, Category.assoc]

private theorem innerAnodyne_sourceComparisonLocal {A B Q : SSet.{u + 1}} {δ : A ⟶ B} {p : Q ⟶ Δ[1]}
    (k : LeftExtensionCylinder δ ⟶ Q) (hk : k ≫ p = LeftExtensionCylinder.projection δ)
    (hi : SSet.innerAnodyneExtensions k) :
    SSet.innerAnodyneExtensions (sourceComparisonLocal k hk) := by
  apply SSet.innerAnodyneExtensions.comp_mem _ _ (SSet.innerAnodyneExtensions.of_isIso _)
  apply SSet.innerAnodyneExtensions.comp_mem _ _ _ (SSet.innerAnodyneExtensions.of_isIso _)
  exact LeftKanExtension.zeroFiberMap_innerAnodyne _ _ k hi hk

private theorem trivial_of_innerAnodyne_pre_local {D V W : SSet.{u + 1}} [D.Quasicategory]
    {i : V ⟶ W} (hi : SSet.innerAnodyneExtensions i) :
    trivialKanFibrations ((pre i).app D) := by
  change SSet.modelCategoryQuillen.I.rlp _
  rw [← SSet.rlp_monomorphisms]
  exact hi.rlp_pre

private def terminalSectionSpaceIsoLocal {D A : SSet.{u + 1}} (g : A ⟶ ⊤_ SSet.{u + 1}) :
    sectionSpace (terminal.from D) g ≅ (ihom A).obj D where
  hom := pullback.fst _ _
  inv := pullback.lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _)
    ((IsTerminal.isTerminalObj (ihom A) _ terminalIsTerminal).hom_ext _ _)
  hom_inv_id := by
    apply pullback.hom_ext
    · simp
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  inv_hom_id := pullback.lift_fst _ _ _

private theorem exists_leftKanFamily_local {A B Q D : SSet.{u + 1}} [Q.Quasicategory] [D.Quasicategory]
    {δ : A ⟶ B} (p : Q ⟶ Δ[1]) (k : LeftExtensionCylinder δ ⟶ Q)
    (hi : SSet.innerAnodyneExtensions k) (hk : k ≫ p = LeftExtensionCylinder.projection δ)
    (h : PointwiseKanExtension.HasPointwiseExtensions (LeftKanExtension.zeroVertices p)
      (terminal.from D) (terminal.from Q)) :
    ∃ l : (ihom A).obj D ⟶ LeftKanExtension.zeroFiberLeftKanDiagrams p D,
      l ≫ LeftKanExtension.diagramRestriction p D k = 𝟙 _ := by
  let P := LeftKanExtension.zeroVertices p
  let f := terminal.from D
  let G := terminal.from Q
  let X := PointwiseKanExtension.pointwiseExtensions P f G
  let j := (fullSubcategory Q P).ι
  let r := sectionSpaceRestriction j f G
  let e := terminalSectionSpaceIsoLocal (D := D) G
  let e₀ := terminalSectionSpaceIsoLocal (D := D) (j ≫ G)
  let q := e₀.hom ≫ (pre (sourceComparisonLocal k hk)).app D
  let : (⊤_ SSet.{u + 1}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.id_mem _⟩
  have hp := (quasicategory_iff_categoricalFibrations_terminal_from D).1 inferInstance
  have hq : trivialKanFibrations q :=
    trivialKanFibrations.comp_mem _ _ (trivialKanFibrations.of_isIso e₀.hom)
      (trivial_of_innerAnodyne_pre_local (innerAnodyne_sourceComparisonLocal k hk hi))
  have hr : trivialKanFibrations (X.ι ≫ r) := by
    change trivialKanFibrations ((PointwiseKanExtension.pointwiseExtensions P f G).ι ≫
      sectionSpaceRestriction (fullSubcategory Q P).ι f G)
    rw [← PointwiseKanExtension.pointwiseRestriction_ι]
    have hTop : PointwiseKanExtension.commaColimitDiagrams P f G = ⊤ :=
      PointwiseKanExtension.commaColimitDiagrams_eq_top P f G h
    have hIsoC : IsIso (PointwiseKanExtension.commaColimitDiagrams P f G).ι :=
      ⟨SSet.Subcomplex.lift (𝟙 _) (by rw [hTop]; exact le_top),
        (cancel_mono (PointwiseKanExtension.commaColimitDiagrams P f G).ι).1
          (by rw [Category.assoc, SSet.Subcomplex.lift_ι, Category.comp_id, Category.id_comp]),
        SSet.Subcomplex.lift_ι _ _⟩
    exact trivialKanFibrations.comp_mem _ _
      (PointwiseKanExtension.trivialKanFibrations_pointwiseRestriction P f G hp)
      (trivialKanFibrations.of_isIso _)
  have hm : trivialKanFibrations ((X.ι ≫ r) ≫ q) :=
    trivialKanFibrations.comp_mem _ _ hr hq
  have hrlp : (monomorphisms SSet.{u + 1}).rlp ((X.ι ≫ r) ≫ q) := by
    change SSet.modelCategoryQuillen.I.rlp _ at hm
    rwa [SSet.rlp_monomorphisms]
  obtain ⟨s, _, hs, _, _, _⟩ := SSet.exists_coherentSection_of_rlp_monomorphisms hrlp
  let liftPt : (X : SSet.{u + 1}) ⟶ LeftKanExtension.zeroFiberLeftKanDiagrams p D :=
    SSet.Subcomplex.lift (X.ι ≫ e.hom) (by
      apply range_le_fullSubcategory_of_vertices
      intro w
      let w0 := X.ι.app (op ⦋0⦌) w
      have hw := (PointwiseKanExtension.mem_pointwiseExtensions_vertex P f G w0).1 w.property
      change LeftKanExtension.IsLeftKanFromZeroFiber p
        ((functionSpaceVertexEquiv Q D).symm ((pullback.fst ((ihom Q).map f)
          (functionSpaceDiagramPoint G)).app (op ⦋0⦌) w0))
      rw [← PointwiseKanExtension.strictSectionVertex_projection f G, Equiv.symm_apply_apply]
      exact (LeftKanExtension.isLeftKanFromZeroFiber_iff_pointwise p _).2 (hw.prefix_eq.symm ▸ hw))
  refine ⟨s ≫ liftPt, ?_⟩
  have hRest : r ≫ e₀.hom = e.hom ≫ (pre j).app D := pullback.lift_fst _ _ _
  have hcomp : e.hom ≫ (pre k).app D ≫ (pre (LeftExtensionCylinder.sourceIn δ)).app D =
      r ≫ q := by
    change e.hom ≫ _ = r ≫ e₀.hom ≫ _
    rw [← NatTrans.comp_app, ← pre_map, ← sourceComparisonLocal_ι k hk, pre_map,
      NatTrans.comp_app, ← Category.assoc, ← hRest, Category.assoc]
  unfold LeftKanExtension.diagramRestriction LeftKanExtension.cylinderFamily
  simp only [liftPt, Category.assoc, SSet.Subcomplex.lift_ι_assoc]
  change s ≫ X.ι ≫ e.hom ≫ (pre k).app D ≫ (pre (LeftExtensionCylinder.sourceIn δ)).app D = _
  rw [hcomp, ← Category.assoc X.ι]
  rwa [Category.assoc] at hs

/-- Existence of pointwise left Kan extension functors along any map of `u`-small simplicial sets
into a quasicategory admitting all `u`-small colimits (from `GeneralLeftKanExtensionAdjunction`). -/
private theorem exists_leftExtension_of_smallColimits_local {A B D : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} A] [FunctorToTypes.Small.{u} B] [D.Quasicategory]
    (δ : A ⟶ B) (hD : PresheafAmbient.AdmitsSmallColimits.{u, u + 1} D) :
    ∃ L : (ihom A).obj D ⟶ (ihom B).obj D,
      IsQuasicategoryLeftAdjoint L ((pre δ).app D) ∧
      ∀ F : A ⟶ D, ∃ H : LeftExtensionCylinder δ ⟶ D,
        LeftExtensionCylinder.sourceIn δ ≫ H = F ∧
        LeftExtensionCylinder.targetIn δ ≫ H =
          (functionSpaceVertexEquiv B D).symm (L.app (op ⦋0⦌) (functionSpaceVertexEquiv A D F)) ∧
        IsLeftKanExtensionAlong H := by
  obtain ⟨Q, hQ, hsmall, p, k, hi, hk⟩ := exists_small_kanShape_local δ
  let : Q.Quasicategory := hQ
  let : FunctorToTypes.Small.{u} Q := hsmall
  obtain ⟨l, hl⟩ := exists_leftKanFamily_local p k hi hk
    (hasPointwiseExtensions_of_smallColimits_local (LeftKanExtension.zeroVertices p) hD)
  refine ⟨(l ≫ LeftKanExtension.cylinderFamily p D k) ≫ (pre (LeftExtensionCylinder.targetIn δ)).app D,
    LeftKanExtension.leftKanExtension_isLeftAdjoint hi hk l hl, fun F ↦ ?_⟩
  let x := functionSpaceVertexEquiv A D F
  let y := l.app (op ⦋0⦌) x
  let G := (functionSpaceVertexEquiv Q D).symm y.val
  have hy : LeftKanExtension.IsLeftKanFromZeroFiber p G :=
    (mem_fullSubcategory_obj_zero (LeftKanExtension.zeroFiberLeftKanObjects p D) y.val).1 y.property
  have hVertex : functionSpaceVertexEquiv _ D (k ≫ G) =
      (l ≫ LeftKanExtension.cylinderFamily p D k).app (op ⦋0⦌) x := by
    rw [← functionSpaceVertexEquiv_pre, Equiv.apply_symm_apply]
    rfl
  refine ⟨k ≫ G, ?_, ?_, ⟨⟨Q, hQ, p, k, hi.categoricalEquivalence, hk, G, rfl, hy⟩⟩⟩
  · apply (functionSpaceVertexEquiv A D).injective
    rw [← functionSpaceVertexEquiv_pre, hVertex]
    have hx := ConcreteCategory.congr_hom (NatTrans.congr_app hl (op ⦋0⦌)) x
    change _ = x at hx
    exact hx
  · apply (functionSpaceVertexEquiv B D).injective
    rw [← functionSpaceVertexEquiv_pre, hVertex, Equiv.apply_symm_apply]
    rfl

/-- Local `u`-smallness of `(ihom K).obj C` for any `u`-small simplicial set `K` and any locally
`u`-small quasicategory `C`. -/
private theorem isLocallySmall_functor_of_small {K C : SSet.{u + 1}} [C.Quasicategory]
    (hK : FunctorToTypes.Small.{u} K) (hC : IsLocallySmallQuasicategory.{u, u + 1} C) :
    IsLocallySmallQuasicategory.{u, u + 1} ((ihom K).obj C) := by
  intro x y
  let a : Bool → ((Δ[0] : SSet.{u + 1}) ⟶ (ihom K).obj C) :=
    fun b ↦ SSet.yonedaEquiv.symm (if b then x else y)
  let A := functorFamilyVertexImage a
  let j := (ihom K).map A.ι
  have hSmall0 : Small.{u} ((Δ[0] : SSet.{u + 1}) _⦋0⦌) := by
    let : Finite ((Δ[0] : SSet.{u + 1}) _⦋0⦌) :=
      Finite.of_injective _ SSet.stdSimplex.obj₀Equiv.injective
    infer_instance
  obtain ⟨_, hF⟩ := essentiallySmall_functorFamilyVertexImage hK hSmall0 hC a
  let x' := SSet.yonedaEquiv (functorFamilyFactor a true)
  let y' := SSet.yonedaEquiv (functorFamilyFactor a false)
  have hx : j.app (op ⦋0⦌) x' = x := by
    change j.app (op ⦋0⦌) (SSet.yonedaEquiv _) = x
    rw [← SSet.yonedaEquiv_comp, functorFamilyFactor_comp]
    exact Equiv.apply_symm_apply _ _
  have hy : j.app (op ⦋0⦌) y' = y := by
    change j.app (op ⦋0⦌) (SSet.yonedaEquiv _) = y
    rw [← SSet.yonedaEquiv_comp, functorFamilyFactor_comp]
    exact Equiv.apply_symm_apply _ _
  let t := toFullVertexImage j
  let : IsIso t := isIso_toFullVertexImage_ihom_fullSubcategory K _
  let tx := t.app (op ⦋0⦌) x'
  let ty := t.app (op ⦋0⦌) y'
  obtain ⟨M, hMsmall, hMq, eM, heM⟩ := hF
  let : M.Quasicategory := hMq
  have hMloc : IsLocallySmallQuasicategory.{u, u + 1} M := by
    apply (locallySmallQuasicategory_iff_fullSubcategory_essentiallySmall M).2
    intro S _
    let FM := fullSubcategory M (fun z ↦ SSet.HomotopyCategory.objEquiv z ∈ S)
    exact ⟨FM.toSSet, fun d ↦ by let := hMsmall d; exact small_of_injective Subtype.val_injective,
      inferInstance, 𝟙 _, categoricalEquivalences.of_isIso _⟩
  have hFloc : IsLocallySmallQuasicategory.{u, u + 1} ((ihom K).obj A.toSSet) :=
    hMloc.of_categoricalEquivalences heM
  have hTloc : IsLocallySmallQuasicategory.{u, u + 1} (fullVertexImage j).toSSet :=
    hFloc.of_categoricalEquivalences (categoricalEquivalences.of_isIso t)
  have ht : IsEssentiallySmallSpace.{u, u + 1} (rightMappingSpace tx ty) := hTloc tx ty
  let i := (fullVertexImage j).ι
  have hi : IsIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap i tx ty) :=
    isIso_rightMappingSpaceMap_fullSubcategory_ι _ _ _
  obtain ⟨S₀, hS₀small, hS₀kan, g₀, hg₀⟩ := ht
  have hRight : IsEssentiallySmallSpace.{u, u + 1}
      (rightMappingSpace (i.app (op ⦋0⦌) tx) (i.app (op ⦋0⦌) ty)) :=
    ⟨S₀, hS₀small, hS₀kan,
      g₀ ≫ (rightMappingSpaceIso tx ty).hom ≫
        LeanFormalizations.Quasicategories.rightMappingSpaceMap i tx ty ≫
        (rightMappingSpaceIso _ _).inv,
      simplicialGeometricWeakEquivalences.comp_mem _ _ hg₀
        (simplicialGeometricWeakEquivalences.of_isIso _)⟩
  have htx : i.app (op ⦋0⦌) tx = x := by
    change (t ≫ i).app (op ⦋0⦌) x' = x
    rw [toFullVertexImage_ι]
    exact hx
  have hty : i.app (op ⦋0⦌) ty = y := by
    change (t ≫ i).app (op ⦋0⦌) y' = y
    rw [toFullVertexImage_ι]
    exact hy
  rwa [htx, hty] at hRight

/-- In a locally `u`-small `κ`-accessible quasicategory `C`, the full subcategory of `κ`-compact
objects is essentially `u`-small. -/
private theorem isEssentiallySmall_kappaCompactObjects {C : SSet.{u + 1}} [C.Quasicategory]
    {κ : Cardinal.{u}} (hLoc : IsLocallySmallQuasicategory.{u, u + 1} C)
    (hAcc : IsKappaAccessibleQuasicategory.{u + 1, u, u} C κ) :
    IsEssentiallySmallQuasicategory.{u, u + 1} (kappaCompactObjects.{u + 1, u, u} C κ).toSSet := by
  obtain ⟨I, rep, hRepComp, hRepCover⟩ := small_compactIsoClasses hAcc
  let V : Set (C _⦋0⦌) := Set.range rep
  let P_V : ObjectProperty C.HomotopyCategory := fun x ↦ SSet.HomotopyCategory.objEquiv x ∈ V
  let Pκ : ObjectProperty C.HomotopyCategory :=
    fun x ↦ IsKappaCompactObject.{u + 1, u, u} κ (SSet.HomotopyCategory.objEquiv x)
  have hSub : fullSubcategory C P_V ≤ kappaCompactObjects.{u + 1, u, u} C κ := by
    intro d σ hσ
    change σ ∈ (fullSubcategory C Pκ).obj d
    apply (mem_fullSubcategory_obj Pκ σ).2
    intro v
    rcases (mem_fullSubcategory_obj P_V σ).1 hσ v with ⟨i, hi⟩
    change IsKappaCompactObject.{u + 1, u, u} κ (C.map v.op σ)
    exact hi ▸ hRepComp i
  have hVSmall : IsEssentiallySmallQuasicategory.{u, u + 1} (fullSubcategory C P_V).toSSet :=
    (locallySmallQuasicategory_iff_fullSubcategory_essentiallySmall C).1 hLoc V (small_range rep)
  let inc : (fullSubcategory C P_V).toSSet ⟶ (kappaCompactObjects.{u + 1, u, u} C κ).toSSet :=
    SSet.Subcomplex.homOfLE hSub
  let : (kappaCompactObjects.{u + 1, u, u} C κ).toSSet.Quasicategory :=
    (inferInstance : (fullSubcategory C Pκ : SSet.{u + 1}).Quasicategory)
  have hIncFF : SimplicialMap.IsFullyFaithful inc := by
    let Q_V : ObjectProperty (kappaCompactObjects.{u + 1, u, u} C κ).toSSet.HomotopyCategory :=
      fun x ↦ P_V ((SSet.mapHomotopyCategory (kappaCompactObjects.{u + 1, u, u} C κ).ι).obj x)
    let eV : (fullSubcategory C P_V).toSSet ≅
        (fullSubcategory (kappaCompactObjects.{u + 1, u, u} C κ).toSSet Q_V).toSSet :=
      NatIso.ofComponents (fun d ↦ Equiv.toIso
        { toFun := fun x ↦ ⟨⟨x.val, hSub d x.property⟩, (mem_fullSubcategory_obj Q_V _).2 fun v ↦
            (mem_fullSubcategory_obj P_V x.val).1 x.property v⟩
          invFun := fun y ↦ ⟨y.val.val, (mem_fullSubcategory_obj P_V y.val.val).2 fun v ↦
            (mem_fullSubcategory_obj Q_V y.val).1 y.property v⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl })
        (fun _ ↦ by apply ConcreteCategory.hom_ext; intro _; rfl)
    have hFac : inc = eV.hom ≫
        (fullSubcategory (kappaCompactObjects.{u + 1, u, u} C κ).toSSet Q_V).ι := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
    have hEV : SimplicialMap.IsFullyFaithful eV.hom :=
      ((SimplicialMap.isGeometricEquivalence_iff eV.hom).1
        ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences eV.hom).2
          (categoricalEquivalences.of_isIso eV.hom))).1
    have hG : SimplicialMap.IsFullyFaithful
        (fullSubcategory (kappaCompactObjects.{u + 1, u, u} C κ).toSSet Q_V).ι :=
      isFullyFaithful_fullSubcategory_ι Q_V
    rw [hFac, SimplicialMap.IsFullyFaithful, Functor.map_comp]
    intro a b
    have : IsIso (simplicialGeometricWeakEquivalences.Q.map
        ((coherentRealization.map eV.hom).map a b)) := hEV a b
    have : IsIso (simplicialGeometricWeakEquivalences.Q.map
        ((coherentRealization.map
          (fullSubcategory (kappaCompactObjects.{u + 1, u, u} C κ).toSSet Q_V).ι).map
          ((coherentRealization.map eV.hom).obj a)
          ((coherentRealization.map eV.hom).obj b))) := hG _ _
    change IsIso (simplicialGeometricWeakEquivalences.Q.map
      ((coherentRealization.map eV.hom).map a b ≫
        (coherentRealization.map
          (fullSubcategory (kappaCompactObjects.{u + 1, u, u} C κ).toSSet Q_V).ι).map _ _))
    rw [Functor.map_comp]
    infer_instance
  have hIncEss : (SSet.mapHomotopyCategory inc).EssSurj := ⟨by
    intro z
    obtain ⟨y, rfl⟩ := SSet.HomotopyCategory.objEquiv.symm.surjective z
    obtain ⟨i, ⟨e⟩⟩ := hRepCover y.val ((mem_fullSubcategory_obj_zero Pκ y.val).1 y.property)
    let x : (fullSubcategory C P_V).toSSet _⦋0⦌ :=
      ⟨rep i, (mem_fullSubcategory_obj_zero P_V (rep i)).2 ⟨i, rfl⟩⟩
    obtain ⟨hFFκ⟩ := (isFullyFaithful_fullSubcategory_ι Pκ).ordinary
    let eC : (SSet.mapHomotopyCategory (kappaCompactObjects.{u + 1, u, u} C κ).ι).obj
        ((SSet.mapHomotopyCategory inc).obj (SSet.HomotopyCategory.mk x)) ≅
        (SSet.mapHomotopyCategory (kappaCompactObjects.{u + 1, u, u} C κ).ι).obj
          (SSet.HomotopyCategory.mk y) := e.symm
    exact ⟨SSet.HomotopyCategory.mk x, ⟨hFFκ.preimageIso eC⟩⟩⟩
  have hIncEq : SimplicialMap.IsCategoricalEquivalence inc :=
    (SimplicialMap.isGeometricEquivalence_iff inc).2 ⟨hIncFF, hIncEss⟩
  have hIncCat : SSet.categoricalEquivalences inc := hIncEq.categoricalEquivalences
  obtain ⟨M, hMs, hMq, fM, hfM⟩ := hVSmall
  exact ⟨M, hMs, hMq, fM ≫ inc, categoricalEquivalences.comp_mem _ _ hfM hIncCat⟩

/-- For a `u`-small simplicial set `K`, the object property on `h(Fun(K, C))` of diagrams whose
vertices are all `κ`-compact in `C`. -/
private def compactDiagramProperty (K C : SSet.{u + 1}) (κ : Cardinal.{u}) :
    ObjectProperty ((ihom K).obj C).HomotopyCategory :=
  fun x ↦ ∀ k : K _⦋0⦌,
    IsKappaCompactObject.{u + 1, u, u} κ
      ((evalAtVertex k C).app (op ⦋0⦌) (SSet.HomotopyCategory.objEquiv x))

/-- The full subcategory of `Fun(K, C)` on vertexwise `κ`-compact diagrams is essentially
`u`-small whenever `K` is `u`-small and `C` is locally `u`-small and `κ`-accessible. -/
private theorem isEssentiallySmall_compactDiagrams {K C : SSet.{u + 1}} [C.Quasicategory]
    {κ : Cardinal.{u}} (hK : FunctorToTypes.Small.{u} K)
    (hLoc : IsLocallySmallQuasicategory.{u, u + 1} C)
    (hAcc : IsKappaAccessibleQuasicategory.{u + 1, u, u} C κ) :
    IsEssentiallySmallQuasicategory.{u, u + 1}
      (fullSubcategory ((ihom K).obj C) (compactDiagramProperty K C κ)).toSSet := by
  let CK := kappaCompactObjects.{u + 1, u, u} C κ
  let Pκ : ObjectProperty C.HomotopyCategory :=
    fun x ↦ IsKappaCompactObject.{u + 1, u, u} κ (SSet.HomotopyCategory.objEquiv x)
  let : CK.toSSet.Quasicategory := (inferInstance : (fullSubcategory C Pκ : SSet.{u + 1}).Quasicategory)
  have hCKSmall : IsEssentiallySmallQuasicategory.{u, u + 1} CK.toSSet :=
    isEssentiallySmall_kappaCompactObjects hLoc hAcc
  obtain ⟨M, hMsmall, hMq, eM, heM⟩ := hCKSmall
  let : M.Quasicategory := hMq
  let j := (ihom K).map CK.ι
  have hIso : IsIso (toFullVertexImage j) := isIso_toFullVertexImage_ihom_fullSubcategory K _
  have hSubEq : fullVertexImage j =
      fullSubcategory ((ihom K).obj C) (compactDiagramProperty K C κ) := by
    apply le_antisymm
    · intro d σ hσ
      apply (mem_fullSubcategory_obj (compactDiagramProperty K C κ) σ).2
      intro v
      obtain ⟨z, hz⟩ := (mem_fullSubcategory_obj (fun a ↦ ∃ z, j.app (op ⦋0⦌) z = SSet.HomotopyCategory.objEquiv a) σ).1 hσ v
      intro k
      change IsKappaCompactObject.{u + 1, u, u} κ
        ((evalAtVertex k C).app (op ⦋0⦌) (((ihom K).obj C).map v.op σ))
      have hz' : ((ihom K).obj C).map v.op σ = j.app (op ⦋0⦌) z := hz.symm
      rw [hz']
      have hNat : (evalAtVertex k C).app (op ⦋0⦌) (j.app (op ⦋0⦌) z) =
          CK.ι.app (op ⦋0⦌) ((evalAtVertex k CK.toSSet).app (op ⦋0⦌) z) :=
        ConcreteCategory.congr_hom
          (NatTrans.congr_app (ihom_map_comp_evalAtVertex k CK.ι) (op ⦋0⦌)) z
      rw [hNat]
      exact (mem_fullSubcategory_obj_zero Pκ _).1 ((evalAtVertex k CK.toSSet).app (op ⦋0⦌) z).property
    · intro d σ hσ
      apply (mem_fullSubcategory_obj (fun a ↦ ∃ z, j.app (op ⦋0⦌) z = SSet.HomotopyCategory.objEquiv a) σ).2
      intro v
      have hv : ∀ k : K _⦋0⦌,
          IsKappaCompactObject.{u + 1, u, u} κ
            ((evalAtVertex k C).app (op ⦋0⦌) (((ihom K).obj C).map v.op σ)) :=
        (mem_fullSubcategory_obj (compactDiagramProperty K C κ) σ).1 hσ v
      let p : K ⟶ C := (functionSpaceVertexEquiv K C).symm (((ihom K).obj C).map v.op σ)
      have hpRange : SSet.Subcomplex.range p ≤ CK := by
        apply range_le_fullSubcategory_of_vertices
        intro k
        have hEval : p.app (op ⦋0⦌) k =
            (evalAtVertex k C).app (op ⦋0⦌) (((ihom K).obj C).map v.op σ) := by
          have h1 := comp_evalAtVertex k (SSet.yonedaEquiv.symm (((ihom K).obj C).map v.op σ))
          have h2 := congrArg SSet.yonedaEquiv h1
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h2
          rw [h2]
          have h4 : curry (fst K (Δ[0] : SSet.{u + 1}) ≫ p) =
              SSet.yonedaEquiv.symm (((ihom K).obj C).map v.op σ) := by
            apply SSet.yonedaEquiv.injective
            rw [Equiv.apply_symm_apply]
            exact Equiv.apply_symm_apply (functionSpaceVertexEquiv K C) _
          have hp : SSet.const k ≫ p = lift (SSet.const k) (𝟙 (Δ[0] : SSet.{u + 1})) ≫
              uncurry (SSet.yonedaEquiv.symm (((ihom K).obj C).map v.op σ)) := by
            rw [← h4, uncurry_curry, ← Category.assoc, CartesianMonoidalCategory.lift_fst]
          have h5 := congrArg SSet.yonedaEquiv hp
          rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h5
          exact h5
        rw [hEval]
        exact hv k
      let p' : K ⟶ CK.toSSet := SSet.Subcomplex.lift p hpRange
      refine ⟨functionSpaceVertexEquiv K CK.toSSet p', ?_⟩
      have hComp : p' ≫ CK.ι = p := SSet.Subcomplex.lift_ι p hpRange
      have hApp : j.app (op ⦋0⦌) (functionSpaceVertexEquiv K CK.toSSet p') =
          functionSpaceVertexEquiv K C (p' ≫ CK.ι) := by
        apply SSet.yonedaEquiv.symm.injective
        rw [← SSet.yonedaEquiv_symm_comp]
        change curry (fst K Δ[0] ≫ p') ≫ (ihom K).map CK.ι = curry (fst K Δ[0] ≫ p' ≫ CK.ι)
        rw [← curry_natural_right, Category.assoc]
      rw [hApp, hComp, Equiv.apply_symm_apply]
      rfl
  have hMFunSmall : FunctorToTypes.Small.{u} ((ihom K).obj M) := by
    intro d
    let T := SSet.stdSimplex.{u + 1}.obj d.unop
    have hT : FunctorToTypes.Small.{u} T := fun e ↦ by
      let : Finite (T.obj e) := Finite.of_injective _ SSet.stdSimplex.objEquiv.injective
      infer_instance
    let (e : SimplexCategoryᵒᵖ) : Small.{u} ((K ⊗ T).obj e) :=
      haveI := hK e
      haveI := hT e
      inferInstanceAs (Small.{u} (K.obj e × T.obj e))
    let (e : SimplexCategoryᵒᵖ) : Small.{u} (M.obj e) := hMsmall e
    let φ : ((ihom K).obj M).obj d → ((e : SimplexCategoryᵒᵖ) → (K ⊗ T).obj e → M.obj e) :=
      fun s e ↦ (functorSimplicialSetSimplexEquiv K M d.unop s).app e
    apply small_of_injective (f := φ)
    intro s t h
    apply (functorSimplicialSetSimplexEquiv K M d.unop).injective
    apply SSet.hom_ext
    intro e
    apply ConcreteCategory.hom_ext
    exact congrFun (congrFun h e)
  exact ⟨(ihom K).obj M, hMFunSmall, quasicategory_ihom K M,
    (ihom K).map eM ≫ toFullVertexImage j ≫ (SSet.Subcomplex.eqToIso hSubEq).hom,
    categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.ihom_map heM K)
      (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
        (categoricalEquivalences.of_isIso _))⟩

/-- Attaching a single nondegenerate inner horn `Λ[n, i] ↪ Δ[n]` along a monomorphism `σ : Δ[n] ⟶ Q`
produces an inner anodyne subcomplex inclusion `A ↪ B`. -/
private theorem innerAnodyne_subcomplex_attach_horn {Q : SSet.{v}} {n : ℕ} {i : Fin (n + 1)}
    (hi₀ : 0 < i) (hi₁ : i < Fin.last n)
    {A B : Q.Subcomplex} (hAB : A ≤ B) (σ : (Δ[n] : SSet.{v}) ⟶ Q) [Mono σ]
    (hUnion : ∀ d (x : Q.obj d), x ∈ B.obj d ↔ x ∈ A.obj d ∨ ∃ y, σ.app d y = x)
    (hInter : ∀ d (y : (Δ[n] : SSet.{v}).obj d), σ.app d y ∈ A.obj d ↔ y ∈ (SSet.horn n i).obj d) :
    SSet.innerAnodyneExtensions (SSet.Subcomplex.homOfLE hAB) := by
  classical
  let top : (SSet.horn n i).toSSet ⟶ A.toSSet :=
    SSet.Subcomplex.lift ((SSet.horn n i).ι ≫ σ) (by
      rintro d _ ⟨y, rfl⟩
      exact (hInter d y.val).2 y.property)
  let bot : (Δ[n] : SSet.{v}) ⟶ B.toSSet :=
    SSet.Subcomplex.lift σ (by
      rintro d _ ⟨y, rfl⟩
      exact (hUnion d (σ.app d y)).2 (Or.inr ⟨y, rfl⟩))
  have hComm : top ≫ SSet.Subcomplex.homOfLE hAB = (SSet.horn n i).ι ≫ bot := by
    apply (cancel_mono B.ι).1
    have hTop : top ≫ A.ι = (SSet.horn n i).ι ≫ σ := SSet.Subcomplex.lift_ι _ _
    have hBot : bot ≫ B.ι = σ := SSet.Subcomplex.lift_ι _ _
    rw [Category.assoc, SSet.Subcomplex.homOfLE_ι, hTop, Category.assoc, hBot]
  have hPush : IsPushout top (SSet.horn n i).ι (SSet.Subcomplex.homOfLE hAB) bot := by
    refine ⟨⟨hComm⟩, ⟨PushoutCocone.IsColimit.mk _ ?_ ?_ ?_ ?_⟩⟩
    · intro s
      refine
        { app := fun d ↦ TypeCat.ofHom fun x ↦
            if hx : x.val ∈ A.obj d then s.inl.app d ⟨x.val, hx⟩
            else s.inr.app d ((Or.resolve_left ((hUnion d x.val).1 x.property) hx).choose)
          naturality := fun {d₁ d₂} φ ↦ by
            apply ConcreteCategory.hom_ext
            intro x
            by_cases hx : x.val ∈ A.obj d₁
            · have hfx : Q.map φ x.val ∈ A.obj d₂ := A.map φ hx
              change (if h : Q.map φ x.val ∈ A.obj d₂ then _ else _) =
                s.pt.map φ (if h : x.val ∈ A.obj d₁ then _ else _)
              simp only [hfx, hx, ↓reduceDIte]
              exact ConcreteCategory.congr_hom (s.inl.naturality φ) ⟨x.val, hx⟩
            · let y := (Or.resolve_left ((hUnion d₁ x.val).1 x.property) hx).choose
              have hy : σ.app d₁ y = x.val :=
                (Or.resolve_left ((hUnion d₁ x.val).1 x.property) hx).choose_spec
              have hφy : σ.app d₂ ((Δ[n] : SSet.{v}).map φ y) = Q.map φ x.val := by
                rw [← hy]; exact ConcreteCategory.congr_hom (σ.naturality φ) y
              change (if h : Q.map φ x.val ∈ A.obj d₂ then _ else _) =
                s.pt.map φ (if h : x.val ∈ A.obj d₁ then _ else _)
              simp only [hx, ↓reduceDIte]
              by_cases hfx : Q.map φ x.val ∈ A.obj d₂
              · simp only [hfx, ↓reduceDIte]
                have hyHorn : (Δ[n] : SSet.{v}).map φ y ∈ (SSet.horn n i).obj d₂ :=
                  (hInter d₂ _).1 (hφy.symm ▸ hfx)
                have hTopEq : top.app d₂ ⟨(Δ[n] : SSet.{v}).map φ y, hyHorn⟩ = ⟨Q.map φ x.val, hfx⟩ :=
                  Subtype.ext hφy
                have hCond := ConcreteCategory.congr_hom (NatTrans.congr_app s.condition d₂)
                  ⟨(Δ[n] : SSet.{v}).map φ y, hyHorn⟩
                change s.inl.app d₂ (top.app d₂ _) = s.inr.app d₂ ((Δ[n] : SSet.{v}).map φ y) at hCond
                rw [hTopEq] at hCond
                exact hCond.trans (ConcreteCategory.congr_hom (s.inr.naturality φ) y)
              · simp only [hfx, ↓reduceDIte]
                have hInj : Function.Injective (σ.app d₂) := (mono_iff_injective (σ.app d₂)).1 inferInstance
                have hEq : (Or.resolve_left ((hUnion d₂ (Q.map φ x.val)).1 (B.map φ x.property)) hfx).choose =
                    (Δ[n] : SSet.{v}).map φ y :=
                  hInj ((Or.resolve_left ((hUnion d₂ (Q.map φ x.val)).1
                    (B.map φ x.property)) hfx).choose_spec.trans hφy.symm)
                rw [hEq]
                exact ConcreteCategory.congr_hom (s.inr.naturality φ) y }
    · intro s
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
      change (if h : x.val ∈ A.obj d then _ else _) = s.inl.app d x
      simp only [x.property, ↓reduceDIte]
      rfl
    · intro s
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro y
      change (if h : σ.app d y ∈ A.obj d then _ else _) = s.inr.app d y
      by_cases hA : σ.app d y ∈ A.obj d
      · simp only [hA, ↓reduceDIte]
        have hyHorn : y ∈ (SSet.horn n i).obj d := (hInter d y).1 hA
        have hCond := ConcreteCategory.congr_hom (NatTrans.congr_app s.condition d) ⟨y, hyHorn⟩
        exact hCond
      · simp only [hA, ↓reduceDIte]
        have hInj : Function.Injective (σ.app d) := (mono_iff_injective (σ.app d)).1 inferInstance
        congr 1
        exact hInj (Or.resolve_left ((hUnion d (σ.app d y)).1
          ((hUnion d (σ.app d y)).2 (Or.inr ⟨y, rfl⟩))) hA).choose_spec
    · intro s m hml hmr
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
      change m.app d x = if h : x.val ∈ A.obj d then _ else _
      by_cases hx : x.val ∈ A.obj d
      · simp only [hx, ↓reduceDIte]
        have := ConcreteCategory.congr_hom (NatTrans.congr_app hml d) ⟨x.val, hx⟩
        exact this
      · simp only [hx, ↓reduceDIte]
        let y := (Or.resolve_left ((hUnion d x.val).1 x.property) hx).choose
        have hy : σ.app d y = x.val :=
          (Or.resolve_left ((hUnion d x.val).1 x.property) hx).choose_spec
        have hBot : bot.app d y = x := Subtype.ext hy
        have := ConcreteCategory.congr_hom (NatTrans.congr_app hmr d) y
        change m.app d (bot.app d y) = s.inr.app d y at this
        rwa [hBot] at this
  exact SSet.innerAnodyneExtensions.of_isPushout hPush
    (SSet.innerAnodyneExtensions.horn_ι (n := n) (i := i) hi₀ hi₁)

/-- Helper: extracting the poset inequality from a composable chain in `nerve (ULift P)`. -/
private theorem nerve_obj_le {P : Type w} [PartialOrder P] {n : ℕ}
    (c : (nerve (ULift.{v} P)).obj (op ⦋n⦌)) {i j : Fin (n + 1)} (hij : i ≤ j) :
    (c.obj i).down ≤ (c.obj j).down := by
  have h : c.obj i ≤ c.obj j := leOfHom (c.map' i.1 j.1 hij (Nat.lt_succ_iff.mp j.isLt))
  exact h

private theorem mem_range_of_insert_eq_univ {α β : Type*} {f : β → α} {i j : α}
    (hSet : Set.range f ∪ {i} = Set.univ) (hne : j ≠ i) : j ∈ Set.range f :=
  ((Set.mem_union j _ _).1 (hSet.symm ▸ Set.mem_univ j)).resolve_right hne

/-- Three-vertex span poset `left ← zero → right`, whose nerve is isomorphic to `Λ[2, 0]`. -/
private inductive SpanVertex : Type where
  | zero
  | left
  | right
  deriving DecidableEq

private local instance : Fintype SpanVertex where
  elems := {.zero, .left, .right}
  complete x := by cases x <;> simp

private def spanVertexLE (a b : SpanVertex) : Prop :=
  match a, b with
  | .zero, _ => True
  | .left, .left => True
  | .right, .right => True
  | _, _ => False

private local instance : PartialOrder SpanVertex where
  le := spanVertexLE
  le_refl a := by cases a <;> trivial
  le_trans a b c hab hbc := by cases a <;> cases b <;> cases c <;> simp_all [spanVertexLE]
  le_antisymm a b hab hba := by cases a <;> cases b <;> simp_all [spanVertexLE]

private local instance (a b : SpanVertex) : Decidable (a ≤ b) :=
  match a, b with
  | .zero, _ => isTrue trivial
  | .left, .left => isTrue trivial
  | .right, .right => isTrue trivial
  | .left, .zero => isFalse id
  | .left, .right => isFalse id
  | .right, .zero => isFalse id
  | .right, .left => isFalse id

private def spanVertexToFin3 (a : SpanVertex) : Fin 3 :=
  match a with
  | .zero => 0
  | .left => 1
  | .right => 2

private def fin3ToSpanVertex (a : Fin 3) : SpanVertex :=
  match a with
  | ⟨0, _⟩ => .zero
  | ⟨1, _⟩ => .left
  | ⟨2, _⟩ => .right

/-- Explicit isomorphism `Λ[2, 0] ≅ nerve (ULift SpanVertex)`. -/
private def hornTwoZeroIsoNerveSpan :
    (SSet.horn (2 : ℕ) (0 : Fin 3)).toSSet ≅ nerve (ULift.{u + 1} SpanVertex) := by
  refine NatIso.ofComponents (fun ⟨d⟩ ↦ d.rec fun n ↦ Equiv.toIso
    { toFun := fun σ ↦ ComposableArrows.mkOfObjOfMapSucc
        (fun i ↦ ULift.up (fin3ToSpanVertex (SSet.stdSimplex.asOrderHom σ.val i)))
        (fun i ↦ homOfLE (show fin3ToSpanVertex (SSet.stdSimplex.asOrderHom σ.val i.castSucc) ≤
            fin3ToSpanVertex (SSet.stdSimplex.asOrderHom σ.val i.succ) from by
          have hle : SSet.stdSimplex.asOrderHom σ.val i.castSucc ≤
              SSet.stdSimplex.asOrderHom σ.val i.succ :=
            (SSet.stdSimplex.asOrderHom σ.val).monotone (Fin.castSucc_le_succ i)
          have hHorn := (SSet.mem_horn_iff (0 : Fin 3) σ.val).1 σ.property
          have h12 : ¬ (SSet.stdSimplex.asOrderHom σ.val i.castSucc = 1 ∧
              SSet.stdSimplex.asOrderHom σ.val i.succ = 2) := by
            rintro ⟨h1, h2⟩
            apply hHorn
            ext j
            simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_univ, iff_true]
            fin_cases j
            · exact Or.inr rfl
            · exact Or.inl ⟨i.castSucc, h1⟩
            · exact Or.inl ⟨i.succ, h2⟩
          generalize ha : SSet.stdSimplex.asOrderHom σ.val i.castSucc = a at hle h12 ⊢
          generalize hb : SSet.stdSimplex.asOrderHom σ.val i.succ = b at hle h12 ⊢
          fin_cases a <;> fin_cases b
          · trivial
          · trivial
          · trivial
          · exact absurd hle (by decide)
          · trivial
          · exact absurd ⟨rfl, rfl⟩ h12
          · exact absurd hle (by decide)
          · exact absurd hle (by decide)
          · trivial))
      invFun := fun c ↦
        ⟨SSet.stdSimplex.objEquiv.symm
          (SimplexCategory.Hom.mk ⟨fun i ↦ spanVertexToFin3 (c.obj i).down, fun i j hij ↦ by
            have hle : (c.obj i).down ≤ (c.obj j).down := nerve_obj_le c hij
            dsimp only
            cases h1 : (c.obj i).down <;> cases h2 : (c.obj j).down <;>
              rw [h1, h2] at hle <;> dsimp only [spanVertexToFin3]
            all_goals first | decide | dsimp only [LE.le, Preorder.toLE, PartialOrder.toPreorder, spanVertexLE] at hle⟩), by
          rw [SSet.mem_horn_iff]
          intro hSet
          have h1 := mem_range_of_insert_eq_univ hSet (j := (1 : Fin 3)) (by decide)
          have h2 := mem_range_of_insert_eq_univ hSet (j := (2 : Fin 3)) (by decide)
          rcases h1 with ⟨i, hi⟩
          rcases h2 with ⟨j, hj⟩
          have hci : (c.obj i).down = .left := by
            change spanVertexToFin3 (c.obj i).down = 1 at hi
            cases h : (c.obj i).down
            · rw [h] at hi; exact absurd hi (by decide)
            · rfl
            · rw [h] at hi; exact absurd hi (by decide)
          have hcj : (c.obj j).down = .right := by
            change spanVertexToFin3 (c.obj j).down = 2 at hj
            cases h : (c.obj j).down
            · rw [h] at hj; exact absurd hj (by decide)
            · rw [h] at hj; exact absurd hj (by decide)
            · rfl
          rcases le_total i j with hij | hji
          · have hle : (c.obj i).down ≤ (c.obj j).down := nerve_obj_le c hij
            rw [hci, hcj] at hle; exact hle
          · have hle : (c.obj j).down ≤ (c.obj i).down := nerve_obj_le c hji
            rw [hci, hcj] at hle; exact hle⟩
      left_inv := fun σ ↦ by
        apply Subtype.ext
        apply SSet.stdSimplex.ext
        intro i
        change spanVertexToFin3 (fin3ToSpanVertex (SSet.stdSimplex.asOrderHom σ.val i)) =
          SSet.stdSimplex.asOrderHom σ.val i
        generalize ha : SSet.stdSimplex.asOrderHom σ.val i = a
        fin_cases a <;> rfl
      right_inv := fun c ↦ by
        refine ComposableArrows.ext (fun i ↦ ULift.ext ?_) (by subsingleton)
        change fin3ToSpanVertex (spanVertexToFin3 (c.obj i).down) = (c.obj i).down
        cases (c.obj i).down <;> rfl })
    (by
      rintro ⟨d₁⟩ ⟨d₂⟩ φ
      induction d₁ using SimplexCategory.rec with | _ n₁ =>
      induction d₂ using SimplexCategory.rec with | _ n₂ =>
      apply ConcreteCategory.hom_ext
      intro σ
      refine ComposableArrows.ext (fun i ↦ rfl) (by subsingleton))

/-- Explicit isomorphism `Δ[2] ≅ nerve (ULift (Fin 3))`. -/
private def stdSimplexTwoIsoNerveFin3 :
    (Δ[2] : SSet.{u + 1}) ≅ nerve (ULift.{u + 1} (Fin 3)) :=
  NatIso.ofComponents (fun ⟨d⟩ ↦ d.rec fun n ↦ Equiv.toIso
    { toFun := fun σ ↦ ComposableArrows.mkOfObjOfMapSucc
        (fun i ↦ ULift.up (SSet.stdSimplex.asOrderHom σ i))
        (fun i ↦ homOfLE ((SSet.stdSimplex.asOrderHom σ).monotone (Fin.castSucc_le_succ i)))
      invFun := fun c ↦ SSet.stdSimplex.objEquiv.symm
        (SimplexCategory.Hom.mk ⟨fun i ↦ (c.obj i).down, fun i j hij ↦ nerve_obj_le c hij⟩)
      left_inv := fun σ ↦ SSet.stdSimplex.ext _ _ (fun _ ↦ rfl)
      right_inv := fun c ↦ ComposableArrows.ext (fun _ ↦ rfl) (by subsingleton) })
    (by
      rintro ⟨d₁⟩ ⟨d₂⟩ φ
      induction d₁ using SimplexCategory.rec with | _ n₁ =>
      induction d₂ using SimplexCategory.rec with | _ n₂ =>
      apply ConcreteCategory.hom_ext
      intro σ
      exact ComposableArrows.ext (fun _ ↦ rfl) (by subsingleton))

/-- The augmented poset `Unit ⊕ P` modeling the left Kan extension shape of `const k : Δ[0] ⟶ nerve P`:
`inl () ≤ inr b ↔ k ≤ b`, with `inl ()` at time `0` and `inr P` at time `1`. -/
private structure PosetLeftKanShape (P : Type) [PartialOrder P] (k : P) where
  val : Unit ⊕ P

private def posetLeftKanLE {P : Type} [PartialOrder P] (k : P)
    (x y : PosetLeftKanShape P k) : Prop :=
  match x.val, y.val with
  | Sum.inl (), Sum.inl () => True
  | Sum.inl (), Sum.inr b => k ≤ b
  | Sum.inr a, Sum.inr b => a ≤ b
  | Sum.inr _, Sum.inl () => False

private theorem posetLeftKanShape_eq_mk {P : Type} [PartialOrder P] {k : P}
    {x : PosetLeftKanShape P k} {v : Unit ⊕ P} (h : x.val = v) :
    x = PosetLeftKanShape.mk v := by
  cases x; exact congrArg PosetLeftKanShape.mk h

private local instance {P : Type} [PartialOrder P] (k : P) :
    PartialOrder (PosetLeftKanShape P k) where
  le := posetLeftKanLE k
  le_refl x := by
    rcases x with ⟨⟨⟩ | a⟩
    · trivial
    · exact le_rfl
  le_trans x y z hxy hyz := by
    rcases x with ⟨⟨⟩ | a⟩ <;> rcases y with ⟨⟨⟩ | b⟩ <;> rcases z with ⟨⟨⟩ | c⟩
    · trivial
    · exact hyz
    · exact hyz.elim
    · exact le_trans hxy hyz
    · exact hxy.elim
    · exact hxy.elim
    · exact hyz.elim
    · exact le_trans hxy hyz
  le_antisymm x y hxy hyx := by
    rcases x with ⟨⟨⟩ | a⟩ <;> rcases y with ⟨⟨⟩ | b⟩
    · rfl
    · exact hyx.elim
    · exact hxy.elim
    · exact congrArg (fun v ↦ PosetLeftKanShape.mk (Sum.inr v)) (le_antisymm hxy hyx)

private def posetLeftKanProj {P : Type} [PartialOrder P] (k : P) :
    nerve (ULift.{u + 1} (PosetLeftKanShape P k)) ⟶ (Δ[1] : SSet.{u + 1}) :=
  { app := fun ⟨d⟩ ↦ d.rec fun n ↦ TypeCat.ofHom fun c ↦
      SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨(fun i ↦
        match (c.obj i).down.val with
        | Sum.inl () => (0 : Fin 2)
        | Sum.inr _ => (1 : Fin 2)), fun i j hij ↦ by
        have hle : (c.obj i).down ≤ (c.obj j).down := nerve_obj_le c hij
        dsimp only
        rcases h1 : (c.obj i).down with ⟨⟨⟩ | a⟩ <;> rcases h2 : (c.obj j).down with ⟨⟨⟩ | b⟩
        · exact Fin.le_refl _
        · exact Fin.zero_le _
        · rw [h1, h2] at hle; exact hle.elim
        · exact Fin.le_refl _⟩)
    naturality := fun {d₁ d₂} φ ↦ by
      rcases d₁ with ⟨d₁⟩; rcases d₂ with ⟨d₂⟩
      induction d₁ using SimplexCategory.rec with | _ n₁ =>
      induction d₂ using SimplexCategory.rec with | _ n₂ =>
      apply ConcreteCategory.hom_ext; intro c
      exact SSet.stdSimplex.ext _ _ (fun _ ↦ rfl) }

private def posetLeftKanMap {P : Type} [PartialOrder P] (k : P) :
    LeftExtensionCylinder (SSet.const (nerveEquiv.symm (ULift.up k)) :
      (Δ[0] : SSet.{u + 1}) ⟶ nerve (ULift.{u + 1} P)) ⟶
      nerve (ULift.{u + 1} (PosetLeftKanShape P k)) :=
  pushout.desc
    { app := fun ⟨d⟩ ↦ d.rec fun n ↦ TypeCat.ofHom fun ⟨_, t⟩ ↦
        ComposableArrows.mkOfObjOfMapSucc
          (fun i ↦ ULift.up (if SSet.stdSimplex.asOrderHom t i = 0 then
            PosetLeftKanShape.mk (Sum.inl ()) else PosetLeftKanShape.mk (Sum.inr k)))
          (fun i ↦ homOfLE (show (if SSet.stdSimplex.asOrderHom t i.castSucc = 0 then
              PosetLeftKanShape.mk (Sum.inl ()) else PosetLeftKanShape.mk (Sum.inr k)) ≤
              (if SSet.stdSimplex.asOrderHom t i.succ = 0 then
              PosetLeftKanShape.mk (Sum.inl ()) else PosetLeftKanShape.mk (Sum.inr k)) from by
            have hle := (SSet.stdSimplex.asOrderHom t).monotone (Fin.castSucc_le_succ i)
            generalize ha : SSet.stdSimplex.asOrderHom t i.castSucc = a at hle ⊢
            generalize hb : SSet.stdSimplex.asOrderHom t i.succ = b at hle ⊢
            fin_cases a <;> fin_cases b
            · trivial
            · exact le_rfl
            · exact absurd hle (by decide)
            · exact le_rfl))
      naturality := fun {d₁ d₂} φ ↦ by
        rcases d₁ with ⟨d₁⟩; rcases d₂ with ⟨d₂⟩
        induction d₁ using SimplexCategory.rec with | _ n₁ =>
        induction d₂ using SimplexCategory.rec with | _ n₂ =>
        apply ConcreteCategory.hom_ext; rintro ⟨_, t⟩
        exact ComposableArrows.ext (fun _ ↦ rfl) (by subsingleton) }
    { app := fun ⟨d⟩ ↦ d.rec fun n ↦ TypeCat.ofHom fun c ↦
        ComposableArrows.mkOfObjOfMapSucc
          (fun i ↦ ULift.up (PosetLeftKanShape.mk (Sum.inr (c.obj i).down)))
          (fun i ↦ homOfLE (show PosetLeftKanShape.mk (Sum.inr (c.obj i.castSucc).down) ≤
              PosetLeftKanShape.mk (Sum.inr (c.obj i.succ).down) from
            nerve_obj_le c (Fin.castSucc_le_succ i)))
      naturality := fun {d₁ d₂} φ ↦ by
        rcases d₁ with ⟨d₁⟩; rcases d₂ with ⟨d₂⟩
        induction d₁ using SimplexCategory.rec with | _ n₁ =>
        induction d₂ using SimplexCategory.rec with | _ n₂ =>
        apply ConcreteCategory.hom_ext; intro c
        exact ComposableArrows.ext (fun _ ↦ rfl) (by subsingleton) }
    (by
      apply SSet.hom_ext; rintro ⟨d⟩
      induction d using SimplexCategory.rec with | _ n =>
      apply ConcreteCategory.hom_ext; intro _
      refine ComposableArrows.ext (fun i ↦ ?_) (by subsingleton)
      change ULift.up (if (1 : Fin 2) = 0 then PosetLeftKanShape.mk (Sum.inl ())
        else PosetLeftKanShape.mk (Sum.inr k)) = ULift.up (PosetLeftKanShape.mk (Sum.inr k))
      rfl)

set_option backward.isDefEq.respectTransparency false in
private theorem posetLeftKanMap_proj {P : Type} [PartialOrder P] (k : P) :
    posetLeftKanMap.{u} k ≫ posetLeftKanProj k =
      LeftExtensionCylinder.projection (SSet.const (nerveEquiv.symm (ULift.up k)) :
        (Δ[0] : SSet.{u + 1}) ⟶ nerve (ULift.{u + 1} P)) := by
  apply pushout.hom_ext
  · rw [← Category.assoc, LeftExtensionCylinder.prismIn_projection]
    dsimp only [posetLeftKanMap]
    rw [pushout.inl_desc]
    apply SSet.hom_ext; rintro ⟨d⟩
    induction d using SimplexCategory.rec with | _ n =>
    apply ConcreteCategory.hom_ext; rintro ⟨_, t⟩
    apply SSet.stdSimplex.ext; intro i
    change (match (if SSet.stdSimplex.asOrderHom t i = 0 then PosetLeftKanShape.mk (Sum.inl ())
        else PosetLeftKanShape.mk (Sum.inr k)).val with
      | Sum.inl () => (0 : Fin 2)
      | Sum.inr _ => 1) = SSet.stdSimplex.asOrderHom t i
    generalize ha : SSet.stdSimplex.asOrderHom t i = a
    fin_cases a <;> rfl
  · rw [← Category.assoc, LeftExtensionCylinder.targetIn_projection]
    dsimp only [posetLeftKanMap]
    rw [pushout.inr_desc]
    apply SSet.hom_ext; rintro ⟨d⟩
    induction d using SimplexCategory.rec with | _ n =>
    apply ConcreteCategory.hom_ext; intro c
    exact SSet.stdSimplex.ext _ _ (fun _ ↦ rfl)

/-- The canonical map `LeftExtensionCylinder (const k) ⟶ nerve (ULift (PosetLeftKanShape P k))`
is always a monomorphism, and its range consists of simplices whose vertices all lie in
`{inl (), inr k}` or all lie in `inr P`. -/
private theorem mono_posetLeftKanMap {P : Type} [PartialOrder P] (k : P) :
    Mono (posetLeftKanMap.{u} k) := by
  classical
  let δ : (Δ[0] : SSet.{u + 1}) ⟶ nerve (ULift.{u + 1} P) :=
    SSet.const (nerveEquiv.symm (ULift.up k))
  let Q := nerve (ULift.{u + 1} (PosetLeftKanShape P k))
  let R : Q.Subcomplex :=
    { obj := fun ⟨d⟩ ↦ d.rec fun n ↦
        { c | (∀ i, (c.obj i).down.val = Sum.inl () ∨ (c.obj i).down.val = Sum.inr k) ∨
              (∀ i, ∃ a : P, (c.obj i).down.val = Sum.inr a) }
      map := fun {d₁ d₂} φ c hc ↦ by
        rcases d₁ with ⟨d₁⟩; rcases d₂ with ⟨d₂⟩
        induction d₁ using SimplexCategory.rec with | _ n₁ =>
        induction d₂ using SimplexCategory.rec with | _ n₂ =>
        rcases hc with h1 | h2
        · exact Or.inl (fun i ↦ h1 (φ.unop.toOrderHom i))
        · exact Or.inr (fun i ↦ h2 (φ.unop.toOrderHom i)) }
  have hPrismIn : SSet.Subcomplex.range (LeftExtensionCylinder.prismIn δ ≫ posetLeftKanMap k) ≤ R := by
    rintro ⟨e⟩ _ ⟨⟨u, t⟩, rfl⟩
    induction e using SimplexCategory.rec with | _ n =>
    have hEval : (LeftExtensionCylinder.prismIn δ ≫ posetLeftKanMap k).app (op ⦋n⦌) (u, t) =
        ComposableArrows.mkOfObjOfMapSucc
          (fun i ↦ ULift.up (if SSet.stdSimplex.asOrderHom t i = 0 then
            PosetLeftKanShape.mk (Sum.inl ()) else PosetLeftKanShape.mk (Sum.inr k)))
          (fun i ↦ homOfLE (show (if SSet.stdSimplex.asOrderHom t i.castSucc = 0 then
              PosetLeftKanShape.mk (Sum.inl ()) else PosetLeftKanShape.mk (Sum.inr k)) ≤
              (if SSet.stdSimplex.asOrderHom t i.succ = 0 then
              PosetLeftKanShape.mk (Sum.inl ()) else PosetLeftKanShape.mk (Sum.inr k)) from by
            have hle := (SSet.stdSimplex.asOrderHom t).monotone (Fin.castSucc_le_succ i)
            generalize ha : SSet.stdSimplex.asOrderHom t i.castSucc = a at hle ⊢
            generalize hb : SSet.stdSimplex.asOrderHom t i.succ = b at hle ⊢
            fin_cases a <;> fin_cases b
            · trivial
            · exact le_rfl
            · exact absurd hle (by decide)
            · exact le_rfl)) := by
      dsimp only [posetLeftKanMap]; rw [pushout.inl_desc]; rfl
    rw [hEval]
    left; intro i
    change (if SSet.stdSimplex.asOrderHom t i = 0 then PosetLeftKanShape.mk (Sum.inl ())
      else PosetLeftKanShape.mk (Sum.inr k)).val = _ ∨ _
    by_cases ht : SSet.stdSimplex.asOrderHom t i = 0
    · left; simp [ht]
    · right; simp [ht]
  have hTargetIn : SSet.Subcomplex.range (LeftExtensionCylinder.targetIn δ ≫ posetLeftKanMap k) ≤ R := by
    rintro ⟨e⟩ _ ⟨c, rfl⟩
    induction e using SimplexCategory.rec with | _ n =>
    have hEval : (LeftExtensionCylinder.targetIn δ ≫ posetLeftKanMap k).app (op ⦋n⦌) c =
        ComposableArrows.mkOfObjOfMapSucc
          (fun i ↦ ULift.up (PosetLeftKanShape.mk (Sum.inr (c.obj i).down)))
          (fun i ↦ homOfLE (show PosetLeftKanShape.mk (Sum.inr (c.obj i.castSucc).down) ≤
              PosetLeftKanShape.mk (Sum.inr (c.obj i.succ).down) from
            nerve_obj_le c (Fin.castSucc_le_succ i))) := by
      dsimp only [posetLeftKanMap]; rw [pushout.inr_desc]; rfl
    rw [hEval]
    right; intro i; exact ⟨(c.obj i).down, rfl⟩
  let toR : LeftExtensionCylinder δ ⟶ R.toSSet :=
    pushout.desc
      (SSet.Subcomplex.lift (LeftExtensionCylinder.prismIn δ ≫ posetLeftKanMap k) hPrismIn)
      (SSet.Subcomplex.lift (LeftExtensionCylinder.targetIn δ ≫ posetLeftKanMap k) hTargetIn)
      (by
        apply (cancel_mono R.ι).1
        simp only [Category.assoc, SSet.Subcomplex.lift_ι]
        rw [← Category.assoc, LeftExtensionCylinder.timeOne_prismIn, Category.assoc])
  have hFac : toR ≫ R.ι = posetLeftKanMap k := by
    apply pushout.hom_ext
    · rw [← Category.assoc, pushout.inl_desc, SSet.Subcomplex.lift_ι]
    · rw [← Category.assoc, pushout.inr_desc, SSet.Subcomplex.lift_ι]
  let fromR : R.toSSet ⟶ LeftExtensionCylinder δ :=
    { app := fun ⟨d⟩ ↦ d.rec fun n ↦ TypeCat.ofHom fun c ↦
        if h : ∀ i, ∃ a : P, (c.val.obj i).down.val = Sum.inr a then
          (LeftExtensionCylinder.targetIn δ).app (op ⦋n⦌)
            (ComposableArrows.mkOfObjOfMapSucc
              (fun i ↦ ULift.up (h i).choose)
              (fun i ↦ homOfLE (show (h i.castSucc).choose ≤ (h i.succ).choose from by
                have hle : (c.val.obj i.castSucc).down ≤ (c.val.obj i.succ).down :=
                  nerve_obj_le c.val (Fin.castSucc_le_succ i)
                have h1 := posetLeftKanShape_eq_mk (h i.castSucc).choose_spec
                have h2 := posetLeftKanShape_eq_mk (h i.succ).choose_spec
                rw [h1, h2] at hle; exact hle)))
        else
          (LeftExtensionCylinder.prismIn δ).app (op ⦋n⦌)
            (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0),
             (posetLeftKanProj k).app (op ⦋n⦌) c.val)
      naturality := fun {d₁ d₂} φ ↦ by
        rcases d₁ with ⟨d₁⟩; rcases d₂ with ⟨d₂⟩
        induction d₁ using SimplexCategory.rec with | _ n₁ =>
        induction d₂ using SimplexCategory.rec with | _ n₂ =>
        apply ConcreteCategory.hom_ext; intro c
        by_cases h1 : ∀ i, ∃ a : P, (c.val.obj i).down.val = Sum.inr a
        · have h2 : ∀ i, ∃ a : P, ((R.toSSet.map φ c).val.obj i).down.val = Sum.inr a :=
            fun i ↦ h1 (φ.unop.toOrderHom i)
          change (if _ : _ then _ else _) = (LeftExtensionCylinder δ).map φ (if _ : _ then _ else _)
          split_ifs with h2'
          · let arr1 : (nerve (ULift.{u + 1} P)).obj (op ⦋n₁⦌) :=
              ComposableArrows.mkOfObjOfMapSucc (fun i ↦ ULift.up (h1 i).choose)
                (fun i ↦ homOfLE (show (h1 i.castSucc).choose ≤ (h1 i.succ).choose from by
                  have hle : (c.val.obj i.castSucc).down ≤ (c.val.obj i.succ).down :=
                    nerve_obj_le c.val (Fin.castSucc_le_succ i)
                  have ha := posetLeftKanShape_eq_mk (h1 i.castSucc).choose_spec
                  have hb := posetLeftKanShape_eq_mk (h1 i.succ).choose_spec
                  rw [ha, hb] at hle; exact hle))
            have hNat := ConcreteCategory.congr_hom ((LeftExtensionCylinder.targetIn δ).naturality φ) arr1
            rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hNat
            rw [← hNat]
            congr 1
          · exact absurd h2 h2'
        · have hAll := Or.resolve_right c.property h1
          change (if _ : _ then _ else _) = (LeftExtensionCylinder δ).map φ (if _ : _ then _ else _)
          split_ifs with h2
          · have hEqK : ∀ i, (h2 i).choose = k := fun i ↦ by
              rcases hAll (φ.unop.toOrderHom i) with h0 | hk
              · exact absurd ((h2 i).choose_spec.symm.trans h0) (by simp)
              · exact Sum.inr.inj ((h2 i).choose_spec.symm.trans hk)
            have hT1 : (posetLeftKanProj k).app (op ⦋n₂⦌) (Q.map φ c.val) =
                (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]).app
                  (op ⦋n₂⦌) (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋n₂⦌ ⦋0⦌ 0)) := by
              apply SSet.stdSimplex.ext; intro i
              change (match ((Q.map φ c.val).obj i).down.val with
                | Sum.inl () => (0 : Fin 2)
                | Sum.inr _ => 1) = 1
              rw [show ((Q.map φ c.val).obj i).down.val = Sum.inr (h2 i).choose from (h2 i).choose_spec]
            have hNat := ConcreteCategory.congr_hom ((LeftExtensionCylinder.prismIn δ).naturality φ)
              (show ((Δ[0] : SSet.{u + 1}) ⊗ Δ[1]) _⦋n₁⦌ from
                (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋n₁⦌ ⦋0⦌ 0),
                 (posetLeftKanProj k).app (op ⦋n₁⦌) c.val))
            rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hNat
            rw [← hNat]
            have hCond := ConcreteCategory.congr_hom
              (NatTrans.congr_app (LeftExtensionCylinder.timeOne_prismIn δ) (op ⦋n₂⦌))
              (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋n₂⦌ ⦋0⦌ 0))
            simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at hCond
            have hArg1 : ((Δ[0] : SSet.{u + 1}) ⊗ Δ[1]).map φ
                (show ((Δ[0] : SSet.{u + 1}) ⊗ Δ[1]) _⦋n₁⦌ from
                  (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋n₁⦌ ⦋0⦌ 0),
                   (posetLeftKanProj k).app (op ⦋n₁⦌) c.val)) =
                (SSet.ι₁ : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⊗ Δ[1]).app (op ⦋n₂⦌)
                  (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋n₂⦌ ⦋0⦌ 0)) := by
              refine Prod.ext (SSet.stdSimplex.ext _ _ (fun _ ↦ rfl)) ?_
              have hNatP := ConcreteCategory.congr_hom ((posetLeftKanProj k).naturality φ) c.val
              rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hNatP
              exact hNatP.symm.trans hT1
            rw [hArg1, hCond]
            congr 1
            refine ComposableArrows.ext (fun i ↦ ULift.ext ?_) (by subsingleton)
            exact hEqK i
          · have hNat := ConcreteCategory.congr_hom ((LeftExtensionCylinder.prismIn δ).naturality φ)
              (show ((Δ[0] : SSet.{u + 1}) ⊗ Δ[1]) _⦋n₁⦌ from
                (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋n₁⦌ ⦋0⦌ 0),
                 (posetLeftKanProj k).app (op ⦋n₁⦌) c.val))
            rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hNat
            rw [← hNat]
            congr 1 }
  have hRet : toR ≫ fromR = 𝟙 (LeftExtensionCylinder δ) := by
    apply pushout.hom_ext
    · rw [Category.comp_id, ← Category.assoc]
      have hInl : pushout.inl (SSet.ι₁ : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⊗ Δ[1]) δ ≫ toR =
          SSet.Subcomplex.lift (LeftExtensionCylinder.prismIn δ ≫ posetLeftKanMap k) hPrismIn :=
        pushout.inl_desc _ _ _
      rw [hInl]
      apply SSet.hom_ext; rintro ⟨d⟩
      induction d using SimplexCategory.rec with | _ n =>
      apply ConcreteCategory.hom_ext; rintro ⟨u, t⟩
      have hVal : ((SSet.Subcomplex.lift (LeftExtensionCylinder.prismIn δ ≫ posetLeftKanMap k)
          hPrismIn).app (op ⦋n⦌) (u, t)).val =
          ComposableArrows.mkOfObjOfMapSucc
            (fun i ↦ ULift.up (if SSet.stdSimplex.asOrderHom t i = 0 then
              PosetLeftKanShape.mk (Sum.inl ()) else PosetLeftKanShape.mk (Sum.inr k)))
            (fun i ↦ homOfLE (show (if SSet.stdSimplex.asOrderHom t i.castSucc = 0 then
                PosetLeftKanShape.mk (Sum.inl ()) else PosetLeftKanShape.mk (Sum.inr k)) ≤
                (if SSet.stdSimplex.asOrderHom t i.succ = 0 then
                PosetLeftKanShape.mk (Sum.inl ()) else PosetLeftKanShape.mk (Sum.inr k)) from by
              have hle := (SSet.stdSimplex.asOrderHom t).monotone (Fin.castSucc_le_succ i)
              generalize ha : SSet.stdSimplex.asOrderHom t i.castSucc = a at hle ⊢
              generalize hb : SSet.stdSimplex.asOrderHom t i.succ = b at hle ⊢
              fin_cases a <;> fin_cases b
              · trivial
              · exact le_rfl
              · exact absurd hle (by decide)
              · exact le_rfl)) := by
        change (LeftExtensionCylinder.prismIn δ ≫ posetLeftKanMap k).app (op ⦋n⦌) (u, t) = _
        dsimp only [posetLeftKanMap]; rw [pushout.inl_desc]; rfl
      change fromR.app (op ⦋n⦌) ((SSet.Subcomplex.lift _ hPrismIn).app (op ⦋n⦌) (u, t)) =
        (LeftExtensionCylinder.prismIn δ).app (op ⦋n⦌) (u, t)
      have hSub : (SSet.Subcomplex.lift (LeftExtensionCylinder.prismIn δ ≫ posetLeftKanMap k)
          hPrismIn).app (op ⦋n⦌) (u, t) = ⟨_, hVal ▸ ((SSet.Subcomplex.lift _ hPrismIn).app (op ⦋n⦌) (u, t)).property⟩ :=
        Subtype.ext hVal
      rw [hSub]
      by_cases h : ∀ i : Fin (n + 1), ∃ a : P,
          ((if SSet.stdSimplex.asOrderHom t i = 0 then (PosetLeftKanShape.mk (Sum.inl ()) : PosetLeftKanShape P k)
            else PosetLeftKanShape.mk (Sum.inr k)).val) = Sum.inr a
      · change (if _ : ∀ i : Fin (n + 1), ∃ a : P,
            ((if SSet.stdSimplex.asOrderHom t i = 0 then (PosetLeftKanShape.mk (Sum.inl ()) : PosetLeftKanShape P k)
              else PosetLeftKanShape.mk (Sum.inr k)).val) = Sum.inr a
            then _ else _) = (LeftExtensionCylinder.prismIn δ).app (op ⦋n⦌) (u, t)
        rw [dite_eq_left_of_eq_true (eq_true h)]
        have ht1 : ∀ i : Fin (n + 1), SSet.stdSimplex.asOrderHom t i = 1 := fun i ↦ by
          generalize hv : SSet.stdSimplex.asOrderHom t i = v
          fin_cases v
          · rcases h i with ⟨a, ha⟩; simp [hv] at ha
          · rfl
        have hEqK : ∀ i : Fin (n + 1), (h i).choose = k := fun i ↦ by
          have ha := (h i).choose_spec
          have hValK : ((if SSet.stdSimplex.asOrderHom t i = 0
              then (PosetLeftKanShape.mk (Sum.inl ()) : PosetLeftKanShape P k)
              else PosetLeftKanShape.mk (Sum.inr k)).val) = Sum.inr k := by
            rw [ht1 i]; rfl
          exact Sum.inr.inj (ha.symm.trans hValK)
        have hCond := ConcreteCategory.congr_hom
          (NatTrans.congr_app (LeftExtensionCylinder.timeOne_prismIn δ) (op ⦋n⦌)) u
        refine (congrArg ((LeftExtensionCylinder.targetIn δ).app (op ⦋n⦌)) ?_).trans
          (hCond.symm.trans (congrArg ((LeftExtensionCylinder.prismIn δ).app (op ⦋n⦌)) ?_))
        · exact ComposableArrows.ext (fun i ↦ ULift.ext (hEqK i)) (by subsingleton)
        · exact Prod.ext (SSet.stdSimplex.ext _ _ (fun _ ↦ (Fin.eq_zero _).trans (Fin.eq_zero _).symm))
            (SSet.stdSimplex.ext _ _ (fun i ↦ (ht1 i).symm))
      · change (if _ : ∀ i : Fin (n + 1), ∃ a : P,
            ((if SSet.stdSimplex.asOrderHom t i = 0 then (PosetLeftKanShape.mk (Sum.inl ()) : PosetLeftKanShape P k)
              else PosetLeftKanShape.mk (Sum.inr k)).val) = Sum.inr a
            then _ else _) = (LeftExtensionCylinder.prismIn δ).app (op ⦋n⦌) (u, t)
        rw [dite_eq_right_of_eq_false (eq_false h)]
        congr 1
        refine Prod.ext (SSet.stdSimplex.ext _ _ (fun _ ↦ (Fin.eq_zero _).trans (Fin.eq_zero _).symm))
          (SSet.stdSimplex.ext _ _ fun i ↦ ?_)
        change (match (if SSet.stdSimplex.asOrderHom t i = 0 then PosetLeftKanShape.mk (Sum.inl ())
            else PosetLeftKanShape.mk (Sum.inr k)).val with
          | Sum.inl () => (0 : Fin 2)
          | Sum.inr _ => 1) = SSet.stdSimplex.asOrderHom t i
        generalize hv : SSet.stdSimplex.asOrderHom t i = v
        fin_cases v <;> rfl
    · rw [Category.comp_id, ← Category.assoc]
      have hInr : pushout.inr (SSet.ι₁ : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⊗ Δ[1]) δ ≫ toR =
          SSet.Subcomplex.lift (LeftExtensionCylinder.targetIn δ ≫ posetLeftKanMap k) hTargetIn :=
        pushout.inr_desc _ _ _
      rw [hInr]
      apply SSet.hom_ext; rintro ⟨d⟩
      induction d using SimplexCategory.rec with | _ n =>
      apply ConcreteCategory.hom_ext; intro c
      have hVal : ((SSet.Subcomplex.lift (LeftExtensionCylinder.targetIn δ ≫ posetLeftKanMap k)
          hTargetIn).app (op ⦋n⦌) c).val =
          ComposableArrows.mkOfObjOfMapSucc
            (fun i ↦ ULift.up (PosetLeftKanShape.mk (Sum.inr (c.obj i).down)))
            (fun i ↦ homOfLE (show PosetLeftKanShape.mk (Sum.inr (c.obj i.castSucc).down) ≤
                PosetLeftKanShape.mk (Sum.inr (c.obj i.succ).down) from
              nerve_obj_le c (Fin.castSucc_le_succ i))) := by
        change (LeftExtensionCylinder.targetIn δ ≫ posetLeftKanMap k).app (op ⦋n⦌) c = _
        dsimp only [posetLeftKanMap]; rw [pushout.inr_desc]; rfl
      change fromR.app (op ⦋n⦌) ((SSet.Subcomplex.lift _ hTargetIn).app (op ⦋n⦌) c) =
        (LeftExtensionCylinder.targetIn δ).app (op ⦋n⦌) c
      have hSub : (SSet.Subcomplex.lift (LeftExtensionCylinder.targetIn δ ≫ posetLeftKanMap k)
          hTargetIn).app (op ⦋n⦌) c = ⟨_, hVal ▸ ((SSet.Subcomplex.lift _ hTargetIn).app (op ⦋n⦌) c).property⟩ :=
        Subtype.ext hVal
      rw [hSub]
      have h : ∀ i, ∃ a : P, (Sum.inr (c.obj i).down : Unit ⊕ P) = Sum.inr a :=
        fun i ↦ ⟨(c.obj i).down, rfl⟩
      change (if _ : _ then _ else _) = (LeftExtensionCylinder.targetIn δ).app (op ⦋n⦌) c
      split_ifs with h'
      · refine congrArg ((LeftExtensionCylinder.targetIn δ).app (op ⦋n⦌)) ?_
        refine ComposableArrows.ext (fun i ↦ ULift.ext ?_) (by subsingleton)
        exact Sum.inr.inj (h' i).choose_spec.symm
      · exact absurd h h'
  have hMonoToR : Mono toR := SplitMono.mono ⟨fromR, hRet⟩
  rw [← hFac]
  exact mono_comp toR R.ι

/-- Explicit characterization of the range of `posetLeftKanMap k`. -/
private theorem mem_range_posetLeftKanMap_iff {P : Type} [PartialOrder P] (k : P)
    {n : ℕ} (c : (nerve (ULift.{u + 1} (PosetLeftKanShape P k))).obj (op ⦋n⦌)) :
    c ∈ (SSet.Subcomplex.range (posetLeftKanMap.{u} k)).obj (op ⦋n⦌) ↔
      (∀ i, (c.obj i).down.val = Sum.inl () ∨ (c.obj i).down.val = Sum.inr k) ∨
      (∀ i, ∃ a : P, (c.obj i).down.val = Sum.inr a) := by
  let δ : (Δ[0] : SSet.{u + 1}) ⟶ nerve (ULift.{u + 1} P) :=
    SSet.const (nerveEquiv.symm (ULift.up k))
  let Q := nerve (ULift.{u + 1} (PosetLeftKanShape P k))
  constructor
  · rintro ⟨x, rfl⟩
    let R : Q.Subcomplex :=
      { obj := fun ⟨d⟩ ↦ d.rec fun m ↦
          { c | (∀ i, (c.obj i).down.val = Sum.inl () ∨ (c.obj i).down.val = Sum.inr k) ∨
                (∀ i, ∃ a : P, (c.obj i).down.val = Sum.inr a) }
        map := fun {d₁ d₂} φ c hc ↦ by
          rcases d₁ with ⟨d₁⟩; rcases d₂ with ⟨d₂⟩
          induction d₁ using SimplexCategory.rec with | _ n₁ =>
          induction d₂ using SimplexCategory.rec with | _ n₂ =>
          rcases hc with h1 | h2
          · exact Or.inl (fun i ↦ h1 (φ.unop.toOrderHom i))
          · exact Or.inr (fun i ↦ h2 (φ.unop.toOrderHom i)) }
    have hL : SSet.Subcomplex.range (LeftExtensionCylinder.prismIn δ ≫ posetLeftKanMap k) ≤ R := by
      rintro ⟨e⟩ _ ⟨⟨u, t⟩, rfl⟩
      induction e using SimplexCategory.rec with | _ m =>
      have hEval : (LeftExtensionCylinder.prismIn δ ≫ posetLeftKanMap k).app (op ⦋m⦌) (u, t) =
          ComposableArrows.mkOfObjOfMapSucc
            (fun i ↦ ULift.up (if SSet.stdSimplex.asOrderHom t i = 0 then
              PosetLeftKanShape.mk (Sum.inl ()) else PosetLeftKanShape.mk (Sum.inr k)))
            (fun i ↦ homOfLE (show (if SSet.stdSimplex.asOrderHom t i.castSucc = 0 then
                PosetLeftKanShape.mk (Sum.inl ()) else PosetLeftKanShape.mk (Sum.inr k)) ≤
                (if SSet.stdSimplex.asOrderHom t i.succ = 0 then
                PosetLeftKanShape.mk (Sum.inl ()) else PosetLeftKanShape.mk (Sum.inr k)) from by
              have hle := (SSet.stdSimplex.asOrderHom t).monotone (Fin.castSucc_le_succ i)
              generalize ha : SSet.stdSimplex.asOrderHom t i.castSucc = a at hle ⊢
              generalize hb : SSet.stdSimplex.asOrderHom t i.succ = b at hle ⊢
              fin_cases a <;> fin_cases b
              · trivial
              · exact le_rfl
              · exact absurd hle (by decide)
              · exact le_rfl)) := by
        dsimp only [posetLeftKanMap]; rw [pushout.inl_desc]; rfl
      rw [hEval]
      left; intro i
      change (if SSet.stdSimplex.asOrderHom t i = 0 then PosetLeftKanShape.mk (Sum.inl ())
        else PosetLeftKanShape.mk (Sum.inr k)).val = _ ∨ _
      by_cases ht : SSet.stdSimplex.asOrderHom t i = 0
      · left; simp [ht]
      · right; simp [ht]
    have hR : SSet.Subcomplex.range (LeftExtensionCylinder.targetIn δ ≫ posetLeftKanMap k) ≤ R := by
      rintro ⟨e⟩ _ ⟨c, rfl⟩
      induction e using SimplexCategory.rec with | _ m =>
      have hEval : (LeftExtensionCylinder.targetIn δ ≫ posetLeftKanMap k).app (op ⦋m⦌) c =
          ComposableArrows.mkOfObjOfMapSucc
            (fun i ↦ ULift.up (PosetLeftKanShape.mk (Sum.inr (c.obj i).down)))
            (fun i ↦ homOfLE (show PosetLeftKanShape.mk (Sum.inr (c.obj i.castSucc).down) ≤
                PosetLeftKanShape.mk (Sum.inr (c.obj i.succ).down) from
              nerve_obj_le c (Fin.castSucc_le_succ i))) := by
        dsimp only [posetLeftKanMap]; rw [pushout.inr_desc]; rfl
      rw [hEval]
      right; intro i; exact ⟨(c.obj i).down, rfl⟩
    let toR : LeftExtensionCylinder δ ⟶ R.toSSet :=
      pushout.desc
        (SSet.Subcomplex.lift (LeftExtensionCylinder.prismIn δ ≫ posetLeftKanMap k) hL)
        (SSet.Subcomplex.lift (LeftExtensionCylinder.targetIn δ ≫ posetLeftKanMap k) hR)
        (by
          apply (cancel_mono R.ι).1
          simp only [Category.assoc, SSet.Subcomplex.lift_ι]
          rw [← Category.assoc, LeftExtensionCylinder.timeOne_prismIn, Category.assoc])
    have hDesc : posetLeftKanMap k = toR ≫ R.ι := by
      apply pushout.hom_ext
      · rw [← Category.assoc, pushout.inl_desc, SSet.Subcomplex.lift_ι]
      · rw [← Category.assoc, pushout.inr_desc, SSet.Subcomplex.lift_ι]
    have hx := congrArg (fun f : LeftExtensionCylinder δ ⟶ Q ↦ f.app (op ⦋n⦌) x) hDesc
    rw [hx]
    exact (toR.app (op ⦋n⦌) x).property
  · rintro (h1 | h2)
    · refine ⟨(LeftExtensionCylinder.prismIn δ).app (op ⦋n⦌)
        (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0),
         (posetLeftKanProj k).app (op ⦋n⦌) c), ?_⟩
      change ((LeftExtensionCylinder.prismIn δ ≫ posetLeftKanMap k).app (op ⦋n⦌)) _ = c
      dsimp only [posetLeftKanMap]
      rw [pushout.inl_desc]
      refine ComposableArrows.ext (fun i ↦ ULift.ext ?_) (by subsingleton)
      rcases h1 i with h0 | hk
      · change (if (match (c.obj i).down.val with
            | Sum.inl () => (0 : Fin 2)
            | Sum.inr _ => 1) = 0
          then PosetLeftKanShape.mk (Sum.inl ()) else PosetLeftKanShape.mk (Sum.inr k)) = (c.obj i).down
        cases hx : (c.obj i).down; simp_all
      · change (if (match (c.obj i).down.val with
            | Sum.inl () => (0 : Fin 2)
            | Sum.inr _ => 1) = 0
          then PosetLeftKanShape.mk (Sum.inl ()) else PosetLeftKanShape.mk (Sum.inr k)) = (c.obj i).down
        cases hx : (c.obj i).down; simp_all
    · refine ⟨(LeftExtensionCylinder.targetIn δ).app (op ⦋n⦌)
        (ComposableArrows.mkOfObjOfMapSucc
          (fun i ↦ ULift.up (h2 i).choose)
          (fun i ↦ homOfLE (show (h2 i.castSucc).choose ≤ (h2 i.succ).choose from by
            have hle : (c.obj i.castSucc).down ≤ (c.obj i.succ).down :=
              nerve_obj_le c (Fin.castSucc_le_succ i)
            have ha := posetLeftKanShape_eq_mk (h2 i.castSucc).choose_spec
            have hb := posetLeftKanShape_eq_mk (h2 i.succ).choose_spec
            rw [ha, hb] at hle; exact hle))), ?_⟩
      change ((LeftExtensionCylinder.targetIn δ ≫ posetLeftKanMap k).app (op ⦋n⦌)) _ = c
      dsimp only [posetLeftKanMap]
      rw [pushout.inr_desc]
      refine ComposableArrows.ext (fun i ↦ ULift.ext ?_) (by subsingleton)
      exact (posetLeftKanShape_eq_mk (h2 i).choose_spec).symm

/-- Helper: build a monomorphism `Δ[n] ⟶ nerve (ULift Q)` from a strictly increasing chain
`f : Fin (n + 1) → Q`. -/
private def nerveChainMap {Q : Type} [PartialOrder Q] {n : ℕ}
    (f : Fin (n + 1) → Q) (hMono : Monotone f) :
    (Δ[n] : SSet.{u + 1}) ⟶ nerve (ULift.{u + 1} Q) :=
  { app := fun ⟨d⟩ ↦ d.rec fun m ↦ TypeCat.ofHom fun σ ↦
      ComposableArrows.mkOfObjOfMapSucc
        (fun i ↦ ULift.up (f (SSet.stdSimplex.asOrderHom σ i)))
        (fun i ↦ homOfLE (hMono ((SSet.stdSimplex.asOrderHom σ).monotone (Fin.castSucc_le_succ i))))
    naturality := fun {d₁ d₂} φ ↦ by
      rcases d₁ with ⟨d₁⟩; rcases d₂ with ⟨d₂⟩
      induction d₁ using SimplexCategory.rec with | _ n₁ =>
      induction d₂ using SimplexCategory.rec with | _ n₂ =>
      apply ConcreteCategory.hom_ext; intro σ
      exact ComposableArrows.ext (fun _ ↦ rfl) (by subsingleton) }

private theorem nerveChainMap_obj {Q : Type} [PartialOrder Q] {n m : ℕ}
    (f : Fin (n + 1) → Q) (hMono : Monotone f)
    (σ : (Δ[n] : SSet.{u + 1}) _⦋m⦌) (i : Fin ((op ⦋m⦌).unop.len + 1)) :
    (((nerveChainMap.{u} f hMono).app (op ⦋m⦌) σ).obj i).down =
      f (SSet.stdSimplex.asOrderHom σ i) := rfl

private theorem nerveChainMap_objEquiv_symm {Q : Type} [PartialOrder Q] {n m : ℕ}
    (f : Fin (n + 1) → Q) (hMono : Monotone f)
    (g : ⦋m⦌ ⟶ ⦋n⦌) (i : Fin ((op ⦋m⦌).unop.len + 1)) :
    (((nerveChainMap.{u} f hMono).app (op ⦋m⦌) (SSet.stdSimplex.objEquiv.symm g)).obj i).down =
      f (g.toOrderHom i) := by
  rw [nerveChainMap_obj]
  rfl

private theorem mono_nerveChainMap {Q : Type} [PartialOrder Q] {n : ℕ}
    (f : Fin (n + 1) → Q) (hMono : Monotone f) (hInj : Function.Injective f) :
    Mono (nerveChainMap.{u} f hMono) := by
  rw [NatTrans.mono_iff_mono_app]
  rintro ⟨d⟩
  induction d using SimplexCategory.rec with | _ m =>
  rw [mono_iff_injective]
  intro σ₁ σ₂ hEq
  apply SSet.stdSimplex.ext
  intro i
  apply hInj
  have hi := congrArg (fun c : ComposableArrows (ULift.{u + 1} Q) m ↦ (c.obj i).down) hEq
  exact hi

/-- `posetLeftKanMap k` is a categorical equivalence for every vertex `k` of `SpanVertex`. -/
private theorem categoricalEquivalences_posetLeftKanMap_span (k : SpanVertex) :
    SSet.categoricalEquivalences (posetLeftKanMap.{u} k) := by
  let Q := nerve (ULift.{u + 1} (PosetLeftKanShape SpanVertex k))
  let : Mono (posetLeftKanMap.{u} k) := mono_posetLeftKanMap k
  have hFactor : posetLeftKanMap.{u} k =
      SSet.Subcomplex.toRange (posetLeftKanMap.{u} k) ≫
        (SSet.Subcomplex.range (posetLeftKanMap.{u} k)).ι :=
    (SSet.Subcomplex.toRange_ι _).symm
  rw [hFactor]
  apply categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
  have hTopIso : (SSet.Subcomplex.range (posetLeftKanMap.{u} k)).ι =
      SSet.Subcomplex.homOfLE (le_top : SSet.Subcomplex.range (posetLeftKanMap.{u} k) ≤ ⊤) ≫
        (⊤ : Q.Subcomplex).ι := rfl
  rw [hTopIso]
  apply categoricalEquivalences.comp_mem _ _ _ (categoricalEquivalences.of_isIso _)
  cases k with
  | left =>
    have hEq : SSet.Subcomplex.range (posetLeftKanMap.{u} SpanVertex.left) = ⊤ := by
      apply top_unique; rintro ⟨d⟩ c _
      induction d using SimplexCategory.rec with | _ m =>
      rw [mem_range_posetLeftKanMap_iff]
      by_cases h0 : ∃ i, (c.obj i).down.val = Sum.inl ()
      · left; rcases h0 with ⟨i₀, hi₀⟩; intro i
        have h0' := posetLeftKanShape_eq_mk hi₀
        rcases le_total i i₀ with hii | hi₀i
        · have hle : (c.obj i).down ≤ (c.obj i₀).down := nerve_obj_le c hii
          cases hx : (c.obj i).down with | mk v =>
          cases v with
          | inl u => left; cases u; rfl
          | inr a =>
            rw [hx, h0'] at hle; exact hle.elim
        · have hle : (c.obj i₀).down ≤ (c.obj i).down := nerve_obj_le c hi₀i
          cases hx : (c.obj i).down with | mk v =>
          cases v with
          | inl u => left; cases u; rfl
          | inr a =>
            rw [h0', hx] at hle
            cases a with
            | zero => exact hle.elim
            | left => right; rfl
            | right => exact hle.elim
      · right; intro i
        cases hx : (c.obj i).down.val with
        | inl u => cases u; exact (h0 ⟨i, hx⟩).elim
        | inr a => exact ⟨a, rfl⟩
    have : IsIso (SSet.Subcomplex.homOfLE (le_top : SSet.Subcomplex.range (posetLeftKanMap.{u} SpanVertex.left) ≤ ⊤)) :=
      (SSet.Subcomplex.eqToIso hEq).isIso_hom
    exact categoricalEquivalences.of_isIso _
  | right =>
    have hEq : SSet.Subcomplex.range (posetLeftKanMap.{u} SpanVertex.right) = ⊤ := by
      apply top_unique; rintro ⟨d⟩ c _
      induction d using SimplexCategory.rec with | _ m =>
      rw [mem_range_posetLeftKanMap_iff]
      by_cases h0 : ∃ i, (c.obj i).down.val = Sum.inl ()
      · left; rcases h0 with ⟨i₀, hi₀⟩; intro i
        have h0' := posetLeftKanShape_eq_mk hi₀
        rcases le_total i i₀ with hii | hi₀i
        · have hle : (c.obj i).down ≤ (c.obj i₀).down := nerve_obj_le c hii
          cases hx : (c.obj i).down with | mk v =>
          cases v with
          | inl u => left; cases u; rfl
          | inr a =>
            rw [hx, h0'] at hle; exact hle.elim
        · have hle : (c.obj i₀).down ≤ (c.obj i).down := nerve_obj_le c hi₀i
          cases hx : (c.obj i).down with | mk v =>
          cases v with
          | inl u => left; cases u; rfl
          | inr a =>
            rw [h0', hx] at hle
            cases a with
            | zero => exact hle.elim
            | left => exact hle.elim
            | right => right; rfl
      · right; intro i
        cases hx : (c.obj i).down.val with
        | inl u => cases u; exact (h0 ⟨i, hx⟩).elim
        | inr a => exact ⟨a, rfl⟩
    have : IsIso (SSet.Subcomplex.homOfLE (le_top : SSet.Subcomplex.range (posetLeftKanMap.{u} SpanVertex.right) ≤ ⊤)) :=
      (SSet.Subcomplex.eqToIso hEq).isIso_hom
    exact categoricalEquivalences.of_isIso _
  | zero =>
    -- Attach two 2-simplices `(inl (), inr zero, inr left)` and `(inl (), inr zero, inr right)` along `Λ[2, 1]`.
    let R₀ := SSet.Subcomplex.range (posetLeftKanMap.{u} SpanVertex.zero)
    let fL : Fin 3 → PosetLeftKanShape SpanVertex .zero := fun x ↦
      match x with
      | ⟨0, _⟩ => ⟨Sum.inl ()⟩
      | ⟨1, _⟩ => ⟨Sum.inr .zero⟩
      | ⟨2, _⟩ => ⟨Sum.inr .left⟩
    let fR : Fin 3 → PosetLeftKanShape SpanVertex .zero := fun x ↦
      match x with
      | ⟨0, _⟩ => ⟨Sum.inl ()⟩
      | ⟨1, _⟩ => ⟨Sum.inr .zero⟩
      | ⟨2, _⟩ => ⟨Sum.inr .right⟩
    have hfLMono : Monotone fL := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> trivial
    have hfLInj : Function.Injective fL := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> first | rfl | cases hab
    have hfRMono : Monotone fR := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> trivial
    have hfRInj : Function.Injective fR := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> first | rfl | cases hab
    let σL := nerveChainMap.{u} fL hfLMono
    let σR := nerveChainMap.{u} fR hfRMono
    let : Mono σL := mono_nerveChainMap fL hfLMono hfLInj
    let : Mono σR := mono_nerveChainMap fR hfRMono hfRInj
    let R₁ := R₀ ⊔ SSet.Subcomplex.range σL
    have h1 : SSet.innerAnodyneExtensions (SSet.Subcomplex.homOfLE (le_sup_left : R₀ ≤ R₁)) := by
      refine innerAnodyne_subcomplex_attach_horn (n := 2) (i := 1) (by decide) (by decide)
        le_sup_left σL (fun d x ↦ Iff.rfl) (fun ⟨d⟩ y ↦ ?_)
      induction d using SimplexCategory.rec with | _ m =>
      rw [mem_range_posetLeftKanMap_iff, SSet.mem_horn_iff]
      constructor
      · rintro (h | h) hSet
        · have h2 := mem_range_of_insert_eq_univ hSet (j := (2 : Fin 3)) (by decide)
          rcases h2 with ⟨j, hj⟩
          rcases h j with hj' | hj' <;> simp [σL, nerveChainMap_obj, hj, fL] at hj'
        · have h0 := mem_range_of_insert_eq_univ hSet (j := (0 : Fin 3)) (by decide)
          rcases h0 with ⟨j, hj⟩
          rcases h j with ⟨a, ha⟩; simp [σL, nerveChainMap_obj, hj, fL] at ha
      · intro hNot
        by_cases h0 : (0 : Fin 3) ∈ Set.range (SSet.stdSimplex.asOrderHom y)
        · left; intro j
          have h2 : (2 : Fin 3) ∉ Set.range (SSet.stdSimplex.asOrderHom y) := fun h2 ↦ hNot (by
            ext k; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_univ, iff_true]
            fin_cases k
            · exact Or.inl h0
            · exact Or.inr rfl
            · exact Or.inl h2)
          generalize hv : SSet.stdSimplex.asOrderHom y j = v
          fin_cases v
          · left; simp [σL, nerveChainMap_obj, hv, fL]
          · right; simp [σL, nerveChainMap_obj, hv, fL]
          · exact (h2 ⟨j, hv⟩).elim
        · right; intro j
          generalize hv : SSet.stdSimplex.asOrderHom y j = v
          fin_cases v
          · exact (h0 ⟨j, hv⟩).elim
          · exact ⟨.zero, by simp [σL, nerveChainMap_obj, hv, fL]⟩
          · exact ⟨.left, by simp [σL, nerveChainMap_obj, hv, fL]⟩
    have h2 : SSet.innerAnodyneExtensions (SSet.Subcomplex.homOfLE (le_top : R₁ ≤ ⊤)) := by
      refine innerAnodyne_subcomplex_attach_horn (n := 2) (i := 1) (by decide) (by decide)
        le_top σR (fun ⟨d⟩ c ↦ ?_) (fun ⟨d⟩ y ↦ ?_)
      · induction d using SimplexCategory.rec with | _ m =>
        simp only [Subfunctor.top_obj, Set.mem_univ, true_iff]
        by_cases hR : ∃ i, (c.obj i).down.val = Sum.inr .right
        · by_cases h0 : ∃ i, (c.obj i).down.val = Sum.inl ()
          · right
            have hNoL (t : Fin (m + 1)) : (c.obj t).down.val ≠ Sum.inr .left := by
              rcases hR with ⟨r, hr⟩
              intro ht
              have h1 := posetLeftKanShape_eq_mk ht
              have h2 := posetLeftKanShape_eq_mk hr
              rcases le_total t r with htr | hrt
              · have h := nerve_obj_le c htr; rw [h1, h2] at h; exact h.elim
              · have h := nerve_obj_le c hrt; rw [h1, h2] at h; exact h.elim
            refine ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨(fun i ↦
              match (c.obj i).down.val with
              | Sum.inl () => (0 : Fin 3)
              | Sum.inr .zero => 1
              | Sum.inr .right => 2
              | Sum.inr .left => 1),
              fun i j hij ↦ by
                have hle : (c.obj i).down ≤ (c.obj j).down := nerve_obj_le c hij
                dsimp only
                cases h1 : (c.obj i).down with | mk v1 =>
                cases h2 : (c.obj j).down with | mk v2 =>
                rw [h1, h2] at hle
                rcases v1 with ⟨⟩ | a1 <;> rcases v2 with ⟨⟩ | a2
                · exact le_rfl
                · cases a2 <;> exact Fin.zero_le _
                · exact hle.elim
                · cases a1 <;> cases a2
                  · exact le_rfl
                  · exact le_rfl
                  · exact Fin.le_last _
                  · exact hle.elim
                  · exact le_rfl
                  · exact hle.elim
                  · exact hle.elim
                  · exact hle.elim
                  · exact le_rfl⟩), ?_⟩
            refine ComposableArrows.ext (fun i ↦ ULift.ext ?_) (by subsingleton)
            rw [show σR = nerveChainMap fR hfRMono from rfl, nerveChainMap_objEquiv_symm]
            cases hx : (c.obj i).down with | mk v =>
            have hx' : (c.obj i).down.val = v := congrArg PosetLeftKanShape.val hx
            change fR (match (c.obj i).down.val with
              | Sum.inl () => (0 : Fin 3)
              | Sum.inr .zero => 1
              | Sum.inr .right => 2
              | Sum.inr .left => 1) = { val := v }
            rw [hx']
            rcases v with ⟨⟩ | a
            · rfl
            · cases a
              · rfl
              · exact absurd hx' (hNoL i)
              · rfl
          · left; left; rw [mem_range_posetLeftKanMap_iff]
            right; intro i
            cases hx : (c.obj i).down.val with
            | inl u => cases u; exact (h0 ⟨i, hx⟩).elim
            | inr a => exact ⟨a, rfl⟩
        · left; right
          refine ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨(fun i ↦
            match (c.obj i).down.val with
            | Sum.inl () => (0 : Fin 3)
            | Sum.inr .zero => 1
            | Sum.inr .left => 2
            | Sum.inr .right => 1),
            fun i j hij ↦ by
              have hle : (c.obj i).down ≤ (c.obj j).down := nerve_obj_le c hij
              dsimp only
              cases h1 : (c.obj i).down with | mk v1 =>
              cases h2 : (c.obj j).down with | mk v2 =>
              rw [h1, h2] at hle
              rcases v1 with ⟨⟩ | a1 <;> rcases v2 with ⟨⟩ | a2
              · exact le_rfl
              · cases a2 <;> exact Fin.zero_le _
              · exact hle.elim
              · cases a1 <;> cases a2
                · exact le_rfl
                · exact Fin.le_last _
                · exact le_rfl
                · exact hle.elim
                · exact le_rfl
                · exact hle.elim
                · exact hle.elim
                · exact hle.elim
                · exact le_rfl⟩), ?_⟩
          refine ComposableArrows.ext (fun i ↦ ULift.ext ?_) (by subsingleton)
          rw [show σL = nerveChainMap fL hfLMono from rfl, nerveChainMap_objEquiv_symm]
          cases hx : (c.obj i).down with | mk v =>
          have hx' : (c.obj i).down.val = v := congrArg PosetLeftKanShape.val hx
          change fL (match (c.obj i).down.val with
            | Sum.inl () => (0 : Fin 3)
            | Sum.inr .zero => 1
            | Sum.inr .left => 2
            | Sum.inr .right => 1) = { val := v }
          rw [hx']
          rcases v with ⟨⟩ | a
          · rfl
          · cases a
            · rfl
            · rfl
            · exact absurd ⟨i, hx'⟩ hR
      · induction d using SimplexCategory.rec with | _ m =>
        rw [SSet.mem_horn_iff]
        constructor
        · rintro (h0 | ⟨z, hz⟩) hSet
          · rw [mem_range_posetLeftKanMap_iff] at h0
            rcases h0 with h | h
            · have h2 := mem_range_of_insert_eq_univ hSet (j := (2 : Fin 3)) (by decide)
              rcases h2 with ⟨j, hj⟩
              rcases h j with hj' | hj' <;> simp [σR, nerveChainMap_obj, hj, fR] at hj'
            · have h0' := mem_range_of_insert_eq_univ hSet (j := (0 : Fin 3)) (by decide)
              rcases h0' with ⟨j, hj⟩
              rcases h j with ⟨a, ha⟩; simp [σR, nerveChainMap_obj, hj, fR] at ha
          · have h2 := mem_range_of_insert_eq_univ hSet (j := (2 : Fin 3)) (by decide)
            rcases h2 with ⟨j, hj⟩
            have hj' := congrArg (fun c : Q.obj (op ⦋m⦌) ↦ (c.obj j).down.val) hz
            simp only [σL, σR, nerveChainMap_obj, hj, fR] at hj'
            generalize hv : SSet.stdSimplex.asOrderHom z j = v at hj'
            fin_cases v <;> simp [fL] at hj'
        · intro hNot
          left; rw [mem_range_posetLeftKanMap_iff]
          by_cases h0 : (0 : Fin 3) ∈ Set.range (SSet.stdSimplex.asOrderHom y)
          · left; intro j
            have h2 : (2 : Fin 3) ∉ Set.range (SSet.stdSimplex.asOrderHom y) := fun h2 ↦ hNot (by
              ext t; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_univ, iff_true]
              fin_cases t
              · exact Or.inl h0
              · exact Or.inr rfl
              · exact Or.inl h2)
            generalize hv : SSet.stdSimplex.asOrderHom y j = v
            fin_cases v
            · left; simp [σR, nerveChainMap_obj, hv, fR]
            · right; simp [σR, nerveChainMap_obj, hv, fR]
            · exact (h2 ⟨j, hv⟩).elim
          · right; intro j
            generalize hv : SSet.stdSimplex.asOrderHom y j = v
            fin_cases v
            · exact (h0 ⟨j, hv⟩).elim
            · exact ⟨.zero, by simp [σR, nerveChainMap_obj, hv, fR]⟩
            · exact ⟨.right, by simp [σR, nerveChainMap_obj, hv, fR]⟩
    have hComp : SSet.innerAnodyneExtensions (SSet.Subcomplex.homOfLE (le_top : R₀ ≤ ⊤)) := by
      have : SSet.Subcomplex.homOfLE (le_top : R₀ ≤ ⊤) =
          SSet.Subcomplex.homOfLE (le_sup_left : R₀ ≤ R₁) ≫
            SSet.Subcomplex.homOfLE (le_top : R₁ ≤ ⊤) := rfl
      rw [this]
      exact SSet.innerAnodyneExtensions.comp_mem _ _ h1 h2
    exact (SimplicialMap.isCategoricalEquivalence_of_innerAnodyneExtensions hComp).categoricalEquivalences

/-- Helper: unfold `≤` on `PosetLeftKanShape P k`. -/
private theorem posetLeftKanShape_le_iff {P : Type} [PartialOrder P] {k : P}
    (x y : PosetLeftKanShape P k) :
    x ≤ y ↔ match x.val, y.val with
      | Sum.inl (), Sum.inl () => True
      | Sum.inl (), Sum.inr b => k ≤ b
      | Sum.inr _, Sum.inl () => False
      | Sum.inr a, Sum.inr b => a ≤ b := by
  cases x with | mk vx =>
  cases y with | mk vy =>
  rcases vx with ⟨⟩ | a <;> rcases vy with ⟨⟩ | b <;> exact Iff.rfl

/-- `posetLeftKanMap k` is a categorical equivalence for every vertex `k` of `Fin 3`. -/
private theorem categoricalEquivalences_posetLeftKanMap_fin3 (k : Fin 3) :
    SSet.categoricalEquivalences (posetLeftKanMap.{u} k) := by
  let Q := nerve (ULift.{u + 1} (PosetLeftKanShape (Fin 3) k))
  let : Mono (posetLeftKanMap.{u} k) := mono_posetLeftKanMap k
  have hFactor : posetLeftKanMap.{u} k =
      SSet.Subcomplex.toRange (posetLeftKanMap.{u} k) ≫
        (SSet.Subcomplex.range (posetLeftKanMap.{u} k)).ι :=
    (SSet.Subcomplex.toRange_ι _).symm
  rw [hFactor]
  apply categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
  have hTopIso : (SSet.Subcomplex.range (posetLeftKanMap.{u} k)).ι =
      SSet.Subcomplex.homOfLE (le_top : SSet.Subcomplex.range (posetLeftKanMap.{u} k) ≤ ⊤) ≫
        (⊤ : Q.Subcomplex).ι := rfl
  rw [hTopIso]
  apply categoricalEquivalences.comp_mem _ _ _ (categoricalEquivalences.of_isIso _)
  fin_cases k
  · -- `k = 0`: `Q ≅ Δ[3]`. Attach `(0,1,2)` along `Λ[2,1]`, `(0,2,3)` along `Λ[2,1]`, then `(0,1,2,3)` along `Λ[3,2]`.
    let R₀ := SSet.Subcomplex.range (posetLeftKanMap.{u} (0 : Fin 3))
    let f₁ : Fin 3 → PosetLeftKanShape (Fin 3) 0 := fun x ↦
      match x with
      | ⟨0, _⟩ => ⟨Sum.inl ()⟩
      | ⟨1, _⟩ => ⟨Sum.inr 0⟩
      | ⟨2, _⟩ => ⟨Sum.inr 1⟩
    let f₂ : Fin 3 → PosetLeftKanShape (Fin 3) 0 := fun x ↦
      match x with
      | ⟨0, _⟩ => ⟨Sum.inl ()⟩
      | ⟨1, _⟩ => ⟨Sum.inr 1⟩
      | ⟨2, _⟩ => ⟨Sum.inr 2⟩
    let f₃ : Fin 4 → PosetLeftKanShape (Fin 3) 0 := fun x ↦
      match x with
      | ⟨0, _⟩ => ⟨Sum.inl ()⟩
      | ⟨1, _⟩ => ⟨Sum.inr 0⟩
      | ⟨2, _⟩ => ⟨Sum.inr 1⟩
      | ⟨3, _⟩ => ⟨Sum.inr 2⟩
    have hf₁M : Monotone f₁ := fun a b hab ↦ by
      rw [posetLeftKanShape_le_iff]
      fin_cases a <;> fin_cases b <;> dsimp only [f₁] at * <;> trivial
    have hf₁I : Function.Injective f₁ := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> first | rfl | cases hab
    have hf₂M : Monotone f₂ := fun a b hab ↦ by
      rw [posetLeftKanShape_le_iff]
      fin_cases a <;> fin_cases b <;> dsimp only [f₂] at * <;> trivial
    have hf₂I : Function.Injective f₂ := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> first | rfl | cases hab
    have hf₃M : Monotone f₃ := fun a b hab ↦ by
      rw [posetLeftKanShape_le_iff]
      fin_cases a <;> fin_cases b <;> dsimp only [f₃] at * <;> trivial
    have hf₃I : Function.Injective f₃ := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> first | rfl | cases hab
    let σ₁ := nerveChainMap.{u} f₁ hf₁M
    let σ₂ := nerveChainMap.{u} f₂ hf₂M
    let σ₃ := nerveChainMap.{u} f₃ hf₃M
    let : Mono σ₁ := mono_nerveChainMap f₁ hf₁M hf₁I
    let : Mono σ₂ := mono_nerveChainMap f₂ hf₂M hf₂I
    let : Mono σ₃ := mono_nerveChainMap f₃ hf₃M hf₃I
    let R₁ := R₀ ⊔ SSet.Subcomplex.range σ₁
    let R₂ := R₁ ⊔ SSet.Subcomplex.range σ₂
    have hStep1 : SSet.innerAnodyneExtensions (SSet.Subcomplex.homOfLE (le_sup_left : R₀ ≤ R₁)) := by
      refine innerAnodyne_subcomplex_attach_horn (n := 2) (i := 1) (by decide) (by decide)
        le_sup_left σ₁ (fun _ _ ↦ Iff.rfl) (fun ⟨d⟩ y ↦ ?_)
      induction d using SimplexCategory.rec with | _ m =>
      rw [mem_range_posetLeftKanMap_iff, SSet.mem_horn_iff]
      constructor
      · rintro (h | h) hSet
        · have h2 := mem_range_of_insert_eq_univ hSet (j := (2 : Fin 3)) (by decide)
          rcases h2 with ⟨j, hj⟩
          rcases h j with hj' | hj' <;> simp [σ₁, nerveChainMap_obj, hj, f₁] at hj'
        · have h0 := mem_range_of_insert_eq_univ hSet (j := (0 : Fin 3)) (by decide)
          rcases h0 with ⟨j, hj⟩
          rcases h j with ⟨a, ha⟩; simp [σ₁, nerveChainMap_obj, hj, f₁] at ha
      · intro hNot
        by_cases h0 : (0 : Fin 3) ∈ Set.range (SSet.stdSimplex.asOrderHom y)
        · left; intro j
          have h2 : (2 : Fin 3) ∉ Set.range (SSet.stdSimplex.asOrderHom y) := fun h2 ↦ hNot (by
            ext t; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_univ, iff_true]
            fin_cases t
            · exact Or.inl h0
            · exact Or.inr rfl
            · exact Or.inl h2)
          generalize hv : SSet.stdSimplex.asOrderHom y j = v
          fin_cases v
          · left; simp [σ₁, nerveChainMap_obj, hv, f₁]
          · right; simp [σ₁, nerveChainMap_obj, hv, f₁]
          · exact (h2 ⟨j, hv⟩).elim
        · right; intro j
          generalize hv : SSet.stdSimplex.asOrderHom y j = v
          fin_cases v
          · exact (h0 ⟨j, hv⟩).elim
          · exact ⟨0, by simp [σ₁, nerveChainMap_obj, hv, f₁]⟩
          · exact ⟨1, by simp [σ₁, nerveChainMap_obj, hv, f₁]⟩
    have hStep2 : SSet.innerAnodyneExtensions (SSet.Subcomplex.homOfLE (le_sup_left : R₁ ≤ R₂)) := by
      refine innerAnodyne_subcomplex_attach_horn (n := 2) (i := 1) (by decide) (by decide)
        le_sup_left σ₂ (fun _ _ ↦ Iff.rfl) (fun ⟨d⟩ y ↦ ?_)
      induction d using SimplexCategory.rec with | _ m =>
      rw [SSet.mem_horn_iff]
      constructor
      · rintro (h0 | ⟨z, hz⟩) hSet
        · rw [mem_range_posetLeftKanMap_iff] at h0
          rcases h0 with h | h
          · have h2 := mem_range_of_insert_eq_univ hSet (j := (2 : Fin 3)) (by decide)
            rcases h2 with ⟨j, hj⟩
            rcases h j with hj' | hj' <;> simp [σ₂, nerveChainMap_obj, hj, f₂] at hj'
          · have h0' := mem_range_of_insert_eq_univ hSet (j := (0 : Fin 3)) (by decide)
            rcases h0' with ⟨j, hj⟩
            rcases h j with ⟨a, ha⟩; simp [σ₂, nerveChainMap_obj, hj, f₂] at ha
        · have h2 := mem_range_of_insert_eq_univ hSet (j := (2 : Fin 3)) (by decide)
          rcases h2 with ⟨j, hj⟩
          have hj' := congrArg (fun c : Q.obj (op ⦋m⦌) ↦ (c.obj j).down.val) hz
          simp only [σ₁, σ₂, nerveChainMap_obj, hj, f₂] at hj'
          generalize hv : SSet.stdSimplex.asOrderHom z j = v at hj'
          fin_cases v <;> simp [f₁] at hj'
      · intro hNot
        by_cases h0 : (0 : Fin 3) ∈ Set.range (SSet.stdSimplex.asOrderHom y)
        · have h2 : (2 : Fin 3) ∉ Set.range (SSet.stdSimplex.asOrderHom y) := fun h2 ↦ hNot (by
            ext t; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_univ, iff_true]
            fin_cases t
            · exact Or.inl h0
            · exact Or.inr rfl
            · exact Or.inl h2)
          right
          refine ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨(fun j ↦
            match SSet.stdSimplex.asOrderHom y j with
            | ⟨0, _⟩ => (0 : Fin 3)
            | ⟨1, _⟩ => 2
            | ⟨2, _⟩ => 2), fun i j hij ↦ by
              have hle : (SSet.stdSimplex.asOrderHom y i).1 ≤ (SSet.stdSimplex.asOrderHom y j).1 :=
                (SSet.stdSimplex.asOrderHom y).monotone hij
              dsimp only
              generalize ha : SSet.stdSimplex.asOrderHom y i = a at hle ⊢
              generalize hb : SSet.stdSimplex.asOrderHom y j = b at hle ⊢
              fin_cases a <;> fin_cases b <;> dsimp only at hle ⊢ <;>
                first | decide | omega⟩), ?_⟩
          refine ComposableArrows.ext (fun j ↦ ULift.ext ?_) (by subsingleton)
          rw [show σ₁ = nerveChainMap f₁ hf₁M from rfl, show σ₂ = nerveChainMap f₂ hf₂M from rfl,
            nerveChainMap_objEquiv_symm, nerveChainMap_obj]
          change f₁ (match SSet.stdSimplex.asOrderHom y j with
            | ⟨0, _⟩ => (0 : Fin 3)
            | ⟨1, _⟩ => 2
            | ⟨2, _⟩ => 2) = f₂ (SSet.stdSimplex.asOrderHom y j)
          generalize hv : SSet.stdSimplex.asOrderHom y j = v
          fin_cases v
          · rfl
          · rfl
          · exact (h2 ⟨j, hv⟩).elim
        · left; rw [mem_range_posetLeftKanMap_iff]
          right; intro j
          generalize hv : SSet.stdSimplex.asOrderHom y j = v
          fin_cases v
          · exact (h0 ⟨j, hv⟩).elim
          · exact ⟨1, by simp [σ₂, nerveChainMap_obj, hv, f₂]⟩
          · exact ⟨2, by simp [σ₂, nerveChainMap_obj, hv, f₂]⟩
    have hStep3 : SSet.innerAnodyneExtensions (SSet.Subcomplex.homOfLE (le_top : R₂ ≤ ⊤)) := by
      refine innerAnodyne_subcomplex_attach_horn (n := 3) (i := 2) (by decide) (by decide)
        le_top σ₃ (fun ⟨d⟩ c ↦ ?_) (fun ⟨d⟩ y ↦ ?_)
      · induction d using SimplexCategory.rec with | _ m =>
        simp only [Subfunctor.top_obj, Set.mem_univ, true_iff]
        right
        refine ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨(fun j ↦
          match (c.obj j).down.val with
          | Sum.inl () => (0 : Fin 4)
          | Sum.inr ⟨0, _⟩ => 1
          | Sum.inr ⟨1, _⟩ => 2
          | Sum.inr ⟨2, _⟩ => 3),
          fun i j hij ↦ by
            have hle : (c.obj i).down ≤ (c.obj j).down := nerve_obj_le c hij
            dsimp only
            cases h1 : (c.obj i).down with | mk v1 =>
            cases h2 : (c.obj j).down with | mk v2 =>
            rw [h1, h2] at hle
            rcases v1 with ⟨⟩ | a1 <;> rcases v2 with ⟨⟩ | a2
            · exact le_rfl
            · fin_cases a2 <;> exact Fin.zero_le _
            · exact hle.elim
            · rw [posetLeftKanShape_le_iff] at hle
              dsimp only at hle
              fin_cases a1 <;> fin_cases a2 <;> dsimp only at hle ⊢ <;>
                first | decide | exact absurd hle (by decide)⟩), ?_⟩
        refine ComposableArrows.ext (fun j ↦ ULift.ext ?_) (by subsingleton)
        rw [show σ₃ = nerveChainMap f₃ hf₃M from rfl, nerveChainMap_objEquiv_symm]
        cases hx : (c.obj j).down with | mk v =>
        have hx' : (c.obj j).down.val = v := congrArg PosetLeftKanShape.val hx
        change f₃ (match (c.obj j).down.val with
          | Sum.inl () => (0 : Fin 4)
          | Sum.inr ⟨0, _⟩ => 1
          | Sum.inr ⟨1, _⟩ => 2
          | Sum.inr ⟨2, _⟩ => 3) = { val := v }
        rw [hx']
        rcases v with ⟨⟩ | a
        · rfl
        · fin_cases a <;> rfl
      · induction d using SimplexCategory.rec with | _ m =>
        rw [SSet.mem_horn_iff]
        constructor
        · rintro ((h0 | ⟨z, hz⟩) | ⟨z, hz⟩) hSet
          · rw [mem_range_posetLeftKanMap_iff] at h0
            rcases h0 with h | h
            · have h3 := mem_range_of_insert_eq_univ hSet (j := (3 : Fin 4)) (by decide)
              rcases h3 with ⟨j, hj⟩
              rcases h j with hj' | hj' <;> simp [σ₃, nerveChainMap_obj, hj, f₃] at hj'
            · have h0' := mem_range_of_insert_eq_univ hSet (j := (0 : Fin 4)) (by decide)
              rcases h0' with ⟨j, hj⟩
              rcases h j with ⟨a, ha⟩; simp [σ₃, nerveChainMap_obj, hj, f₃] at ha
          · have h3 := mem_range_of_insert_eq_univ hSet (j := (3 : Fin 4)) (by decide)
            rcases h3 with ⟨j, hj⟩
            have hj' := congrArg (fun c : Q.obj (op ⦋m⦌) ↦ (c.obj j).down.val) hz
            simp only [σ₁, σ₃, nerveChainMap_obj, hj, f₃] at hj'
            generalize hv : SSet.stdSimplex.asOrderHom z j = v at hj'
            fin_cases v <;> simp [f₁] at hj'
          · have h1 := mem_range_of_insert_eq_univ hSet (j := (1 : Fin 4)) (by decide)
            rcases h1 with ⟨j, hj⟩
            have hj' := congrArg (fun c : Q.obj (op ⦋m⦌) ↦ (c.obj j).down.val) hz
            simp only [σ₂, σ₃, nerveChainMap_obj, hj, f₃] at hj'
            generalize hv : SSet.stdSimplex.asOrderHom z j = v at hj'
            fin_cases v <;> simp [f₂] at hj'
        · intro hNot
          -- Since `{0, 1, 3} ⊈ range y`, at least one of `0`, `1`, or `3` is omitted.
          by_cases h0 : (0 : Fin 4) ∈ Set.range (SSet.stdSimplex.asOrderHom y)
          · by_cases h1 : (1 : Fin 4) ∈ Set.range (SSet.stdSimplex.asOrderHom y)
            · have h3 : (3 : Fin 4) ∉ Set.range (SSet.stdSimplex.asOrderHom y) := fun h3 ↦ hNot (by
                ext t; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_univ, iff_true]
                fin_cases t
                · exact Or.inl h0
                · exact Or.inl h1
                · exact Or.inr rfl
                · exact Or.inl h3)
              left; right
              refine ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨(fun j ↦
                match SSet.stdSimplex.asOrderHom y j with
                | ⟨0, _⟩ => (0 : Fin 3)
                | ⟨1, _⟩ => 1
                | ⟨2, _⟩ => 2
                | ⟨3, _⟩ => 2), fun i j hij ↦ by
                  have hle : (SSet.stdSimplex.asOrderHom y i).1 ≤ (SSet.stdSimplex.asOrderHom y j).1 :=
                    (SSet.stdSimplex.asOrderHom y).monotone hij
                  dsimp only
                  generalize ha : SSet.stdSimplex.asOrderHom y i = a at hle ⊢
                  generalize hb : SSet.stdSimplex.asOrderHom y j = b at hle ⊢
                  fin_cases a <;> fin_cases b <;> dsimp only at hle ⊢ <;>
                    first | decide | omega⟩), ?_⟩
              refine ComposableArrows.ext (fun j ↦ ULift.ext ?_) (by subsingleton)
              rw [show σ₁ = nerveChainMap f₁ hf₁M from rfl, show σ₃ = nerveChainMap f₃ hf₃M from rfl,
                nerveChainMap_objEquiv_symm, nerveChainMap_obj]
              change f₁ (match SSet.stdSimplex.asOrderHom y j with
                | ⟨0, _⟩ => (0 : Fin 3)
                | ⟨1, _⟩ => 1
                | ⟨2, _⟩ => 2
                | ⟨3, _⟩ => 2) = f₃ (SSet.stdSimplex.asOrderHom y j)
              generalize hv : SSet.stdSimplex.asOrderHom y j = v
              fin_cases v
              · rfl
              · rfl
              · rfl
              · exact (h3 ⟨j, hv⟩).elim
            · right
              refine ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨(fun j ↦
                match SSet.stdSimplex.asOrderHom y j with
                | ⟨0, _⟩ => (0 : Fin 3)
                | ⟨1, _⟩ => 0
                | ⟨2, _⟩ => 1
                | ⟨3, _⟩ => 2), fun i j hij ↦ by
                  have hle : (SSet.stdSimplex.asOrderHom y i).1 ≤ (SSet.stdSimplex.asOrderHom y j).1 :=
                    (SSet.stdSimplex.asOrderHom y).monotone hij
                  dsimp only
                  generalize ha : SSet.stdSimplex.asOrderHom y i = a at hle ⊢
                  generalize hb : SSet.stdSimplex.asOrderHom y j = b at hle ⊢
                  fin_cases a <;> fin_cases b <;> dsimp only at hle ⊢ <;>
                    first | decide | omega⟩), ?_⟩
              refine ComposableArrows.ext (fun j ↦ ULift.ext ?_) (by subsingleton)
              rw [show σ₂ = nerveChainMap f₂ hf₂M from rfl, show σ₃ = nerveChainMap f₃ hf₃M from rfl,
                nerveChainMap_objEquiv_symm, nerveChainMap_obj]
              change f₂ (match SSet.stdSimplex.asOrderHom y j with
                | ⟨0, _⟩ => (0 : Fin 3)
                | ⟨1, _⟩ => 0
                | ⟨2, _⟩ => 1
                | ⟨3, _⟩ => 2) = f₃ (SSet.stdSimplex.asOrderHom y j)
              generalize hv : SSet.stdSimplex.asOrderHom y j = v
              fin_cases v
              · rfl
              · exact (h1 ⟨j, hv⟩).elim
              · rfl
              · rfl
          · left; left; rw [mem_range_posetLeftKanMap_iff]
            right; intro j
            generalize hv : SSet.stdSimplex.asOrderHom y j = v
            fin_cases v
            · exact (h0 ⟨j, hv⟩).elim
            · exact ⟨0, by simp [σ₃, nerveChainMap_obj, hv, f₃]⟩
            · exact ⟨1, by simp [σ₃, nerveChainMap_obj, hv, f₃]⟩
            · exact ⟨2, by simp [σ₃, nerveChainMap_obj, hv, f₃]⟩
    have hComp : SSet.innerAnodyneExtensions (SSet.Subcomplex.homOfLE (le_top : R₀ ≤ ⊤)) := by
      have : SSet.Subcomplex.homOfLE (le_top : R₀ ≤ ⊤) =
          SSet.Subcomplex.homOfLE (le_sup_left : R₀ ≤ R₁) ≫
            SSet.Subcomplex.homOfLE (le_sup_left : R₁ ≤ R₂) ≫
            SSet.Subcomplex.homOfLE (le_top : R₂ ≤ ⊤) := rfl
      rw [this]
      exact SSet.innerAnodyneExtensions.comp_mem _ _ hStep1
        (SSet.innerAnodyneExtensions.comp_mem _ _ hStep2 hStep3)
    exact (SimplicialMap.isCategoricalEquivalence_of_innerAnodyneExtensions hComp).categoricalEquivalences
  · -- `k = 1`: attach a single 2-simplex `(inl (), inr 1, inr 2)` along `Λ[2, 1]`.
    let R₀ := SSet.Subcomplex.range (posetLeftKanMap.{u} (1 : Fin 3))
    let f : Fin 3 → PosetLeftKanShape (Fin 3) 1 := fun x ↦
      match x with
      | ⟨0, _⟩ => ⟨Sum.inl ()⟩
      | ⟨1, _⟩ => ⟨Sum.inr 1⟩
      | ⟨2, _⟩ => ⟨Sum.inr 2⟩
    have hfM : Monotone f := fun a b hab ↦ by
      rw [posetLeftKanShape_le_iff]
      fin_cases a <;> fin_cases b <;> dsimp only [f] at * <;> trivial
    have hfI : Function.Injective f := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> first | rfl | cases hab
    let σ := nerveChainMap.{u} f hfM
    let : Mono σ := mono_nerveChainMap f hfM hfI
    have hStep : SSet.innerAnodyneExtensions (SSet.Subcomplex.homOfLE (le_top : R₀ ≤ ⊤)) := by
      refine innerAnodyne_subcomplex_attach_horn (n := 2) (i := 1) (by decide) (by decide)
        le_top σ (fun ⟨d⟩ c ↦ ?_) (fun ⟨d⟩ y ↦ ?_)
      · induction d using SimplexCategory.rec with | _ m =>
        simp only [Subfunctor.top_obj, Set.mem_univ, true_iff]
        by_cases h0 : ∃ i, (c.obj i).down.val = Sum.inl ()
        · right
          have hNo0 (t : Fin (m + 1)) : (c.obj t).down.val ≠ Sum.inr 0 := by
            rcases h0 with ⟨i₀, hi₀⟩; intro ht
            have h1 := posetLeftKanShape_eq_mk ht
            have h2 := posetLeftKanShape_eq_mk hi₀
            rcases le_total t i₀ with hti | hit
            · have h := nerve_obj_le c hti; rw [h1, h2] at h; exact h.elim
            · have h := nerve_obj_le c hit; rw [h1, h2] at h; exact absurd (show (1 : Fin 3) ≤ 0 from h) (by decide)
          refine ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨(fun j ↦
            match (c.obj j).down.val with
            | Sum.inl () => (0 : Fin 3)
            | Sum.inr ⟨1, _⟩ => 1
            | Sum.inr ⟨2, _⟩ => 2
            | Sum.inr ⟨0, _⟩ => 0),
            fun i j hij ↦ by
              have hle : (c.obj i).down ≤ (c.obj j).down := nerve_obj_le c hij
              dsimp only
              cases h1 : (c.obj i).down with | mk v1 =>
              cases h2 : (c.obj j).down with | mk v2 =>
              rw [h1, h2] at hle
              rcases v1 with ⟨⟩ | a1 <;> rcases v2 with ⟨⟩ | a2
              · exact le_rfl
              · fin_cases a2
                · exact absurd (congrArg PosetLeftKanShape.val h2) (hNo0 j)
                · exact Fin.zero_le _
                · exact Fin.zero_le _
              · exact hle.elim
              · rw [posetLeftKanShape_le_iff] at hle
                dsimp only at hle
                fin_cases a1 <;> fin_cases a2 <;> dsimp only at hle ⊢ <;>
                  first | decide | exact absurd hle (by decide)⟩), ?_⟩
          refine ComposableArrows.ext (fun j ↦ ULift.ext ?_) (by subsingleton)
          rw [show σ = nerveChainMap f hfM from rfl, nerveChainMap_objEquiv_symm]
          cases hx : (c.obj j).down with | mk v =>
          have hx' : (c.obj j).down.val = v := congrArg PosetLeftKanShape.val hx
          change f (match (c.obj j).down.val with
            | Sum.inl () => (0 : Fin 3)
            | Sum.inr ⟨1, _⟩ => 1
            | Sum.inr ⟨2, _⟩ => 2
            | Sum.inr ⟨0, _⟩ => 0) = { val := v }
          rw [hx']
          rcases v with ⟨⟩ | a
          · rfl
          · fin_cases a
            · exact absurd hx' (hNo0 j)
            · rfl
            · rfl
        · left; rw [mem_range_posetLeftKanMap_iff]
          right; intro i
          cases hx : (c.obj i).down.val with
          | inl u => cases u; exact (h0 ⟨i, hx⟩).elim
          | inr a => exact ⟨a, rfl⟩
      · induction d using SimplexCategory.rec with | _ m =>
        rw [mem_range_posetLeftKanMap_iff, SSet.mem_horn_iff]
        constructor
        · rintro (h | h) hSet
          · have h2 := mem_range_of_insert_eq_univ hSet (j := (2 : Fin 3)) (by decide)
            rcases h2 with ⟨j, hj⟩
            rcases h j with hj' | hj' <;> simp [σ, nerveChainMap_obj, hj, f] at hj'
          · have h0 := mem_range_of_insert_eq_univ hSet (j := (0 : Fin 3)) (by decide)
            rcases h0 with ⟨j, hj⟩
            rcases h j with ⟨a, ha⟩; simp [σ, nerveChainMap_obj, hj, f] at ha
        · intro hNot
          by_cases h0 : (0 : Fin 3) ∈ Set.range (SSet.stdSimplex.asOrderHom y)
          · left; intro j
            have h2 : (2 : Fin 3) ∉ Set.range (SSet.stdSimplex.asOrderHom y) := fun h2 ↦ hNot (by
              ext t; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_univ, iff_true]
              fin_cases t
              · exact Or.inl h0
              · exact Or.inr rfl
              · exact Or.inl h2)
            generalize hv : SSet.stdSimplex.asOrderHom y j = v
            fin_cases v
            · left; simp [σ, nerveChainMap_obj, hv, f]
            · right; simp [σ, nerveChainMap_obj, hv, f]
            · exact (h2 ⟨j, hv⟩).elim
          · right; intro j
            generalize hv : SSet.stdSimplex.asOrderHom y j = v
            fin_cases v
            · exact (h0 ⟨j, hv⟩).elim
            · exact ⟨1, by simp [σ, nerveChainMap_obj, hv, f]⟩
            · exact ⟨2, by simp [σ, nerveChainMap_obj, hv, f]⟩
    exact (SimplicialMap.isCategoricalEquivalence_of_innerAnodyneExtensions hStep).categoricalEquivalences
  · -- `k = 2`: `posetLeftKanMap 2` is already an isomorphism!
    have hEq : SSet.Subcomplex.range (posetLeftKanMap.{u} (2 : Fin 3)) = ⊤ := by
      apply top_unique; rintro ⟨d⟩ c _
      induction d using SimplexCategory.rec with | _ m =>
      rw [mem_range_posetLeftKanMap_iff]
      by_cases h0 : ∃ i, (c.obj i).down.val = Sum.inl ()
      · left; rcases h0 with ⟨i₀, hi₀⟩; intro i
        have h0' := posetLeftKanShape_eq_mk hi₀
        rcases le_total i i₀ with hii | hi₀i
        · have hle : (c.obj i).down ≤ (c.obj i₀).down := nerve_obj_le c hii
          cases hx : (c.obj i).down with | mk v =>
          cases v with
          | inl u => left; cases u; rfl
          | inr a =>
            rw [hx, h0'] at hle; exact hle.elim
        · have hle : (c.obj i₀).down ≤ (c.obj i).down := nerve_obj_le c hi₀i
          cases hx : (c.obj i).down with | mk v =>
          cases v with
          | inl u => left; cases u; rfl
          | inr a =>
            rw [h0', hx] at hle
            fin_cases a
            · exact absurd (show (2 : Fin 3) ≤ 0 from hle) (by decide)
            · exact absurd (show (2 : Fin 3) ≤ 1 from hle) (by decide)
            · right; rfl
      · right; intro i
        cases hx : (c.obj i).down.val with
        | inl u => cases u; exact (h0 ⟨i, hx⟩).elim
        | inr a => exact ⟨a, rfl⟩
    have : IsIso (SSet.Subcomplex.homOfLE (le_top : SSet.Subcomplex.range (posetLeftKanMap.{u} (2 : Fin 3)) ≤ ⊤)) :=
      (SSet.Subcomplex.eqToIso hEq).isIso_hom
    exact categoricalEquivalences.of_isIso _

private theorem nerve_yonedaEquiv_obj {P : Type w} [PartialOrder P] {n : ℕ}
    (g : (Δ[n] : SSet.{max v w}) ⟶ nerve (ULift.{v, w} P)) (i : Fin (n + 1)) :
    (SSet.yonedaEquiv g).obj i =
      (SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) ≫ g)).obj 0 := by
  have hNat := ConcreteCategory.congr_hom (g.naturality (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op)
    (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))
  have hLHS : SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) ≫ g) =
      g.app (op ⦋0⦌) ((Δ[n] : SSet.{max v w}).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))) := by
    rw [SSet.yonedaEquiv_comp]
    congr 1
  have hApp : ((nerve (ULift.{v, w} P)).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op
      (SSet.yonedaEquiv g)).obj 0 = (SSet.yonedaEquiv g).obj i := rfl
  exact hApp.symm.trans
    (congrArg (fun c : (nerve (ULift.{v, w} P)) _⦋0⦌ ↦ c.obj 0) (hNat.symm.trans hLHS.symm))

set_option backward.isDefEq.respectTransparency false in
/-- If `posetLeftKanMap k` is a categorical equivalence, then any pointwise left Kan extension of a
`κ`-compact object along `const k : Δ[0] ⟶ nerve (ULift P)` has all vertices `κ`-compact in `C`. -/
private theorem isKappaCompactObject_of_posetLeftKan {P : Type} [PartialOrder P] (k : P)
    {C : SSet.{u + 1}} [C.Quasicategory] {κ : Cardinal.{u}}
    (hCol : HasSmallKappaFilteredColimits.{u + 1, u, u} C κ)
    (hjCat : SSet.categoricalEquivalences (posetLeftKanMap.{u} k))
    (H : LeftExtensionCylinder (SSet.const (nerveEquiv.symm (ULift.up k)) :
      (Δ[0] : SSet.{u + 1}) ⟶ nerve (ULift.{u + 1} P)) ⟶ C)
    (hH : IsLeftKanExtensionAlong H)
    (hSrc : IsKappaCompactObject.{u + 1, u, u} κ
      ((LeftExtensionCylinder.sourceIn _ ≫ H).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) :
    ∀ v : (nerve (ULift.{u + 1} P)) _⦋0⦌,
      IsKappaCompactObject.{u + 1, u, u} κ
        ((LeftExtensionCylinder.targetIn _ ≫ H).app (op ⦋0⦌) v) := by
  let Q := nerve (ULift.{u + 1} (PosetLeftKanShape P k))
  let : Mono (posetLeftKanMap.{u} k) := mono_posetLeftKanMap k
  obtain ⟨G, hJG, hGKan⟩ := hH.exists_factorization_diagram (posetLeftKanProj k)
    (posetLeftKanMap k) hjCat (posetLeftKanMap_proj k)
  intro v
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective v
  let x : Q _⦋0⦌ := nerveEquiv.symm (ULift.up ⟨Sum.inr a.down⟩)
  have hGx : G.app (op ⦋0⦌) x =
      (LeftExtensionCylinder.targetIn _ ≫ H).app (op ⦋0⦌) (nerveEquiv.symm a) := by
    rw [← hJG, ← Category.assoc]
    change G.app (op ⦋0⦌) x =
      G.app (op ⦋0⦌) ((LeftExtensionCylinder.targetIn _ ≫ posetLeftKanMap k).app (op ⦋0⦌)
        (nerveEquiv.symm a))
    congr 1
    dsimp only [posetLeftKanMap]
    rw [pushout.inr_desc]
    exact ComposableArrows.ext (fun _ ↦ rfl) (by subsingleton)
  rw [← hGx]
  have hCone : IsColimitDiagram (LeftKanExtension.zeroFiberCone (posetLeftKanProj k) G x) := hGKan x
  let L := PointwiseKanExtension.relativeLink (LeftKanExtension.zeroFiberInclusion (posetLeftKanProj k))
    (SSet.yonedaEquiv.symm x)
  have hApex : colimitConeApex (LeftKanExtension.zeroFiberCone (posetLeftKanProj k) G x) =
      G.app (op ⦋0⦌) x := by
    change SSet.yonedaEquiv (simplicialJoinInr L (Δ[0] : SSet.{u + 1}) ≫
      LeftKanExtension.zeroFiberCone (posetLeftKanProj k) G x) = _
    rw [LeftKanExtension.zeroFiberCone_inr, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rw [← hApex]
  -- Every vertex in the zero fiber of `posetLeftKanProj k` equals `inl ()`.
  have hZeroVal {m : ℕ} (f : (Δ[m] : SSet.{u + 1}) ⟶ LeftKanExtension.zeroFiber (posetLeftKanProj k))
      (j : Fin (m + 1)) :
      ((SSet.yonedaEquiv (f ≫ LeftKanExtension.zeroFiberInclusion (posetLeftKanProj k))).obj j).down =
        ⟨Sum.inl ()⟩ := by
    let g : (Δ[m] : SSet.{u + 1}) ⟶ Q := f ≫ LeftKanExtension.zeroFiberInclusion (posetLeftKanProj k)
    have hProjZero : g ≫ posetLeftKanProj k = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
      dsimp only [g]
      rw [Category.assoc]
      have hCond : LeftKanExtension.zeroFiberInclusion (posetLeftKanProj k) ≫ posetLeftKanProj k =
          pullback.snd (posetLeftKanProj k) LeftKanExtension.zeroEndpoint ≫
            LeftKanExtension.zeroEndpoint := pullback.condition
      rw [hCond, ← Category.assoc]
      exact SSet.comp_const _ _
    have hp := congrArg (fun h : (Δ[m] : SSet.{u + 1}) ⟶ Δ[1] ↦
      SSet.stdSimplex.asOrderHom (SSet.yonedaEquiv h) j) hProjZero
    change (match ((SSet.yonedaEquiv g).obj j).down.val with
      | Sum.inl () => (0 : Fin 2)
      | Sum.inr _ => 1) = 0 at hp
    cases hv : ((SSet.yonedaEquiv g).obj j).down with | mk v =>
    rcases v with ⟨⟩ | b
    · rfl
    · rw [hv] at hp; exact absurd hp (by show (1 : Fin 2) ≠ 0; decide)
  -- Every simplex of `zeroFiber (posetLeftKanProj k)` is constant at `inl ()`, so `L` has at most
  -- one simplex in each degree (`Subsingleton (L.obj d)`), hence at most one nondegenerate simplex!
  have hLSub : ∀ d : SimplexCategoryᵒᵖ, Subsingleton (L.obj d) := by
    rintro ⟨d⟩
    induction d using SimplexCategory.rec with | _ m =>
    refine ⟨fun s₁ s₂ ↦ ?_⟩
    apply SSet.yonedaEquiv.symm.injective
    apply pullback.hom_ext
    · apply (simplicialOvercategoryHomEquiv (SSet.yonedaEquiv.symm x) Δ[m]).injective
      apply Subtype.ext
      apply (cancel_epi (HigherToposTheory.simplicialJoinStdIso.{u + 1} m 0).inv).1
      apply SSet.yonedaEquiv.injective
      refine ComposableArrows.ext (fun i ↦ ?_) (by subsingleton)
      by_cases hi : i.1 < m + 1
      · have hInl (s : L.obj (op ⦋m⦌)) :
            ((SSet.yonedaEquiv ((HigherToposTheory.simplicialJoinStdIso.{u + 1} m 0).inv ≫
              (simplicialOvercategoryHomEquiv (SSet.yonedaEquiv.symm x) Δ[m]
                (SSet.yonedaEquiv.symm s ≫ pullback.fst _ _)).val)).obj i).down = ⟨Sum.inl ()⟩ := by
          have hcond := congrArg (fun f : (Δ[m] : SSet.{u + 1}) ⟶ Q ↦
              ((SSet.yonedaEquiv f).obj ⟨i.1, hi⟩).down)
            (show (SSet.yonedaEquiv.symm s ≫ pullback.fst _ _) ≫
                simplicialOvercategoryProjection (SSet.yonedaEquiv.symm x) =
              (SSet.yonedaEquiv.symm s ≫ pullback.snd _ _) ≫
                LeftKanExtension.zeroFiberInclusion (posetLeftKanProj k) by
              rw [Category.assoc, Category.assoc, pullback.condition])
          have hProj : simplicialJoinInl (Δ[m] : SSet.{u + 1}) Δ[0] ≫
              (simplicialOvercategoryHomEquiv (SSet.yonedaEquiv.symm x) Δ[m]
                (SSet.yonedaEquiv.symm s ≫ pullback.fst _ _)).val =
              (SSet.yonedaEquiv.symm s ≫ pullback.fst _ _) ≫
                simplicialOvercategoryProjection (SSet.yonedaEquiv.symm x) :=
            (simplicialOvercategoryProjection_homEquiv _ _).symm
          have hInlEq : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ i) =
              stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ ⟨i.1, hi⟩) ≫
                simplicialJoinInl (Δ[m] : SSet.{u + 1}) Δ[0] ≫
                (HigherToposTheory.simplicialJoinStdIso.{u + 1} m 0).hom := by
            rw [HigherToposTheory.simplicialJoinStdIso_inl, ← Functor.map_comp]
            congr 1
          have hVert : ((SSet.yonedaEquiv ((HigherToposTheory.simplicialJoinStdIso.{u + 1} m 0).inv ≫
              (simplicialOvercategoryHomEquiv (SSet.yonedaEquiv.symm x) Δ[m]
                (SSet.yonedaEquiv.symm s ≫ pullback.fst _ _)).val)).obj i).down =
              ((SSet.yonedaEquiv ((SSet.yonedaEquiv.symm s ≫ pullback.fst _ _) ≫
                simplicialOvercategoryProjection (SSet.yonedaEquiv.symm x))).obj ⟨i.1, hi⟩).down := by
            rw [nerve_yonedaEquiv_obj _ i, nerve_yonedaEquiv_obj _ ⟨i.1, hi⟩]
            have hMapEq : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ i) ≫
                (HigherToposTheory.simplicialJoinStdIso.{u + 1} m 0).inv ≫
                  (simplicialOvercategoryHomEquiv (SSet.yonedaEquiv.symm x) Δ[m]
                    (SSet.yonedaEquiv.symm s ≫ pullback.fst _ _)).val =
                stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ ⟨i.1, hi⟩) ≫
                  (SSet.yonedaEquiv.symm s ≫ pullback.fst _ _) ≫
                    simplicialOvercategoryProjection (SSet.yonedaEquiv.symm x) := by
              rw [hInlEq, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, hProj]
            exact congrArg (fun g : (Δ[0] : SSet.{u + 1}) ⟶ Q ↦ ((SSet.yonedaEquiv g).obj 0).down)
              hMapEq
          exact hVert.trans (hcond.trans (hZeroVal _ ⟨i.1, hi⟩))
        exact ULift.ext ((hInl s₁).trans (hInl s₂).symm)
      · have hiLast : i = Fin.last (m + 1) := Fin.ext (by
          have hiLt : i.1 < m + 2 := i.isLt
          exact Nat.le_antisymm (Nat.lt_succ_iff.mp hiLt) (Nat.not_lt.mp hi))
        subst hiLast
        have hInr (s : L.obj (op ⦋m⦌)) :
            ((SSet.yonedaEquiv ((HigherToposTheory.simplicialJoinStdIso.{u + 1} m 0).inv ≫
              (simplicialOvercategoryHomEquiv (SSet.yonedaEquiv.symm x) Δ[m]
                (SSet.yonedaEquiv.symm s ≫ pullback.fst _ _)).val)).obj (Fin.last (m + 1))) =
              x.obj 0 := by
          have hInrEq : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))) =
              simplicialJoinInr (Δ[m] : SSet.{u + 1}) Δ[0] ≫
                (HigherToposTheory.simplicialJoinStdIso.{u + 1} m 0).hom := by
            rw [HigherToposTheory.simplicialJoinStdIso_inr]
            congr 1; ext j; rw [Fin.eq_zero j]; rfl
          rw [nerve_yonedaEquiv_obj]
          have hA := congrArg (fun g : (Δ[0] : SSet.{u + 1}) ⟶ Q ↦ (SSet.yonedaEquiv g).obj 0)
            (show stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))) ≫
                (HigherToposTheory.simplicialJoinStdIso.{u + 1} m 0).inv ≫
                  (simplicialOvercategoryHomEquiv (SSet.yonedaEquiv.symm x) Δ[m]
                    (SSet.yonedaEquiv.symm s ≫ pullback.fst _ _)).val =
              SSet.yonedaEquiv.symm x by
              rw [hInrEq, Category.assoc, Iso.hom_inv_id_assoc,
                (simplicialOvercategoryHomEquiv (SSet.yonedaEquiv.symm x) Δ[m]
                  (SSet.yonedaEquiv.symm s ≫ pullback.fst _ _)).property])
          exact hA.trans (congrArg (fun c : Q _⦋0⦌ ↦ c.obj 0) (Equiv.apply_symm_apply SSet.yonedaEquiv x))
        exact (hInr s₁).trans (hInr s₂).symm
    · apply pullback.hom_ext
      · apply SSet.yonedaEquiv.injective
        refine ComposableArrows.ext (fun i ↦ ULift.ext ?_) (by subsingleton)
        exact (hZeroVal _ i).trans (hZeroVal _ i).symm
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  -- Since `L.obj d` is subsingleton in every degree, `L.N` has at most 1 element (only degree 0
  -- can be nondegenerate!).
  have hLCard : HasCardinalLT L.N κ := by
    have hSubN : Subsingleton L.N := by
      refine ⟨fun s₁ s₂ ↦ ?_⟩
      obtain ⟨n₁, ⟨x₁, hx₁⟩, rfl⟩ := SSet.N.mk_surjective s₁
      obtain ⟨n₂, ⟨x₂, hx₂⟩, rfl⟩ := SSet.N.mk_surjective s₂
      have hZeroDeg : ∀ (n : ℕ) (x : L _⦋n⦌), x ∈ L.nonDegenerate n → n = 0 := by
        intro n x hx
        by_contra hne
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
        have hEq : L.σ (0 : Fin (m + 1)) (L.δ 0 x) = x := Subsingleton.elim _ _
        exact hx (hEq ▸ L.σ_mem_degenerate (0 : Fin (m + 1)) (L.δ 0 x))
      have hn₁ : n₁ = 0 := hZeroDeg n₁ x₁ hx₁
      have hn₂ : n₂ = 0 := hZeroDeg n₂ x₂ hx₂
      subst hn₁; subst hn₂
      congr 1
      exact Subsingleton.elim _ _
    have : Finite L.N := Finite.of_subsingleton
    exact lt_of_lt_of_le (Cardinal.mk_lt_aleph0_iff.2 inferInstance)
      (by simpa using Cardinal.lift_le.{u + 1, u}.2 hCol.isRegular.aleph0_le)
  apply IsKappaCompactObject.of_isColimitDiagram_smallCardinal hCol hLCard _ hCone
  intro l
  -- The vertex `l : L _⦋0⦌` maps into `zeroFiber`, hence to `inl ()`, whose image under `G` is `H(sourceIn 0)`!
  have hlEq : (simplicialRightConeDiagram.app L ≫
      LeftKanExtension.zeroFiberCone (posetLeftKanProj k) G x).app (op ⦋0⦌) l =
      (LeftExtensionCylinder.sourceIn _ ≫ H).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
    change (simplicialJoinInl L (Δ[0] : SSet.{u + 1}) ≫
      LeftKanExtension.zeroFiberCone (posetLeftKanProj k) G x).app (op ⦋0⦌) l = _
    rw [LeftKanExtension.zeroFiberCone_inl, ← hJG, ← Category.assoc]
    have h1 : (PointwiseKanExtension.linkProjection
        (LeftKanExtension.zeroFiberInclusion (posetLeftKanProj k))
        (SSet.yonedaEquiv.symm x) ≫ LeftKanExtension.zeroFiberInclusion (posetLeftKanProj k)).app
          (op ⦋0⦌) l = nerveEquiv.symm (ULift.up ⟨Sum.inl ()⟩) := by
      have hY : SSet.yonedaEquiv ((SSet.yonedaEquiv.symm l ≫
          PointwiseKanExtension.linkProjection
            (LeftKanExtension.zeroFiberInclusion (posetLeftKanProj k))
            (SSet.yonedaEquiv.symm x)) ≫ LeftKanExtension.zeroFiberInclusion (posetLeftKanProj k)) =
          (PointwiseKanExtension.linkProjection
            (LeftKanExtension.zeroFiberInclusion (posetLeftKanProj k))
            (SSet.yonedaEquiv.symm x) ≫ LeftKanExtension.zeroFiberInclusion (posetLeftKanProj k)).app
              (op ⦋0⦌) l := by
        rw [Category.assoc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rw [← hY]
      refine ComposableArrows.ext (fun i ↦ ULift.ext (hZeroVal _ i)) (by subsingleton)
    have h2 : (LeftExtensionCylinder.sourceIn _ ≫ posetLeftKanMap k).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0) = nerveEquiv.symm (ULift.up ⟨Sum.inl ()⟩) := by
      dsimp only [LeftExtensionCylinder.sourceIn, posetLeftKanMap]
      rw [Category.assoc, pushout.inl_desc]
      refine ComposableArrows.ext (fun _ ↦ rfl) (by subsingleton)
    exact congrArg (G.app (op ⦋0⦌)) (h1.trans h2.symm)
  rw [hlEq]
  exact hSrc

private theorem isKappaFiltered_uliftPoset_iff {A : Type u} [PartialOrder A]
    {κ : Cardinal.{u}} [Fact κ.IsRegular] :
    IsKappaFiltered (nerve (ULift.{u + 1} A)) κ ↔ IsCardinalFiltered A κ := by
  rw [isKappaFiltered_nerve_iff Fact.out]
  constructor
  · intro h
    refine ⟨fun {J} _ F hF ↦ ?_⟩
    have hSet : HasCardinalLT (Set.range (fun j ↦ ULift.up.{u + 1} (F.obj j))) κ := by
      have hJ : HasCardinalLT J κ := hasCardinalLT_of_hasCardinalLT_arrow hF
      exact hJ.of_surjective (Set.rangeFactorization _) Set.rangeFactorization_surjective
    obtain ⟨b, hb⟩ := h _ hSet
    exact ⟨{ pt := b.down, ι.app j := homOfLE (show F.obj j ≤ b.down from hb _ ⟨j, rfl⟩) }⟩
  · intro h S hS
    let : IsCardinalFiltered A κ := h
    have hS' : HasCardinalLT (ULift.down '' S) κ :=
      hS.of_surjective (fun s : S ↦ (⟨s.1.down, s.1, s.2, rfl⟩ : ULift.down '' S))
        (by rintro ⟨a, ⟨x, hx, rfl⟩⟩; exact ⟨⟨x, hx⟩, rfl⟩)
    let m := IsCardinalFiltered.max (Subtype.val : (ULift.down '' S) → A) hS'
    refine ⟨ULift.up m, fun a ha ↦ ?_⟩
    have hle : a.down ≤ m :=
      leOfHom (IsCardinalFiltered.toMax (Subtype.val : (ULift.down '' S) → A) hS'
        ⟨a.down, a, ha, rfl⟩)
    exact hle

set_option backward.isDefEq.respectTransparency false in
/-- **Micro-lemma B (finite-diagram compact poset presentation).** For a presentable quasicategory
`C : SSet.{u + 1}` that is `κ`-accessible (`κ.IsRegular`), and for any diagram shape `K` isomorphic
to `nerve (ULift P)` whose left Kan extension shape is categorically equivalent (`K = Λ[2, 0]` or
`K = Δ[2]`), every diagram `p : K ⟶ C` is isomorphic in `h(Fun(K, C))` to the colimit of a
diagram `q : nerve (ULift A) ⟶ Fun(K, C)` indexed by a `κ`-filtered poset `A : Type u` whose
vertices all land in `Fun(K, C_κ)`. -/
private theorem exists_compact_poset_presentation_of_poset {P : Type} [PartialOrder P]
    [Fintype P] (hLan : ∀ k : P, SSet.categoricalEquivalences (posetLeftKanMap.{u} k))
    {K C : SSet.{u + 1}} [C.Quasicategory] {κ : Cardinal.{u}}
    (eK : K ≅ nerve (ULift.{u + 1} P))
    (hLoc : IsLocallySmallQuasicategory.{u, u + 1} C)
    (hColim : PresheafAmbient.AdmitsSmallColimits.{u, u + 1} C)
    (hAcc : IsKappaAccessibleQuasicategory.{u + 1, u, u} C κ)
    (p : K ⟶ C) :
    ∃ (A : Type u) (_ : PartialOrder A) (_ : IsKappaFiltered (nerve (ULift.{u + 1} A)) κ)
      (q : nerve (ULift.{u + 1} A) ⟶ (ihom K).obj C)
      (c : simplicialRightCone (nerve (ULift.{u + 1} A)) ⟶ (ihom K).obj C),
      simplicialRightConeDiagram.app _ ≫ c = q ∧
      IsColimitDiagram c ∧
      Nonempty (SSet.HomotopyCategory.mk (colimitConeApex c) ≅
        SSet.HomotopyCategory.mk (functionSpaceVertexEquiv K C p)) ∧
      (∀ (a : A) (k : K _⦋0⦌),
        IsKappaCompactObject.{u + 1, u, u} κ
          ((evalAtVertex k C).app (op ⦋0⦌) (q.app (op ⦋0⦌) (nerveEquiv.symm (ULift.up a))))) := by
  let hCol := hAcc.1
  have hKSmall : FunctorToTypes.Small.{u} K := by
    intro ⟨d⟩
    induction d using SimplexCategory.rec with | _ n =>
    have hFin : Finite ((nerve (ULift.{u + 1} P)).obj (op ⦋n⦌)) := by
      let φ : (nerve (ULift.{u + 1} P)).obj (op ⦋n⦌) → (Fin (n + 1) → P) :=
        fun c i ↦ (c.obj i).down
      exact Finite.of_injective φ (fun c₁ c₂ h ↦
        ComposableArrows.ext (fun i ↦ ULift.ext (congrFun h i)) (by subsingleton))
    exact @small_of_injective _ _ inferInstance
      (eK.hom.app (op ⦋n⦌)) (ConcreteCategory.bijective_of_isIso (eK.hom.app (op ⦋n⦌))).1
  let E := (ihom K).obj C
  let : E.Quasicategory := quasicategory_ihom K C
  let PK := compactDiagramProperty K C κ
  let PSub := fullSubcategory E PK
  let : PSub.toSSet.Quasicategory := (inferInstance : (fullSubcategory E PK : SSet.{u + 1}).Quasicategory)
  have hELoc : IsLocallySmallQuasicategory.{u, u + 1} E := isLocallySmall_functor_of_small hKSmall hLoc
  have hPSmall : IsEssentiallySmallQuasicategory.{u, u + 1} PSub.toSSet :=
    isEssentiallySmall_compactDiagrams hKSmall hLoc hAcc
  let x : E _⦋0⦌ := functionSpaceVertexEquiv K C p
  have hEColim : PresheafAmbient.AdmitsSmallColimits.{u, u + 1} E := by
    intro L _ d
    exact exists_colimitDiagram_functorSimplicialSet d (fun k ↦ hColim (d ≫ evalAtVertex k C))
  -- `PSub` is closed under `κ`-small colimits in `E` (pointwise + HTT Corollary 5.3.4.15).
  have hPCol : ∀ {L : SSet.{u + 1}} [FunctorToTypes.Small.{u} L],
      HasCardinalLT L.N κ → ∀ (q : simplicialRightCone L ⟶ E), IsColimitDiagram q →
        (∀ l : L _⦋0⦌, PK (SSet.HomotopyCategory.mk ((simplicialRightConeDiagram.app L ≫ q).app (op ⦋0⦌) l))) →
        PK (SSet.HomotopyCategory.mk (colimitConeApex q)) := by
    intro L _ hL q hqCol hBase k
    have hEvalCol : IsColimitDiagram (q ≫ evalAtVertex k C) :=
      (isColimitDiagram_functorSimplicialSet_iff q
        (fun j ↦ hColim (K := L) ((simplicialRightConeDiagram.app L ≫ q) ≫ evalAtVertex j C))).1 hqCol k
    have hApex : (evalAtVertex k C).app (op ⦋0⦌) (colimitConeApex q) =
        colimitConeApex (q ≫ evalAtVertex k C) :=
      (SSet.yonedaEquiv_comp _ _).symm
    change IsKappaCompactObject.{u + 1, u, u} κ ((evalAtVertex k C).app (op ⦋0⦌) (colimitConeApex q))
    rw [hApex]
    apply IsKappaCompactObject.of_isColimitDiagram_smallCardinal hCol hL _ hEvalCol
    intro l
    rw [← Category.assoc]
    exact hBase l k
  -- The slice `Sl = PSub / x` is `κ`-filtered and essentially `u`-small.
  let Sl := pullback (pointSliceProjection x) PSub.ι
  have hSlRight : IsRightFibration (pullback.snd (pointSliceProjection x) PSub.ι) :=
    (isRightFibration_iff_rightFibrations _).2
      (rightFibrations.of_isPullback (IsPullback.of_hasPullback (pointSliceProjection x) PSub.ι)
        ((isRightFibration_iff_rightFibrations _).1
          (isRightFibration_simplicialOvercategoryProjection _)))
  have hSlFilt : IsKappaFiltered Sl κ :=
    isKappaFiltered_fullSubcategorySlice hEColim hCol.isRegular PK hPCol x
  let : Sl.Quasicategory := hSlFilt.1
  have hSlSmall : IsEssentiallySmallQuasicategory.{u, u + 1} Sl := by
    refine isEssentiallySmallQuasicategory_of_rightFibration hSlRight hPSmall (fun z ↦ ?_)
    let a : (Δ[0] : SSet.{u + 1}) ⟶ PSub.toSSet := SSet.const z
    have pb := ((IsPullback.of_hasPullback (pullback.snd (pointSliceProjection x) PSub.ι) a).flip.paste_vert
      (IsPullback.of_hasPullback (pointSliceProjection x) PSub.ι).flip).flip
    have eq : a ≫ PSub.ι = SSet.const (PSub.ι.app (op ⦋0⦌) z) := SSet.const_comp z PSub.ι
    rw [eq] at pb
    have hMapSmall : IsEssentiallySmallSpace.{u, u + 1}
        (rightMappingSpace (PSub.ι.app (op ⦋0⦌) z) x) := hELoc _ _
    obtain ⟨S₀, hS₀small, hS₀kan, g₀, hg₀⟩ := hMapSmall
    have hFibIso : pullback (pointSliceProjection x) (SSet.const (PSub.ι.app (op ⦋0⦌) z)) ≅
        rightMappingSpace (PSub.ι.app (op ⦋0⦌) z) x := Iso.refl _
    exact ⟨S₀, hS₀small, hS₀kan,
      g₀ ≫ hFibIso.inv ≫ pb.isoPullback.inv,
      simplicialGeometricWeakEquivalences.comp_mem _ _ hg₀
        (simplicialGeometricWeakEquivalences.of_isIso _)⟩
  obtain ⟨I, hISmall, hIq, eI, heI⟩ := hSlSmall
  let : I.Quasicategory := hIq
  let : FunctorToTypes.Small.{u} I := hISmall
  have hIFilt : IsKappaFiltered I κ :=
    (isKappaFiltered_iff_of_categoricalEquivalence (κ := κ) heI).2 hSlFilt
  let cSl : simplicialRightCone Sl ⟶ E :=
    (simplicialOvercategoryHomEquiv (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ E) Sl
      (pullback.fst (pointSliceProjection x) PSub.ι)).val
  let cI : simplicialRightCone I ⟶ E := simplicialRightConeFunctor.map eI ≫ cSl
  have hcIApex : colimitConeApex cI = x := by
    change SSet.yonedaEquiv (simplicialJoinInr I (Δ[0] : SSet.{u + 1}) ≫
      simplicialJoinBifunctor.map (eI ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫ cSl) = x
    rw [← Category.assoc, simplicialJoinInr_naturality eI (𝟙 (Δ[0] : SSet.{u + 1})),
      Category.id_comp,
      (simplicialOvercategoryHomEquiv (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ E) Sl
        (pullback.fst (pointSliceProjection x) PSub.ι)).property, SSet.yonedaEquiv_const]
  have hcIBase : simplicialRightConeDiagram.app I ≫ cI =
      (eI ≫ pullback.snd (pointSliceProjection x) PSub.ι) ≫ PSub.ι := by
    change simplicialJoinInl I (Δ[0] : SSet.{u + 1}) ≫
      simplicialJoinBifunctor.map (eI ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫ cSl = _
    rw [← Category.assoc, simplicialJoinInl_naturality eI (𝟙 (Δ[0] : SSet.{u + 1})),
      Category.assoc]
    change eI ≫ simplicialJoinInl Sl Δ[0] ≫ cSl = _
    rw [← simplicialOvercategoryProjection_homEquiv, pullback.condition, Category.assoc]
  -- Fact A on `cI`: for every `w ∈ PSub`, `compactTestCone (PSub.ι w) cI` is a colimit of spaces.
  have hFactAI (w : PSub.toSSet _⦋0⦌) :
      IsColimitDiagram (compactTestCone (PSub.ι.app (op ⦋0⦌) w) cI) := by
    have hFactA : IsColimitDiagram (compactTestCone (PSub.ι.app (op ⦋0⦌) w) cSl) :=
      isColimitDiagram_compactTestCone_fullSubcategorySlice PK x w
    have heICof : IsCofinal eI := isCofinal_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences eI heI)
    have hConeCof : IsCofinal (simplicialRightConeFunctor.map eI) :=
      isCofinal_of_isCategoricalEquivalence
        (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
          (categoricalEquivalences_simplicialJoin_map heI
            (categoricalEquivalences.id_mem (Δ[0] : SSet.{u + 1}))))
    let pz := simplicialUndercategoryProjection (SSet.const (PSub.ι.app (op ⦋0⦌) w) :
      (Δ[0] : SSet.{u + 1}) ⟶ E)
    have hpz : leftFibrations pz :=
      (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _)
    let : simplicialGeometricWeakEquivalences.{u + 1}.HasTwoOutOfThreeProperty := by
      rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]; infer_instance
    let jI : Over.mk (simplicialRightConeDiagram.app I ≫ cI) ⟶ Over.mk cI :=
      Over.homMk (simplicialRightConeDiagram.app I) rfl
    let jSl : Over.mk (simplicialRightConeDiagram.app Sl ≫ cSl) ⟶ Over.mk cSl :=
      Over.homMk (simplicialRightConeDiagram.app Sl) rfl
    let mBase : Over.mk (simplicialRightConeDiagram.app I ≫ cI) ⟶
        Over.mk (simplicialRightConeDiagram.app Sl ≫ cSl) :=
      Over.homMk eI (by
        dsimp only [cI]
        change eI ≫ simplicialRightConeDiagram.app Sl ≫ cSl =
          simplicialRightConeDiagram.app I ≫ simplicialRightConeFunctor.map eI ≫ cSl
        rw [← Category.assoc, ← Category.assoc]
        exact congrArg (· ≫ cSl) (simplicialRightConeDiagram.naturality eI))
    let mCone : Over.mk cI ⟶ Over.mk cSl := Over.homMk (simplicialRightConeFunctor.map eI) rfl
    have hSq : jI ≫ mCone = mBase ≫ jSl :=
      Over.OverMorphism.ext (simplicialRightConeDiagram.naturality eI).symm
    have hmBase := geometric_pullbackMap_of_cofinal pz hpz mBase heICof
    have hmCone := geometric_pullbackMap_of_cofinal pz hpz mCone hConeCof
    have hjSl : simplicialGeometricWeakEquivalences (((Over.pullback pz).map jSl).left) :=
      (geometric_rightConePullbackBaseInclusion_iff pz cSl).1
        ((isColimitDiagram_compactTestCone_iff (PSub.ι.app (op ⦋0⦌) w) cSl).1 hFactA)
    rw [isColimitDiagram_compactTestCone_iff]
    apply (geometric_rightConePullbackBaseInclusion_iff pz cI).2
    apply (simplicialGeometricWeakEquivalences.postcomp_iff _ _ hmCone).1
    rw [← Over.comp_left, ← Functor.map_comp, hSq, Functor.map_comp, Over.comp_left]
    exact simplicialGeometricWeakEquivalences.comp_mem _ _ hmBase hjSl
  -- Show `cI` is a colimit diagram in `E = Fun(K, C)` by checking pointwise at every vertex `k : K _⦋0⦌`!
  have hcICol : IsColimitDiagram cI := by
    apply (isColimitDiagram_functorSimplicialSet_iff cI
      (fun k ↦ hColim (K := I) ((simplicialRightConeDiagram.app I ≫ cI) ≫ evalAtVertex k C))).2
    intro k
    obtain ⟨a₀, ha₀⟩ := nerveEquiv.symm.surjective (eK.hom.app (op ⦋0⦌) k)
    let : FunctorToTypes.Small.{u} (Δ[0] : SSet.{u + 1}) := fun d ↦ by
      let : Finite ((Δ[0] : SSet.{u + 1}).obj d) :=
        Finite.of_injective _ SSet.stdSimplex.objEquiv.injective
      infer_instance
    obtain ⟨L, hLAdj, hLLan⟩ := exists_leftExtension_of_smallColimits_local
      (SSet.const k : (Δ[0] : SSet.{u + 1}) ⟶ K) hColim
    -- Pick an actual colimit cone `q_k` in `C` on the base of `cI ≫ evalAtVertex k C`.
    obtain ⟨qk, hqkBase, hqkCol⟩ := hColim (K := I)
      ((simplicialRightConeDiagram.app I ≫ cI) ≫ evalAtVertex k C)
    let : C.op.Quasicategory := quasicategory_op
    obtain ⟨α, hα1, hα0, hαCol, hαMap⟩ := exists_comparisonEdge_of_colimitCone
      hqkBase (by rw [← Category.assoc] : simplicialRightConeDiagram.app I ≫ (cI ≫ evalAtVertex k C) = _) hqkCol
    -- For every `z ∈ C_κ`, `compactTestCone z (cI ≫ evalAtVertex k C)` is a colimit diagram of spaces!
    have hTestC (z : C _⦋0⦌) (hz : IsKappaCompactObject.{u + 1, u, u} κ z) :
        IsIso (LocalEquivalences.nativePrecomposition (SSet.opObjEquiv.symm z) (edgeOp α)) := by
      let zPt : ((ihom (Δ[0] : SSet.{u + 1})).obj C) _⦋0⦌ :=
        functionSpaceVertexEquiv (Δ[0] : SSet.{u + 1}) C (SSet.const z)
      have hzPt : (ihomPointIso C).hom.app (op ⦋0⦌) zPt = z := by
        have h1 := comp_evalAtVertex (stdSimplex.obj₀Equiv.symm 0) (SSet.yonedaEquiv.symm zPt)
        have h2 := congrArg SSet.yonedaEquiv h1
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h2
        change SSet.yonedaEquiv (SSet.yonedaEquiv.symm zPt ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) C) = z
        rw [h1]
        have hU : uncurry (SSet.yonedaEquiv.symm zPt) = fst (Δ[0] : SSet.{u + 1}) Δ[0] ≫ SSet.const z := by
          dsimp only [zPt]
          change uncurry (curry (fst (Δ[0] : SSet.{u + 1}) Δ[0] ≫ SSet.const z)) = _
          exact uncurry_curry _
        rw [hU, ← Category.assoc, SSet.comp_const, SSet.yonedaEquiv_const]
      -- Show `L(zPt)` lies in `PSub` (every vertex of `L(zPt)` is `κ`-compact in `C`).
      have hLzMem : L.app (op ⦋0⦌) zPt ∈ PSub.obj (op ⦋0⦌) := by
        apply (mem_fullSubcategory_obj_zero PK _).2
        obtain ⟨H, hHsrc, hHtgt, hHKan⟩ := hLLan (SSet.const z)
        -- Transport `H` along `eK : K ≅ nerve (ULift P)`!
        let δP : (Δ[0] : SSet.{u + 1}) ⟶ nerve (ULift.{u + 1} P) :=
          SSet.const (nerveEquiv.symm a₀)
        have hδEq : (SSet.const k : (Δ[0] : SSet.{u + 1}) ⟶ K) ≫ eK.hom = δP := by
          rw [SSet.const_comp, ← ha₀]
        have hδEq' : δP ≫ eK.inv = (SSet.const k : (Δ[0] : SSet.{u + 1}) ⟶ K) := by
          rw [← hδEq, Category.assoc, Iso.hom_inv_id, Category.comp_id]
        let eCyl : LeftExtensionCylinder (SSet.const k : (Δ[0] : SSet.{u + 1}) ⟶ K) ≅
            LeftExtensionCylinder δP :=
          { hom := pushout.desc (LeftExtensionCylinder.prismIn δP)
              (eK.hom ≫ LeftExtensionCylinder.targetIn δP)
              (by rw [LeftExtensionCylinder.timeOne_prismIn, ← Category.assoc, hδEq])
            inv := pushout.desc (LeftExtensionCylinder.prismIn (SSet.const k))
              (eK.inv ≫ LeftExtensionCylinder.targetIn (SSet.const k))
              (by rw [LeftExtensionCylinder.timeOne_prismIn, ← Category.assoc, hδEq'])
            hom_inv_id := by
              apply pushout.hom_ext
              · rw [Category.comp_id, ← Category.assoc, pushout.inl_desc, pushout.inl_desc]
              · rw [Category.comp_id, ← Category.assoc, pushout.inr_desc, Category.assoc,
                  pushout.inr_desc, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
            inv_hom_id := by
              apply pushout.hom_ext
              · rw [Category.comp_id, ← Category.assoc, pushout.inl_desc, pushout.inl_desc]
              · rw [Category.comp_id, ← Category.assoc, pushout.inr_desc, Category.assoc,
                  pushout.inr_desc, ← Category.assoc, Iso.inv_hom_id, Category.id_comp] }
        have hCylSrc : LeftExtensionCylinder.sourceIn δP ≫ eCyl.inv =
            LeftExtensionCylinder.sourceIn (SSet.const k) := by
          dsimp only [LeftExtensionCylinder.sourceIn, eCyl]
          rw [Category.assoc, pushout.inl_desc]
        have hCylTgt : LeftExtensionCylinder.targetIn δP ≫ eCyl.inv =
            eK.inv ≫ LeftExtensionCylinder.targetIn (SSet.const k) :=
          pushout.inr_desc _ _ _
        have hCylProj : eCyl.inv ≫ LeftExtensionCylinder.projection (SSet.const k) =
            LeftExtensionCylinder.projection δP := by
          apply pushout.hom_ext
          · have h1 : LeftExtensionCylinder.prismIn δP ≫ eCyl.inv =
                LeftExtensionCylinder.prismIn (SSet.const k) := pushout.inl_desc _ _ _
            rw [← Category.assoc, h1, LeftExtensionCylinder.prismIn_projection,
              LeftExtensionCylinder.prismIn_projection]
          · rw [← Category.assoc, hCylTgt, Category.assoc,
              LeftExtensionCylinder.targetIn_projection, LeftExtensionCylinder.targetIn_projection,
              SSet.comp_const]
        have hHPKan : IsLeftKanExtensionAlong (eCyl.inv ≫ H) := by
          obtain ⟨w⟩ := hHKan
          have : IsIso eCyl.inv := eCyl.isIso_inv
          exact ⟨⟨w.shape, w.quasicategory, w.projection, eCyl.inv ≫ w.fromCylinder,
            categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso eCyl.inv)
              w.categoricalEquivalence,
            by rw [Category.assoc, w.overInterval, hCylProj], w.diagram,
            by rw [Category.assoc, w.fac], w.isLeftKan⟩⟩
        have hSrcComp : IsKappaCompactObject.{u + 1, u, u} κ
            ((LeftExtensionCylinder.sourceIn δP ≫ eCyl.inv ≫ H).app (op ⦋0⦌)
              (stdSimplex.obj₀Equiv.symm 0)) := by
          rw [← Category.assoc, hCylSrc, hHsrc]
          simpa using hz
        have hAllP := isKappaCompactObject_of_posetLeftKan a₀.down hCol (hLan a₀.down)
          (eCyl.inv ≫ H) hHPKan hSrcComp
        intro v
        have hv := hAllP (eK.hom.app (op ⦋0⦌) v)
        have hvEq : (LeftExtensionCylinder.targetIn δP ≫ eCyl.inv ≫ H).app (op ⦋0⦌)
              (eK.hom.app (op ⦋0⦌) v) =
            (evalAtVertex v C).app (op ⦋0⦌) (L.app (op ⦋0⦌) zPt) := by
          rw [← Category.assoc, hCylTgt, Category.assoc, hHtgt]
          have hev : (eK.inv ≫ (functionSpaceVertexEquiv K C).symm (L.app (op ⦋0⦌) zPt)).app (op ⦋0⦌)
                (eK.hom.app (op ⦋0⦌) v) =
              ((functionSpaceVertexEquiv K C).symm (L.app (op ⦋0⦌) zPt)).app (op ⦋0⦌) v := by
            have := ConcreteCategory.congr_hom (NatTrans.congr_app eK.hom_inv_id (op ⦋0⦌)) v
            change ((functionSpaceVertexEquiv K C).symm _).app (op ⦋0⦌)
              ((eK.hom ≫ eK.inv).app (op ⦋0⦌) v) = _
            rw [eK.hom_inv_id]; rfl
          rw [hev]
          have h1 := comp_evalAtVertex v (SSet.yonedaEquiv.symm (L.app (op ⦋0⦌) zPt))
          have h2 := congrArg SSet.yonedaEquiv h1
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h2
          rw [h2]
          have h3 : SSet.const v ≫ (functionSpaceVertexEquiv K C).symm (L.app (op ⦋0⦌) zPt) =
              CartesianMonoidalCategory.lift (SSet.const v) (𝟙 Δ[0]) ≫
                uncurry (SSet.yonedaEquiv.symm (L.app (op ⦋0⦌) zPt)) := by
            change SSet.const v ≫ CartesianMonoidalCategory.lift (𝟙 K)
              (stdSimplex.isTerminalObj₀.from K) ≫
                uncurry (SSet.yonedaEquiv.symm (L.app (op ⦋0⦌) zPt)) = _
            rw [← Category.assoc]
            congr 1
            apply CartesianMonoidalCategory.hom_ext
            · simp
            · exact stdSimplex.isTerminalObj₀.hom_ext _ _
          have h4 := congrArg SSet.yonedaEquiv h3
          rwa [SSet.const_comp, SSet.yonedaEquiv_const] at h4
        change IsKappaCompactObject.{u + 1, u, u} κ
          ((evalAtVertex v C).app (op ⦋0⦌) (L.app (op ⦋0⦌) zPt))
        rw [← hvEq]
        exact hv
      have hTestLz : IsColimitDiagram (compactTestCone (L.app (op ⦋0⦌) zPt) cI) :=
        hFactAI ⟨L.app (op ⦋0⦌) zPt, hLzMem⟩
      have hTestPre : IsColimitDiagram
          (compactTestCone zPt (cI ≫ (pre (SSet.const k : (Δ[0] : SSet.{u + 1}) ⟶ K)).app C)) :=
        (isColimitDiagram_compactTestCone_leftAdjoint_iff hLAdj zPt cI).1 hTestLz
      -- Transport along the isomorphism `(ihomPointIso C).hom : (ihom Δ[0]).obj C ≅ C`!
      have hIsoAdj : IsQuasicategoryLeftAdjoint (ihomPointIso C).inv (ihomPointIso C).hom :=
        isQuasicategoryLeftAdjoint_of_iso (ihomPointIso C).symm
      have hTestC' : IsColimitDiagram (compactTestCone z (cI ≫ evalAtVertex k C)) := by
        rw [← pre_const_comp_ihomPointIso K C k, ← Category.assoc]
        have hInv : (ihomPointIso C).inv.app (op ⦋0⦌) z = zPt := by
          have := ConcreteCategory.congr_hom (NatTrans.congr_app (ihomPointIso C).hom_inv_id (op ⦋0⦌)) zPt
          change (ihomPointIso C).inv.app (op ⦋0⦌) ((ihomPointIso C).hom.app (op ⦋0⦌) zPt) = zPt at this
          rwa [hzPt] at this
        exact (isColimitDiagram_compactTestCone_leftAdjoint_iff hIsoAdj z
          (cI ≫ (pre (SSet.const k : (Δ[0] : SSet.{u + 1}) ⟶ K)).app C)).1
            (hInv.symm ▸ hTestPre)
      exact hαMap z (hz.2 hIFilt qk hqkCol) hTestC'
    -- Since `C` is `κ`-accessible, `nativePrecomposition w (edgeOp α)` is an iso for EVERY `w : C _⦋0⦌`!
    have hTestAll (w : C _⦋0⦌) :
        IsIso (LocalEquivalences.nativePrecomposition (SSet.opObjEquiv.symm w) (edgeOp α)) := by
      obtain ⟨_, B, hBq, hSmallB, f, _, hComp, hGen⟩ := hAcc
      obtain ⟨J, _, _, dJ, cJ, hcJBase, hcJCol, ⟨isoJ⟩⟩ := hGen w
      apply isIso_nativePrecomposition_op_of_iso α isoJ
      apply isIso_nativePrecomposition_op_of_colimit α hcJCol
      intro j
      rw [hcJBase]
      exact hTestC _ (hComp (dJ.app (op ⦋0⦌) j))
    have hSrc : IsIso (LocalEquivalences.nativePrecomposition
        (SSet.opObjEquiv.symm (C.δ 1 (SSet.yonedaEquiv α))) (edgeOp α)) := hTestAll _
    have hTgt : IsIso (LocalEquivalences.nativePrecomposition
        (SSet.opObjEquiv.symm (C.δ 0 (SSet.yonedaEquiv α))) (edgeOp α)) := hTestAll _
    have hαEquiv : IsEquivalenceEdge α :=
      isEquivalenceEdge_of_nativePrecomposition_endpoints hSrc hTgt
    exact hαCol hαEquiv
  -- Finally, shrink `I` to a cofinal `κ`-filtered poset `A : Type u` via `exists_cofinal_filteredPoset`!
  let : Fact κ.IsRegular := ⟨hCol.isRegular⟩
  let I₀ : SSet.{u} := FunctorToTypes.shrink.{u} I
  let eI₀ : (SSet.uliftFunctor.{u + 1, u}).obj I₀ ≅ I := IndAmbient.shrinkLiftIso.{u, u + 1} I
  have hI₀Filt : IsKappaFiltered I₀ κ := by
    have h1 : IsKappaFiltered ((SSet.uliftFunctor.{u + 1, u}).obj I₀) κ :=
      (isKappaFiltered_iff_of_iso eI₀ κ).2 hIFilt
    exact (isKappaFiltered_iff_shared _ _).2
      ((isKappaFiltered_ulift_iff I₀ κ).1 ((isKappaFiltered_iff_shared _ _).1 h1))
  obtain ⟨A, hPA, j₀, hAfilt, hj₀⟩ := exists_cofinal_filteredPoset hI₀Filt
  let : PartialOrder A := hPA
  have hAFiltN : IsKappaFiltered (nerve (ULift.{u + 1} A)) κ :=
    isKappaFiltered_uliftPoset_iff.2 ⟨fun {J} _ F hF ↦ by
      have hSet : HasCardinalLT (Set.range F.obj) κ :=
        (hasCardinalLT_of_hasCardinalLT_arrow hF).of_surjective
          (Set.rangeFactorization F.obj) Set.rangeFactorization_surjective
      obtain ⟨b, hb⟩ := hAfilt _ hSet
      exact ⟨{ pt := b, ι.app j := homOfLE (hb _ ⟨j, rfl⟩) }⟩⟩
  let eN : nerve (ULift.{u + 1} A) ≅ (SSet.uliftFunctor.{u + 1, u}).obj (nerve A) :=
    NatIso.ofComponents (fun ⟨d⟩ ↦ d.rec fun n ↦ Equiv.toIso
      { toFun c := ULift.up (ComposableArrows.mkOfObjOfMapSucc (fun i ↦ (c.obj i).down)
          (fun i ↦ homOfLE (show (c.obj i.castSucc).down ≤ (c.obj i.succ).down from
            nerve_obj_le c (Fin.castSucc_le_succ i))))
        invFun c := ComposableArrows.mkOfObjOfMapSucc (fun i ↦ ULift.up (c.down.obj i))
          (fun i ↦ homOfLE (show c.down.obj i.castSucc ≤ c.down.obj i.succ from
            leOfHom (c.down.map' i.1 (i.1 + 1) (Nat.le_succ _) i.isLt)))
        left_inv c := ComposableArrows.ext (fun _ ↦ rfl) (by subsingleton)
        right_inv c := ULift.ext (ComposableArrows.ext (fun _ ↦ rfl) (by subsingleton)) })
      (by
        rintro ⟨d₁⟩ ⟨d₂⟩ φ
        induction d₁ using SimplexCategory.rec with | _ n₁ =>
        induction d₂ using SimplexCategory.rec with | _ n₂ =>
        apply ConcreteCategory.hom_ext; intro c; apply ULift.ext
        exact ComposableArrows.ext (fun _ ↦ rfl) (by subsingleton))
  let j : nerve (ULift.{u + 1} A) ⟶ I :=
    eN.hom ≫ (SSet.uliftFunctor.{u + 1, u}).map j₀ ≫ eI₀.hom
  have hjCof : IsCofinal j :=
    (isCofinal_of_isIso eN.hom).comp
      (((isCofinal_cofinalLift_iff.{u, u + 1} j₀).2 hj₀).comp (isCofinal_of_isIso eI₀.hom))
  let cA : simplicialRightCone (nerve (ULift.{u + 1} A)) ⟶ E :=
    simplicialRightConeFunctor.map j ≫ cI
  let qA : nerve (ULift.{u + 1} A) ⟶ E := simplicialRightConeDiagram.app _ ≫ cA
  have hcACol : IsColimitDiagram cA := (hjCof.isColimitDiagram_reindex_iff cI).2 hcICol
  have hcAApex : colimitConeApex cA = x := by
    have h1 : simplicialRightConePoint.app (nerve (ULift.{u + 1} A)) ≫
        simplicialRightConeFunctor.map j = simplicialRightConePoint.app I :=
      (simplicialJoinInr_naturality j (𝟙 (Δ[0] : SSet.{u + 1}))).trans (Category.id_comp _)
    have h2 := congrArg (fun g : (Δ[0] : SSet.{u + 1}) ⟶ E ↦ SSet.yonedaEquiv g)
      (congrArg (· ≫ cI) h1)
    rw [Category.assoc] at h2
    exact h2.trans hcIApex
  refine ⟨A, inferInstance, hAFiltN, qA, cA, rfl, hcACol,
    ⟨eqToIso (congrArg SSet.HomotopyCategory.mk hcAApex)⟩, fun a k ↦ ?_⟩
  have hqA : qA = (j ≫ eI ≫ pullback.snd (pointSliceProjection x) PSub.ι) ≫ PSub.ι := by
    change simplicialRightConeDiagram.app (nerve (ULift.{u + 1} A)) ≫
      simplicialRightConeFunctor.map j ≫ cI = _
    rw [← Category.assoc, ← simplicialRightConeDiagram.naturality j, Category.assoc, hcIBase]
    simp only [Functor.id_map, Category.assoc]
  rw [hqA]
  exact (mem_fullSubcategory_obj_zero PK _).1
    ((j ≫ eI ≫ pullback.snd (pointSliceProjection x) PSub.ι).app (op ⦋0⦌)
      (nerveEquiv.symm (ULift.up a))).property k

/-! ### Section 4: Strong saturation of `S''` (ind-completion of `κ`-compact arrows in `S`) -/

local instance small_id_functor_local {K : SSet.{u + 1}} [h : FunctorToTypes.Small.{u} K] :
    FunctorToTypes.Small.{u} ((𝟭 SSet).obj K) := h

private theorem admitsSmallColimits_functor_local {K C : SSet.{u + 1}} [C.Quasicategory]
    (hCol : PresheafAmbient.AdmitsSmallColimits.{u, u + 1} C) :
    PresheafAmbient.AdmitsSmallColimits.{u, u + 1} ((ihom K).obj C) :=
  fun {_} _ p ↦ exists_colimitDiagram_functorSimplicialSet p (fun _ ↦ hCol _)

private theorem isEquivalenceEdge_const_local {C : SSet.{v}} [C.Quasicategory] (x : C _⦋0⦌) :
    IsEquivalenceEdge (SSet.const x : (Δ[1] : SSet.{v}) ⟶ C) := by
  change IsIso (SSet.HomotopyCategory.homMk
    (Edge.mk' (SSet.yonedaEquiv (SSet.const x : (Δ[1] : SSet.{v}) ⟶ C))))
  have h : (Edge.mk' (SSet.yonedaEquiv (SSet.const x : (Δ[1] : SSet.{v}) ⟶ C))).edge =
      (Edge.id x).edge := by
    change C.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x = C.map (SimplexCategory.σ (0 : Fin 1)).op x
    have hEq : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) := by
      ext i; exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
    rw [hEq]
  have : IsIso (SSet.HomotopyCategory.homMk (Edge.id x)) := by
    rw [SSet.HomotopyCategory.homMk_id]; infer_instance
  exact isIso_homMk_of_edge_eq (Edge.id x) _ h.symm inferInstance

private theorem simplicialJoinInl_ne_simplicialJoinInr_local (X Y : SSet.{v})
    (x : X _⦋0⦌) (y : Y _⦋0⦌) :
    (LeanFormalizations.Quasicategories.simplicialJoinInl X Y).app (op ⦋0⦌) x ≠
      (LeanFormalizations.Quasicategories.simplicialJoinInr X Y).app (op ⦋0⦌) y := by
  intro hEq
  let π : LeanFormalizations.Quasicategories.simplicialJoin X Y ⟶ (Δ[1] : SSet.{v}) :=
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      (SSet.stdSimplex.isTerminalObj₀.from X ×ₘ SSet.stdSimplex.isTerminalObj₀.from Y) ≫
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{v} 0 0).hom
  have hL : LeanFormalizations.Quasicategories.simplicialJoinInl X Y ≫ π =
      SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
    dsimp only [π]
    rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInl_naturality,
      Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
    have hD : stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌) =
        SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
      rw [← stdSimplex.δ_one_eq_const]
      change stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌) =
        stdSimplex.map (SimplexCategory.δ (1 : Fin 2))
      congr 1; ext j; rw [Fin.eq_zero j]; rfl
    rw [hD]; exact SSet.comp_const _ _
  have hR : LeanFormalizations.Quasicategories.simplicialJoinInr X Y ≫ π =
      SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
    dsimp only [π]
    rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
      Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
    have hD : stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) =
        SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
      rw [← stdSimplex.δ_zero_eq_const]
      change stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) =
        stdSimplex.map (SimplexCategory.δ (0 : Fin 2))
      congr 1; ext j; rw [Fin.eq_zero j]; rfl
    rw [hD]; exact SSet.comp_const _ _
  have h01 : (stdSimplex.obj₀Equiv.symm (0 : Fin 2) : (Δ[1] : SSet.{v}) _⦋0⦌) =
      stdSimplex.obj₀Equiv.symm 1 := by
    have h1 := congrArg (π.app (op ⦋0⦌)) hEq
    have hL' := ConcreteCategory.congr_hom (NatTrans.congr_app hL (op ⦋0⦌)) x
    have hR' := ConcreteCategory.congr_hom (NatTrans.congr_app hR (op ⦋0⦌)) y
    exact hL'.symm.trans (h1.trans hR')
  have hFin : (0 : Fin 2) = 1 := stdSimplex.obj₀Equiv.symm.injective h01
  exact absurd hFin (by decide)

/-- A `κ`-compact arrow belonging to `S`: its underlying edge lies in `S` and both endpoints
are `κ`-compact in `C`. -/
private def compactSaturatedProperty {C : SSet.{u + 1}} [C.Quasicategory]
    (S : Set ((Δ[1] : SSet.{u + 1}) ⟶ C)) (κ : Cardinal.{u}) :
    ObjectProperty ((ihom (Δ[1] : SSet.{u + 1})).obj C).HomotopyCategory :=
  fun x ↦
    let v := SSet.HomotopyCategory.objEquiv x
    edgeOfArrowVertex v ∈ S ∧
    IsKappaCompactObject.{u + 1, u, u} κ ((arrowEndpoint C 0).app (op ⦋0⦌) v) ∧
    IsKappaCompactObject.{u + 1, u, u} κ ((arrowEndpoint C 1).app (op ⦋0⦌) v)

private theorem compactSaturatedProperty_of_iso {C : SSet.{u + 1}} [C.Quasicategory]
    (hInit : HasInitialObject C)
    {S : Set ((Δ[1] : SSet.{u + 1}) ⟶ C)} (hS : LocalEquivalences.IsStronglySaturated.{u + 1, u} S)
    {κ : Cardinal.{u}} {x y : ((ihom (Δ[1] : SSet.{u + 1})).obj C) _⦋0⦌}
    (e : SSet.HomotopyCategory.mk x ≅ SSet.HomotopyCategory.mk y)
    (hx : compactSaturatedProperty S κ (SSet.HomotopyCategory.mk x)) :
    compactSaturatedProperty S κ (SSet.HomotopyCategory.mk y) := by
  let : ((ihom (Δ[1] : SSet.{u + 1})).obj C).Quasicategory := quasicategory_ihom _ _
  have hx' : edgeOfArrowVertex x ∈ S ∧
      IsKappaCompactObject.{u + 1, u, u} κ ((arrowEndpoint C 0).app (op ⦋0⦌) x) ∧
      IsKappaCompactObject.{u + 1, u, u} κ ((arrowEndpoint C 1).app (op ⦋0⦌) x) := hx
  have hS_y : edgeOfArrowVertex y ∈ S :=
    hS.mem_of_arrowIso hInit e hx'.1
  have h0 : IsKappaCompactObject.{u + 1, u, u} κ ((arrowEndpoint C 0).app (op ⦋0⦌) y) :=
    hx'.2.1.of_iso ((SSet.mapHomotopyCategory (arrowEndpoint C 0)).mapIso e)
  have h1 : IsKappaCompactObject.{u + 1, u, u} κ ((arrowEndpoint C 1).app (op ⦋0⦌) y) :=
    hx'.2.2.of_iso ((SSet.mapHomotopyCategory (arrowEndpoint C 1)).mapIso e)
  exact ⟨hS_y, h0, h1⟩

private theorem isKappaCompactObject_of_compactSaturatedProperty {C : SSet.{u + 1}} [C.Quasicategory]
    {S : Set ((Δ[1] : SSet.{u + 1}) ⟶ C)} {κ : Cardinal.{u}}
    {x : ((ihom (Δ[1] : SSet.{u + 1})).obj C) _⦋0⦌}
    (hx : compactSaturatedProperty S κ (SSet.HomotopyCategory.mk x)) :
    IsKappaCompactObject.{u + 1, u, u} κ x :=
  isKappaCompactObject_arrow_of_endpoints x hx.2.1 hx.2.2

private theorem isEssentiallySmall_compactSaturated {C : SSet.{u + 1}} [C.Quasicategory]
    {κ : Cardinal.{u}} (hLoc : IsLocallySmallQuasicategory.{u, u + 1} C)
    (hAcc : IsKappaAccessibleQuasicategory.{u + 1, u, u} C κ)
    (S : Set ((Δ[1] : SSet.{u + 1}) ⟶ C)) :
    IsEssentiallySmallQuasicategory.{u, u + 1}
      (fullSubcategory ((ihom (Δ[1] : SSet.{u + 1})).obj C)
        (compactSaturatedProperty S κ) : SSet.{u + 1}) := by
  let E := (ihom (Δ[1] : SSet.{u + 1})).obj C
  let : E.Quasicategory := quasicategory_ihom _ _
  let : FunctorToTypes.Small.{u} (Δ[1] : SSet.{u + 1}) := fun d ↦ by
    let : Finite ((Δ[1] : SSet.{u + 1}).obj d) :=
      Finite.of_injective _ SSet.stdSimplex.objEquiv.injective
    infer_instance
  have hELoc : IsLocallySmallQuasicategory.{u, u + 1} E :=
    isLocallySmall_functor_of_small inferInstance hLoc
  let PK := compactDiagramProperty (Δ[1] : SSet.{u + 1}) C κ
  let PS := compactSaturatedProperty S κ
  have hPKSmall : IsEssentiallySmallQuasicategory.{u, u + 1}
      (fullSubcategory E PK : SSet.{u + 1}) :=
    isEssentiallySmall_compactDiagrams (K := (Δ[1] : SSet.{u + 1})) inferInstance hLoc hAcc
  obtain ⟨M, hMs, _, fM, hfM⟩ := hPKSmall
  let I : Type u := Shrink.{u} (M _⦋0⦌)
  let eI := equivShrink.{u} (M _⦋0⦌)
  have hCover (x : (fullSubcategory E PS : SSet.{u + 1}) _⦋0⦌) :
      ∃ i : I, Nonempty (SSet.HomotopyCategory.mk x.val ≅
        SSet.HomotopyCategory.mk ((fullSubcategory E PK).ι.app (op ⦋0⦌)
          (fM.app (op ⦋0⦌) (eI.symm i)))) := by
    have hxPK : x.val ∈ (fullSubcategory E PK).obj (op ⦋0⦌) := by
      apply (mem_fullSubcategory_obj_zero PK _).2
      intro v
      have hPS := (mem_fullSubcategory_obj_zero PS x.val).1 x.property
      have hv : v = stdSimplex.obj₀Equiv.symm 0 ∨ v = stdSimplex.obj₀Equiv.symm 1 := by
        obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
        fin_cases k <;> [exact Or.inl rfl; exact Or.inr rfl]
      rcases hv with rfl | rfl
      · exact hPS.2.1
      · exact hPS.2.2
    let y : (fullSubcategory E PK : SSet.{u + 1}) _⦋0⦌ := ⟨x.val, hxPK⟩
    have hEss : (SSet.mapHomotopyCategory fM).EssSurj :=
      ((SimplicialMap.isGeometricEquivalence_iff fM).1
        ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences fM).2 hfM)).2
    obtain ⟨m, ⟨e⟩⟩ := hEss.mem_essImage (SSet.HomotopyCategory.mk y)
    let m₀ : M _⦋0⦌ := SSet.HomotopyCategory.objEquiv m
    have hm : m = SSet.HomotopyCategory.mk m₀ :=
      (Equiv.symm_apply_apply SSet.HomotopyCategory.objEquiv m).symm
    rw [hm] at e
    refine ⟨eI m₀, ⟨?_⟩⟩
    have hIso : SSet.HomotopyCategory.mk x.val ≅
        SSet.HomotopyCategory.mk ((fullSubcategory E PK).ι.app (op ⦋0⦌) (fM.app (op ⦋0⦌) m₀)) :=
      (SSet.mapHomotopyCategory (fullSubcategory E PK).ι).mapIso e.symm
    simpa only [Equiv.symm_apply_apply] using hIso
  -- Pick one representative in `PS` for each `i : I` whose iso class meets `PS`.
  let J : Type u := { i : I // ∃ x : (fullSubcategory E PS : SSet.{u + 1}) _⦋0⦌,
    Nonempty (SSet.HomotopyCategory.mk x.val ≅
      SSet.HomotopyCategory.mk ((fullSubcategory E PK).ι.app (op ⦋0⦌)
        (fM.app (op ⦋0⦌) (eI.symm i)))) }
  let rep : J → (fullSubcategory E PS : SSet.{u + 1}) _⦋0⦌ := fun j ↦ j.2.choose
  let V : Set (E _⦋0⦌) := Set.range fun j : J ↦ (rep j).val
  let P_V : ObjectProperty E.HomotopyCategory := fun x ↦ SSet.HomotopyCategory.objEquiv x ∈ V
  have hSub : fullSubcategory E P_V ≤ fullSubcategory E PS := by
    intro d σ hσ
    apply (mem_fullSubcategory_obj PS σ).2
    intro v
    rcases (mem_fullSubcategory_obj P_V σ).1 hσ v with ⟨j, hj⟩
    have hj' := (mem_fullSubcategory_obj_zero PS (rep j).val).1 (rep j).property
    exact hj ▸ hj'
  have hVSmall : IsEssentiallySmallQuasicategory.{u, u + 1} (fullSubcategory E P_V).toSSet :=
    (locallySmallQuasicategory_iff_fullSubcategory_essentiallySmall E).1 hELoc V (small_range _)
  let inc : (fullSubcategory E P_V).toSSet ⟶ (fullSubcategory E PS).toSSet :=
    SSet.Subcomplex.homOfLE hSub
  have hIncFF : SimplicialMap.IsFullyFaithful inc := by
    let Q_V : ObjectProperty (fullSubcategory E PS).toSSet.HomotopyCategory :=
      fun x ↦ P_V ((SSet.mapHomotopyCategory (fullSubcategory E PS).ι).obj x)
    let eV : (fullSubcategory E P_V).toSSet ≅
        (fullSubcategory (fullSubcategory E PS).toSSet Q_V).toSSet :=
      NatIso.ofComponents (fun d ↦ Equiv.toIso
        { toFun := fun x ↦ ⟨⟨x.val, hSub d x.property⟩, (mem_fullSubcategory_obj Q_V _).2 fun v ↦
            (mem_fullSubcategory_obj P_V x.val).1 x.property v⟩
          invFun := fun y ↦ ⟨y.val.val, (mem_fullSubcategory_obj P_V y.val.val).2 fun v ↦
            (mem_fullSubcategory_obj Q_V y.val).1 y.property v⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl })
        (fun _ ↦ by apply ConcreteCategory.hom_ext; intro _; rfl)
    have hFac : inc = eV.hom ≫ (fullSubcategory (fullSubcategory E PS).toSSet Q_V).ι := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
    have hEV : SimplicialMap.IsFullyFaithful eV.hom :=
      ((SimplicialMap.isGeometricEquivalence_iff eV.hom).1
        ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences eV.hom).2
          (categoricalEquivalences.of_isIso eV.hom))).1
    have hG : SimplicialMap.IsFullyFaithful
        (fullSubcategory (fullSubcategory E PS).toSSet Q_V).ι :=
      isFullyFaithful_fullSubcategory_ι Q_V
    rw [hFac, SimplicialMap.IsFullyFaithful, Functor.map_comp]
    intro a b
    have : IsIso (simplicialGeometricWeakEquivalences.Q.map
        ((coherentRealization.map eV.hom).map a b)) := hEV a b
    have : IsIso (simplicialGeometricWeakEquivalences.Q.map
        ((coherentRealization.map
          (fullSubcategory (fullSubcategory E PS).toSSet Q_V).ι).map
          ((coherentRealization.map eV.hom).obj a)
          ((coherentRealization.map eV.hom).obj b))) := hG _ _
    change IsIso (simplicialGeometricWeakEquivalences.Q.map
      ((coherentRealization.map eV.hom).map a b ≫
        (coherentRealization.map
          (fullSubcategory (fullSubcategory E PS).toSSet Q_V).ι).map _ _))
    rw [Functor.map_comp]
    infer_instance
  have hIncEss : (SSet.mapHomotopyCategory inc).EssSurj := ⟨by
    intro z
    let x : (fullSubcategory E PS : SSet.{u + 1}) _⦋0⦌ := SSet.HomotopyCategory.objEquiv z
    have hz : z = SSet.HomotopyCategory.mk x :=
      (Equiv.symm_apply_apply SSet.HomotopyCategory.objEquiv z).symm
    obtain ⟨i, ⟨ex⟩⟩ := hCover x
    let j : J := ⟨i, ⟨x, ⟨ex⟩⟩⟩
    obtain ⟨ej⟩ := j.2.choose_spec
    obtain ⟨hFF⟩ := (isFullyFaithful_fullSubcategory_ι PS).ordinary
    have eE : (SSet.mapHomotopyCategory (fullSubcategory E PS).ι).obj
          (SSet.HomotopyCategory.mk (rep j)) ≅
        (SSet.mapHomotopyCategory (fullSubcategory E PS).ι).obj
          (SSet.HomotopyCategory.mk x) := ej ≪≫ ex.symm
    let y : (fullSubcategory E P_V).toSSet _⦋0⦌ :=
      ⟨(rep j).val, (mem_fullSubcategory_obj_zero P_V _).2 ⟨j, rfl⟩⟩
    refine ⟨SSet.HomotopyCategory.mk y, ⟨?_⟩⟩
    rw [hz]
    exact hFF.preimageIso eE⟩
  have hIncCat : SSet.categoricalEquivalences inc :=
    (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences inc).1
      ((SimplicialMap.isGeometricEquivalence_iff inc).2 ⟨hIncFF, hIncEss⟩)
  obtain ⟨M', hM's, hM'q, fM', hfM'⟩ := hVSmall
  exact ⟨M', hM's, hM'q, fM' ≫ inc, categoricalEquivalences.comp_mem _ _ hfM' hIncCat⟩

private theorem compactSaturatedProperty_colimit {C : SSet.{u + 1}} [C.Quasicategory]
    {κ : Cardinal.{u}} (hCol : HasSmallKappaFilteredColimits.{u + 1, u, u} C κ)
    (hColim : PresheafAmbient.AdmitsSmallColimits.{u, u + 1} C)
    {S : Set ((Δ[1] : SSet.{u + 1}) ⟶ C)} (hS : LocalEquivalences.IsStronglySaturated.{u + 1, u} S)
    {L : SSet.{u + 1}} [FunctorToTypes.Small.{u} L] (hL : HasCardinalLT L.N κ)
    (q : simplicialRightCone L ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj C)
    (hq : IsColimitDiagram q)
    (hBase : ∀ l : L _⦋0⦌, compactSaturatedProperty S κ
      (SSet.HomotopyCategory.mk ((simplicialRightConeDiagram.app L ≫ q).app (op ⦋0⦌) l))) :
    compactSaturatedProperty S κ (SSet.HomotopyCategory.mk (colimitConeApex q)) := by
  have hS_apex : edgeOfArrowVertex (colimitConeApex q) ∈ S :=
    hS.colimit inferInstance hq (fun l ↦ (hBase l).1)
  have hPt (i : Fin 2) : IsColimitDiagram (q ≫ arrowEndpoint C i) := by
    have hAll := (isColimitDiagram_functorSimplicialSet_iff q
      (fun v ↦ hColim ((simplicialRightConeDiagram.app L ≫ q) ≫ evalAtVertex v C))).1 hq
    exact hAll (stdSimplex.obj₀Equiv.symm i)
  have hApexPt (i : Fin 2) :
      colimitConeApex (q ≫ arrowEndpoint C i) = (arrowEndpoint C i).app (op ⦋0⦌) (colimitConeApex q) := by
    change SSet.yonedaEquiv (simplicialRightConePoint.app L ≫ q ≫ arrowEndpoint C i) = _
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
    rfl
  have h0 : IsKappaCompactObject.{u + 1, u, u} κ
      ((arrowEndpoint C 0).app (op ⦋0⦌) (colimitConeApex q)) := by
    rw [← hApexPt 0]
    exact IsKappaCompactObject.of_isColimitDiagram_smallCardinal hCol hL
      (q ≫ arrowEndpoint C 0) (hPt 0) (fun l ↦ by
        change IsKappaCompactObject.{u + 1, u, u} κ
          ((arrowEndpoint C 0).app (op ⦋0⦌) ((simplicialRightConeDiagram.app L ≫ q).app (op ⦋0⦌) l))
        exact (hBase l).2.1)
  have h1 : IsKappaCompactObject.{u + 1, u, u} κ
      ((arrowEndpoint C 1).app (op ⦋0⦌) (colimitConeApex q)) := by
    rw [← hApexPt 1]
    exact IsKappaCompactObject.of_isColimitDiagram_smallCardinal hCol hL
      (q ≫ arrowEndpoint C 1) (hPt 1) (fun l ↦ by
        change IsKappaCompactObject.{u + 1, u, u} κ
          ((arrowEndpoint C 1).app (op ⦋0⦌) ((simplicialRightConeDiagram.app L ≫ q).app (op ⦋0⦌) l))
        exact (hBase l).2.2)
  exact ⟨hS_apex, h0, h1⟩

/-- `S''` in HTT Lemma 5.5.4.14: the class of arrows equivalent in `h(Fun(Δ[1], C))` to a
`u`-small `κ`-filtered colimit of `κ`-compact arrows in `S`. -/
private def indSaturatedClass {C : SSet.{u + 1}} [C.Quasicategory]
    (S : Set ((Δ[1] : SSet.{u + 1}) ⟶ C)) (κ : Cardinal.{u}) :
    Set ((Δ[1] : SSet.{u + 1}) ⟶ C) :=
  { f | ∃ (I : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} I), IsKappaFiltered I κ ∧
      ∃ (d : I ⟶ (fullSubcategory ((ihom (Δ[1] : SSet.{u + 1})).obj C)
          (compactSaturatedProperty S κ) : SSet.{u + 1}))
        (q : simplicialRightCone I ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj C),
        simplicialRightConeDiagram.app I ≫ q =
          d ≫ (fullSubcategory ((ihom (Δ[1] : SSet.{u + 1})).obj C)
            (compactSaturatedProperty S κ)).ι ∧
        IsColimitDiagram q ∧
        Nonempty (SSet.HomotopyCategory.mk (colimitConeApex q) ≅
          SSet.HomotopyCategory.mk (arrowVertex f)) }

private theorem indSaturatedClass_subset {C : SSet.{u + 1}} [C.Quasicategory]
    (hInit : HasInitialObject C)
    {S : Set ((Δ[1] : SSet.{u + 1}) ⟶ C)} (hS : LocalEquivalences.IsStronglySaturated.{u + 1, u} S)
    {κ : Cardinal.{u}} :
    indSaturatedClass S κ ⊆ S := by
  rintro f ⟨I, hSmallI, _, d, q, hBase, hqCol, ⟨e⟩⟩
  have hApexS : edgeOfArrowVertex (colimitConeApex q) ∈ S :=
    hS.colimit hSmallI hqCol (fun x ↦ by
      rw [hBase]
      exact ((mem_fullSubcategory_obj_zero (compactSaturatedProperty S κ) _).1
        (d.app (op ⦋0⦌) x).property).1)
  have hMem : edgeOfArrowVertex (arrowVertex f) ∈ S :=
    hS.mem_of_arrowIso hInit e hApexS
  rwa [edgeOfArrowVertex_arrowVertex] at hMem

private theorem indSaturatedClass_mem_of_arrowIso {C : SSet.{u + 1}} [C.Quasicategory]
    {S : Set ((Δ[1] : SSet.{u + 1}) ⟶ C)} {κ : Cardinal.{u}}
    {f g : (Δ[1] : SSet.{u + 1}) ⟶ C}
    (e : SSet.HomotopyCategory.mk (arrowVertex f) ≅ SSet.HomotopyCategory.mk (arrowVertex g))
    (hf : f ∈ indSaturatedClass S κ) : g ∈ indSaturatedClass S κ := by
  rcases hf with ⟨I, hSmallI, hIFilt, d, q, hBase, hqCol, ⟨ef⟩⟩
  exact ⟨I, hSmallI, hIFilt, d, q, hBase, hqCol, ⟨ef ≪≫ e⟩⟩

private theorem indSaturatedClass_colimit {C : SSet.{u + 1}} [C.Quasicategory]
    {κ : Cardinal.{u}} (hLoc : IsLocallySmallQuasicategory.{u, u + 1} C)
    (hColim : PresheafAmbient.AdmitsSmallColimits.{u, u + 1} C)
    (hAcc : IsKappaAccessibleQuasicategory.{u + 1, u, u} C κ)
    {S : Set ((Δ[1] : SSet.{u + 1}) ⟶ C)} (hS : LocalEquivalences.IsStronglySaturated.{u + 1, u} S)
    {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (q : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj C)
    (hq : IsColimitDiagram q)
    (hBase : ∀ k : K _⦋0⦌,
      edgeOfArrowVertex ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k) ∈
        indSaturatedClass S κ) :
    edgeOfArrowVertex (colimitConeApex q) ∈ indSaturatedClass S κ := by
  let E := (ihom (Δ[1] : SSet.{u + 1})).obj C
  let : E.Quasicategory := quasicategory_ihom _ _
  let : FunctorToTypes.Small.{u} (Δ[1] : SSet.{u + 1}) := fun d ↦ by
    let : Finite ((Δ[1] : SSet.{u + 1}).obj d) :=
      Finite.of_injective _ SSet.stdSimplex.objEquiv.injective
    infer_instance
  have hELoc : IsLocallySmallQuasicategory.{u, u + 1} E :=
    isLocallySmall_functor_of_small inferInstance hLoc
  have hEColim : PresheafAmbient.AdmitsSmallColimits.{u, u + 1} E :=
    admitsSmallColimits_functor_local hColim
  have hPSmall := isEssentiallySmall_compactSaturated hLoc hAcc S
  have hPComp (z : (fullSubcategory E (compactSaturatedProperty S κ) : SSet.{u + 1}) _⦋0⦌) :
      IsKappaCompactObject.{u + 1, u, u} κ
        ((fullSubcategory E (compactSaturatedProperty S κ)).ι.app (op ⦋0⦌) z) :=
    isKappaCompactObject_of_compactSaturatedProperty
      ((mem_fullSubcategory_obj_zero (compactSaturatedProperty S κ) _).1 z.property)
  have hPCol {L : SSet.{u + 1}} [FunctorToTypes.Small.{u} L] (hL : HasCardinalLT L.N κ)
      (qL : simplicialRightCone L ⟶ E) (hqL : IsColimitDiagram qL)
      (hLBase : ∀ l : L _⦋0⦌, compactSaturatedProperty S κ
        (SSet.HomotopyCategory.mk ((simplicialRightConeDiagram.app L ≫ qL).app (op ⦋0⦌) l))) :
      compactSaturatedProperty S κ (SSet.HomotopyCategory.mk (colimitConeApex qL)) :=
    compactSaturatedProperty_colimit hAcc.1 hColim hS hL qL hqL hLBase
  obtain ⟨I, hSmallI, hIFilt, d, qI, hqIBase, hqICol, ⟨e⟩⟩ :=
    colimit_closure_of_compact_generators hELoc hEColim hAcc.1.isRegular
      (compactSaturatedProperty S κ) hPSmall hPComp hPCol q hq (fun k ↦ by
        obtain ⟨Ik, hSmallIk, hIkFilt, dk, qk, hqkBase, hqkCol, ⟨ek⟩⟩ := hBase k
        exact ⟨Ik, hSmallIk, hIkFilt, dk, qk, hqkBase, hqkCol,
          ⟨by simpa only [arrowVertex_edgeOfArrowVertex] using ek⟩⟩)
  exact ⟨I, hSmallI, hIFilt, d, qI, hqIBase, hqICol,
    ⟨by simpa only [arrowVertex_edgeOfArrowVertex] using e⟩⟩

private theorem indSaturatedClass_mem_of_compact {C : SSet.{u + 1}} [C.Quasicategory]
    {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    {S : Set ((Δ[1] : SSet.{u + 1}) ⟶ C)} {f : (Δ[1] : SSet.{u + 1}) ⟶ C}
    (hf : compactSaturatedProperty S κ (SSet.HomotopyCategory.mk (arrowVertex f))) :
    f ∈ indSaturatedClass S κ := by
  let E := (ihom (Δ[1] : SSet.{u + 1})).obj C
  let : E.Quasicategory := quasicategory_ihom _ _
  let : FunctorToTypes.Small.{u} (Δ[0] : SSet.{u + 1}) := fun d ↦ by
    let : Finite ((Δ[0] : SSet.{u + 1}).obj d) :=
      Finite.of_injective _ SSet.stdSimplex.objEquiv.injective
    infer_instance
  have hFilt0 : IsKappaFiltered (Δ[0] : SSet.{u + 1}) κ := by
    let e0 : (Δ[0] : SSet.{u + 1}) ≅ nerve (ULift.{u + 1} PUnit.{u + 1}) :=
      NatIso.ofComponents (fun ⟨d⟩ ↦ d.rec fun n ↦ Equiv.toIso
        { toFun _ := ComposableArrows.mkOfObjOfMapSucc (fun _ ↦ ULift.up PUnit.unit)
            (fun _ ↦ 𝟙 _)
          invFun _ := SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)
          left_inv x := SSet.stdSimplex.ext _ _ (fun _ ↦ (Fin.eq_zero _).trans (Fin.eq_zero _).symm)
          right_inv c := ComposableArrows.ext (fun _ ↦ rfl) (by subsingleton) })
        (by
          rintro ⟨d₁⟩ ⟨d₂⟩ φ
          induction d₁ using SimplexCategory.rec with | _ n₁ =>
          induction d₂ using SimplexCategory.rec with | _ n₂ =>
          apply ConcreteCategory.hom_ext; intro _
          exact ComposableArrows.ext (fun _ ↦ rfl) (by subsingleton))
    let : Fact κ.IsRegular := ⟨hκ⟩
    exact (isKappaFiltered_iff_of_iso e0 κ).2
      ((isKappaFiltered_uliftPoset_iff (A := PUnit.{u + 1}) (κ := κ)).2 ⟨fun _ _ ↦
        ⟨{ pt := PUnit.unit, ι.app _ := 𝟙 _ }⟩⟩)
  let x : (fullSubcategory E (compactSaturatedProperty S κ) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨arrowVertex f, (mem_fullSubcategory_obj_zero (compactSaturatedProperty S κ) _).2 hf⟩
  let q : simplicialRightCone (Δ[0] : SSet.{u + 1}) ⟶ E := SSet.const (arrowVertex f)
  have hqCol : IsColimitDiagram q := by
    have hEq : q = (simplicialJoinStdIso.{u + 1} 0 0).hom ≫ SSet.const (arrowVertex f) :=
      (SSet.comp_const _ _).symm
    rw [hEq]
    exact isColimitDiagram_pointCone_of_isEquivalenceEdge (isEquivalenceEdge_const_local (arrowVertex f))
  refine ⟨Δ[0], inferInstance, hFilt0, SSet.const x, q, ?_, hqCol, ⟨eqToIso rfl⟩⟩
  rw [SSet.comp_const, SSet.const_comp]; rfl

/-- Every arrow in `S''` admits a `κ`-filtered poset presentation in `P_S`. -/
private theorem indSaturatedClass_exists_poset_presentation {C : SSet.{u + 1}} [C.Quasicategory]
    {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    {S : Set ((Δ[1] : SSet.{u + 1}) ⟶ C)} {f : (Δ[1] : SSet.{u + 1}) ⟶ C}
    (hf : f ∈ indSaturatedClass S κ) :
    ∃ (A : Type u) (_ : PartialOrder A),
      IsKappaFiltered (nerve (ULift.{u + 1} A)) κ ∧
      ∃ (d : nerve (ULift.{u + 1} A) ⟶
          (fullSubcategory ((ihom (Δ[1] : SSet.{u + 1})).obj C)
            (compactSaturatedProperty S κ) : SSet.{u + 1}))
        (c : simplicialRightCone (nerve (ULift.{u + 1} A)) ⟶
          (ihom (Δ[1] : SSet.{u + 1})).obj C),
        simplicialRightConeDiagram.app _ ≫ c =
          d ≫ (fullSubcategory ((ihom (Δ[1] : SSet.{u + 1})).obj C)
            (compactSaturatedProperty S κ)).ι ∧
        IsColimitDiagram c ∧
        Nonempty (SSet.HomotopyCategory.mk (colimitConeApex c) ≅
          SSet.HomotopyCategory.mk (arrowVertex f)) := by
  let E := (ihom (Δ[1] : SSet.{u + 1})).obj C
  let : E.Quasicategory := quasicategory_ihom _ _
  obtain ⟨I, hSmallI, hIFilt, dI, cI, hcIBase, hcICol, ⟨e⟩⟩ := hf
  let : FunctorToTypes.Small.{u} I := hSmallI
  let : Fact κ.IsRegular := ⟨hκ⟩
  let I₀ : SSet.{u} := FunctorToTypes.shrink.{u} I
  let eI₀ : (SSet.uliftFunctor.{u + 1, u}).obj I₀ ≅ I := IndAmbient.shrinkLiftIso.{u, u + 1} I
  have hI₀Filt : IsKappaFiltered I₀ κ := by
    have h1 : IsKappaFiltered ((SSet.uliftFunctor.{u + 1, u}).obj I₀) κ :=
      (isKappaFiltered_iff_of_iso eI₀ κ).2 hIFilt
    exact (isKappaFiltered_iff_shared _ _).2
      ((isKappaFiltered_ulift_iff I₀ κ).1 ((isKappaFiltered_iff_shared _ _).1 h1))
  obtain ⟨A, hPA, j₀, hAfilt, hj₀⟩ := exists_cofinal_filteredPoset hI₀Filt
  let : PartialOrder A := hPA
  have hAFiltN : IsKappaFiltered (nerve (ULift.{u + 1} A)) κ :=
    isKappaFiltered_uliftPoset_iff.2 ⟨fun {J} _ F hF ↦ by
      have hSet : HasCardinalLT (Set.range F.obj) κ :=
        (hasCardinalLT_of_hasCardinalLT_arrow hF).of_surjective
          (Set.rangeFactorization F.obj) Set.rangeFactorization_surjective
      obtain ⟨b, hb⟩ := hAfilt _ hSet
      exact ⟨{ pt := b, ι.app j := homOfLE (hb _ ⟨j, rfl⟩) }⟩⟩
  let eN : nerve (ULift.{u + 1} A) ≅ (SSet.uliftFunctor.{u + 1, u}).obj (nerve A) :=
    NatIso.ofComponents (fun ⟨d⟩ ↦ d.rec fun n ↦ Equiv.toIso
      { toFun c := ULift.up (ComposableArrows.mkOfObjOfMapSucc (fun i ↦ (c.obj i).down)
          (fun i ↦ homOfLE (show (c.obj i.castSucc).down ≤ (c.obj i.succ).down from
            nerve_obj_le c (Fin.castSucc_le_succ i))))
        invFun c := ComposableArrows.mkOfObjOfMapSucc (fun i ↦ ULift.up (c.down.obj i))
          (fun i ↦ homOfLE (show c.down.obj i.castSucc ≤ c.down.obj i.succ from
            leOfHom (c.down.map' i.1 (i.1 + 1) (Nat.le_succ _) i.isLt)))
        left_inv c := ComposableArrows.ext (fun _ ↦ rfl) (by subsingleton)
        right_inv c := ULift.ext (ComposableArrows.ext (fun _ ↦ rfl) (by subsingleton)) })
      (by
        rintro ⟨d₁⟩ ⟨d₂⟩ φ
        induction d₁ using SimplexCategory.rec with | _ n₁ =>
        induction d₂ using SimplexCategory.rec with | _ n₂ =>
        apply ConcreteCategory.hom_ext; intro c; apply ULift.ext
        exact ComposableArrows.ext (fun _ ↦ rfl) (by subsingleton))
  let j : nerve (ULift.{u + 1} A) ⟶ I :=
    eN.hom ≫ (SSet.uliftFunctor.{u + 1, u}).map j₀ ≫ eI₀.hom
  have hjCof : IsCofinal j :=
    (isCofinal_of_isIso eN.hom).comp
      (((isCofinal_cofinalLift_iff.{u, u + 1} j₀).2 hj₀).comp (isCofinal_of_isIso eI₀.hom))
  let cA : simplicialRightCone (nerve (ULift.{u + 1} A)) ⟶ E :=
    simplicialRightConeFunctor.map j ≫ cI
  have hcACol : IsColimitDiagram cA := (hjCof.isColimitDiagram_reindex_iff cI).2 hcICol
  have hcABase : simplicialRightConeDiagram.app _ ≫ cA =
      (j ≫ dI) ≫ (fullSubcategory E (compactSaturatedProperty S κ)).ι := by
    dsimp only [cA]
    rw [← Category.assoc, ← simplicialRightConeDiagram.naturality j, Category.assoc, hcIBase]
    simp only [Functor.id_map, Category.assoc]
    rfl
  have hcAApex : colimitConeApex cA = colimitConeApex cI := by
    have h1 : simplicialRightConePoint.app (nerve (ULift.{u + 1} A)) ≫
        simplicialRightConeFunctor.map j = simplicialRightConePoint.app I :=
      (simplicialJoinInr_naturality j (𝟙 (Δ[0] : SSet.{u + 1}))).trans (Category.id_comp _)
    have h2 := congrArg (fun g : (Δ[0] : SSet.{u + 1}) ⟶ E ↦ SSet.yonedaEquiv g)
      (congrArg (· ≫ cI) h1)
    rwa [Category.assoc] at h2
  exact ⟨A, inferInstance, hAFiltN, j ≫ dI, cA, hcABase, hcACol,
    ⟨eqToIso (congrArg SSet.HomotopyCategory.mk hcAApex) ≪≫ e⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- Every equivalence edge in `C` lies in `S''`. -/
private theorem indSaturatedClass_mem_of_isEquivalenceEdge {C : SSet.{u + 1}} [C.Quasicategory]
    {κ : Cardinal.{u}} (hLoc : IsLocallySmallQuasicategory.{u, u + 1} C)
    (hColim : PresheafAmbient.AdmitsSmallColimits.{u, u + 1} C)
    (hAcc : IsKappaAccessibleQuasicategory.{u + 1, u, u} C κ)
    {S : Set ((Δ[1] : SSet.{u + 1}) ⟶ C)} (hS : LocalEquivalences.IsStronglySaturated.{u + 1, u} S)
    {f : (Δ[1] : SSet.{u + 1}) ⟶ C} (hf : IsEquivalenceEdge f) :
    f ∈ indSaturatedClass S κ := by
  let E := (ihom (Δ[1] : SSet.{u + 1})).obj C
  let : E.Quasicategory := quasicategory_ihom _ _
  have hInit : HasInitialObject C := hasInitialObject_of_admitsSmallColimits hColim
  -- First show `SSet.const x ∈ indSaturatedClass S κ` for every `x : C _⦋0⦌`.
  have hIdMem (x : C _⦋0⦌) : (SSet.const x : (Δ[1] : SSet.{u + 1}) ⟶ C) ∈ indSaturatedClass S κ := by
    have ⟨_, B, _, _, g, _, hComp, hGen⟩ := hAcc
    obtain ⟨I, hSmallI, hIFilt, d, c, hcd, hcCol, ⟨ec⟩⟩ := hGen x
    let idMap : C ⟶ E := curry (snd (Δ[1] : SSet.{u + 1}) C)
    have hidPt (i : Fin 2) : idMap ≫ arrowEndpoint C i = 𝟙 C := by
      change curry (snd (Δ[1] : SSet.{u + 1}) C) ≫
        evalAtVertex (stdSimplex.obj₀Equiv.symm i) C = 𝟙 C
      apply SSet.hom_ext; rintro ⟨d'⟩
      induction d' using SimplexCategory.rec with | _ m =>
      apply ConcreteCategory.hom_ext; intro σ
      have h1 := comp_evalAtVertex (stdSimplex.obj₀Equiv.symm i)
        (SSet.yonedaEquiv.symm σ ≫ idMap)
      have h2 := congrArg SSet.yonedaEquiv h1
      rw [Category.assoc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h2
      have hU : uncurry (SSet.yonedaEquiv.symm σ ≫ idMap) =
          snd (Δ[1] : SSet.{u + 1}) Δ[m] ≫ SSet.yonedaEquiv.symm σ := by
        rw [uncurry_natural_left, uncurry_curry]
        exact CartesianMonoidalCategory.whiskerLeft_snd _ _
      rw [hU, ← Category.assoc, CartesianMonoidalCategory.lift_snd, Category.id_comp,
        Equiv.apply_symm_apply] at h2
      exact h2
    have hidEdge (y : C _⦋0⦌) : edgeOfArrowVertex (idMap.app (op ⦋0⦌) y) = SSet.const y := by
      have h1 : SSet.yonedaEquiv.symm (idMap.app (op ⦋0⦌) y) = SSet.const y ≫ idMap := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
      change CartesianMonoidalCategory.lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
        uncurry (SSet.yonedaEquiv.symm (idMap.app (op ⦋0⦌) y)) = SSet.const y
      rw [h1, uncurry_natural_left, uncurry_curry,
        CartesianMonoidalCategory.whiskerLeft_snd, ← Category.assoc,
        CartesianMonoidalCategory.lift_snd]
      exact SSet.comp_const _ _
    let : FunctorToTypes.Small.{u} I := hSmallI
    have hqCol : IsColimitDiagram (c ≫ idMap) := by
      apply (isColimitDiagram_functorSimplicialSet_iff (c ≫ idMap)
        (fun v ↦ hColim ((simplicialRightConeDiagram.app I ≫ c ≫ idMap) ≫ evalAtVertex v C))).2
      intro v
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
      change IsColimitDiagram (c ≫ idMap ≫ arrowEndpoint C i)
      rw [hidPt i, Category.comp_id]
      exact hcCol
    have hBaseMem (k : I _⦋0⦌) :
        edgeOfArrowVertex ((simplicialRightConeDiagram.app I ≫ c ≫ idMap).app (op ⦋0⦌) k) ∈
          indSaturatedClass S κ := by
      let y : C _⦋0⦌ := (simplicialRightConeDiagram.app I ≫ c).app (op ⦋0⦌) k
      have hyComp : IsKappaCompactObject.{u + 1, u, u} κ y := by
        dsimp only [y]; rw [hcd]; exact hComp (d.app (op ⦋0⦌) k)
      have hEq : edgeOfArrowVertex ((simplicialRightConeDiagram.app I ≫ c ≫ idMap).app (op ⦋0⦌) k) =
          SSet.const y := by
        rw [← Category.assoc]
        exact hidEdge y
      rw [hEq]
      apply indSaturatedClass_mem_of_compact hAcc.1.isRegular
      have hPtY (i : Fin 2) :
          (arrowEndpoint C i).app (op ⦋0⦌) (arrowVertex (SSet.const y)) = y := by
        have hA : arrowVertex (SSet.const y) = idMap.app (op ⦋0⦌) y := by
          rw [← hidEdge y, arrowVertex_edgeOfArrowVertex]
        rw [hA]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app (hidPt i) (op ⦋0⦌)) y
      refine ⟨by
          change edgeOfArrowVertex (arrowVertex (SSet.const y)) ∈ S
          rw [edgeOfArrowVertex_arrowVertex]
          exact hS.mem_of_isEquivalenceEdge hInit (isEquivalenceEdge_const_local y), ?_, ?_⟩
      · change IsKappaCompactObject.{u + 1, u, u} κ
          ((arrowEndpoint C 0).app (op ⦋0⦌) (arrowVertex (SSet.const y)))
        rw [hPtY 0]; exact hyComp
      · change IsKappaCompactObject.{u + 1, u, u} κ
          ((arrowEndpoint C 1).app (op ⦋0⦌) (arrowVertex (SSet.const y)))
        rw [hPtY 1]; exact hyComp
    have hApexMem := indSaturatedClass_colimit hLoc hColim hAcc hS (c ≫ idMap) hqCol hBaseMem
    have hApexEq : colimitConeApex (c ≫ idMap) = idMap.app (op ⦋0⦌) (colimitConeApex c) := by
      change SSet.yonedaEquiv (simplicialRightConePoint.app I ≫ c ≫ idMap) = _
      rw [← Category.assoc, SSet.yonedaEquiv_comp]
      rfl
    have hIso : SSet.HomotopyCategory.mk (arrowVertex (edgeOfArrowVertex (colimitConeApex (c ≫ idMap)))) ≅
        SSet.HomotopyCategory.mk (arrowVertex (SSet.const x)) := by
      rw [arrowVertex_edgeOfArrowVertex, hApexEq]
      have hIdX : arrowVertex (SSet.const x) = idMap.app (op ⦋0⦌) x := by
        rw [← hidEdge x, arrowVertex_edgeOfArrowVertex]
      rw [hIdX]
      exact (SSet.mapHomotopyCategory idMap).mapIso ec
    exact indSaturatedClass_mem_of_arrowIso hIso hApexMem
  -- Now construct the edge `α` in `Fun(Δ[1], C)` from `SSet.const (edgeSource f)` to `f`.
  let τ : (Δ[2] : SSet.{u + 1}) ⟶ C := stdSimplex.σ (0 : Fin 2) ≫ f
  have hτ1 : stdSimplex.δ (2 : Fin 3) ≫ τ = SSet.const (edgeSource f) := by
    change (stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫
      stdSimplex.map (SimplexCategory.σ (0 : Fin 2))) ≫ f = SSet.const (edgeSource f)
    rw [← Functor.map_comp]
    have hEq : SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) =
        SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.δ (1 : Fin 2) := by
      ext i; fin_cases i <;> rfl
    rw [hEq, Functor.map_comp, Category.assoc]
    have hSrc : stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ f = SSet.const (edgeSource f) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const]
      change SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ f) = _
      rw [SSet.yonedaEquiv_comp, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_const]
    rw [hSrc, SSet.comp_const]
  have hτ2 : stdSimplex.δ (0 : Fin 3) ≫ τ = f := by
    change (stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫
      stdSimplex.map (SimplexCategory.σ (0 : Fin 2))) ≫ f = f
    rw [← CategoryTheory.Functor.map_comp]
    have hEq : SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 ⦋1⦌ := by
      ext i; fin_cases i <;> rfl
    rw [hEq, CategoryTheory.Functor.map_id, Category.id_comp]
  let α : (Δ[1] : SSet.{u + 1}) ⟶ E := curry (SimplicialSquareGluing.glue τ τ rfl)
  have hαSrc : edgeOfArrowVertex (edgeSource α) = SSet.const (edgeSource f) := by
    have h1 : edgeOfArrowVertex (edgeSource α) =
        CartesianMonoidalCategory.lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
          SimplicialSquareGluing.glue τ τ rfl := by
      change CartesianMonoidalCategory.lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
        uncurry (SSet.yonedaEquiv.symm (α.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) = _
      have hV : SSet.yonedaEquiv.symm (α.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) =
          stdSimplex.δ (1 : Fin 2) ≫ α := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, stdSimplex.δ_one_eq_const,
          SSet.yonedaEquiv_const]
      rw [hV, uncurry_natural_left, uncurry_curry, ← Category.assoc]
      congr 1
    rw [h1]
    exact (SimplicialSquareGluing.horizontal0_glue τ τ rfl).trans hτ1
  have hαTgt : edgeOfArrowVertex (edgeTarget α) = f := by
    have h1 : edgeOfArrowVertex (edgeTarget α) =
        CartesianMonoidalCategory.lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫
          SimplicialSquareGluing.glue τ τ rfl := by
      change CartesianMonoidalCategory.lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
        uncurry (SSet.yonedaEquiv.symm (α.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) = _
      have hV : SSet.yonedaEquiv.symm (α.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) =
          stdSimplex.δ (0 : Fin 2) ≫ α := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, stdSimplex.δ_zero_eq_const,
          SSet.yonedaEquiv_const]
      rw [hV, uncurry_natural_left, uncurry_curry, ← Category.assoc]
      congr 1
    rw [h1]
    exact (SimplicialSquareGluing.horizontal1_glue τ τ rfl).trans hτ2
  have hα0 : α ≫ arrowEndpoint C 0 = SSet.const (edgeSource f) := by
    change curry (SimplicialSquareGluing.glue τ τ rfl) ≫
      evalAtVertex (stdSimplex.obj₀Equiv.symm 0) C = _
    rw [comp_evalAtVertex, uncurry_curry]
    exact (SimplicialSquareGluing.vertical0_glue τ τ rfl).trans hτ1
  have hα1 : α ≫ arrowEndpoint C 1 = f := by
    change curry (SimplicialSquareGluing.glue τ τ rfl) ≫
      evalAtVertex (stdSimplex.obj₀Equiv.symm 1) C = _
    rw [comp_evalAtVertex, uncurry_curry]
    exact (SimplicialSquareGluing.vertical1_glue τ τ rfl).trans hτ2
  let : FunctorToTypes.Small.{u} (Δ[0] : SSet.{u + 1}) := fun d ↦ by
    let : Finite ((Δ[0] : SSet.{u + 1}).obj d) :=
      Finite.of_injective _ SSet.stdSimplex.objEquiv.injective
    infer_instance
  let q : simplicialRightCone (Δ[0] : SSet.{u + 1}) ⟶ E :=
    (simplicialJoinStdIso.{u + 1} 0 0).hom ≫ α
  have hqCol : IsColimitDiagram q := by
    apply (isColimitDiagram_functorSimplicialSet_iff q
      (fun v ↦ hColim ((simplicialRightConeDiagram.app Δ[0] ≫ q) ≫ evalAtVertex v C))).2
    intro v
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    change IsColimitDiagram (((simplicialJoinStdIso.{u + 1} 0 0).hom ≫ α) ≫ arrowEndpoint C i)
    rw [Category.assoc]
    apply isColimitDiagram_pointCone_of_isEquivalenceEdge
    fin_cases i
    · change IsEquivalenceEdge (α ≫ arrowEndpoint C 0)
      rw [hα0]; exact isEquivalenceEdge_const_local _
    · change IsEquivalenceEdge (α ≫ arrowEndpoint C 1)
      rw [hα1]; exact hf
  have hBaseEq : edgeOfArrowVertex ((simplicialRightConeDiagram.app Δ[0] ≫ q).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0)) = SSet.const (edgeSource f) := by
    have hInl : simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[0] ≫
        (simplicialJoinStdIso.{u + 1} 0 0).hom = stdSimplex.δ (1 : Fin 2) := by
      rw [HigherToposTheory.simplicialJoinStdIso_inl]
      change stdSimplex.map _ = stdSimplex.map _
      congr 1; ext j; rw [Fin.eq_zero j]; rfl
    have hComp : simplicialRightConeDiagram.app (Δ[0] : SSet.{u + 1}) ≫ q =
        stdSimplex.δ (1 : Fin 2) ≫ α := by
      change simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[0] ≫
        (simplicialJoinStdIso.{u + 1} 0 0).hom ≫ α = _
      rw [← Category.assoc, hInl]
    rw [hComp]
    have h0 : (stdSimplex.δ (1 : Fin 2) ≫ α).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
        edgeSource α := by
      rw [stdSimplex.δ_one_eq_const]; rfl
    exact (congrArg edgeOfArrowVertex h0).trans hαSrc
  have hApexEq : edgeOfArrowVertex (colimitConeApex q) = f := by
    have hInr : simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[0] ≫
        (simplicialJoinStdIso.{u + 1} 0 0).hom = stdSimplex.δ (0 : Fin 2) := by
      rw [HigherToposTheory.simplicialJoinStdIso_inr]
      change stdSimplex.map _ = stdSimplex.map _
      congr 1; ext j; rw [Fin.eq_zero j]; rfl
    have hY : colimitConeApex q = edgeTarget α := by
      change SSet.yonedaEquiv (simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[0] ≫
        (simplicialJoinStdIso.{u + 1} 0 0).hom ≫ α) = _
      rw [← Category.assoc, hInr, SSet.yonedaEquiv_comp, stdSimplex.δ_zero_eq_const,
        SSet.yonedaEquiv_const]
    rw [hY]
    exact hαTgt
  rw [← hApexEq]
  apply indSaturatedClass_colimit hLoc hColim hAcc hS q hqCol
  intro k
  have hk : k = stdSimplex.obj₀Equiv.symm 0 := by
    apply stdSimplex.obj₀Equiv.injective
    rw [Equiv.apply_symm_apply]
    exact Fin.eq_zero _
  rw [hk, hBaseEq]
  exact hIdMem (edgeSource f)

/-- For a poset `A` with `HasCardinalLT A κ` where `κ` is uncountable and regular,
`nerve (ULift A)` has `< κ` nondegenerate simplices. -/
private theorem hasCardinalLT_nerve_nonDegenerate {A : Type u} [PartialOrder A]
    {κ : Cardinal.{u}} (hκ : κ.IsRegular) (_hκ₀ : Cardinal.aleph0 < κ)
    (hA : HasCardinalLT A κ) :
    HasCardinalLT (nerve (ULift.{u + 1} A)).N κ :=
  hasCardinalLT_nerve_of_partialOrder hκ.aleph0_le (hA.of_injective ULift.down ULift.down_injective)

/-- Subcomplex of `nerve (ULift A)` spanned by a subset `U : Set A`. -/
private def subposetNerveSubcomplexLocal {A : Type u} [PartialOrder A] (U : Set A) :
    (nerve (ULift.{u + 1} A)).Subcomplex where
  obj d := { c | ∀ i : Fin (d.unop.len + 1), (c.obj i).down ∈ U }
  map f _ hc i := hc (f.unop.toOrderHom i)

private def subposetNerveIsoLocal {A : Type u} [PartialOrder A] (U : Set A) :
    nerve (ULift.{u + 1} U) ≅ (subposetNerveSubcomplexLocal U).toSSet := by
  let incl : ULift.{u + 1} U ⥤ ULift.{u + 1} A :=
    { obj s := ULift.up s.down.1
      map f := homOfLE f.down.down }
  let g : nerve (ULift.{u + 1} U) ⟶ (subposetNerveSubcomplexLocal U).toSSet :=
    SSet.Subcomplex.lift (nerveMap incl) (by
      rintro ⟨n⟩ _ ⟨c, rfl⟩ i
      exact (c.obj i).down.2)
  have hbij (d : SimplexCategoryᵒᵖ) : Function.Bijective (g.app d) := by
    rcases d with ⟨d⟩
    induction d using SimplexCategory.rec with | _ n =>
    constructor
    · intro c₁ c₂ h
      have hv := congrArg Subtype.val h
      refine ComposableArrows.ext (fun i ↦ ULift.ext (Subtype.ext ?_)) (by subsingleton)
      exact congrArg (fun c : ComposableArrows (ULift.{u + 1} A) n ↦ (c.obj i).down) hv
    · rintro ⟨c, hc⟩
      let c' : ComposableArrows (ULift.{u + 1} U) n :=
        ComposableArrows.mkOfObjOfMapSucc (fun i ↦ ULift.up ⟨(c.obj i).down, hc i⟩)
          (fun i ↦ homOfLE (show ULift.up.{u + 1, u} (⟨(c.obj i.castSucc).down, hc i.castSucc⟩ : U) ≤
              ULift.up.{u + 1, u} (⟨(c.obj i.succ).down, hc i.succ⟩ : U) from
            nerve_obj_le c (Fin.castSucc_le_succ i)))
      refine ⟨c', Subtype.ext ?_⟩
      exact ComposableArrows.ext (fun _ ↦ ULift.ext rfl) (by subsingleton)
  have : IsIso g := (NatTrans.isIso_iff_isIso_app g).2 fun d ↦
    (isIso_iff_bijective (f := g.app d)).2 (hbij d)
  exact asIso g

private def uliftSubsetEquiv {A : Type u} [PartialOrder A] (U : Set A) :
    nerve (ULift.{u + 1} U) ≅ nerve (ULift.down ⁻¹' U : Set (ULift.{u + 1} A)) :=
  NatIso.ofComponents (fun ⟨d⟩ ↦ d.rec fun n ↦ Equiv.toIso
    { toFun c := ComposableArrows.mkOfObjOfMapSucc
        (fun i ↦ ⟨ULift.up (c.obj i).down.1, (c.obj i).down.2⟩)
        (fun i ↦ homOfLE (show ULift.up.{u + 1, u} (c.obj i.castSucc).down.1 ≤
            ULift.up.{u + 1, u} (c.obj i.succ).down.1 from
          nerve_obj_le c (Fin.castSucc_le_succ i)))
      invFun c := ComposableArrows.mkOfObjOfMapSucc
        (fun i ↦ ULift.up ⟨(c.obj i).1.down, (c.obj i).2⟩)
        (fun i ↦ homOfLE (show (c.obj i.castSucc).1.down ≤ (c.obj i.succ).1.down from
          (leOfHom (c.map (homOfLE (Fin.castSucc_le_succ i))) : c.obj i.castSucc ≤ c.obj i.succ)))
      left_inv c := ComposableArrows.ext (fun _ ↦ rfl) (by subsingleton)
      right_inv c := ComposableArrows.ext (fun _ ↦ rfl) (by subsingleton) })
    (by
      rintro ⟨d₁⟩ ⟨d₂⟩ φ
      induction d₁ using SimplexCategory.rec with | _ n₁ =>
      induction d₂ using SimplexCategory.rec with | _ n₂ =>
      apply ConcreteCategory.hom_ext; intro c; dsimp only
      exact ComposableArrows.ext (fun _ ↦ rfl) (by subsingleton))

private theorem uliftSubsetEquiv_comp_inclusion {A : Type u} [PartialOrder A] (U : Set A) :
    (uliftSubsetEquiv U).hom ≫ nerveSubsetInclusion (ULift.down ⁻¹' U : Set (ULift.{u + 1} A)) =
      (subposetNerveIsoLocal U).hom ≫ (subposetNerveSubcomplexLocal U).ι := by
  apply SSet.hom_ext; rintro ⟨d⟩
  induction d using SimplexCategory.rec with | _ n =>
  apply ConcreteCategory.hom_ext; intro c
  refine ComposableArrows.ext (fun i ↦ ?_) (by subsingleton)
  exact (LeanFormalizations.Quasicategories.nerveSubsetInclusion_app_obj
    (ULift.down ⁻¹' U : Set (ULift.{u + 1} A)) (d := op ⦋n⦌)
    ((uliftSubsetEquiv U).hom.app (op ⦋n⦌) c) i).trans rfl

set_option backward.isDefEq.respectTransparency false in
/-- **Reusable colimit decomposition helper (HTT Corollary 4.2.3.10).**
Given a `u`-small poset `A`, a directed `u`-small covering family `U : I → Set A` of subsets
covering `A`, and a colimit cone `cA` on `p : nerve (ULift A) ⟶ X` in a quasicategory `X`
admitting `u`-small colimits, there is a colimit cone `cI` on `nerve (ULift I)` with the SAME apex
`colimitConeApex cA`, whose value at each stage `i : I` is the apex of a colimit cone on the
restriction of `p` to `U i`. -/
private theorem exists_subcomplexDecomposition_colimit {X : SSet.{u + 1}} [X.Quasicategory]
    (hColimX : PresheafAmbient.AdmitsSmallColimits.{u, u + 1} X)
    {A : Type u} [PartialOrder A]
    {I : Type u} [PartialOrder I] [IsDirectedOrder I]
    (U : I → Set A) (hUmono : Monotone U) (hUcov : ∀ a : A, ∃ i : I, a ∈ U i)
    (p : nerve (ULift.{u + 1} A) ⟶ X)
    (cA : simplicialRightCone (nerve (ULift.{u + 1} A)) ⟶ X)
    (hcAbase : simplicialRightConeDiagram.app _ ≫ cA = p)
    (hcAcol : IsColimitDiagram cA) :
    ∃ (cI : simplicialRightCone (nerve (ULift.{u + 1} I)) ⟶ X),
      IsColimitDiagram cI ∧
      colimitConeApex cI = colimitConeApex cA ∧
      ∀ i : I, ∃ q : simplicialRightCone (nerve (ULift.{u + 1} (U i))) ⟶ X,
        simplicialRightConeDiagram.app _ ≫ q =
          (subposetNerveIsoLocal (U i)).hom ≫ (subposetNerveSubcomplexLocal (U i)).ι ≫ p ∧
        IsColimitDiagram q ∧
        colimitConeApex q =
          (simplicialRightConeDiagram.app _ ≫ cI).app (op ⦋0⦌) (nerveEquiv.symm (ULift.up i)) := by
  let : IsDirectedOrder (ULift.{u + 1} I) := ⟨fun a b ↦ by
    obtain ⟨c, hac, hbc⟩ := directed_of (· ≤ ·) a.down b.down
    exact ⟨ULift.up c, hac, hbc⟩⟩
  let fam : ULift.{u + 1} I →o (nerve (ULift.{u + 1} A)).Subcomplex :=
    ⟨fun i ↦ subposetNerveSubcomplexLocal (U i.down),
      fun _ _ h _ _ hc j ↦ hUmono h (hc j)⟩
  have hCover : (⨆ i : ULift.{u + 1} I, fam i) = ⊤ := by
    refine top_unique fun ⟨d⟩ c _ ↦ ?_
    induction d using SimplexCategory.rec with | _ n =>
    rw [Subfunctor.iSup_obj, Set.mem_iUnion]
    -- Find a single `i : I` containing all `n + 1` vertices of `c`.
    have hFinCov (m : ℕ) (f : Fin (m + 1) → A) : ∃ i : I, ∀ k, f k ∈ U i := by
      induction m with
      | zero =>
        obtain ⟨i₀, hi₀⟩ := hUcov (f 0)
        exact ⟨i₀, fun k ↦ by rw [Fin.eq_zero k]; exact hi₀⟩
      | succ m ih =>
        obtain ⟨i₁, hi₁⟩ := ih (fun k ↦ f k.castSucc)
        obtain ⟨i₂, hi₂⟩ := hUcov (f (Fin.last (m + 1)))
        obtain ⟨i, h₁, h₂⟩ := directed_of (· ≤ ·) i₁ i₂
        refine ⟨i, fun k ↦ ?_⟩
        refine Fin.lastCases ?_ (fun j ↦ hUmono h₁ (hi₁ j)) k
        exact hUmono h₂ hi₂
    obtain ⟨i, hi⟩ := hFinCov n (fun k ↦ (c.obj k).down)
    exact ⟨ULift.up i, hi⟩
  let F := DiagramDecomposition.subcomplexDiagram fam
  have hRight : IsRightAnodyne (DiagramDecomposition.nerveInclusion F) := by
    obtain ⟨hnd, hdeg⟩ := (DiagramDecomposition.simplexLiftConditions_subcomplexDiagram_iff fam).2
      fun n σ ↦ DiagramDecomposition.isWeaklyContractible_nerve_simplexLiftCategory_subcomplexDiagram
        fam hCover σ
    exact DiagramDecomposition.isRightAnodyne_nerveInclusion F hnd hdeg
  have hStage (i : ULift.{u + 1} I) :
      ∃ q : simplicialRightCone (F.obj i).left ⟶ X,
        simplicialRightConeDiagram.app (F.obj i).left ≫ q = (F.obj i).hom ≫ p ∧
        IsColimitDiagram q := by
    let eS := subposetNerveIsoLocal (U i.down)
    let : FunctorToTypes.Small.{u} (nerve (ULift.{u + 1} (U i.down))) :=
      small_nerve_liftedPoset (U i.down)
    let : FunctorToTypes.Small.{u} (F.obj i).left := fun d ↦
      small_of_injective (f := eS.inv.app d)
        (ConcreteCategory.bijective_of_isIso (eS.inv.app d)).1
    exact hColimX ((F.obj i).hom ≫ p)
  choose qS hqSbase hqScol using hStage
  obtain ⟨r, hrPrefix, hrCone⟩ :=
    DiagramDecomposition.exists_decomposition_extension F p qS hqSbase hqScol
  let vA := (simplicialUndercategoryVertexEquiv p).symm ⟨cA, hcAbase⟩
  have hvAinit : SimplicialMap.IsHInitial vA :=
    (isInfinityColimit_iff_isHInitial p vA).1
      ((isInfinityColimit_iff_isColimitDiagram p vA).2 (by simpa [vA] using hcAcol))
  have hvAproj : (simplicialUndercategoryProjection p).app (op ⦋0⦌) vA = colimitConeApex cA := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.yonedaEquiv_symm_comp, simplicialUndercategoryProjection_homEquiv,
      ← simplicialUndercategoryVertexEquiv_apply_val, Equiv.apply_symm_apply]
    exact (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm
  obtain ⟨vI, hvIproj, hvIinit⟩ :=
    (DiagramDecomposition.exists_colimit_at_iff F p r hrPrefix
      (fun i ↦ (hrCone i).symm ▸ hqScol i) hRight (colimitConeApex cA)).1
      ⟨vA, hvAproj, hvAinit⟩
  let cI : simplicialRightCone (nerve (ULift.{u + 1} I)) ⟶ X :=
    (simplicialUndercategoryVertexEquiv (DiagramDecomposition.nerveInclusion F ≫ r) vI).val
  have hcIbase : simplicialRightConeDiagram.app _ ≫ cI =
      DiagramDecomposition.nerveInclusion F ≫ r :=
    (simplicialUndercategoryVertexEquiv (DiagramDecomposition.nerveInclusion F ≫ r) vI).property
  have hcIcol : IsColimitDiagram cI :=
    (isInfinityColimit_iff_isColimitDiagram _ vI).1 ((isInfinityColimit_iff_isHInitial _ vI).2 hvIinit)
  have hcIapex : colimitConeApex cI = colimitConeApex cA := by
    have h1 : (simplicialUndercategoryProjection (DiagramDecomposition.nerveInclusion F ≫ r)).app
        (op ⦋0⦌) vI = colimitConeApex cI := by
      apply SSet.yonedaEquiv.symm.injective
      rw [← SSet.yonedaEquiv_symm_comp, simplicialUndercategoryProjection_homEquiv,
        ← simplicialUndercategoryVertexEquiv_apply_val]
      exact (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm
    exact h1.symm.trans hvIproj
  refine ⟨cI, hcIcol, hcIapex, fun i ↦ ?_⟩
  let S : ULift.{u + 1} I := ULift.up i
  let eS := subposetNerveIsoLocal (U i)
  let q : simplicialRightCone (nerve (ULift.{u + 1} (U i))) ⟶ X :=
    simplicialRightConeFunctor.map eS.hom ≫ qS S
  have hqBase : simplicialRightConeDiagram.app _ ≫ q =
      eS.hom ≫ (subposetNerveSubcomplexLocal (U i)).ι ≫ p := by
    dsimp only [q]
    rw [← Category.assoc, ← simplicialRightConeDiagram.naturality eS.hom, Category.assoc]
    change eS.hom ≫ simplicialRightConeDiagram.app (F.obj S).left ≫ qS S = _
    rw [hqSbase S]
    rfl
  have hqCol : IsColimitDiagram q :=
    ((isCofinal_of_isIso eS.hom).isColimitDiagram_reindex_iff (qS S)).2 (hqScol S)
  have hqApex : colimitConeApex q =
      (simplicialRightConeDiagram.app _ ≫ cI).app (op ⦋0⦌) (nerveEquiv.symm S) := by
    have h1 : colimitConeApex q = colimitConeApex (qS S) := by
      have hp : simplicialRightConePoint.app (nerve (ULift.{u + 1} (U i))) ≫
          simplicialRightConeFunctor.map eS.hom = simplicialRightConePoint.app (F.obj S).left :=
        (simplicialJoinInr_naturality eS.hom (𝟙 (Δ[0] : SSet.{u + 1}))).trans (Category.id_comp _)
      have h2 := congrArg (fun g : (Δ[0] : SSet.{u + 1}) ⟶ X ↦ SSet.yonedaEquiv g)
        (congrArg (· ≫ qS S) hp)
      rwa [Category.assoc] at h2
    have h2 : colimitConeApex (qS S) =
        (DiagramDecomposition.nerveInclusion F ≫ r).app (op ⦋0⦌) (nerveEquiv.symm S) := by
      rw [← hrCone S]
      change SSet.yonedaEquiv (simplicialRightConePoint.app (F.obj S).left ≫
        DiagramDecomposition.coneMap F S ≫ r) = _
      rw [SSet.yonedaEquiv_comp]
      change r.app (op ⦋0⦌) ((DiagramDecomposition.coneMap F S).app (op ⦋0⦌)
          (simplicialRightConeVertex (F.obj S).left)) =
        r.app (op ⦋0⦌) ((DiagramDecomposition.nerveInclusion F).app (op ⦋0⦌) (nerveEquiv.symm S))
      congr 1
      exact (DiagramDecomposition.coneMap_vertex F S).trans rfl
    rw [hcIbase]
    exact h1.trans h2
  exact ⟨q, hqBase, hqCol, hqApex⟩

local instance (P : Type u) [PartialOrder P] :
    FunctorToTypes.Small.{u} (nerve (ULift.{u + 1} P)) :=
  small_nerve_liftedPoset P

set_option backward.isDefEq.respectTransparency false in
/-- Helper: given a `u`-small `κ`-filtered colimit presentation of a 2-simplex `σ` in `Fun(Δ[2], C)`,
and two faces `i, j : Fin 3` (`δ i ≫ σ ∈ S''`, `δ j ≫ σ ∈ S''`), the third face `δ k ≫ σ` lies in
`S''` as well. -/
private theorem indSaturatedClass_twoOfThree_aux {C : SSet.{u + 1}} [C.Quasicategory]
    {κ : Cardinal.{u}} (hκ₀ : Cardinal.aleph0 < κ)
    (hLoc : IsLocallySmallQuasicategory.{u, u + 1} C)
    (hColim : PresheafAmbient.AdmitsSmallColimits.{u, u + 1} C)
    (hAcc : IsKappaAccessibleQuasicategory.{u + 1, u, u} C κ)
    {S : Set ((Δ[1] : SSet.{u + 1}) ⟶ C)} (hS : LocalEquivalences.IsStronglySaturated.{u + 1, u} S)
    (σ : (Δ[2] : SSet.{u + 1}) ⟶ C)
    {i j k : Fin 3}
    (hRule : ∀ τ : (Δ[2] : SSet.{u + 1}) ⟶ C,
      stdSimplex.δ i ≫ τ ∈ S → stdSimplex.δ j ≫ τ ∈ S → stdSimplex.δ k ≫ τ ∈ S)
    (hi : stdSimplex.δ i ≫ σ ∈ indSaturatedClass S κ)
    (hj : stdSimplex.δ j ≫ σ ∈ indSaturatedClass S κ) :
    stdSimplex.δ k ≫ σ ∈ indSaturatedClass S κ := by
  let E₂ := (ihom (Δ[2] : SSet.{u + 1})).obj C
  let E₁ := (ihom (Δ[1] : SSet.{u + 1})).obj C
  let : E₂.Quasicategory := quasicategory_ihom _ _
  let : E₁.Quasicategory := quasicategory_ihom _ _
  let : FunctorToTypes.Small.{u} (Δ[2] : SSet.{u + 1}) := fun d ↦ by
    let : Finite ((Δ[2] : SSet.{u + 1}).obj d) :=
      Finite.of_injective _ SSet.stdSimplex.objEquiv.injective
    infer_instance
  let : FunctorToTypes.Small.{u} (Δ[1] : SSet.{u + 1}) := fun d ↦ by
    let : Finite ((Δ[1] : SSet.{u + 1}).obj d) :=
      Finite.of_injective _ SSet.stdSimplex.objEquiv.injective
    infer_instance
  have hE₂Colim : PresheafAmbient.AdmitsSmallColimits.{u, u + 1} E₂ :=
    admitsSmallColimits_functor_local hColim
  have hE₁Colim : PresheafAmbient.AdmitsSmallColimits.{u, u + 1} E₁ :=
    admitsSmallColimits_functor_local hColim
  have hE₁Aleph0 : HasSmallKappaFilteredColimits.{u + 1, 0, u} E₁ Cardinal.aleph0 :=
    ⟨inferInstance, Cardinal.isRegular_aleph0, fun _ p ↦ hE₁Colim p⟩
  -- Helper: restriction `(pre (stdSimplex.δ m)).app C : E₂ ⟶ E₁` preserves all small colimits
  -- and evaluates on vertices as precomposition by `stdSimplex.δ m`.
  obtain ⟨faceMap, hFaceMap⟩ :
      ∃ F : Fin 3 → (E₂ ⟶ E₁),
        ∀ m, F m = (pre (stdSimplex.δ m : (Δ[1] : SSet.{u + 1}) ⟶ Δ[2])).app C :=
    ⟨fun m ↦ (pre (stdSimplex.δ m : (Δ[1] : SSet.{u + 1}) ⟶ Δ[2])).app C, fun _ ↦ rfl⟩
  have hFaceVertex (m : Fin 3) (τ : (Δ[2] : SSet.{u + 1}) ⟶ C) :
      edgeOfArrowVertex ((faceMap m).app (op ⦋0⦌) (functionSpaceVertexEquiv Δ[2] C τ)) =
        stdSimplex.δ m ≫ τ := by
    have h1 : SSet.yonedaEquiv.symm ((faceMap m).app (op ⦋0⦌) (functionSpaceVertexEquiv Δ[2] C τ)) =
        SSet.yonedaEquiv.symm (functionSpaceVertexEquiv Δ[2] C τ) ≫ faceMap m := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    change CartesianMonoidalCategory.lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
      uncurry (SSet.yonedaEquiv.symm ((faceMap m).app (op ⦋0⦌) (functionSpaceVertexEquiv Δ[2] C τ))) = _
    rw [h1, hFaceMap m, uncurry_pre_app, ← Category.assoc]
    have hU : uncurry (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv Δ[2] C τ)) =
        fst (Δ[2] : SSet.{u + 1}) Δ[0] ≫ τ := by
      change uncurry (curry (fst (Δ[2] : SSet.{u + 1}) Δ[0] ≫ τ)) = _
      exact uncurry_curry _
    rw [hU, ← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight,
      CartesianMonoidalCategory.lift_fst, Category.id_comp]
  have hFaceColim (m : Fin 3) {L : SSet.{u + 1}} [FunctorToTypes.Small.{u} L]
      (q : simplicialRightCone L ⟶ E₂) (hq : IsColimitDiagram q) :
      IsColimitDiagram (q ≫ faceMap m) := by
    apply (isColimitDiagram_functorSimplicialSet_iff (q ≫ faceMap m)
      (fun v ↦ hColim ((simplicialRightConeDiagram.app L ≫ q ≫ faceMap m) ≫ evalAtVertex v C))).2
    intro v
    have hAll := (isColimitDiagram_functorSimplicialSet_iff q
      (fun w ↦ hColim ((simplicialRightConeDiagram.app L ≫ q) ≫ evalAtVertex w C))).1 hq
    have hComp : faceMap m ≫ evalAtVertex v C =
        evalAtVertex ((stdSimplex.δ m).app (op ⦋0⦌) v) C := by
      apply SSet.hom_ext; rintro ⟨d⟩
      induction d using SimplexCategory.rec with | _ n =>
      apply ConcreteCategory.hom_ext; intro x
      apply SSet.yonedaEquiv.symm.injective
      have hL := comp_evalAtVertex v (SSet.yonedaEquiv.symm x ≫ faceMap m)
      have hR := comp_evalAtVertex ((stdSimplex.δ m).app (op ⦋0⦌) v) (SSet.yonedaEquiv.symm x)
      rw [Category.assoc] at hL
      have hY1 : SSet.yonedaEquiv.symm ((faceMap m ≫ evalAtVertex v C).app (op ⦋n⦌) x) =
          SSet.yonedaEquiv.symm x ≫ faceMap m ≫ evalAtVertex v C := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      have hY2 : SSet.yonedaEquiv.symm ((evalAtVertex ((stdSimplex.δ m).app (op ⦋0⦌) v) C).app (op ⦋n⦌) x) =
          SSet.yonedaEquiv.symm x ≫ evalAtVertex ((stdSimplex.δ m).app (op ⦋0⦌) v) C := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rw [hY1, hY2, hL, hR, hFaceMap m, uncurry_pre_app, ← Category.assoc,
        CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
    change IsColimitDiagram (q ≫ faceMap m ≫ evalAtVertex v C)
    rw [hComp]
    exact hAll ((stdSimplex.δ m).app (op ⦋0⦌) v)
  -- Step 1: Micro-lemma B on `Δ[2]` gives a `u`-small `κ`-filtered poset presentation `cA` of `σ`.
  obtain ⟨A, hPA, hAFilt, qA, cA, hcABase, hcACol, ⟨eA⟩, hAComp⟩ :=
    exists_compact_poset_presentation_of_poset
      categoricalEquivalences_posetLeftKanMap_fin3 stdSimplexTwoIsoNerveFin3 hLoc hColim hAcc σ
  let : PartialOrder A := hPA
  -- Step 2: Poset presentations of `δ i ≫ σ` and `δ j ≫ σ` in `P_S`.
  obtain ⟨Ai, hPAi, hAiFilt, di, ci, hciBase, hciCol, ⟨ei⟩⟩ :=
    indSaturatedClass_exists_poset_presentation hAcc.1.isRegular hi
  obtain ⟨Aj, hPAj, hAjFilt, dj, cj, hcjBase, hcjCol, ⟨ej⟩⟩ :=
    indSaturatedClass_exists_poset_presentation hAcc.1.isRegular hj
  let : PartialOrder Ai := hPAi
  let : PartialOrder Aj := hPAj
  -- Package lifting into `kappaCompactObjects E₁ κ` for `qA ≫ faceMap m`, `di`, `dj`.
  have hCompFace (m : Fin 3) :
      SSet.Subcomplex.range (qA ≫ faceMap m) ≤ kappaCompactObjects.{u + 1, u, u} E₁ κ := by
    rintro d _ ⟨s, rfl⟩
    apply (mem_kappaCompactObjects_obj _).2
    intro v
    have hNat := ConcreteCategory.congr_hom ((qA ≫ faceMap m).naturality v.op) s
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hNat
    change IsKappaCompactObject.{u + 1, u, u} κ (E₁.map v.op ((qA ≫ faceMap m).app d s))
    rw [← hNat]
    obtain ⟨a, ha⟩ := nerveEquiv.symm.surjective ((nerve (ULift.{u + 1} A)).map v.op s)
    let a0 : (nerve (ULift.{u + 1} A)) _⦋0⦌ := nerveEquiv.symm a
    have ha0 : a0 = (nerve (ULift.{u + 1} A)).map v.op s := ha
    rw [← ha0]
    apply isKappaCompactObject_arrow_of_endpoints
    · have h1 := comp_evalAtVertex (stdSimplex.obj₀Equiv.symm 0)
        (SSet.yonedaEquiv.symm ((qA ≫ faceMap m).app (op ⦋0⦌) a0))
      have h2 := congrArg SSet.yonedaEquiv h1
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h2
      have h3 := comp_evalAtVertex ((stdSimplex.δ m).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
        (SSet.yonedaEquiv.symm (qA.app (op ⦋0⦌) a0))
      have h4 := congrArg SSet.yonedaEquiv h3
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h4
      have hPt0 : (arrowEndpoint C 0).app (op ⦋0⦌) ((qA ≫ faceMap m).app (op ⦋0⦌) a0) =
          (evalAtVertex ((stdSimplex.δ m).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) C).app (op ⦋0⦌)
            (qA.app (op ⦋0⦌) a0) := by
        refine h2.trans (Eq.trans ?_ h4.symm)
        congr 1
        have hF : SSet.yonedaEquiv.symm ((qA ≫ faceMap m).app (op ⦋0⦌) a0) =
            SSet.yonedaEquiv.symm (qA.app (op ⦋0⦌) a0) ≫ faceMap m := by
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
          exact rfl
        rw [hF, hFaceMap m, uncurry_pre_app, ← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight,
          SSet.const_comp]
      exact Eq.mp (congrArg (IsKappaCompactObject.{u + 1, u, u} κ) hPt0.symm) (hAComp a.down _)
    · have h1 := comp_evalAtVertex (stdSimplex.obj₀Equiv.symm 1)
        (SSet.yonedaEquiv.symm ((qA ≫ faceMap m).app (op ⦋0⦌) a0))
      have h2 := congrArg SSet.yonedaEquiv h1
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h2
      have h3 := comp_evalAtVertex ((stdSimplex.δ m).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))
        (SSet.yonedaEquiv.symm (qA.app (op ⦋0⦌) a0))
      have h4 := congrArg SSet.yonedaEquiv h3
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h4
      have hPt1 : (arrowEndpoint C 1).app (op ⦋0⦌) ((qA ≫ faceMap m).app (op ⦋0⦌) a0) =
          (evalAtVertex ((stdSimplex.δ m).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) C).app (op ⦋0⦌)
            (qA.app (op ⦋0⦌) a0) := by
        refine h2.trans (Eq.trans ?_ h4.symm)
        congr 1
        have hF : SSet.yonedaEquiv.symm ((qA ≫ faceMap m).app (op ⦋0⦌) a0) =
            SSet.yonedaEquiv.symm (qA.app (op ⦋0⦌) a0) ≫ faceMap m := by
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
          exact rfl
        rw [hF, hFaceMap m, uncurry_pre_app, ← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight,
          SSet.const_comp]
      exact Eq.mp (congrArg (IsKappaCompactObject.{u + 1, u, u} κ) hPt1.symm) (hAComp a.down _)
  have hPSleK : fullSubcategory E₁ (compactSaturatedProperty S κ) ≤
      kappaCompactObjects.{u + 1, u, u} E₁ κ := by
    intro d s hs
    apply (mem_kappaCompactObjects_obj _).2
    intro v
    exact isKappaCompactObject_of_compactSaturatedProperty
      ((mem_fullSubcategory_obj (compactSaturatedProperty S κ) s).1 hs v)
  let pFace (m : Fin 3) : nerve (ULift.{u + 1} A) ⟶ (kappaCompactObjects.{u + 1, u, u} E₁ κ : SSet.{u + 1}) :=
    SSet.Subcomplex.lift (qA ≫ faceMap m) (hCompFace m)
  let pi : nerve (ULift.{u + 1} Ai) ⟶ (kappaCompactObjects.{u + 1, u, u} E₁ κ : SSet.{u + 1}) :=
    di ≫ SSet.Subcomplex.homOfLE hPSleK
  let pj : nerve (ULift.{u + 1} Aj) ⟶ (kappaCompactObjects.{u + 1, u, u} E₁ κ : SSet.{u + 1}) :=
    dj ≫ SSet.Subcomplex.homOfLE hPSleK
  -- Helper: single HTT 5.5.4.13 enlargement step for face `m` (`i` or `j`).
  have hStepFace (m : Fin 3) {Am : Type u} [PartialOrder Am]
      (hAmFilt : IsKappaFiltered (nerve (ULift.{u + 1} Am)) κ)
      (dm : nerve (ULift.{u + 1} Am) ⟶
        (fullSubcategory E₁ (compactSaturatedProperty S κ) : SSet.{u + 1}))
      (cm : simplicialRightCone (nerve (ULift.{u + 1} Am)) ⟶ E₁)
      (hcmBase : simplicialRightConeDiagram.app _ ≫ cm =
        dm ≫ (fullSubcategory E₁ (compactSaturatedProperty S κ)).ι)
      (hcmCol : IsColimitDiagram cm)
      (em : SSet.HomotopyCategory.mk (colimitConeApex cm) ≅
        SSet.HomotopyCategory.mk (arrowVertex (stdSimplex.δ m ≫ σ)))
      (S₀ : Set A) (hS₀ : HasCardinalLT S₀ κ) :
      ∃ (T₀ : Set A), S₀ ⊆ T₀ ∧ HasCardinalLT T₀ κ ∧
        ∀ (q : simplicialRightCone (nerve (ULift.{u + 1} T₀)) ⟶ E₂),
          simplicialRightConeDiagram.app _ ≫ q =
            (subposetNerveIsoLocal T₀).hom ≫ (subposetNerveSubcomplexLocal T₀).ι ≫ qA →
          IsColimitDiagram q →
          edgeOfArrowVertex ((faceMap m).app (op ⦋0⦌) (colimitConeApex q)) ∈ S := by
    let pm : nerve (ULift.{u + 1} Am) ⟶ (kappaCompactObjects.{u + 1, u, u} E₁ κ : SSet.{u + 1}) :=
      dm ≫ SSet.Subcomplex.homOfLE hPSleK
    let S₀' : Set (ULift.{u + 1} A) := ULift.down ⁻¹' S₀
    have hS₀' : HasCardinalLT S₀' κ :=
      (hasCardinalLT_iff_of_equiv
        ⟨fun x : S₀ ↦ (⟨ULift.up x.1, x.2⟩ : S₀'), fun x : S₀' ↦ ⟨x.1.down, x.2⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩ κ).1 hS₀
    have hApexIso : Nonempty (SSet.HomotopyCategory.mk (colimitConeApex (cA ≫ faceMap m)) ≅
        SSet.HomotopyCategory.mk (colimitConeApex cm)) := by
      have hAp : colimitConeApex (cA ≫ faceMap m) = (faceMap m).app (op ⦋0⦌) (colimitConeApex cA) := by
        change SSet.yonedaEquiv (simplicialRightConePoint.app _ ≫ cA ≫ faceMap m) = _
        rw [← Category.assoc, SSet.yonedaEquiv_comp]; rfl
      have hSig : (faceMap m).app (op ⦋0⦌) (functionSpaceVertexEquiv Δ[2] C σ) =
          arrowVertex (stdSimplex.δ m ≫ σ) := by
        rw [← hFaceVertex m σ, arrowVertex_edgeOfArrowVertex]
      rw [hAp]
      refine ⟨?_ ≪≫ em.symm⟩
      rw [← hSig, ← SSet.mapHomotopyCategory_obj_mk, ← SSet.mapHomotopyCategory_obj_mk]
      exact (SSet.mapHomotopyCategory (faceMap m)).mapIso eA
    let : Small.{u} (ULift.{u + 1} A) :=
      small_of_surjective (f := ULift.up) (fun x ↦ ⟨x.down, rfl⟩)
    let : Small.{u} (ULift.{u + 1} Am) :=
      small_of_surjective (f := ULift.up) (fun x ↦ ⟨x.down, rfl⟩)
    obtain ⟨T₀', T₁', hST₀, _, hT₀Card, _, _, _, _, ⟨d₁, hd₁Base, hd₁Col⟩, hIsoT⟩ :=
      exists_small_filtered_subsets_of_iso_colimitConeApex hE₁Aleph0 hκ₀ hAFilt hAmFilt
        (pFace m) pm
        (by rw [← Category.assoc, hcABase, SSet.Subcomplex.lift_ι])
        (by rw [hcmBase, Category.assoc, SSet.Subcomplex.homOfLE_ι])
        (hFaceColim m cA hcACol) hcmCol hApexIso S₀' ∅ hS₀'
        (hasCardinalLT_of_finite (∅ : Set (ULift.{u + 1} Am)) κ hAcc.1.isRegular.aleph0_le)
    let T₀ : Set A := ULift.down '' T₀'
    have hST : S₀ ⊆ T₀ := fun a ha ↦ ⟨ULift.up a, hST₀ ha, rfl⟩
    have hT₀Eq : (ULift.down ⁻¹' T₀ : Set (ULift.{u + 1} A)) = T₀' := by
      ext ⟨a⟩; simp [T₀]
    have hT₀Small : HasCardinalLT T₀ κ :=
      hT₀Card.of_surjective (fun x : T₀' ↦ ⟨x.1.down, x.1, x.2, rfl⟩)
        (by rintro ⟨a, ⟨x, hx, rfl⟩⟩; exact ⟨⟨x, hx⟩, rfl⟩)
    refine ⟨T₀, hST, hT₀Small, fun q hqBase hqCol ↦ ?_⟩
    -- Transfer `q ≫ faceMap m` to `nerve T₀'` via `uliftSubsetEquiv T₀` + `hT₀Eq`.
    let eT : nerve T₀' ≅ nerve (ULift.{u + 1} T₀) :=
      eqToIso (congrArg (fun X : Set (ULift.{u + 1} A) ↦ nerve X) hT₀Eq.symm) ≪≫
        (uliftSubsetEquiv T₀).symm
    let d₀ : simplicialRightCone (nerve T₀') ⟶ E₁ :=
      simplicialRightConeFunctor.map eT.hom ≫ q ≫ faceMap m
    have hd₀Base : simplicialRightConeDiagram.app _ ≫ d₀ =
        nerveSubsetInclusion T₀' ≫ pFace m ≫ (kappaCompactObjects.{u + 1, u, u} E₁ κ).ι := by
      dsimp only [d₀, pFace]
      rw [SSet.Subcomplex.lift_ι, ← Category.assoc,
        ← simplicialRightConeDiagram.naturality eT.hom, Category.assoc,
        ← Category.assoc _ q, hqBase]
      change (eT.hom ≫ ((subposetNerveIsoLocal T₀).hom ≫
          (subposetNerveSubcomplexLocal T₀).ι)) ≫ (qA ≫ faceMap m) =
        nerveSubsetInclusion T₀' ≫ (qA ≫ faceMap m)
      refine congrArg (· ≫ (qA ≫ faceMap m)) ?_
      rw [← uliftSubsetEquiv_comp_inclusion T₀]
      dsimp only [eT]
      simp only [CategoryTheory.Iso.trans_hom, CategoryTheory.Iso.symm_hom, Category.assoc,
        CategoryTheory.Iso.inv_hom_id_assoc]
      have hEqInc {U₁ U₂ : Set (ULift.{u + 1} A)} (h : U₁ = U₂) :
          (eqToIso (congrArg (fun X : Set (ULift.{u + 1} A) ↦ nerve X) h.symm)).hom ≫
            nerveSubsetInclusion U₁ = nerveSubsetInclusion U₂ := by
        subst h; simp
      exact hEqInc hT₀Eq
    have hd₀Col : IsColimitDiagram d₀ :=
      ((isCofinal_of_isIso eT.hom).isColimitDiagram_reindex_iff (q ≫ faceMap m)).2
        (hFaceColim m q hqCol)
    obtain ⟨eD⟩ := hIsoT d₀ d₁ hd₀Base hd₁Base hd₀Col hd₁Col
    -- `colimitConeApex d₁ ∈ S` since `d₁` is a `u`-small colimit of arrows in `P_S ⊆ S`!
    have hSmallT₁ : FunctorToTypes.Small.{u} (nerve T₁') := by
      rintro ⟨d⟩
      induction d using SimplexCategory.rec with | _ n =>
      let : Small.{u} T₁' := small_of_injective (f := Subtype.val) Subtype.val_injective
      change Small.{u} (ComposableArrows T₁' n)
      exact small_of_injective (f := fun c : ComposableArrows T₁' n ↦ fun t : Fin (n + 1) ↦ c.obj t)
        (fun c₁ c₂ h ↦ ComposableArrows.ext (fun t ↦ congrFun h t) (by subsingleton))
    have hd₁ApexS : edgeOfArrowVertex (colimitConeApex d₁) ∈ S :=
      hS.colimit hSmallT₁ hd₁Col (fun v ↦ by
        rw [hd₁Base]
        have hFac : (nerveSubsetInclusion T₁' ≫ pm ≫ (kappaCompactObjects.{u + 1, u, u} E₁ κ).ι) =
            (nerveSubsetInclusion T₁' ≫ dm) ≫
              (fullSubcategory E₁ (compactSaturatedProperty S κ)).ι := by
          dsimp only [pm]; rw [Category.assoc, Category.assoc, SSet.Subcomplex.homOfLE_ι]
        rw [hFac]
        exact ((mem_fullSubcategory_obj_zero (compactSaturatedProperty S κ) _).1
          ((nerveSubsetInclusion T₁' ≫ dm).app (op ⦋0⦌) v).property).1)
    have hApex0 : colimitConeApex d₀ = (faceMap m).app (op ⦋0⦌) (colimitConeApex q) := by
      have hp : simplicialRightConePoint.app (nerve T₀') ≫
          simplicialRightConeFunctor.map eT.hom =
          simplicialRightConePoint.app (nerve (ULift.{u + 1} T₀)) :=
        (simplicialJoinInr_naturality eT.hom (𝟙 (Δ[0] : SSet.{u + 1}))).trans (Category.id_comp _)
      have h1 : colimitConeApex d₀ = colimitConeApex (q ≫ faceMap m) := by
        have h2 := congrArg (fun g : (Δ[0] : SSet.{u + 1}) ⟶ E₁ ↦ SSet.yonedaEquiv g)
          (congrArg (· ≫ q ≫ faceMap m) hp)
        rwa [Category.assoc] at h2
      have h2 : colimitConeApex (q ≫ faceMap m) = (faceMap m).app (op ⦋0⦌) (colimitConeApex q) := by
        change SSet.yonedaEquiv (simplicialRightConePoint.app _ ≫ q ≫ faceMap m) = _
        rw [← Category.assoc, SSet.yonedaEquiv_comp]; rfl
      exact h1.trans h2
    exact hApex0 ▸ hS.mem_of_arrowIso (hasInitialObject_of_admitsSmallColimits hColim) eD.symm hd₁ApexS
  -- Step 3: For every `κ`-small subset `S₀ ⊆ A`, build a `κ`-small superset `U_∞ ⊇ S₀`
  -- whose colimit in `E₂` has face `k` in `S` (and all 3 vertices `κ`-compact in `C`).
  have hGoodSuperset (S₀ : Set A) (hS₀ : HasCardinalLT S₀ κ) :
      ∃ U : Set A, S₀ ⊆ U ∧ HasCardinalLT U κ ∧
        ∀ (q : simplicialRightCone (nerve (ULift.{u + 1} U)) ⟶ E₂),
          simplicialRightConeDiagram.app _ ≫ q =
            (subposetNerveIsoLocal U).hom ≫ (subposetNerveSubcomplexLocal U).ι ≫ qA →
          IsColimitDiagram q →
          edgeOfArrowVertex ((faceMap k).app (op ⦋0⦌) (colimitConeApex q)) ∈ S := by
    -- Alternate `hStepFace i` and `hStepFace j` across `n : ℕ`.
    let stepI (X : { T : Set A // HasCardinalLT T κ }) :
        { T : Set A // X.1 ⊆ T ∧ HasCardinalLT T κ ∧
          ∀ q : simplicialRightCone (nerve (ULift.{u + 1} T)) ⟶ E₂,
            simplicialRightConeDiagram.app _ ≫ q =
              (subposetNerveIsoLocal T).hom ≫ (subposetNerveSubcomplexLocal T).ι ≫ qA →
            IsColimitDiagram q →
            edgeOfArrowVertex ((faceMap i).app (op ⦋0⦌) (colimitConeApex q)) ∈ S } :=
      let h := hStepFace i hAiFilt di ci hciBase hciCol ei X.1 X.2
      ⟨h.choose, h.choose_spec⟩
    let stepJ (X : { T : Set A // HasCardinalLT T κ }) :
        { T : Set A // X.1 ⊆ T ∧ HasCardinalLT T κ ∧
          ∀ q : simplicialRightCone (nerve (ULift.{u + 1} T)) ⟶ E₂,
            simplicialRightConeDiagram.app _ ≫ q =
              (subposetNerveIsoLocal T).hom ≫ (subposetNerveSubcomplexLocal T).ι ≫ qA →
            IsColimitDiagram q →
            edgeOfArrowVertex ((faceMap j).app (op ⦋0⦌) (colimitConeApex q)) ∈ S } :=
      let h := hStepFace j hAjFilt dj cj hcjBase hcjCol ej X.1 X.2
      ⟨h.choose, h.choose_spec⟩
    let chain : ℕ → { T : Set A // HasCardinalLT T κ } :=
      Nat.rec ⟨S₀, hS₀⟩ fun n prev ↦
        if n % 2 = 0 then
          let s := stepI prev; ⟨s.1, s.2.2.1⟩
        else
          let s := stepJ prev; ⟨s.1, s.2.2.1⟩
    have hChainSucc (n : ℕ) : chain (n + 1) =
        (if n % 2 = 0 then
          let s := stepI (chain n); ⟨s.1, s.2.2.1⟩
        else
          let s := stepJ (chain n); ⟨s.1, s.2.2.1⟩) := rfl
    have hStepSub (n : ℕ) : (chain n).1 ⊆ (chain (n + 1)).1 := by
      rw [hChainSucc]
      split_ifs
      · exact (stepI (chain n)).2.1
      · exact (stepJ (chain n)).2.1
    have hChainMono : Monotone (fun n : ℕ ↦ (chain n).1) :=
      monotone_nat_of_le_succ hStepSub
    let U : Set A := ⋃ n : ℕ, (chain n).1
    have hSU : S₀ ⊆ U := Set.subset_iUnion (fun n ↦ (chain n).1) 0
    have hUCard : HasCardinalLT U κ := by
      have hSurj : Function.Surjective (fun p : Σ n : ULift.{u} ℕ, (chain n.down).1 ↦
          (⟨p.2.1, Set.mem_iUnion.2 ⟨p.1.down, p.2.2⟩⟩ : U)) := by
        rintro ⟨a, ha⟩
        rcases Set.mem_iUnion.1 ha with ⟨n, hn⟩
        exact ⟨⟨ULift.up n, ⟨a, hn⟩⟩, rfl⟩
      have hSig : HasCardinalLT (Σ n : ULift.{u} ℕ, (chain n.down).1) κ := by
        rw [HasCardinalLT, Cardinal.mk_sigma, Cardinal.lift_id]
        have hN : Cardinal.mk (ULift.{u} ℕ) < κ := by
          rw [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]
          exact hκ₀
        have hSum : Cardinal.sum (fun n : ULift.{u} ℕ ↦ Cardinal.mk (chain n.down).1) < κ :=
          Cardinal.sum_lt_of_isRegular hAcc.1.isRegular hN
            (fun n ↦ by simpa [HasCardinalLT] using (chain n.down).2)
        simpa using hSum
      exact hSig.of_surjective _ hSurj
    refine ⟨U, hSU, hUCard, fun q hqBase hqCol ↦ ?_⟩
    -- Prove face `i` and face `j` of `colimitConeApex q` lie in `S` via `ℕ`-decomposition of `U`!
    have hFaceOfSubseq (m : Fin 3) (idx : ℕ → ℕ) (hIdxMono : Monotone idx)
        (hIdxCof : ∀ n, ∃ r, n ≤ idx r)
        (hGood : ∀ r, ∀ q' : simplicialRightCone (nerve (ULift.{u + 1} (chain (idx r)).1)) ⟶ E₂,
          simplicialRightConeDiagram.app _ ≫ q' =
            (subposetNerveIsoLocal (chain (idx r)).1).hom ≫
              (subposetNerveSubcomplexLocal (chain (idx r)).1).ι ≫ qA →
          IsColimitDiagram q' →
          edgeOfArrowVertex ((faceMap m).app (op ⦋0⦌) (colimitConeApex q')) ∈ S) :
        edgeOfArrowVertex ((faceMap m).app (op ⦋0⦌) (colimitConeApex q)) ∈ S := by
      let subU (r : ULift.{u} ℕ) : Set U := Subtype.val ⁻¹' (chain (idx r.down)).1
      have hSubMono : Monotone subU := fun _ _ hr _ hx ↦ hChainMono (hIdxMono hr) hx
      have hSubCov (x : U) : ∃ r : ULift.{u} ℕ, x ∈ subU r := by
        rcases Set.mem_iUnion.1 x.2 with ⟨n, hn⟩
        obtain ⟨r, hr⟩ := hIdxCof n
        exact ⟨ULift.up r, hChainMono hr hn⟩
      obtain ⟨cN, hcNCol, hcNApex, hcNStage⟩ :=
        exists_subcomplexDecomposition_colimit hE₂Colim subU hSubMono hSubCov
          ((subposetNerveIsoLocal U).hom ≫ (subposetNerveSubcomplexLocal U).ι ≫ qA)
          q hqBase hqCol
      have hApexM : edgeOfArrowVertex ((faceMap m).app (op ⦋0⦌) (colimitConeApex cN)) ∈ S := by
        have hEqAp : colimitConeApex (cN ≫ faceMap m) =
            (faceMap m).app (op ⦋0⦌) (colimitConeApex cN) := by
          change SSet.yonedaEquiv (simplicialRightConePoint.app _ ≫ cN ≫ faceMap m) = _
          rw [← Category.assoc, SSet.yonedaEquiv_comp]; rfl
        rw [← hEqAp]
        apply hS.colimit inferInstance (hFaceColim m cN hcNCol)
        intro v
        obtain ⟨r, rfl⟩ := nerveEquiv.symm.surjective v
        obtain ⟨qr, hqrBase, hqrCol, hqrApex⟩ := hcNStage r.down
        -- Identify `nerve (ULift (subU r.down))` with `nerve (ULift (chain (idx r.down.down)).1)`.
        let eR : nerve (ULift.{u + 1} (chain (idx r.down.down)).1) ≅
            nerve (ULift.{u + 1} (subU r.down)) :=
          NatIso.ofComponents (fun ⟨d⟩ ↦ d.rec fun n ↦ Equiv.toIso
            { toFun c := ComposableArrows.mkOfObjOfMapSucc
                (fun t ↦ ULift.up ⟨⟨(c.obj t).down.1,
                  Set.mem_iUnion.2 ⟨idx r.down.down, (c.obj t).down.2⟩⟩, (c.obj t).down.2⟩)
                (fun t ↦ homOfLE (show (c.obj t.castSucc).down.1 ≤ (c.obj t.succ).down.1 from
                  nerve_obj_le c (Fin.castSucc_le_succ t)))
              invFun c := ComposableArrows.mkOfObjOfMapSucc
                (fun t ↦ ULift.up ⟨(c.obj t).down.1.1, (c.obj t).down.2⟩)
                (fun t ↦ homOfLE (show (c.obj t.castSucc).down.1.1 ≤ (c.obj t.succ).down.1.1 from
                  nerve_obj_le c (Fin.castSucc_le_succ t)))
              left_inv c := ComposableArrows.ext (fun _ ↦ rfl) (by subsingleton)
              right_inv c := ComposableArrows.ext (fun _ ↦ rfl) (by subsingleton) })
            (by
              rintro ⟨d₁⟩ ⟨d₂⟩ φ
              induction d₁ using SimplexCategory.rec with | _ n₁ =>
              induction d₂ using SimplexCategory.rec with | _ n₂ =>
              apply ConcreteCategory.hom_ext; intro c
              exact ComposableArrows.ext (fun _ ↦ rfl) (by subsingleton))
        let q' : simplicialRightCone (nerve (ULift.{u + 1} (chain (idx r.down.down)).1)) ⟶ E₂ :=
          simplicialRightConeFunctor.map eR.hom ≫ qr
        have hq'Base : simplicialRightConeDiagram.app _ ≫ q' =
            (subposetNerveIsoLocal (chain (idx r.down.down)).1).hom ≫
              (subposetNerveSubcomplexLocal (chain (idx r.down.down)).1).ι ≫ qA := by
          dsimp only [q']
          rw [← Category.assoc, ← simplicialRightConeDiagram.naturality eR.hom, Category.assoc,
            hqrBase]
          simp only [Functor.id_map, ← Category.assoc]
          congr 1
        have hq'Col : IsColimitDiagram q' :=
          ((isCofinal_of_isIso eR.hom).isColimitDiagram_reindex_iff qr).2 hqrCol
        have hq'Apex : colimitConeApex q' =
            (simplicialRightConeDiagram.app _ ≫ cN).app (op ⦋0⦌) (nerveEquiv.symm r) := by
          have hp : simplicialRightConePoint.app
                (nerve (ULift.{u + 1} (chain (idx r.down.down)).1)) ≫
              simplicialRightConeFunctor.map eR.hom =
              simplicialRightConePoint.app (nerve (ULift.{u + 1} (subU r.down))) :=
            (simplicialJoinInr_naturality eR.hom (𝟙 (Δ[0] : SSet.{u + 1}))).trans
              (Category.id_comp _)
          have h1 := congrArg (fun g : (Δ[0] : SSet.{u + 1}) ⟶ E₂ ↦ SSet.yonedaEquiv g)
            (congrArg (· ≫ qr) hp)
          rw [Category.assoc] at h1
          exact h1.trans hqrApex
        have hV : (simplicialRightConeDiagram.app _ ≫ cN ≫ faceMap m).app (op ⦋0⦌) (nerveEquiv.symm r) =
            (faceMap m).app (op ⦋0⦌) (colimitConeApex q') := by
          rw [← Category.assoc, hq'Apex]; rfl
        rw [hV]
        exact hGood r.down.down q' hq'Base hq'Col
      rwa [hcNApex] at hApexM
    have hFaceI : edgeOfArrowVertex ((faceMap i).app (op ⦋0⦌) (colimitConeApex q)) ∈ S :=
      hFaceOfSubseq i (fun r ↦ 2 * r + 1)
        (fun _ _ h ↦ Nat.add_le_add_right (Nat.mul_le_mul_left 2 h) 1) (fun n ↦ ⟨n, by omega⟩)
        (fun r q' hBase' hCol' ↦ by
          have hEq : (chain (2 * r + 1)).1 = (stepI (chain (2 * r))).1 := by
            rw [hChainSucc (2 * r)]; simp [Nat.mul_mod_right]
          have hSpec := (stepI (chain (2 * r))).2.2.2
          revert q' hBase' hCol'
          rw [hEq]
          exact hSpec)
    have hFaceJ : edgeOfArrowVertex ((faceMap j).app (op ⦋0⦌) (colimitConeApex q)) ∈ S :=
      hFaceOfSubseq j (fun r ↦ 2 * r + 2)
        (fun _ _ h ↦ Nat.add_le_add_right (Nat.mul_le_mul_left 2 h) 2) (fun n ↦ ⟨n, by omega⟩)
        (fun r q' hBase' hCol' ↦ by
          have hEq : (chain ((2 * r + 1) + 1)).1 = (stepJ (chain (2 * r + 1))).1 := by
            have hOdd : (2 * r + 1) % 2 ≠ 0 := by omega
            rw [hChainSucc (2 * r + 1)]
            split_ifs with hEven
            · exact (hOdd hEven).elim
            · rfl
          have hSpec := (stepJ (chain (2 * r + 1))).2.2.2
          revert q' hBase' hCol'
          change ∀ q' : simplicialRightCone (nerve (ULift.{u + 1} (chain ((2 * r + 1) + 1)).1)) ⟶ E₂,
            simplicialRightConeDiagram.app _ ≫ q' =
              (subposetNerveIsoLocal (chain ((2 * r + 1) + 1)).1).hom ≫
                (subposetNerveSubcomplexLocal (chain ((2 * r + 1) + 1)).1).ι ≫ qA →
            IsColimitDiagram q' → _
          rw [hEq]
          exact hSpec)
    let τU : (Δ[2] : SSet.{u + 1}) ⟶ C := (functionSpaceVertexEquiv Δ[2] C).symm (colimitConeApex q)
    have hApEq : functionSpaceVertexEquiv Δ[2] C τU = colimitConeApex q := Equiv.apply_symm_apply _ _
    rw [← hApEq, hFaceVertex k τU]
    rw [← hApEq, hFaceVertex i τU] at hFaceI
    rw [← hApEq, hFaceVertex j τU] at hFaceJ
    exact hRule τU hFaceI hFaceJ
  -- Step 4: Exhaust `A` by the directed `u`-small poset `B` of good `κ`-small subsets of `A`.
  let B : Type u := { U : Set A // HasCardinalLT U κ ∧
    ∀ q : simplicialRightCone (nerve (ULift.{u + 1} U)) ⟶ E₂,
      simplicialRightConeDiagram.app _ ≫ q =
        (subposetNerveIsoLocal U).hom ≫ (subposetNerveSubcomplexLocal U).ι ≫ qA →
      IsColimitDiagram q →
      edgeOfArrowVertex ((faceMap k).app (op ⦋0⦌) (colimitConeApex q)) ∈ S }
  let : IsDirectedOrder B := ⟨fun U₁ U₂ ↦ by
    have hUnion : HasCardinalLT (U₁.1 ∪ U₂.1 : Set A) κ :=
      hasCardinalLT_union hAcc.1.isRegular.aleph0_le U₁.2.1 U₂.2.1
    obtain ⟨U, hSub, hCard, hGood⟩ := hGoodSuperset (U₁.1 ∪ U₂.1) hUnion
    exact ⟨⟨U, hCard, hGood⟩, fun _ hx ↦ hSub (Set.mem_union_left _ hx),
      fun _ hx ↦ hSub (Set.mem_union_right _ hx)⟩⟩
  have hBCov (a : A) : ∃ b : B, a ∈ b.1 := by
    have hSing : HasCardinalLT ({a} : Set A) κ :=
      (hasCardinalLT_of_finite ({a} : Set A) κ hAcc.1.isRegular.aleph0_le)
    obtain ⟨U, hSub, hCard, hGood⟩ := hGoodSuperset {a} hSing
    exact ⟨⟨U, hCard, hGood⟩, hSub rfl⟩
  obtain ⟨cB, hcBCol, hcBApex, hcBStage⟩ :=
    exists_subcomplexDecomposition_colimit hE₂Colim (fun b : B ↦ b.1) (fun _ _ h ↦ h) hBCov
      qA cA hcABase hcACol
  -- Step 5: Restrict `cB` along `faceMap k` and apply `indSaturatedClass_colimit`!
  let : FunctorToTypes.Small.{u} (nerve (ULift.{u + 1} B)) := small_nerve_liftedPoset B
  have hFaceKApex : edgeOfArrowVertex (colimitConeApex (cB ≫ faceMap k)) ∈ indSaturatedClass S κ := by
    apply indSaturatedClass_colimit hLoc hColim hAcc hS (cB ≫ faceMap k) (hFaceColim k cB hcBCol)
    intro v
    obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective v
    obtain ⟨qb, hqbBase, hqbCol, hqbApex⟩ := hcBStage b.down
    have hVertEq : (simplicialRightConeDiagram.app _ ≫ cB ≫ faceMap k).app (op ⦋0⦌)
        (nerveEquiv.symm b) = (faceMap k).app (op ⦋0⦌) (colimitConeApex qb) := by
      rw [← Category.assoc, hqbApex]; rfl
    rw [hVertEq]
    apply indSaturatedClass_mem_of_compact hAcc.1.isRegular
    rw [arrowVertex_edgeOfArrowVertex]
    refine ⟨b.down.2.2 qb hqbBase hqbCol, ?_, ?_⟩
    · -- Source endpoint of `(faceMap k) (colimitConeApex qb)` is `κ`-compact in `C`!
      have hNCard : HasCardinalLT (nerve (ULift.{u + 1} b.down.1)).N κ :=
        hasCardinalLT_nerve_nonDegenerate hAcc.1.isRegular hκ₀ b.down.2.1
      have hCol0 : IsColimitDiagram (qb ≫ faceMap k ≫ arrowEndpoint C 0) := by
        rw [← Category.assoc]
        exact (isColimitDiagram_functorSimplicialSet_iff (qb ≫ faceMap k)
          (fun w ↦ hColim ((simplicialRightConeDiagram.app
            (nerve (ULift.{u + 1} b.down.1)) ≫ qb ≫ faceMap k) ≫ evalAtVertex w C))).1
          (hFaceColim k qb hqbCol) (stdSimplex.obj₀Equiv.symm 0)
      have hAp0 : colimitConeApex (qb ≫ faceMap k ≫ arrowEndpoint C 0) =
          (arrowEndpoint C 0).app (op ⦋0⦌) ((faceMap k).app (op ⦋0⦌) (colimitConeApex qb)) := by
        change SSet.yonedaEquiv (simplicialRightConePoint.app _ ≫ qb ≫ faceMap k ≫ arrowEndpoint C 0) = _
        rw [← Category.assoc, ← Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]; rfl
      change IsKappaCompactObject.{u + 1, u, u} κ
        ((arrowEndpoint C 0).app (op ⦋0⦌) ((faceMap k).app (op ⦋0⦌) (colimitConeApex qb)))
      rw [← hAp0]
      apply IsKappaCompactObject.of_isColimitDiagram_smallCardinal hAcc.1 hNCard
        (qb ≫ faceMap k ≫ arrowEndpoint C 0) hCol0
      intro u
      obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective u
      let a0 : (nerve (ULift.{u + 1} A)) _⦋0⦌ := nerveEquiv.symm (ULift.up a.down.1)
      have hBase0 : (simplicialRightConeDiagram.app _ ≫ qb ≫ faceMap k ≫ arrowEndpoint C 0).app
          (op ⦋0⦌) (nerveEquiv.symm a) =
          (arrowEndpoint C 0).app (op ⦋0⦌) ((qA ≫ faceMap k).app (op ⦋0⦌) a0) := by
        rw [← Category.assoc, ← Category.assoc, hqbBase, Category.assoc, Category.assoc]
        rfl
      rw [hBase0]
      have hPt0 : (arrowEndpoint C 0).app (op ⦋0⦌) ((qA ≫ faceMap k).app (op ⦋0⦌) a0) =
          (evalAtVertex ((stdSimplex.δ k).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) C).app (op ⦋0⦌)
            (qA.app (op ⦋0⦌) a0) := by
        have h1 := comp_evalAtVertex (stdSimplex.obj₀Equiv.symm 0)
          (SSet.yonedaEquiv.symm ((qA ≫ faceMap k).app (op ⦋0⦌) a0))
        have h2 := congrArg SSet.yonedaEquiv h1
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h2
        have h3 := comp_evalAtVertex ((stdSimplex.δ k).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
          (SSet.yonedaEquiv.symm (qA.app (op ⦋0⦌) a0))
        have h4 := congrArg SSet.yonedaEquiv h3
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h4
        refine h2.trans (Eq.trans ?_ h4.symm)
        congr 1
        have hF1 : SSet.yonedaEquiv.symm ((qA ≫ faceMap k).app (op ⦋0⦌) a0) =
            SSet.yonedaEquiv.symm (qA.app (op ⦋0⦌) a0) ≫ faceMap k := by
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
          exact rfl
        rw [hF1, hFaceMap k, uncurry_pre_app, ← Category.assoc,
          CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
      exact Eq.mp (congrArg (IsKappaCompactObject.{u + 1, u, u} κ) hPt0.symm) (hAComp a.down.1 _)
    · -- Target endpoint of `(faceMap k) (colimitConeApex qb)` is `κ`-compact in `C`!
      have hNCard : HasCardinalLT (nerve (ULift.{u + 1} b.down.1)).N κ :=
        hasCardinalLT_nerve_nonDegenerate hAcc.1.isRegular hκ₀ b.down.2.1
      have hCol1 : IsColimitDiagram (qb ≫ faceMap k ≫ arrowEndpoint C 1) := by
        rw [← Category.assoc]
        exact (isColimitDiagram_functorSimplicialSet_iff (qb ≫ faceMap k)
          (fun w ↦ hColim ((simplicialRightConeDiagram.app
            (nerve (ULift.{u + 1} b.down.1)) ≫ qb ≫ faceMap k) ≫ evalAtVertex w C))).1
          (hFaceColim k qb hqbCol) (stdSimplex.obj₀Equiv.symm 1)
      have hAp1 : colimitConeApex (qb ≫ faceMap k ≫ arrowEndpoint C 1) =
          (arrowEndpoint C 1).app (op ⦋0⦌) ((faceMap k).app (op ⦋0⦌) (colimitConeApex qb)) := by
        change SSet.yonedaEquiv (simplicialRightConePoint.app _ ≫ qb ≫ faceMap k ≫ arrowEndpoint C 1) = _
        rw [← Category.assoc, ← Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]; rfl
      change IsKappaCompactObject.{u + 1, u, u} κ
        ((arrowEndpoint C 1).app (op ⦋0⦌) ((faceMap k).app (op ⦋0⦌) (colimitConeApex qb)))
      rw [← hAp1]
      apply IsKappaCompactObject.of_isColimitDiagram_smallCardinal hAcc.1 hNCard
        (qb ≫ faceMap k ≫ arrowEndpoint C 1) hCol1
      intro u
      obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective u
      let a0 : (nerve (ULift.{u + 1} A)) _⦋0⦌ := nerveEquiv.symm (ULift.up a.down.1)
      have hBase1 : (simplicialRightConeDiagram.app _ ≫ qb ≫ faceMap k ≫ arrowEndpoint C 1).app
          (op ⦋0⦌) (nerveEquiv.symm a) =
          (arrowEndpoint C 1).app (op ⦋0⦌) ((qA ≫ faceMap k).app (op ⦋0⦌) a0) := by
        rw [← Category.assoc, ← Category.assoc, hqbBase, Category.assoc, Category.assoc]
        rfl
      rw [hBase1]
      have hPt1 : (arrowEndpoint C 1).app (op ⦋0⦌) ((qA ≫ faceMap k).app (op ⦋0⦌) a0) =
          (evalAtVertex ((stdSimplex.δ k).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) C).app (op ⦋0⦌)
            (qA.app (op ⦋0⦌) a0) := by
        have h1 := comp_evalAtVertex (stdSimplex.obj₀Equiv.symm 1)
          (SSet.yonedaEquiv.symm ((qA ≫ faceMap k).app (op ⦋0⦌) a0))
        have h2 := congrArg SSet.yonedaEquiv h1
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h2
        have h3 := comp_evalAtVertex ((stdSimplex.δ k).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))
          (SSet.yonedaEquiv.symm (qA.app (op ⦋0⦌) a0))
        have h4 := congrArg SSet.yonedaEquiv h3
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h4
        refine h2.trans (Eq.trans ?_ h4.symm)
        congr 1
        have hF1 : SSet.yonedaEquiv.symm ((qA ≫ faceMap k).app (op ⦋0⦌) a0) =
            SSet.yonedaEquiv.symm (qA.app (op ⦋0⦌) a0) ≫ faceMap k := by
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
          exact rfl
        rw [hF1, hFaceMap k, uncurry_pre_app, ← Category.assoc,
          CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
      exact Eq.mp (congrArg (IsKappaCompactObject.{u + 1, u, u} κ) hPt1.symm) (hAComp a.down.1 _)
  have hApexEq : colimitConeApex (cB ≫ faceMap k) = (faceMap k).app (op ⦋0⦌) (colimitConeApex cA) := by
    change SSet.yonedaEquiv (simplicialRightConePoint.app _ ≫ cB ≫ faceMap k) = _
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
    exact congrArg ((faceMap k).app (op ⦋0⦌)) hcBApex
  have hIso : SSet.HomotopyCategory.mk
        (arrowVertex (edgeOfArrowVertex (colimitConeApex (cB ≫ faceMap k)))) ≅
      SSet.HomotopyCategory.mk (arrowVertex (stdSimplex.δ k ≫ σ)) := by
    rw [arrowVertex_edgeOfArrowVertex, hApexEq]
    have hSig : (faceMap k).app (op ⦋0⦌) (functionSpaceVertexEquiv Δ[2] C σ) =
        arrowVertex (stdSimplex.δ k ≫ σ) := by
      rw [← hFaceVertex k σ, arrowVertex_edgeOfArrowVertex]
    rw [← hSig, ← SSet.mapHomotopyCategory_obj_mk, ← SSet.mapHomotopyCategory_obj_mk]
    exact (SSet.mapHomotopyCategory (faceMap k)).mapIso eA
  exact indSaturatedClass_mem_of_arrowIso hIso hFaceKApex

/-- 2-out-of-3 closure of `S''`. -/
private theorem indSaturatedClass_twoOfThree {C : SSet.{u + 1}} [C.Quasicategory]
    {κ : Cardinal.{u}} (hκ₀ : Cardinal.aleph0 < κ)
    (hLoc : IsLocallySmallQuasicategory.{u, u + 1} C)
    (hColim : PresheafAmbient.AdmitsSmallColimits.{u, u + 1} C)
    (hAcc : IsKappaAccessibleQuasicategory.{u + 1, u, u} C κ)
    {S : Set ((Δ[1] : SSet.{u + 1}) ⟶ C)} (hS : LocalEquivalences.IsStronglySaturated.{u + 1, u} S)
    (σ : (Δ[2] : SSet.{u + 1}) ⟶ C) :
    (stdSimplex.δ 2 ≫ σ ∈ indSaturatedClass S κ →
      stdSimplex.δ 0 ≫ σ ∈ indSaturatedClass S κ →
      stdSimplex.δ 1 ≫ σ ∈ indSaturatedClass S κ) ∧
    (stdSimplex.δ 2 ≫ σ ∈ indSaturatedClass S κ →
      stdSimplex.δ 1 ≫ σ ∈ indSaturatedClass S κ →
      stdSimplex.δ 0 ≫ σ ∈ indSaturatedClass S κ) ∧
    (stdSimplex.δ 0 ≫ σ ∈ indSaturatedClass S κ →
      stdSimplex.δ 1 ≫ σ ∈ indSaturatedClass S κ →
      stdSimplex.δ 2 ≫ σ ∈ indSaturatedClass S κ) :=
  ⟨indSaturatedClass_twoOfThree_aux hκ₀ hLoc hColim hAcc hS σ (fun τ ↦ (hS.twoOfThree τ).1),
   indSaturatedClass_twoOfThree_aux hκ₀ hLoc hColim hAcc hS σ (fun τ ↦ (hS.twoOfThree τ).2.1),
   indSaturatedClass_twoOfThree_aux hκ₀ hLoc hColim hAcc hS σ (fun τ ↦ (hS.twoOfThree τ).2.2)⟩

/-! ### Pushout stability of `S''` -/

/-- Canonical isomorphism `simplicialRightCone Λ[2, 0] ≅ Δ[1] ⊗ Δ[1]` matching
`arrowCoherentPushoutSquare`. -/
private def pushoutSquareShapeIso :
    simplicialRightCone (Λ[2, 0] : SSet.{u + 1}) ≅ (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] :=
  LeanFormalizations.Quasicategories.fiberCofiberSquareShapeIso.symm ≪≫
    cospanConeProductIso ≪≫ β_ (Δ[1] : SSet.{u + 1}) Δ[1]

private theorem arrowCoherentPushoutSquare_eq_shapeIso {C : SSet.{u + 1}}
    (F : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj C) :
    arrowCoherentPushoutSquare F = pushoutSquareShapeIso.hom ≫ uncurry F := by
  rw [arrowCoherentPushoutSquare, arrowCoherentSquare_eq]
  rfl

/-- The pushout target leg `Δ[1] ⟶ simplicialRightCone Λ[2, 0]` corresponding to `F(1)`. -/
private def pushoutTargetLeg :
    (Δ[1] : SSet.{u + 1}) ⟶ simplicialRightCone (Λ[2, 0] : SSet.{u + 1}) :=
  (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 0).inv ≫
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      ((stdSimplex.δ (0 : Fin 2) ≫ SSet.horn₂₀.ι₀₂) ×ₘ 𝟙 (Δ[0] : SSet.{u + 1}))

private theorem edge_eq_of_vertices_prod {f g : (Δ[1] : SSet.{u + 1}) ⟶ (Δ[1] : SSet.{u + 1}) ⊗ Δ[1]}
    (h0 : stdSimplex.δ (1 : Fin 2) ≫ f = stdSimplex.δ (1 : Fin 2) ≫ g)
    (h1 : stdSimplex.δ (0 : Fin 2) ≫ f = stdSimplex.δ (0 : Fin 2) ≫ g) : f = g := by
  apply SSet.yonedaEquiv.injective
  have hv (k : Fin 2) (h : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ k) ≫ f =
      stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ k) ≫ g) :
      (SSet.stdSimplex.asOrderHom (SSet.yonedaEquiv f).1 k,
       SSet.stdSimplex.asOrderHom (SSet.yonedaEquiv f).2 k) =
      (SSet.stdSimplex.asOrderHom (SSet.yonedaEquiv g).1 k,
       SSet.stdSimplex.asOrderHom (SSet.yonedaEquiv g).2 k) := by
    have hNat (p : (Δ[1] : SSet.{u + 1}) ⟶ (Δ[1] : SSet.{u + 1}) ⊗ Δ[1]) :
        (SSet.stdSimplex.asOrderHom (SSet.yonedaEquiv p).1 k,
         SSet.stdSimplex.asOrderHom (SSet.yonedaEquiv p).2 k) =
        (SSet.stdSimplex.asOrderHom (SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ k) ≫ p)).1 0,
         SSet.stdSimplex.asOrderHom (SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ k) ≫ p)).2 0) := by
      have hn := ConcreteCategory.congr_hom (p.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ k).op)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
      rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hn
      have hY : SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ k) ≫ p) =
          p.app (op ⦋0⦌) ((Δ[1] : SSet.{u + 1}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ k).op
            (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) := by
        rw [SSet.yonedaEquiv_comp]; congr 1
      rw [hY, hn]; rfl
    rw [hNat f, hNat g, h]
  have hConst0 : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) =
      (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) := by
    change stdSimplex.map _ = stdSimplex.map _
    congr 1; ext j; rw [Fin.eq_zero j]; rfl
  have hConst1 : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) =
      (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) := by
    change stdSimplex.map _ = stdSimplex.map _
    congr 1; ext j; rw [Fin.eq_zero j]; rfl
  refine Prod.ext (SSet.stdSimplex.ext _ _ fun k ↦ ?_) (SSet.stdSimplex.ext _ _ fun k ↦ ?_)
  · fin_cases k
    · exact congrArg Prod.fst (hv 0 (by rw [hConst0]; exact h0))
    · exact congrArg Prod.fst (hv 1 (by rw [hConst1]; exact h1))
  · fin_cases k
    · exact congrArg Prod.snd (hv 0 (by rw [hConst0]; exact h0))
    · exact congrArg Prod.snd (hv 1 (by rw [hConst1]; exact h1))

set_option backward.isDefEq.respectTransparency false in
private theorem cospanConeProductIso_inl :
    LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u + 1}) Λ[2, 2] ≫
      cospanConeProductIso.hom =
      CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm 0))
        (SSet.const (stdSimplex.obj₀Equiv.symm 0)) := by
  have hInj : Function.Injective (cospanConeProductIso.{u + 1}.hom.app (op ⦋0⦌)) :=
    (ConcreteCategory.bijective_of_isIso _).1
  let pairV (a b : Fin 2) : ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1]) _⦋0⦌ :=
    SSet.yonedaEquiv (CartesianMonoidalCategory.lift
      (SSet.const (stdSimplex.obj₀Equiv.symm a))
      (SSet.const (stdSimplex.obj₀Equiv.symm b)))
  let vL := SSet.yonedaEquiv
    (LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u + 1}) Λ[2, 2])
  have hHit01 : (cospanConeProductIso.{u + 1}.hom.app (op ⦋0⦌))
      (SSet.yonedaEquiv ((stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₀₂) ≫
        LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u + 1}) Λ[2, 2])) =
      pairV 0 1 := by
    rw [← SSet.yonedaEquiv_comp]
    refine congrArg SSet.yonedaEquiv ?_
    rw [Category.assoc, Category.assoc, productSquareCospan_eq,
      productSquareCospan_first]
    apply CartesianMonoidalCategory.hom_ext
    · simp [SSet.ι₁, stdSimplex.δ_one_eq_const]
    · simp [SSet.ι₁, SSet.comp_const]
  have hHit10 : (cospanConeProductIso.{u + 1}.hom.app (op ⦋0⦌))
      (SSet.yonedaEquiv ((stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₁₂) ≫
        LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u + 1}) Λ[2, 2])) =
      pairV 1 0 := by
    rw [← SSet.yonedaEquiv_comp]
    refine congrArg SSet.yonedaEquiv ?_
    rw [Category.assoc, Category.assoc, productSquareCospan_eq,
      productSquareCospan_second]
    apply CartesianMonoidalCategory.hom_ext
    · simp [SSet.comp_const]
    · simp [stdSimplex.δ_one_eq_const]
  have hHit11 : (cospanConeProductIso.{u + 1}.hom.app (op ⦋0⦌))
      (SSet.yonedaEquiv ((stdSimplex.δ (0 : Fin 2) ≫ SSet.horn₂₂.ι₀₂) ≫
        LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u + 1}) Λ[2, 2])) =
      pairV 1 1 := by
    rw [← SSet.yonedaEquiv_comp]
    refine congrArg SSet.yonedaEquiv ?_
    rw [Category.assoc, Category.assoc, productSquareCospan_eq,
      productSquareCospan_first]
    apply CartesianMonoidalCategory.hom_ext
    · simp [SSet.ι₁, stdSimplex.δ_zero_eq_const]
    · simp [SSet.ι₁, SSet.comp_const]
  have hNeInr (g : (Δ[0] : SSet.{u + 1}) ⟶ Λ[2, 2]) :
      vL ≠ SSet.yonedaEquiv (g ≫
        LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u + 1}) Λ[2, 2]) := by
    rw [SSet.yonedaEquiv_comp]
    have hvL : vL = (LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u + 1})
        Λ[2, 2]).app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u + 1}))) := by
      dsimp only [vL]
      rw [← SSet.yonedaEquiv_comp, Category.id_comp]
    rw [hvL]
    exact simplicialJoinInl_ne_simplicialJoinInr_local (Δ[0] : SSet.{u + 1}) (Λ[2, 2] : SSet.{u + 1}) _ _
  apply SSet.yonedaEquiv.injective
  change SSet.yonedaEquiv (_ ≫ cospanConeProductIso.hom) = pairV 0 0
  rw [SSet.yonedaEquiv_comp]
  let z := cospanConeProductIso.hom.app (op ⦋0⦌) vL
  obtain ⟨a, ha⟩ := stdSimplex.obj₀Equiv.symm.surjective
    (SSet.yonedaEquiv (SSet.yonedaEquiv.symm z ≫ fst (Δ[1] : SSet.{u + 1}) Δ[1]))
  obtain ⟨b, hb⟩ := stdSimplex.obj₀Equiv.symm.surjective
    (SSet.yonedaEquiv (SSet.yonedaEquiv.symm z ≫ snd (Δ[1] : SSet.{u + 1}) Δ[1]))
  have hPair : z = pairV a b := by
    apply SSet.yonedaEquiv.symm.injective
    dsimp only [pairV]
    rw [Equiv.symm_apply_apply]
    apply CartesianMonoidalCategory.hom_ext
    · rw [CartesianMonoidalCategory.lift_fst]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const, ha]
    · rw [CartesianMonoidalCategory.lift_snd]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const, hb]
  fin_cases a <;> fin_cases b
  · exact hPair
  · change z = pairV 0 1 at hPair; exact (hNeInr _ (hInj (hPair.trans hHit01.symm))).elim
  · change z = pairV 1 0 at hPair; exact (hNeInr _ (hInj (hPair.trans hHit10.symm))).elim
  · change z = pairV 1 1 at hPair; exact (hNeInr _ (hInj (hPair.trans hHit11.symm))).elim

set_option backward.isDefEq.respectTransparency false in
private theorem pushoutSourceLeg_shapeIso :
    SSet.horn₂₀.ι₀₁ ≫ simplicialRightConeDiagram.app (Λ[2, 0] : SSet.{u + 1}) ≫
      pushoutSquareShapeIso.hom =
      CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u + 1}))
        (SSet.const (stdSimplex.obj₀Equiv.symm 0)) := by
  have hTri : stdSimplex.δ (2 : Fin 3) ≫
      LeanFormalizations.Quasicategories.spanCoconeTriangle (SSet.horn₂₀.ι₀₁ : (Δ[1] : SSet.{u + 1}) ⟶ Λ[2, 0]) =
      SSet.horn₂₀.ι₀₁ ≫ simplicialRightConeDiagram.app (Λ[2, 0] : SSet.{u + 1}) := by
    have hInl : stdSimplex.δ (2 : Fin 3) ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 1 0).inv =
        LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[1] : SSet.{u + 1}) Δ[0] := by
      rw [Iso.comp_inv_eq, LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
      change stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) =
        stdSimplex.map (AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌)
      congr 1; ext j; fin_cases j <;> rfl
    change stdSimplex.δ (2 : Fin 3) ≫
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 1 0).inv ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (SSet.horn₂₀.ι₀₁ ×ₘ 𝟙 Δ[0]) = _
    rw [← Category.assoc, hInl]
    exact LeanFormalizations.Quasicategories.simplicialJoinInl_naturality SSet.horn₂₀.ι₀₁ (𝟙 Δ[0])
  have hF : LeanFormalizations.Quasicategories.spanCoconeTriangle (SSet.horn₂₀.ι₀₁ : (Δ[1] : SSet.{u + 1}) ⟶ Λ[2, 0]) ≫
      LeanFormalizations.Quasicategories.fiberCofiberSquareShapeIso.inv =
      LeanFormalizations.Quasicategories.cospanConeTriangle SSet.horn₂₂.ι₀₂ := by
    rw [← LeanFormalizations.Quasicategories.fiberCofiberSquareShapeIso_first_triangle,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hShapeHom : pushoutSquareShapeIso.{u}.hom =
      LeanFormalizations.Quasicategories.fiberCofiberSquareShapeIso.inv ≫
        cospanConeProductIso.hom ≫ (β_ (Δ[1] : SSet.{u + 1}) Δ[1]).hom := rfl
  apply edge_eq_of_vertices_prod
  · -- Vertex 0: `δ 1 ≫ δ 2 = const 0`, maps to `inl` of `Δ[0] ⋆ Λ[2, 2]`, hence `(0, 0)`.
    have hV0 : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫
        LeanFormalizations.Quasicategories.cospanConeTriangle (SSet.horn₂₂.ι₀₂ : (Δ[1] : SSet.{u + 1}) ⟶ Λ[2, 2]) =
        LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u + 1}) Λ[2, 2] := by
      have h0 : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫
          (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 1).inv =
          LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[1] := by
        rw [← Category.assoc, Iso.comp_inv_eq,
          LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
        change stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫
          stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) =
          stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋1⦌)
        rw [← CategoryTheory.Functor.map_comp]; congr 1; ext j; rw [Fin.eq_zero j]; rfl
      change stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 1).inv ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ SSet.horn₂₂.ι₀₂) = _
      rw [← Category.assoc (stdSimplex.δ 2), ← Category.assoc (stdSimplex.δ 1), h0]
      exact (LeanFormalizations.Quasicategories.simplicialJoinInl_naturality (𝟙 Δ[0]) SSet.horn₂₂.ι₀₂).trans
        (Category.id_comp _)
    calc stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₀.ι₀₁ ≫
          simplicialRightConeDiagram.app (Λ[2, 0] : SSet.{u + 1}) ≫ pushoutSquareShapeIso.hom
        = (stdSimplex.δ (1 : Fin 2) ≫ (SSet.horn₂₀.ι₀₁ ≫
            simplicialRightConeDiagram.app (Λ[2, 0] : SSet.{u + 1}))) ≫
            pushoutSquareShapeIso.hom := by simp only [Category.assoc]
      _ = stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫
            (LeanFormalizations.Quasicategories.spanCoconeTriangle (SSet.horn₂₀.ι₀₁ : (Δ[1] : SSet.{u + 1}) ⟶ Λ[2, 0]) ≫
              LeanFormalizations.Quasicategories.fiberCofiberSquareShapeIso.inv) ≫
            cospanConeProductIso.hom ≫ (β_ (Δ[1] : SSet.{u + 1}) Δ[1]).hom := by
          rw [← hTri, hShapeHom]; repeat rw [Category.assoc]
      _ = (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫
            LeanFormalizations.Quasicategories.cospanConeTriangle (SSet.horn₂₂.ι₀₂ : (Δ[1] : SSet.{u + 1}) ⟶ Λ[2, 2])) ≫
            cospanConeProductIso.hom ≫ (β_ (Δ[1] : SSet.{u + 1}) Δ[1]).hom := by
          rw [hF]; simp only [Category.assoc]
      _ = (LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u + 1}) Λ[2, 2] ≫
            cospanConeProductIso.hom) ≫ (β_ (Δ[1] : SSet.{u + 1}) Δ[1]).hom := by
          rw [hV0, Category.assoc]
      _ = stdSimplex.δ (1 : Fin 2) ≫ CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u + 1}))
            (SSet.const (stdSimplex.obj₀Equiv.symm 0)) := by
          rw [cospanConeProductIso_inl]
          apply CartesianMonoidalCategory.hom_ext
          · simp [stdSimplex.δ_one_eq_const]
          · simp [SSet.comp_const]
  · -- Vertex 1: `δ 0 ≫ δ 2` maps to vertex 0 of `Λ[2, 2]` via `ι₀₂`, hence `(0, 1)`, swapped to `(1, 0)`.
    have hV1 : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫
        LeanFormalizations.Quasicategories.cospanConeTriangle (SSet.horn₂₂.ι₀₂ : (Δ[1] : SSet.{u + 1}) ⟶ Λ[2, 2]) =
        stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₀₂ ≫
          LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u + 1}) Λ[2, 2] := by
      have h1 : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫
          (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 1).inv =
          stdSimplex.δ (1 : Fin 2) ≫ LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[1] := by
        rw [← Category.assoc, Iso.comp_inv_eq, Category.assoc,
          LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
        change stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫
          stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) =
          stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫
          stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌)
        rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
        congr 1; ext j; rw [Fin.eq_zero j]; rfl
      change stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 1).inv ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ SSet.horn₂₂.ι₀₂) = _
      rw [← Category.assoc (stdSimplex.δ 2), ← Category.assoc (stdSimplex.δ 0), h1, Category.assoc]
      rw [LeanFormalizations.Quasicategories.simplicialJoinInr_naturality (𝟙 Δ[0]) SSet.horn₂₂.ι₀₂]
    calc stdSimplex.δ (0 : Fin 2) ≫ SSet.horn₂₀.ι₀₁ ≫
          simplicialRightConeDiagram.app (Λ[2, 0] : SSet.{u + 1}) ≫ pushoutSquareShapeIso.hom
        = (stdSimplex.δ (0 : Fin 2) ≫ (SSet.horn₂₀.ι₀₁ ≫
            simplicialRightConeDiagram.app (Λ[2, 0] : SSet.{u + 1}))) ≫
            pushoutSquareShapeIso.hom := by simp only [Category.assoc]
      _ = stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫
            (LeanFormalizations.Quasicategories.spanCoconeTriangle (SSet.horn₂₀.ι₀₁ : (Δ[1] : SSet.{u + 1}) ⟶ Λ[2, 0]) ≫
              LeanFormalizations.Quasicategories.fiberCofiberSquareShapeIso.inv) ≫
            cospanConeProductIso.hom ≫ (β_ (Δ[1] : SSet.{u + 1}) Δ[1]).hom := by
          rw [← hTri, hShapeHom]; repeat rw [Category.assoc]
      _ = (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫
            LeanFormalizations.Quasicategories.cospanConeTriangle (SSet.horn₂₂.ι₀₂ : (Δ[1] : SSet.{u + 1}) ⟶ Λ[2, 2])) ≫
            cospanConeProductIso.hom ≫ (β_ (Δ[1] : SSet.{u + 1}) Δ[1]).hom := by
          rw [hF]; simp only [Category.assoc]
      _ = stdSimplex.δ (1 : Fin 2) ≫ (SSet.horn₂₂.ι₀₂ ≫
            LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u + 1}) Λ[2, 2] ≫
            cospanConeProductIso.hom) ≫ (β_ (Δ[1] : SSet.{u + 1}) Δ[1]).hom := by
          rw [hV1]; simp only [Category.assoc]
      _ = stdSimplex.δ (0 : Fin 2) ≫ CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u + 1}))
            (SSet.const (stdSimplex.obj₀Equiv.symm 0)) := by
          rw [productSquareCospan_eq, productSquareCospan_first]
          apply CartesianMonoidalCategory.hom_ext
          · simp [SSet.ι₁, stdSimplex.δ_zero_eq_const, SSet.comp_const]
          · simp [SSet.ι₁, stdSimplex.δ_one_eq_const, SSet.comp_const]

set_option backward.isDefEq.respectTransparency false in
private theorem pushoutTargetLeg_shapeIso :
    pushoutTargetLeg.{u} ≫ pushoutSquareShapeIso.hom =
      CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u + 1}))
        (SSet.const (stdSimplex.obj₀Equiv.symm 1)) := by
  have hTri : stdSimplex.δ (0 : Fin 3) ≫
      LeanFormalizations.Quasicategories.spanCoconeTriangle (SSet.horn₂₀.ι₀₂ : (Δ[1] : SSet.{u + 1}) ⟶ Λ[2, 0]) =
      pushoutTargetLeg.{u} := by
    change stdSimplex.δ (0 : Fin 3) ≫
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 1 0).inv ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (SSet.horn₂₀.ι₀₂ ×ₘ 𝟙 Δ[0]) =
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 0).inv ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          ((stdSimplex.δ (0 : Fin 2) ≫ SSet.horn₂₀.ι₀₂) ×ₘ 𝟙 (Δ[0] : SSet.{u + 1}))
    have hNat := LeanFormalizations.Quasicategories.simplicialJoinStdIso_naturality.{u + 1}
      (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌)
    have hId0 : stdSimplex.map (𝟙 ⦋0⦌) = 𝟙 (Δ[0] : SSet.{u + 1}) :=
      CategoryTheory.Functor.map_id stdSimplex ⦋0⦌
    rw [hId0] at hNat
    have hNat' : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 1 0).hom =
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 0).hom ≫
          stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌)) :=
      hNat
    have hInv : stdSimplex.δ (0 : Fin 3) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 1 0).inv =
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 0).inv ≫
          LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
            (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) := by
      rw [Iso.comp_inv_eq, Category.assoc, hNat', Iso.inv_hom_id_assoc]
      change stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) =
        stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌))
      congr 1; ext j; fin_cases j <;> rfl
    rw [← Category.assoc, hInv, Category.assoc, ← CategoryTheory.Functor.map_comp]
    simp [prod_comp]
  have hF : LeanFormalizations.Quasicategories.spanCoconeTriangle (SSet.horn₂₀.ι₀₂ : (Δ[1] : SSet.{u + 1}) ⟶ Λ[2, 0]) ≫
      LeanFormalizations.Quasicategories.fiberCofiberSquareShapeIso.inv =
      LeanFormalizations.Quasicategories.cospanConeTriangle SSet.horn₂₂.ι₁₂ := by
    rw [← LeanFormalizations.Quasicategories.fiberCofiberSquareShapeIso_second_triangle,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hShapeHom : pushoutSquareShapeIso.{u}.hom =
      LeanFormalizations.Quasicategories.fiberCofiberSquareShapeIso.inv ≫
        cospanConeProductIso.hom ≫ (β_ (Δ[1] : SSet.{u + 1}) Δ[1]).hom := rfl
  apply edge_eq_of_vertices_prod
  · -- Vertex 0: `δ 1 ≫ δ 0` maps to vertex 1 of `Λ[2, 2]` via `ι₁₂`, hence `(1, 0)`, swapped to `(0, 1)`.
    have hV0 : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫
        LeanFormalizations.Quasicategories.cospanConeTriangle (SSet.horn₂₂.ι₁₂ : (Δ[1] : SSet.{u + 1}) ⟶ Λ[2, 2]) =
        stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₁₂ ≫
          LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u + 1}) Λ[2, 2] := by
      have h0 : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫
          (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 1).inv =
          stdSimplex.δ (1 : Fin 2) ≫ LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[1] := by
        rw [← Category.assoc, Iso.comp_inv_eq, Category.assoc,
          LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
        change stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫
          stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) =
          stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫
          stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌)
        rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
        congr 1; ext j; rw [Fin.eq_zero j]; rfl
      change stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 1).inv ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ SSet.horn₂₂.ι₁₂) = _
      rw [← Category.assoc (stdSimplex.δ 0), ← Category.assoc (stdSimplex.δ 1), h0, Category.assoc]
      rw [LeanFormalizations.Quasicategories.simplicialJoinInr_naturality (𝟙 Δ[0]) SSet.horn₂₂.ι₁₂]
    calc stdSimplex.δ (1 : Fin 2) ≫ pushoutTargetLeg.{u} ≫ pushoutSquareShapeIso.hom
        = stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫
            (LeanFormalizations.Quasicategories.spanCoconeTriangle (SSet.horn₂₀.ι₀₂ : (Δ[1] : SSet.{u + 1}) ⟶ Λ[2, 0]) ≫
              LeanFormalizations.Quasicategories.fiberCofiberSquareShapeIso.inv) ≫
            cospanConeProductIso.hom ≫ (β_ (Δ[1] : SSet.{u + 1}) Δ[1]).hom := by
          rw [← hTri, hShapeHom]; repeat rw [Category.assoc]
      _ = (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫
            LeanFormalizations.Quasicategories.cospanConeTriangle (SSet.horn₂₂.ι₁₂ : (Δ[1] : SSet.{u + 1}) ⟶ Λ[2, 2])) ≫
            cospanConeProductIso.hom ≫ (β_ (Δ[1] : SSet.{u + 1}) Δ[1]).hom := by
          rw [hF]; simp only [Category.assoc]
      _ = stdSimplex.δ (1 : Fin 2) ≫ (SSet.horn₂₂.ι₁₂ ≫
            LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u + 1}) Λ[2, 2] ≫
            cospanConeProductIso.hom) ≫ (β_ (Δ[1] : SSet.{u + 1}) Δ[1]).hom := by
          rw [hV0]; simp only [Category.assoc]
      _ = stdSimplex.δ (1 : Fin 2) ≫ CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u + 1}))
            (SSet.const (stdSimplex.obj₀Equiv.symm 1)) := by
          rw [productSquareCospan_eq, productSquareCospan_second]
          apply CartesianMonoidalCategory.hom_ext
          · simp [stdSimplex.δ_one_eq_const, SSet.comp_const]
          · simp [SSet.comp_const]
  · -- Vertex 1: `δ 0 ≫ δ 0` maps to vertex 2 of `Λ[2, 2]` via `ι₁₂`, hence `(1, 1)`, swapped to `(1, 1)`.
    have hV1 : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫
        LeanFormalizations.Quasicategories.cospanConeTriangle (SSet.horn₂₂.ι₁₂ : (Δ[1] : SSet.{u + 1}) ⟶ Λ[2, 2]) =
        stdSimplex.δ (0 : Fin 2) ≫ SSet.horn₂₂.ι₁₂ ≫
          LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u + 1}) Λ[2, 2] := by
      have h1 : (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3)) ≫
          (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 1).inv =
          stdSimplex.δ (0 : Fin 2) ≫ LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[1] := by
        rw [Iso.comp_inv_eq, Category.assoc,
          LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
        change stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫
          stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) =
          stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫
          stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌)
        rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
        congr 1; ext j; rw [Fin.eq_zero j]; rfl
      change stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 1).inv ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ SSet.horn₂₂.ι₁₂) = _
      rw [← Category.assoc (stdSimplex.δ (0 : Fin 2)), ← Category.assoc (_ ≫ _), h1, Category.assoc]
      rw [LeanFormalizations.Quasicategories.simplicialJoinInr_naturality (𝟙 Δ[0]) SSet.horn₂₂.ι₁₂]
    calc stdSimplex.δ (0 : Fin 2) ≫ pushoutTargetLeg.{u} ≫ pushoutSquareShapeIso.hom
        = stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫
            (LeanFormalizations.Quasicategories.spanCoconeTriangle (SSet.horn₂₀.ι₀₂ : (Δ[1] : SSet.{u + 1}) ⟶ Λ[2, 0]) ≫
              LeanFormalizations.Quasicategories.fiberCofiberSquareShapeIso.inv) ≫
            cospanConeProductIso.hom ≫ (β_ (Δ[1] : SSet.{u + 1}) Δ[1]).hom := by
          rw [← hTri, hShapeHom]; repeat rw [Category.assoc]
      _ = (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫
            LeanFormalizations.Quasicategories.cospanConeTriangle (SSet.horn₂₂.ι₁₂ : (Δ[1] : SSet.{u + 1}) ⟶ Λ[2, 2])) ≫
            cospanConeProductIso.hom ≫ (β_ (Δ[1] : SSet.{u + 1}) Δ[1]).hom := by
          rw [hF]; simp only [Category.assoc]
      _ = stdSimplex.δ (0 : Fin 2) ≫ (SSet.horn₂₂.ι₁₂ ≫
            LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u + 1}) Λ[2, 2] ≫
            cospanConeProductIso.hom) ≫ (β_ (Δ[1] : SSet.{u + 1}) Δ[1]).hom := by
          rw [hV1]; simp only [Category.assoc]
      _ = stdSimplex.δ (0 : Fin 2) ≫ CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u + 1}))
            (SSet.const (stdSimplex.obj₀Equiv.symm 1)) := by
          rw [productSquareCospan_eq, productSquareCospan_second]
          apply CartesianMonoidalCategory.hom_ext
          · simp [stdSimplex.δ_zero_eq_const, SSet.comp_const]
          · simp [SSet.comp_const]

/-- For any pushout cocone `q : simplicialRightCone Λ[2, 0] ⟶ C`, the edge `F = curry (pushoutSquareShapeIso.inv ≫ q)`
satisfies `arrowCoherentPushoutSquare F = q`, `F(0) = ι₀₁ ≫ base(q)`, and `F(1) = pushoutTargetLeg ≫ q`. -/
private theorem arrowOfPushoutCocone_spec {C : SSet.{u + 1}}
    (q : simplicialRightCone (Λ[2, 0] : SSet.{u + 1}) ⟶ C) :
    let F : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj C :=
      curry (pushoutSquareShapeIso.inv ≫ q)
    arrowCoherentPushoutSquare F = q ∧
    edgeOfArrowVertex (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) =
      SSet.horn₂₀.ι₀₁ ≫ simplicialRightConeDiagram.app (Λ[2, 0] : SSet.{u + 1}) ≫ q ∧
    edgeOfArrowVertex (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) =
      pushoutTargetLeg.{u} ≫ q := by
  intro F
  refine ⟨?_, ?_, ?_⟩
  · rw [arrowCoherentPushoutSquare_eq_shapeIso, uncurry_curry, Iso.hom_inv_id_assoc]
  · have hV : SSet.yonedaEquiv.symm (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) =
        stdSimplex.δ (1 : Fin 2) ≫ F := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, stdSimplex.δ_one_eq_const,
        SSet.yonedaEquiv_const]
    change CartesianMonoidalCategory.lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
      uncurry (SSet.yonedaEquiv.symm (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) = _
    rw [hV, uncurry_natural_left, uncurry_curry, ← Category.assoc]
    have hL : CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u + 1})) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
        ((Δ[1] : SSet.{u + 1}) ◁ stdSimplex.δ (1 : Fin 2)) =
        CartesianMonoidalCategory.lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp [stdSimplex.δ_one_eq_const, SSet.comp_const]
    rw [← Category.assoc, hL, ← pushoutSourceLeg_shapeIso]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  · have hV : SSet.yonedaEquiv.symm (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) =
        stdSimplex.δ (0 : Fin 2) ≫ F := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, stdSimplex.δ_zero_eq_const,
        SSet.yonedaEquiv_const]
    change CartesianMonoidalCategory.lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
      uncurry (SSet.yonedaEquiv.symm (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) = _
    rw [hV, uncurry_natural_left, uncurry_curry, ← Category.assoc]
    have hL : CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u + 1})) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
        ((Δ[1] : SSet.{u + 1}) ◁ stdSimplex.δ (0 : Fin 2)) =
        CartesianMonoidalCategory.lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp [stdSimplex.δ_zero_eq_const, SSet.comp_const]
    rw [← Category.assoc, hL, ← pushoutTargetLeg_shapeIso]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Pushout stability of `S''`. -/
private theorem indSaturatedClass_pushout {C : SSet.{u + 1}} [C.Quasicategory]
    {κ : Cardinal.{u}} (hκ₀ : Cardinal.aleph0 < κ)
    (hLoc : IsLocallySmallQuasicategory.{u, u + 1} C)
    (hColim : PresheafAmbient.AdmitsSmallColimits.{u, u + 1} C)
    (hAcc : IsKappaAccessibleQuasicategory.{u + 1, u, u} C κ)
    {S : Set ((Δ[1] : SSet.{u + 1}) ⟶ C)} (hS : LocalEquivalences.IsStronglySaturated.{u + 1, u} S)
    {s : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj C}
    (hsCol : IsColimitDiagram (arrowCoherentPushoutSquare s))
    (hs0 : edgeOfArrowVertex (s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) ∈ indSaturatedClass S κ) :
    edgeOfArrowVertex (s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) ∈ indSaturatedClass S κ := by
  let K := (Λ[2, 0] : SSet.{u + 1})
  let E_K := (ihom K).obj C
  let E₁ := (ihom (Δ[1] : SSet.{u + 1})).obj C
  let : E_K.Quasicategory := quasicategory_ihom _ _
  let : E₁.Quasicategory := quasicategory_ihom _ _
  let : FunctorToTypes.Small.{u} K := fun d ↦ by
    let : Finite (K.obj d) := Subtype.finite
    infer_instance
  let : FunctorToTypes.Small.{u} (Δ[1] : SSet.{u + 1}) := fun d ↦ by
    let : Finite ((Δ[1] : SSet.{u + 1}).obj d) :=
      Finite.of_injective _ SSet.stdSimplex.objEquiv.injective
    infer_instance
  have hEKColim : PresheafAmbient.AdmitsSmallColimits.{u, u + 1} E_K :=
    admitsSmallColimits_functor_local hColim
  have hE₁Colim : PresheafAmbient.AdmitsSmallColimits.{u, u + 1} E₁ :=
    admitsSmallColimits_functor_local hColim
  have hE₁Aleph0 : HasSmallKappaFilteredColimits.{u + 1, 0, u} E₁ Cardinal.aleph0 :=
    ⟨inferInstance, Cardinal.isRegular_aleph0, fun _ p ↦ hE₁Colim p⟩
  -- Build a pushout-cocone functor `PushCone : Fun(Λ[2, 0], C) ⟶ Fun(Λ[2, 0]▷, C)` preserving small colimits.
  obtain ⟨sec, hsec⟩ := exists_colimitDiagramSection_of_colimits (K := K) (X := C)
    (fun d ↦ hColim d)
  obtain ⟨PushCone, hPushConeDef⟩ :
      ∃ F : E_K ⟶ (ihom (simplicialRightCone K)).obj C, F = sec ≫ (colimitDiagrams K C).ι :=
    ⟨sec ≫ (colimitDiagrams K C).ι, rfl⟩
  obtain ⟨PushEdge, hPushEdgeDef⟩ :
      ∃ F : E_K ⟶ E₁, F = PushCone ≫ (pre pushoutTargetLeg.{u}).app C :=
    ⟨PushCone ≫ (pre pushoutTargetLeg.{u}).app C, rfl⟩
  obtain ⟨leg0Map, hLeg0Map⟩ :
      ∃ F : E_K ⟶ E₁, F = (pre (SSet.horn₂₀.ι₀₁ : (Δ[1] : SSet.{u + 1}) ⟶ K)).app C :=
    ⟨(pre (SSet.horn₂₀.ι₀₁ : (Δ[1] : SSet.{u + 1}) ⟶ K)).app C, rfl⟩
  have hPushConeBase : PushCone ≫ (pre (simplicialRightConeDiagram.app K)).app C = 𝟙 E_K := by
    rw [hPushConeDef]
    change sec ≫ (colimitDiagrams K C).ι ≫ (pre (simplicialJoinInl K Δ[0])).app C = 𝟙 E_K
    rw [← FunctorFilteredColimits.colimitDiagramRestriction_eq]
    exact hsec
  have hPushConeVertex (p : K ⟶ C) :
      let q := (functionSpaceVertexEquiv (simplicialRightCone K) C).symm
        (PushCone.app (op ⦋0⦌) (functionSpaceVertexEquiv K C p))
      simplicialRightConeDiagram.app K ≫ q = p ∧ IsColimitDiagram q := by
    have hV := colimitFunctorFromSection_vertex hsec (functionSpaceVertexEquiv K C p)
    have hEqBase : functorSimplicialSetVertexEquiv K C (functionSpaceVertexEquiv K C p) = p := by
      rw [← functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
        Equiv.apply_symm_apply]
    have hEqCone : functorSimplicialSetVertexEquiv (simplicialJoin K Δ[0]) C
          (sec.app (op ⦋0⦌) (functionSpaceVertexEquiv K C p)).val =
        (functionSpaceVertexEquiv (simplicialRightCone K) C).symm
          (PushCone.app (op ⦋0⦌) (functionSpaceVertexEquiv K C p)) := by
      apply (functionSpaceVertexEquiv (simplicialRightCone K) C).injective
      rw [Equiv.apply_symm_apply, hPushConeDef]
      change functionSpaceVertexEquiv (simplicialJoin K Δ[0]) C _ = _
      rw [← functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
        Equiv.symm_apply_apply]
      rfl
    rw [hEqCone, hEqBase] at hV
    exact ⟨hV.1, hV.2.1⟩
  have hPushConePreserves {L : SSet.{u + 1}} [FunctorToTypes.Small.{u} L]
      (q : simplicialRightCone L ⟶ E_K) (hq : IsColimitDiagram q) :
      IsColimitDiagram (q ≫ PushCone) := by
    -- Pointwise at every vertex of `simplicialRightCone K`!
    apply (isColimitDiagram_functorSimplicialSet_iff (q ≫ PushCone)
      (fun v ↦ hColim ((simplicialRightConeDiagram.app L ≫ q ≫ PushCone) ≫ evalAtVertex v C))).2
    intro v
    have hAllK := (isColimitDiagram_functorSimplicialSet_iff q
      (fun k ↦ hColim ((simplicialRightConeDiagram.app L ≫ q) ≫ evalAtVertex k C))).1 hq
    -- Every vertex of `simplicialRightCone K` is either in the base `K` or is the cone point.
    let P : simplicialRightCone L ⊗ simplicialRightCone K ⟶ C :=
      (β_ (simplicialRightCone L) (simplicialRightCone K)).hom ≫ uncurry (q ≫ PushCone)
    have hP1 (x : (simplicialRightCone L) _⦋0⦌) :
        IsColimitDiagram (CartesianMonoidalCategory.lift (SSet.const x) (𝟙 (simplicialRightCone K)) ≫ P) := by
      have hEq : CartesianMonoidalCategory.lift (SSet.const x) (𝟙 (simplicialRightCone K)) ≫ P =
          (functionSpaceVertexEquiv (simplicialRightCone K) C).symm
            (PushCone.app (op ⦋0⦌) (q.app (op ⦋0⦌) x)) := by
        dsimp only [P]
        rw [← Category.assoc, CartesianMonoidalCategory.lift_braiding_hom]
        change _ = CartesianMonoidalCategory.lift (𝟙 (simplicialRightCone K))
          (stdSimplex.isTerminalObj₀.from _) ≫
            uncurry (SSet.yonedaEquiv.symm ((q ≫ PushCone).app (op ⦋0⦌) x))
        have hX : SSet.yonedaEquiv.symm ((q ≫ PushCone).app (op ⦋0⦌) x) =
            SSet.const x ≫ (q ≫ PushCone) := by
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
        rw [hX, uncurry_natural_left (SSet.const x) (q ≫ PushCone), ← Category.assoc]
        refine congrArg (· ≫ uncurry (q ≫ PushCone)) ?_
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · simp [SSet.comp_const]
      rw [hEq]
      have hV := hPushConeVertex ((functionSpaceVertexEquiv K C).symm (q.app (op ⦋0⦌) x))
      rw [Equiv.apply_symm_apply] at hV
      exact hV.2
    have hP2 (k : K _⦋0⦌) :
        IsColimitDiagram (CartesianMonoidalCategory.lift (𝟙 (simplicialRightCone L))
          (SSet.const (rightConeBaseVertex k)) ≫ P) := by
      have hEq : CartesianMonoidalCategory.lift (𝟙 (simplicialRightCone L))
          (SSet.const (rightConeBaseVertex k)) ≫ P = q ≫ evalAtVertex k C := by
        dsimp only [P]
        rw [← Category.assoc, CartesianMonoidalCategory.lift_braiding_hom,
          ← comp_evalAtVertex (rightConeBaseVertex k) (q ≫ PushCone), Category.assoc]
        congr 1
        have hEv : PushCone ≫ evalAtVertex (rightConeBaseVertex k) C = evalAtVertex k C := by
          have h1 : (pre (simplicialRightConeDiagram.app K)).app C ≫ evalAtVertex k C =
              evalAtVertex (rightConeBaseVertex k) C := by
            apply SSet.hom_ext; rintro ⟨d⟩
            induction d using SimplexCategory.rec with | _ n =>
            apply ConcreteCategory.hom_ext; intro x
            apply SSet.yonedaEquiv.symm.injective
            have hL := comp_evalAtVertex k (SSet.yonedaEquiv.symm x ≫ (pre (simplicialRightConeDiagram.app K)).app C)
            have hR := comp_evalAtVertex (rightConeBaseVertex k) (SSet.yonedaEquiv.symm x)
            rw [Category.assoc] at hL
            have hY1 : SSet.yonedaEquiv.symm (((pre (simplicialRightConeDiagram.app K)).app C ≫
                evalAtVertex k C).app (op ⦋n⦌) x) =
                SSet.yonedaEquiv.symm x ≫ (pre (simplicialRightConeDiagram.app K)).app C ≫ evalAtVertex k C := by
              apply SSet.yonedaEquiv.injective
              rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
            have hY2 : SSet.yonedaEquiv.symm ((evalAtVertex (rightConeBaseVertex k) C).app (op ⦋n⦌) x) =
                SSet.yonedaEquiv.symm x ≫ evalAtVertex (rightConeBaseVertex k) C := by
              apply SSet.yonedaEquiv.injective
              rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
            rw [hY1, hY2, hL, hR, uncurry_pre_app, ← Category.assoc,
              CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]; rfl
          rw [← h1, ← Category.assoc, hPushConeBase, Category.id_comp]
        exact hEv
      rw [hEq]
      exact hAllK k
    have hApexCol := isColimitDiagram_productRightCones P hP1 hP2
    -- Every vertex of `simplicialRightCone K` is either `rightConeBaseVertex k` or the cone point!
    have hVCase : (∃ k : K _⦋0⦌, v = rightConeBaseVertex k) ∨
        v = SSet.yonedaEquiv (simplicialRightConePoint.app K) := by
      rcases simplicialJoin_vertex_mem_range K (Δ[0] : SSet.{u + 1}) v with ⟨k, rfl⟩ | ⟨u0, rfl⟩
      · exact Or.inl ⟨k, rfl⟩
      · right
        have hu0 : u0 = stdSimplex.obj₀Equiv.symm 0 := by
          apply stdSimplex.obj₀Equiv.injective; rw [Equiv.apply_symm_apply]; exact Fin.eq_zero _
        rw [hu0]
        change (simplicialJoinInr K (Δ[0] : SSet.{u + 1})).app (op ⦋0⦌) _ =
          (simplicialJoinInr K (Δ[0] : SSet.{u + 1})).app (op ⦋0⦌) _
        congr 1; apply SSet.stdSimplex.ext; intro j; rw [Fin.eq_zero j]; rfl
    rcases hVCase with ⟨k, rfl⟩ | rfl
    · have hEq : (q ≫ PushCone) ≫ evalAtVertex (rightConeBaseVertex k) C =
          CartesianMonoidalCategory.lift (𝟙 (simplicialRightCone L))
            (SSet.const (rightConeBaseVertex k)) ≫ P := by
        dsimp only [P]
        rw [← Category.assoc, CartesianMonoidalCategory.lift_braiding_hom,
          ← comp_evalAtVertex (rightConeBaseVertex k) (q ≫ PushCone)]
      rw [hEq]; exact hP2 k
    · have hEq : (q ≫ PushCone) ≫ evalAtVertex (SSet.yonedaEquiv (simplicialRightConePoint.app K)) C =
          CartesianMonoidalCategory.lift (𝟙 (simplicialRightCone L))
            (SSet.const (SSet.yonedaEquiv (simplicialRightConePoint.app K))) ≫ P := by
        dsimp only [P]
        rw [← Category.assoc, CartesianMonoidalCategory.lift_braiding_hom,
          ← comp_evalAtVertex (SSet.yonedaEquiv (simplicialRightConePoint.app K)) (q ≫ PushCone)]
      rw [hEq]; exact hApexCol
  have hPushEdgePreserves {L : SSet.{u + 1}} [FunctorToTypes.Small.{u} L]
      (q : simplicialRightCone L ⟶ E_K) (hq : IsColimitDiagram q) :
      IsColimitDiagram (q ≫ PushEdge) := by
    rw [hPushEdgeDef, ← Category.assoc]
    apply (isColimitDiagram_functorSimplicialSet_iff _
      (fun v ↦ hColim ((simplicialRightConeDiagram.app L ≫ _) ≫ evalAtVertex v C))).2
    intro v
    have hAll := (isColimitDiagram_functorSimplicialSet_iff (q ≫ PushCone)
      (fun w ↦ hColim ((simplicialRightConeDiagram.app L ≫ q ≫ PushCone) ≫ evalAtVertex w C))).1
      (hPushConePreserves q hq)
    have hEv : (pre pushoutTargetLeg.{u}).app C ≫ evalAtVertex v C =
        evalAtVertex (pushoutTargetLeg.{u}.app (op ⦋0⦌) v) C := by
      apply SSet.hom_ext; rintro ⟨d⟩
      induction d using SimplexCategory.rec with | _ n =>
      apply ConcreteCategory.hom_ext; intro x
      apply SSet.yonedaEquiv.symm.injective
      have hL := comp_evalAtVertex v (SSet.yonedaEquiv.symm x ≫ (pre pushoutTargetLeg.{u}).app C)
      have hR := comp_evalAtVertex (pushoutTargetLeg.{u}.app (op ⦋0⦌) v) (SSet.yonedaEquiv.symm x)
      rw [Category.assoc] at hL
      have hY1 : SSet.yonedaEquiv.symm (((pre pushoutTargetLeg.{u}).app C ≫ evalAtVertex v C).app
          (op ⦋n⦌) x) =
          SSet.yonedaEquiv.symm x ≫ (pre pushoutTargetLeg.{u}).app C ≫ evalAtVertex v C := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      have hY2 : SSet.yonedaEquiv.symm ((evalAtVertex (pushoutTargetLeg.{u}.app (op ⦋0⦌) v) C).app
          (op ⦋n⦌) x) =
          SSet.yonedaEquiv.symm x ≫ evalAtVertex (pushoutTargetLeg.{u}.app (op ⦋0⦌) v) C := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rw [hY1, hY2, hL, hR, uncurry_pre_app, ← Category.assoc,
        CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
    rw [Category.assoc, hEv]
    exact hAll _
  -- Step 1: Restrict `arrowCoherentPushoutSquare s` to its base span `p₀ : Λ[2, 0] ⟶ C`.
  let q₀ : simplicialRightCone K ⟶ C := arrowCoherentPushoutSquare s
  let p₀ : K ⟶ C := simplicialRightConeDiagram.app K ≫ q₀
  have hp₀Leg0 : SSet.horn₂₀.ι₀₁ ≫ p₀ =
      edgeOfArrowVertex (s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) := by
    have hSpec := arrowOfPushoutCocone_spec q₀
    have hEqF : curry (pushoutSquareShapeIso.inv ≫ q₀) = s := by
      dsimp only [q₀]
      rw [arrowCoherentPushoutSquare_eq_shapeIso, Iso.inv_hom_id_assoc, curry_uncurry]
    rw [hEqF] at hSpec
    exact hSpec.2.1.symm
  have hq₀Leg1 : pushoutTargetLeg.{u} ≫ q₀ =
      edgeOfArrowVertex (s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) := by
    have hSpec := arrowOfPushoutCocone_spec q₀
    have hEqF : curry (pushoutSquareShapeIso.inv ≫ q₀) = s := by
      dsimp only [q₀]
      rw [arrowCoherentPushoutSquare_eq_shapeIso, Iso.inv_hom_id_assoc, curry_uncurry]
    rw [hEqF] at hSpec
    exact hSpec.2.2.symm
  -- Step 2: Micro-lemma B on `Λ[2, 0]` gives a `u`-small `κ`-filtered poset presentation `cA` of `p₀`.
  obtain ⟨A, hPA, hAFilt, qA, cA, hcABase, hcACol, ⟨eA⟩, hAComp⟩ :=
    exists_compact_poset_presentation_of_poset
      categoricalEquivalences_posetLeftKanMap_span hornTwoZeroIsoNerveSpan hLoc hColim hAcc p₀
  let : PartialOrder A := hPA
  -- Step 3: Poset presentation of `s(0)` in `P_S`.
  obtain ⟨A', hPA', hA'Filt, d', c', hc'Base, hc'Col, ⟨e'⟩⟩ :=
    indSaturatedClass_exists_poset_presentation hAcc.1.isRegular hs0
  let : PartialOrder A' := hPA'
  have hLeg0Vertex (p : K ⟶ C) :
      edgeOfArrowVertex (leg0Map.app (op ⦋0⦌) (functionSpaceVertexEquiv K C p)) =
        SSet.horn₂₀.ι₀₁ ≫ p := by
    have h1 : SSet.yonedaEquiv.symm (leg0Map.app (op ⦋0⦌) (functionSpaceVertexEquiv K C p)) =
        SSet.yonedaEquiv.symm (functionSpaceVertexEquiv K C p) ≫ leg0Map := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    change CartesianMonoidalCategory.lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
      uncurry (SSet.yonedaEquiv.symm (leg0Map.app (op ⦋0⦌) (functionSpaceVertexEquiv K C p))) = _
    rw [h1, hLeg0Map, uncurry_pre_app, ← Category.assoc]
    have hU : uncurry (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv K C p)) =
        fst K Δ[0] ≫ p := by
      change uncurry (curry (fst K Δ[0] ≫ p)) = _; exact uncurry_curry _
    rw [hU, ← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight,
      CartesianMonoidalCategory.lift_fst, Category.id_comp]
  have hLeg0Colim {L : SSet.{u + 1}} [FunctorToTypes.Small.{u} L]
      (q : simplicialRightCone L ⟶ E_K) (hq : IsColimitDiagram q) :
      IsColimitDiagram (q ≫ leg0Map) := by
    apply (isColimitDiagram_functorSimplicialSet_iff (q ≫ leg0Map)
      (fun v ↦ hColim ((simplicialRightConeDiagram.app L ≫ q ≫ leg0Map) ≫ evalAtVertex v C))).2
    intro v
    have hAll := (isColimitDiagram_functorSimplicialSet_iff q
      (fun w ↦ hColim ((simplicialRightConeDiagram.app L ≫ q) ≫ evalAtVertex w C))).1 hq
    have hComp : leg0Map ≫ evalAtVertex v C = evalAtVertex (SSet.horn₂₀.ι₀₁.app (op ⦋0⦌) v) C := by
      apply SSet.hom_ext; rintro ⟨d⟩
      induction d using SimplexCategory.rec with | _ n =>
      apply ConcreteCategory.hom_ext; intro x
      apply SSet.yonedaEquiv.symm.injective
      have hL := comp_evalAtVertex v (SSet.yonedaEquiv.symm x ≫ leg0Map)
      have hR := comp_evalAtVertex (SSet.horn₂₀.ι₀₁.app (op ⦋0⦌) v) (SSet.yonedaEquiv.symm x)
      rw [Category.assoc] at hL
      have hY1 : SSet.yonedaEquiv.symm ((leg0Map ≫ evalAtVertex v C).app (op ⦋n⦌) x) =
          SSet.yonedaEquiv.symm x ≫ leg0Map ≫ evalAtVertex v C := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      have hY2 : SSet.yonedaEquiv.symm ((evalAtVertex (SSet.horn₂₀.ι₀₁.app (op ⦋0⦌) v) C).app (op ⦋n⦌) x) =
          SSet.yonedaEquiv.symm x ≫ evalAtVertex (SSet.horn₂₀.ι₀₁.app (op ⦋0⦌) v) C := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rw [hY1, hY2, hL, hR, hLeg0Map, uncurry_pre_app, ← Category.assoc,
        CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
    rw [Category.assoc, hComp]
    exact hAll _
  -- Lift `qA ≫ leg0Map` and `d'` into `kappaCompactObjects E₁ κ`.
  have hCompLeg0 : SSet.Subcomplex.range (qA ≫ leg0Map) ≤ kappaCompactObjects.{u + 1, u, u} E₁ κ := by
    rintro d _ ⟨x, rfl⟩
    apply (mem_kappaCompactObjects_obj _).2
    intro v
    have hNat := ConcreteCategory.congr_hom ((qA ≫ leg0Map).naturality v.op) x
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hNat
    change IsKappaCompactObject.{u + 1, u, u} κ (E₁.map v.op ((qA ≫ leg0Map).app d x))
    rw [← hNat]
    obtain ⟨a, ha⟩ := nerveEquiv.symm.surjective ((nerve (ULift.{u + 1} A)).map v.op x)
    let a0 : (nerve (ULift.{u + 1} A)) _⦋0⦌ := nerveEquiv.symm a
    have ha0 : a0 = (nerve (ULift.{u + 1} A)).map v.op x := ha
    rw [← ha0]
    apply isKappaCompactObject_arrow_of_endpoints
    · have h1 := comp_evalAtVertex (stdSimplex.obj₀Equiv.symm 0)
        (SSet.yonedaEquiv.symm ((qA ≫ leg0Map).app (op ⦋0⦌) a0))
      have h2 := congrArg SSet.yonedaEquiv h1
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h2
      have h3 := comp_evalAtVertex (SSet.horn₂₀.ι₀₁.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
        (SSet.yonedaEquiv.symm (qA.app (op ⦋0⦌) a0))
      have h4 := congrArg SSet.yonedaEquiv h3
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h4
      have hEq : (arrowEndpoint C 0).app (op ⦋0⦌) ((qA ≫ leg0Map).app (op ⦋0⦌) a0) =
          (evalAtVertex (SSet.horn₂₀.ι₀₁.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) C).app (op ⦋0⦌)
            (qA.app (op ⦋0⦌) a0) := by
        refine h2.trans (Eq.trans ?_ h4.symm)
        congr 1
        have hF : SSet.yonedaEquiv.symm ((qA ≫ leg0Map).app (op ⦋0⦌) a0) =
            SSet.yonedaEquiv.symm (qA.app (op ⦋0⦌) a0) ≫ leg0Map := by
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
          exact rfl
        rw [hF, hLeg0Map, uncurry_pre_app, ← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight,
          SSet.const_comp]
      exact Eq.mp (congrArg (IsKappaCompactObject.{u + 1, u, u} κ) hEq.symm) (hAComp a.down _)
    · have h1 := comp_evalAtVertex (stdSimplex.obj₀Equiv.symm 1)
        (SSet.yonedaEquiv.symm ((qA ≫ leg0Map).app (op ⦋0⦌) a0))
      have h2 := congrArg SSet.yonedaEquiv h1
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h2
      have h3 := comp_evalAtVertex (SSet.horn₂₀.ι₀₁.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))
        (SSet.yonedaEquiv.symm (qA.app (op ⦋0⦌) a0))
      have h4 := congrArg SSet.yonedaEquiv h3
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h4
      have hEq : (arrowEndpoint C 1).app (op ⦋0⦌) ((qA ≫ leg0Map).app (op ⦋0⦌) a0) =
          (evalAtVertex (SSet.horn₂₀.ι₀₁.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) C).app (op ⦋0⦌)
            (qA.app (op ⦋0⦌) a0) := by
        refine h2.trans (Eq.trans ?_ h4.symm)
        congr 1
        have hF : SSet.yonedaEquiv.symm ((qA ≫ leg0Map).app (op ⦋0⦌) a0) =
            SSet.yonedaEquiv.symm (qA.app (op ⦋0⦌) a0) ≫ leg0Map := by
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
          exact rfl
        rw [hF, hLeg0Map, uncurry_pre_app, ← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight,
          SSet.const_comp]
      exact Eq.mp (congrArg (IsKappaCompactObject.{u + 1, u, u} κ) hEq.symm) (hAComp a.down _)
  have hPSleK : fullSubcategory E₁ (compactSaturatedProperty S κ) ≤
      kappaCompactObjects.{u + 1, u, u} E₁ κ := by
    intro d x hx
    apply (mem_kappaCompactObjects_obj _).2
    intro v
    exact isKappaCompactObject_of_compactSaturatedProperty
      ((mem_fullSubcategory_obj (compactSaturatedProperty S κ) x).1 hx v)
  let pLeg0 : nerve (ULift.{u + 1} A) ⟶ (kappaCompactObjects.{u + 1, u, u} E₁ κ : SSet.{u + 1}) :=
    SSet.Subcomplex.lift (qA ≫ leg0Map) hCompLeg0
  let p' : nerve (ULift.{u + 1} A') ⟶ (kappaCompactObjects.{u + 1, u, u} E₁ κ : SSet.{u + 1}) :=
    d' ≫ SSet.Subcomplex.homOfLE hPSleK
  -- Step 4: Every `κ`-small subset `S₀ ⊆ A` enlarges to a `κ`-small `T₀ ⊆ A` whose colimit span
  -- has its `ι₀₁`-leg in `S` (by HTT Lemma 5.5.4.13).
  have hGoodSuperset (S₀ : Set A) (hS₀ : HasCardinalLT S₀ κ) :
      ∃ T₀ : Set A, S₀ ⊆ T₀ ∧ HasCardinalLT T₀ κ ∧
        ∀ q : simplicialRightCone (nerve (ULift.{u + 1} T₀)) ⟶ E_K,
          simplicialRightConeDiagram.app _ ≫ q =
            (subposetNerveIsoLocal T₀).hom ≫ (subposetNerveSubcomplexLocal T₀).ι ≫ qA →
          IsColimitDiagram q →
          edgeOfArrowVertex (leg0Map.app (op ⦋0⦌) (colimitConeApex q)) ∈ S := by
    let S₀' : Set (ULift.{u + 1} A) := ULift.down ⁻¹' S₀
    have hS₀' : HasCardinalLT S₀' κ :=
      (hasCardinalLT_iff_of_equiv
        ⟨fun x : S₀ ↦ (⟨ULift.up x.1, x.2⟩ : S₀'), fun x : S₀' ↦ ⟨x.1.down, x.2⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩ κ).1 hS₀
    have hApexIso : Nonempty (SSet.HomotopyCategory.mk (colimitConeApex (cA ≫ leg0Map)) ≅
        SSet.HomotopyCategory.mk (colimitConeApex c')) := by
      have hAp : colimitConeApex (cA ≫ leg0Map) = leg0Map.app (op ⦋0⦌) (colimitConeApex cA) := by
        change SSet.yonedaEquiv (simplicialRightConePoint.app _ ≫ cA ≫ leg0Map) = _
        rw [← Category.assoc, SSet.yonedaEquiv_comp]; rfl
      have hP0 : leg0Map.app (op ⦋0⦌) (functionSpaceVertexEquiv K C p₀) =
          arrowVertex (edgeOfArrowVertex (s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) := by
        rw [← hp₀Leg0, ← hLeg0Vertex p₀, arrowVertex_edgeOfArrowVertex]
      rw [hAp]
      refine ⟨?_ ≪≫ e'.symm⟩
      rw [← hP0, ← SSet.mapHomotopyCategory_obj_mk, ← SSet.mapHomotopyCategory_obj_mk]
      exact (SSet.mapHomotopyCategory leg0Map).mapIso eA
    let : Small.{u} (ULift.{u + 1} A) :=
      small_of_surjective (f := ULift.up) (fun x ↦ ⟨x.down, rfl⟩)
    let : Small.{u} (ULift.{u + 1} A') :=
      small_of_surjective (f := ULift.up) (fun x ↦ ⟨x.down, rfl⟩)
    obtain ⟨T₀', T₁', hST₀, _, hT₀Card, _, _, _, _, ⟨d₁, hd₁Base, hd₁Col⟩, hIsoT⟩ :=
      exists_small_filtered_subsets_of_iso_colimitConeApex hE₁Aleph0 hκ₀ hAFilt hA'Filt
        pLeg0 p'
        (by rw [← Category.assoc, hcABase, SSet.Subcomplex.lift_ι])
        (by rw [hc'Base, Category.assoc, SSet.Subcomplex.homOfLE_ι])
        (hLeg0Colim cA hcACol) hc'Col hApexIso S₀' ∅ hS₀'
        (hasCardinalLT_of_finite (∅ : Set (ULift.{u + 1} A')) κ hAcc.1.isRegular.aleph0_le)
    let T₀ : Set A := ULift.down '' T₀'
    have hST : S₀ ⊆ T₀ := fun a ha ↦ ⟨ULift.up a, hST₀ ha, rfl⟩
    have hT₀Eq : (ULift.down ⁻¹' T₀ : Set (ULift.{u + 1} A)) = T₀' := by ext ⟨a⟩; simp [T₀]
    have hT₀Small : HasCardinalLT T₀ κ :=
      hT₀Card.of_surjective (fun x : T₀' ↦ ⟨x.1.down, x.1, x.2, rfl⟩)
        (by rintro ⟨a, ⟨x, hx, rfl⟩⟩; exact ⟨⟨x, hx⟩, rfl⟩)
    refine ⟨T₀, hST, hT₀Small, fun q hqBase hqCol ↦ ?_⟩
    let eT : nerve T₀' ≅ nerve (ULift.{u + 1} T₀) :=
      eqToIso (congrArg (fun X : Set (ULift.{u + 1} A) ↦ nerve X) hT₀Eq.symm) ≪≫
        (uliftSubsetEquiv T₀).symm
    let d₀ : simplicialRightCone (nerve T₀') ⟶ E₁ :=
      simplicialRightConeFunctor.map eT.hom ≫ q ≫ leg0Map
    have hd₀Base : simplicialRightConeDiagram.app _ ≫ d₀ =
        nerveSubsetInclusion T₀' ≫ pLeg0 ≫ (kappaCompactObjects.{u + 1, u, u} E₁ κ).ι := by
      dsimp only [d₀, pLeg0]
      rw [SSet.Subcomplex.lift_ι, ← Category.assoc,
        ← simplicialRightConeDiagram.naturality eT.hom, Category.assoc,
        ← Category.assoc _ q, hqBase]
      change (eT.hom ≫ ((subposetNerveIsoLocal T₀).hom ≫
          (subposetNerveSubcomplexLocal T₀).ι)) ≫ (qA ≫ leg0Map) =
        nerveSubsetInclusion T₀' ≫ (qA ≫ leg0Map)
      refine congrArg (· ≫ (qA ≫ leg0Map)) ?_
      rw [← uliftSubsetEquiv_comp_inclusion T₀]
      dsimp only [eT]
      simp only [CategoryTheory.Iso.trans_hom, CategoryTheory.Iso.symm_hom, Category.assoc,
        CategoryTheory.Iso.inv_hom_id_assoc]
      have hEqInc {U₁ U₂ : Set (ULift.{u + 1} A)} (h : U₁ = U₂) :
          (eqToIso (congrArg (fun X : Set (ULift.{u + 1} A) ↦ nerve X) h.symm)).hom ≫
            nerveSubsetInclusion U₁ = nerveSubsetInclusion U₂ := by
        subst h; simp
      exact hEqInc hT₀Eq
    have hd₀Col : IsColimitDiagram d₀ :=
      ((isCofinal_of_isIso eT.hom).isColimitDiagram_reindex_iff (q ≫ leg0Map)).2
        (hLeg0Colim q hqCol)
    obtain ⟨eD⟩ := hIsoT d₀ d₁ hd₀Base hd₁Base hd₀Col hd₁Col
    have hSmallT₁ : FunctorToTypes.Small.{u} (nerve T₁') := by
      rintro ⟨d⟩
      induction d using SimplexCategory.rec with | _ n =>
      let : Small.{u} T₁' := small_of_injective (f := Subtype.val) Subtype.val_injective
      change Small.{u} (ComposableArrows T₁' n)
      exact small_of_injective (f := fun c : ComposableArrows T₁' n ↦ fun t : Fin (n + 1) ↦ c.obj t)
        (fun c₁ c₂ h ↦ ComposableArrows.ext (fun t ↦ congrFun h t) (by subsingleton))
    have hd₁ApexS : edgeOfArrowVertex (colimitConeApex d₁) ∈ S :=
      hS.colimit hSmallT₁ hd₁Col (fun v ↦ by
        rw [hd₁Base]
        have hFac : nerveSubsetInclusion T₁' ≫ p' ≫ (kappaCompactObjects.{u + 1, u, u} E₁ κ).ι =
            (nerveSubsetInclusion T₁' ≫ d') ≫
              (fullSubcategory E₁ (compactSaturatedProperty S κ)).ι := by
          dsimp only [p']; rw [Category.assoc, Category.assoc, SSet.Subcomplex.homOfLE_ι]
        rw [hFac]
        exact ((mem_fullSubcategory_obj_zero (compactSaturatedProperty S κ) _).1
          ((nerveSubsetInclusion T₁' ≫ d').app (op ⦋0⦌) v).property).1)
    have hApex0 : colimitConeApex d₀ = leg0Map.app (op ⦋0⦌) (colimitConeApex q) := by
      have hp : simplicialRightConePoint.app (nerve T₀') ≫
          simplicialRightConeFunctor.map eT.hom =
          simplicialRightConePoint.app (nerve (ULift.{u + 1} T₀)) :=
        (simplicialJoinInr_naturality eT.hom (𝟙 (Δ[0] : SSet.{u + 1}))).trans (Category.id_comp _)
      have h1 : colimitConeApex d₀ = colimitConeApex (q ≫ leg0Map) := by
        have h2 := congrArg (fun g : (Δ[0] : SSet.{u + 1}) ⟶ E₁ ↦ SSet.yonedaEquiv g)
          (congrArg (· ≫ q ≫ leg0Map) hp)
        rwa [Category.assoc] at h2
      have h2 : colimitConeApex (q ≫ leg0Map) = leg0Map.app (op ⦋0⦌) (colimitConeApex q) := by
        change SSet.yonedaEquiv (simplicialRightConePoint.app _ ≫ q ≫ leg0Map) = _
        rw [← Category.assoc, SSet.yonedaEquiv_comp]; rfl
      exact h1.trans h2
    exact hApex0 ▸ hS.mem_of_arrowIso (hasInitialObject_of_admitsSmallColimits hColim) eD.symm hd₁ApexS
  -- Step 5: Exhaust `A` by the directed `u`-small poset `B` of good `κ`-small subsets, and apply `PushEdge`.
  let B : Type u := { U : Set A // HasCardinalLT U κ ∧
    ∀ q : simplicialRightCone (nerve (ULift.{u + 1} U)) ⟶ E_K,
      simplicialRightConeDiagram.app _ ≫ q =
        (subposetNerveIsoLocal U).hom ≫ (subposetNerveSubcomplexLocal U).ι ≫ qA →
      IsColimitDiagram q →
      edgeOfArrowVertex (leg0Map.app (op ⦋0⦌) (colimitConeApex q)) ∈ S }
  let : IsDirectedOrder B := ⟨fun U₁ U₂ ↦ by
    have hUnion : HasCardinalLT (U₁.1 ∪ U₂.1 : Set A) κ :=
      hasCardinalLT_union hAcc.1.isRegular.aleph0_le U₁.2.1 U₂.2.1
    obtain ⟨U, hSub, hCard, hGood⟩ := hGoodSuperset (U₁.1 ∪ U₂.1) hUnion
    exact ⟨⟨U, hCard, hGood⟩, fun _ hx ↦ hSub (Set.mem_union_left _ hx),
      fun _ hx ↦ hSub (Set.mem_union_right _ hx)⟩⟩
  have hBCov (a : A) : ∃ b : B, a ∈ b.1 := by
    have hSing : HasCardinalLT ({a} : Set A) κ :=
      hasCardinalLT_of_finite ({a} : Set A) κ hAcc.1.isRegular.aleph0_le
    obtain ⟨U, hSub, hCard, hGood⟩ := hGoodSuperset {a} hSing
    exact ⟨⟨U, hCard, hGood⟩, hSub rfl⟩
  obtain ⟨cB, hcBCol, hcBApex, hcBStage⟩ :=
    exists_subcomplexDecomposition_colimit hEKColim (fun b : B ↦ b.1) (fun _ _ h ↦ h) hBCov
      qA cA hcABase hcACol
  let : FunctorToTypes.Small.{u} (nerve (ULift.{u + 1} B)) := small_nerve_liftedPoset B
  -- `PushEdge (p₀) ∈ indSaturatedClass S κ`!
  have hPushApex : edgeOfArrowVertex (colimitConeApex (cB ≫ PushEdge)) ∈ indSaturatedClass S κ := by
    apply indSaturatedClass_colimit hLoc hColim hAcc hS (cB ≫ PushEdge) (hPushEdgePreserves cB hcBCol)
    intro v
    obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective v
    obtain ⟨qb, hqbBase, hqbCol, hqbApex⟩ := hcBStage b.down
    have hVertEq : (simplicialRightConeDiagram.app _ ≫ cB ≫ PushEdge).app (op ⦋0⦌)
        (nerveEquiv.symm b) = PushEdge.app (op ⦋0⦌) (colimitConeApex qb) := by
      rw [← Category.assoc, hqbApex]; rfl
    rw [hVertEq]
    -- `PushCone (colimitConeApex qb)` is a pushout cocone on `span_b` whose `ι₀₁`-leg lies in `S`
    -- and all vertices of `span_b` (hence of the pushout cocone!) are `κ`-compact in `C`.
    let spanB : K ⟶ C := (functionSpaceVertexEquiv K C).symm (colimitConeApex qb)
    let coconeB : simplicialRightCone K ⟶ C :=
      (functionSpaceVertexEquiv (simplicialRightCone K) C).symm
        (PushCone.app (op ⦋0⦌) (colimitConeApex qb))
    have hCoconeBSpec := hPushConeVertex spanB
    rw [Equiv.apply_symm_apply] at hCoconeBSpec
    have hEdgeB : edgeOfArrowVertex (PushEdge.app (op ⦋0⦌) (colimitConeApex qb)) =
        pushoutTargetLeg.{u} ≫ coconeB := by
      have hPE : PushEdge.app (op ⦋0⦌) (colimitConeApex qb) =
          functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) C (pushoutTargetLeg.{u} ≫ coconeB) := by
        have hPC : PushCone.app (op ⦋0⦌) (colimitConeApex qb) =
            functionSpaceVertexEquiv (simplicialRightCone K) C coconeB :=
          (Equiv.apply_symm_apply _ _).symm
        calc PushEdge.app (op ⦋0⦌) (colimitConeApex qb)
            = ((pre pushoutTargetLeg.{u}).app C).app (op ⦋0⦌)
                (PushCone.app (op ⦋0⦌) (colimitConeApex qb)) := by rw [hPushEdgeDef]; rfl
          _ = functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) C (pushoutTargetLeg.{u} ≫ coconeB) := by
              rw [hPC, SSet.functionSpaceVertexEquiv_pre]
      rw [hPE]
      change CartesianMonoidalCategory.lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
        uncurry (SSet.yonedaEquiv.symm
          (functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) C (pushoutTargetLeg.{u} ≫ coconeB))) = _
      have hU : uncurry (SSet.yonedaEquiv.symm
          (functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) C (pushoutTargetLeg.{u} ≫ coconeB))) =
          fst (Δ[1] : SSet.{u + 1}) Δ[0] ≫ (pushoutTargetLeg.{u} ≫ coconeB) := by
        change uncurry (curry (fst (Δ[1] : SSet.{u + 1}) Δ[0] ≫ (pushoutTargetLeg.{u} ≫ coconeB))) = _
        exact uncurry_curry _
      rw [hU, ← Category.assoc, CartesianMonoidalCategory.lift_fst, Category.id_comp]
    have hSpanBCompact (w : K _⦋0⦌) : IsKappaCompactObject.{u + 1, u, u} κ (spanB.app (op ⦋0⦌) w) := by
      have hNCard : HasCardinalLT (nerve (ULift.{u + 1} b.down.1)).N κ :=
        hasCardinalLT_nerve_nonDegenerate hAcc.1.isRegular hκ₀ b.down.2.1
      have hColW : IsColimitDiagram (qb ≫ evalAtVertex w C) :=
        (isColimitDiagram_functorSimplicialSet_iff qb
          (fun w' ↦ hColim ((simplicialRightConeDiagram.app
            (nerve (ULift.{u + 1} b.down.1)) ≫ qb) ≫ evalAtVertex w' C))).1 hqbCol w
      have hApW : colimitConeApex (qb ≫ evalAtVertex w C) = spanB.app (op ⦋0⦌) w := by
        have h1 : colimitConeApex (qb ≫ evalAtVertex w C) =
            (evalAtVertex w C).app (op ⦋0⦌) (colimitConeApex qb) := by
          change SSet.yonedaEquiv (simplicialRightConePoint.app _ ≫ qb ≫ evalAtVertex w C) = _
          rw [← Category.assoc, SSet.yonedaEquiv_comp]; rfl
        have hQB : colimitConeApex qb = functionSpaceVertexEquiv K C spanB :=
          (Equiv.apply_symm_apply _ _).symm
        rw [h1, hQB]
        have h2 := comp_evalAtVertex w (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv K C spanB))
        have h3 := congrArg SSet.yonedaEquiv h2
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h3
        rw [h3]
        have hU : uncurry (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv K C spanB)) =
            fst K Δ[0] ≫ spanB := by
          change uncurry (curry (fst K Δ[0] ≫ spanB)) = _
          exact uncurry_curry _
        rw [hU, ← Category.assoc, CartesianMonoidalCategory.lift_fst,
          SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
      rw [← hApW]
      apply IsKappaCompactObject.of_isColimitDiagram_smallCardinal hAcc.1 hNCard
        (qb ≫ evalAtVertex w C) hColW
      intro u
      obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective u
      have hBaseW : (simplicialRightConeDiagram.app _ ≫ qb ≫ evalAtVertex w C).app (op ⦋0⦌)
          (nerveEquiv.symm a) =
          (evalAtVertex w C).app (op ⦋0⦌) (qA.app (op ⦋0⦌) (nerveEquiv.symm (ULift.up a.down.1))) := by
        rw [← Category.assoc, hqbBase, Category.assoc]; rfl
      rw [hBaseW]
      exact hAComp a.down.1 w
    have hCoconeBVertComp (w : (simplicialRightCone K) _⦋0⦌) :
        IsKappaCompactObject.{u + 1, u, u} κ (coconeB.app (op ⦋0⦌) w) := by
      rcases simplicialJoin_vertex_mem_range K (Δ[0] : SSet.{u + 1}) w with
        ⟨k, rfl⟩ | ⟨u0, rfl⟩
      · change IsKappaCompactObject.{u + 1, u, u} κ
          ((simplicialRightConeDiagram.app K ≫ coconeB).app (op ⦋0⦌) k)
        rw [hCoconeBSpec.1]
        exact hSpanBCompact k
      · have hu0 : u0 = stdSimplex.obj₀Equiv.symm 0 := by
          apply stdSimplex.obj₀Equiv.injective; rw [Equiv.apply_symm_apply]; exact Fin.eq_zero _
        rw [hu0]
        let apexK : (simplicialRightCone K) _⦋0⦌ :=
          (LeanFormalizations.Quasicategories.simplicialJoinInr K
            (Δ[0] : SSet.{u + 1})).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
        have hAp : coconeB.app (op ⦋0⦌) apexK = colimitConeApex coconeB := by
          change coconeB.app (op ⦋0⦌) ((simplicialRightConePoint.app K).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm 0)) =
            (simplicialRightConePoint.app K ≫ coconeB).app (op ⦋0⦌) _
          rw [NatTrans.comp_app_apply]
          congr 2
          exact stdSimplex.obj₀Equiv.injective ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
        change IsKappaCompactObject.{u + 1, u, u} κ (coconeB.app (op ⦋0⦌) apexK)
        rw [hAp]
        have hKNCard : HasCardinalLT K.N κ := by
          have hFin : Finite K.N := by
            -- Nondegenerate simplices of `Λ[2, 0]` have dim ≤ 1 (strictly increasing maps `Fin (n+1) → Fin 3`).
            have hDimLe (s : K.N) : s.dim ≤ 1 := by
              obtain ⟨d, ⟨⟨x, hx⟩, hnd⟩, rfl⟩ := SSet.N.mk_surjective s
              change d ≤ 1
              by_contra hGt
              obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
              have hND : x ∈ (Δ[2] : SSet.{u + 1}).nonDegenerate (m + 1) := by
                intro hD
                rcases (SSet.mem_degenerate_iff _ _).1 hD with ⟨k, hk, f, hfEpi, y, rfl⟩
                have hmem : y ∈ (Λ[2, 0] : (Δ[2] : SSet.{u + 1}).Subcomplex).obj (op ⦋k⦌) :=
                  (SSet.mem_horn_iff (0 : Fin 3) y).2 fun hSet ↦
                    (SSet.mem_horn_iff (0 : Fin 3) _).1 hx (by
                      ext t; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_univ, iff_true]
                      have ht := Set.ext_iff.1 hSet t
                      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_univ, iff_true] at ht
                      rcases ht with ⟨j, hj⟩ | rfl
                      · obtain ⟨i, hi⟩ := (SimplexCategory.epi_iff_surjective (f := f)).1 hfEpi j
                        left
                        refine ⟨i, ?_⟩
                        change (SSet.stdSimplex.asOrderHom y) ((SimplexCategory.Hom.toOrderHom f) i) = t
                        rw [hi, hj]
                      · exact Or.inr rfl)
                exact hnd ((SSet.mem_degenerate_iff _ _).2
                  ⟨k, hk, f, hfEpi, ⟨y, hmem⟩, Subtype.ext rfl⟩)
              have hInjS : Function.Injective (SSet.stdSimplex.asOrderHom x) :=
                ((SSet.stdSimplex.mem_nonDegenerate_iff_strictMono _).1 hND).injective
              have hCardLe := Fintype.card_le_of_injective _ hInjS
              simp only [Fintype.card_fin] at hCardLe
              have hm1 : m = 1 := by omega
              subst hm1
              have hSurj : Function.Surjective (SSet.stdSimplex.asOrderHom x) :=
                Finite.injective_iff_surjective.1 hInjS
              exact (SSet.mem_horn_iff (0 : Fin 3) x).1 hx (by
                rw [hSurj.range_eq, Set.univ_union])
            refine Finite.of_injective (f := fun s : K.N ↦
                (⟨⟨s.dim, Nat.lt_succ_of_le (hDimLe s)⟩, s.simplex⟩ : Σ n : Fin 2, K _⦋n.1⦌)) ?_
            intro s₁ s₂ h
            obtain ⟨n₁, ⟨x₁, _⟩, rfl⟩ := SSet.N.mk_surjective s₁
            obtain ⟨n₂, ⟨x₂, _⟩, rfl⟩ := SSet.N.mk_surjective s₂
            have hn : n₁ = n₂ := congrArg Fin.val (Sigma.mk.inj_iff.mp h).1; subst hn
            have hx : x₁ = x₂ := eq_of_heq (Sigma.mk.inj_iff.mp h).2; subst hx; rfl
          exact hasCardinalLT_of_finite K.N κ hAcc.1.isRegular.aleph0_le
        apply IsKappaCompactObject.of_isColimitDiagram_smallCardinal hAcc.1 hKNCard coconeB hCoconeBSpec.2
        intro k
        rw [hCoconeBSpec.1]
        exact hSpanBCompact k
    apply indSaturatedClass_mem_of_compact hAcc.1.isRegular
    rw [hEdgeB]
    have hCoconeSpec := arrowOfPushoutCocone_spec coconeB
    have hLeg0S : SSet.horn₂₀.ι₀₁ ≫ simplicialRightConeDiagram.app K ≫ coconeB ∈ S := by
      rw [hCoconeBSpec.1, ← hLeg0Vertex spanB, Equiv.apply_symm_apply]
      exact b.down.2.2 qb hqbBase hqbCol
    have hLeg1S : pushoutTargetLeg.{u} ≫ coconeB ∈ S := by
      rw [← hCoconeSpec.2.2]
      exact hS.pushout (hCoconeSpec.1.symm ▸ hCoconeBSpec.2) (hCoconeSpec.2.1.symm ▸ hLeg0S)
    have hEndComp (i : Fin 2) :
        IsKappaCompactObject.{u + 1, u, u} κ
          ((arrowEndpoint C i).app (op ⦋0⦌) (arrowVertex (pushoutTargetLeg.{u} ≫ coconeB))) := by
      have h1 := comp_evalAtVertex (stdSimplex.obj₀Equiv.symm i)
        (SSet.yonedaEquiv.symm (arrowVertex (pushoutTargetLeg.{u} ≫ coconeB)))
      have h2 := congrArg SSet.yonedaEquiv h1
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h2
      have hU : uncurry (SSet.yonedaEquiv.symm (arrowVertex (pushoutTargetLeg.{u} ≫ coconeB))) =
          fst (Δ[1] : SSet.{u + 1}) Δ[0] ≫ pushoutTargetLeg.{u} ≫ coconeB := by
        change uncurry (curry (fst (Δ[1] : SSet.{u + 1}) Δ[0] ≫ pushoutTargetLeg.{u} ≫ coconeB)) = _
        exact uncurry_curry _
      rw [hU, ← Category.assoc, CartesianMonoidalCategory.lift_fst, ← Category.assoc,
        SSet.const_comp, SSet.const_comp, SSet.yonedaEquiv_const] at h2
      change IsKappaCompactObject.{u + 1, u, u} κ
        ((evalAtVertex (stdSimplex.obj₀Equiv.symm i) C).app (op ⦋0⦌)
          (arrowVertex (pushoutTargetLeg.{u} ≫ coconeB)))
      rw [h2]
      exact hCoconeBVertComp _
    exact ⟨show edgeOfArrowVertex (arrowVertex (pushoutTargetLeg.{u} ≫ coconeB)) ∈ S by
      rwa [edgeOfArrowVertex_arrowVertex], hEndComp 0, hEndComp 1⟩
  -- Step 6: Deduce `pushoutTargetLeg ≫ PushCone(p₀) ∈ indSaturatedClass S κ` via `eA`.
  let q' : simplicialRightCone K ⟶ C :=
    (functionSpaceVertexEquiv (simplicialRightCone K) C).symm
      (PushCone.app (op ⦋0⦌) (functionSpaceVertexEquiv K C p₀))
  have hq'Spec := hPushConeVertex p₀
  have hPushEdgeP0 : edgeOfArrowVertex (PushEdge.app (op ⦋0⦌) (functionSpaceVertexEquiv K C p₀)) =
      pushoutTargetLeg.{u} ≫ q' := by
    have hPE : PushEdge.app (op ⦋0⦌) (functionSpaceVertexEquiv K C p₀) =
        functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) C (pushoutTargetLeg.{u} ≫ q') := by
      have hPC : PushCone.app (op ⦋0⦌) (functionSpaceVertexEquiv K C p₀) =
          functionSpaceVertexEquiv (simplicialRightCone K) C q' :=
        (Equiv.apply_symm_apply _ _).symm
      calc PushEdge.app (op ⦋0⦌) (functionSpaceVertexEquiv K C p₀)
          = ((pre pushoutTargetLeg.{u}).app C).app (op ⦋0⦌)
              (PushCone.app (op ⦋0⦌) (functionSpaceVertexEquiv K C p₀)) := by rw [hPushEdgeDef]; rfl
        _ = functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) C (pushoutTargetLeg.{u} ≫ q') := by
            rw [hPC, SSet.functionSpaceVertexEquiv_pre]
    rw [hPE]
    change CartesianMonoidalCategory.lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
      uncurry (SSet.yonedaEquiv.symm
        (functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) C (pushoutTargetLeg.{u} ≫ q'))) = _
    have hU : uncurry (SSet.yonedaEquiv.symm
        (functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) C (pushoutTargetLeg.{u} ≫ q'))) =
        fst (Δ[1] : SSet.{u + 1}) Δ[0] ≫ (pushoutTargetLeg.{u} ≫ q') := by
      change uncurry (curry (fst (Δ[1] : SSet.{u + 1}) Δ[0] ≫ (pushoutTargetLeg.{u} ≫ q'))) = _
      exact uncurry_curry _
    rw [hU, ← Category.assoc, CartesianMonoidalCategory.lift_fst, Category.id_comp]
  have hf1' : pushoutTargetLeg.{u} ≫ q' ∈ indSaturatedClass S κ := by
    rw [← hPushEdgeP0]
    have hApEq : colimitConeApex (cB ≫ PushEdge) = PushEdge.app (op ⦋0⦌) (colimitConeApex cA) := by
      change SSet.yonedaEquiv (simplicialRightConePoint.app _ ≫ cB ≫ PushEdge) = _
      rw [← Category.assoc, SSet.yonedaEquiv_comp]
      exact congrArg (PushEdge.app (op ⦋0⦌)) hcBApex
    have hIso : SSet.HomotopyCategory.mk
          (arrowVertex (edgeOfArrowVertex (colimitConeApex (cB ≫ PushEdge)))) ≅
        SSet.HomotopyCategory.mk
          (arrowVertex (edgeOfArrowVertex (PushEdge.app (op ⦋0⦌) (functionSpaceVertexEquiv K C p₀)))) := by
      rw [arrowVertex_edgeOfArrowVertex, arrowVertex_edgeOfArrowVertex, hApEq,
        ← SSet.mapHomotopyCategory_obj_mk, ← SSet.mapHomotopyCategory_obj_mk]
      exact (SSet.mapHomotopyCategory PushEdge).mapIso eA
    exact indSaturatedClass_mem_of_arrowIso hIso hPushApex
  -- Step 7: Compare `q'` and `q₀` in `C_{p₀/}` to get a 2-simplex `τ` relating `pushoutTargetLeg ≫ q'`,
  -- `pushoutTargetLeg ≫ q₀` (= `s(1)`), and an equivalence edge in `C`, then apply 2-out-of-3!
  let : (simplicialUndercategory p₀).Quasicategory := quasicategory_simplicialUndercategory p₀
  let v' : (simplicialUndercategory p₀) _⦋0⦌ :=
    (simplicialUndercategoryVertexEquiv p₀).symm ⟨q', hq'Spec.1⟩
  let v₀ : (simplicialUndercategory p₀) _⦋0⦌ :=
    (simplicialUndercategoryVertexEquiv p₀).symm ⟨q₀, rfl⟩
  have hv'Init : SimplicialMap.IsHInitial v' :=
    (isInfinityColimit_iff_isHInitial p₀ v').1
      ((isInfinityColimit_iff_isColimitDiagram p₀ v').2 (by simpa [v'] using hq'Spec.2))
  have hv₀Init : SimplicialMap.IsHInitial v₀ :=
    (isInfinityColimit_iff_isHInitial p₀ v₀).1
      ((isInfinityColimit_iff_isColimitDiagram p₀ v₀).2 (by simpa [v₀] using hsCol))
  have hIsoU : Nonempty (SSet.HomotopyCategory.mk v' ≅ SSet.HomotopyCategory.mk v₀) :=
    ⟨hv'Init.isInitial_homotopyCategory.some.uniqueUpToIso hv₀Init.isInitial_homotopyCategory.some⟩
  obtain ⟨eU⟩ := hIsoU
  obtain ⟨αE, hαE⟩ := exists_edge_of_homotopyCategory_hom eU.hom
  let α : (Δ[1] : SSet.{u + 1}) ⟶ simplicialUndercategory p₀ := SSet.yonedaEquiv.symm αE.edge
  have hαEquiv : IsEquivalenceEdge α := by
    change IsIso (SSet.HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv α)))
    have heq : (Edge.mk' (SSet.yonedaEquiv α)).edge = αE.edge := Equiv.apply_symm_apply _ _
    have heIso : IsIso eU.hom := Iso.isIso_hom eU
    have : IsIso (SSet.HomotopyCategory.homMk αE) := hαE.symm ▸ heIso
    exact isIso_homMk_of_edge_eq αE (Edge.mk' (SSet.yonedaEquiv α)) heq.symm inferInstance
  let H : LeanFormalizations.Quasicategories.simplicialJoin K (Δ[1] : SSet.{u + 1}) ⟶ C :=
    (simplicialUndercategoryHomEquiv p₀ (Δ[1] : SSet.{u + 1}) α).val
  let v₂ : (Δ[0] : SSet.{u + 1}) ⟶ K := stdSimplex.δ (0 : Fin 2) ≫ SSet.horn₂₀.ι₀₂
  let τ : (Δ[2] : SSet.{u + 1}) ⟶ C :=
    (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 1).inv ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (v₂ ×ₘ 𝟙 (Δ[1] : SSet.{u + 1})) ≫ H
  have hH_src : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      (𝟙 K ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ H = q' := by
    have hNat := simplicialUndercategoryHomEquiv_naturality p₀ (stdSimplex.δ (1 : Fin 2)) α
    have hαSrc : stdSimplex.δ (1 : Fin 2) ≫ α = SSet.yonedaEquiv.symm v' :=
      αE.δ_one_yonedaEquiv_symm
    have h1 : (simplicialUndercategoryHomEquiv p₀ (Δ[0] : SSet.{u + 1})
        (stdSimplex.δ (1 : Fin 2) ≫ α)).val = q' := by
      rw [hαSrc, ← simplicialUndercategoryVertexEquiv_apply_val]
      exact congrArg Subtype.val ((simplicialUndercategoryVertexEquiv p₀).apply_symm_apply _)
    exact hNat.symm.trans h1
  have hH_tgt : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      (𝟙 K ×ₘ stdSimplex.δ (0 : Fin 2)) ≫ H = q₀ := by
    have hNat := simplicialUndercategoryHomEquiv_naturality p₀ (stdSimplex.δ (0 : Fin 2)) α
    have hαTgt : stdSimplex.δ (0 : Fin 2) ≫ α = SSet.yonedaEquiv.symm v₀ :=
      αE.δ_zero_yonedaEquiv_symm
    have h1 : (simplicialUndercategoryHomEquiv p₀ (Δ[0] : SSet.{u + 1})
        (stdSimplex.δ (0 : Fin 2) ≫ α)).val = q₀ := by
      rw [hαTgt, ← simplicialUndercategoryVertexEquiv_apply_val]
      exact congrArg Subtype.val ((simplicialUndercategoryVertexEquiv p₀).apply_symm_apply _)
    exact hNat.symm.trans h1
  have hτ2 : stdSimplex.δ (2 : Fin 3) ≫ τ = pushoutTargetLeg.{u} ≫ q' := by
    have hNat := LeanFormalizations.Quasicategories.simplicialJoinStdIso_naturality.{u + 1}
      (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2))
    have hId0 : stdSimplex.map (𝟙 ⦋0⦌) = 𝟙 (Δ[0] : SSet.{u + 1}) :=
      CategoryTheory.Functor.map_id stdSimplex ⦋0⦌
    rw [hId0] at hNat
    have hNat' : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ stdSimplex.δ (1 : Fin 2)) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 1).hom =
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 0).hom ≫
          stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2))) :=
      hNat
    have hInv : stdSimplex.δ (2 : Fin 3) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 1).inv =
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 0).inv ≫
          LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
            (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ stdSimplex.δ (1 : Fin 2)) := by
      rw [Iso.comp_inv_eq, Category.assoc, hNat', Iso.inv_hom_id_assoc]
      change stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) =
        stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2)))
      congr 1; ext j; fin_cases j <;> rfl
    have hProd : ((𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ (v₂ ×ₘ 𝟙 Δ[1])) =
        (v₂ ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫ (𝟙 K ×ₘ stdSimplex.δ (1 : Fin 2)) := by
      simp [prod_comp]
    calc stdSimplex.δ (2 : Fin 3) ≫ τ
        = (stdSimplex.δ (2 : Fin 3) ≫
            (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 1).inv) ≫
            LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
              (v₂ ×ₘ 𝟙 (Δ[1] : SSet.{u + 1})) ≫ H := by dsimp only [τ]; simp only [Category.assoc]
      _ = (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 0).inv ≫
            (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
              (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ stdSimplex.δ (1 : Fin 2)) ≫
            LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
              (v₂ ×ₘ 𝟙 (Δ[1] : SSet.{u + 1}))) ≫ H := by rw [hInv]; simp only [Category.assoc]
      _ = (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 0).inv ≫
            LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
              (v₂ ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
            (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
              (𝟙 K ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ H) := by
          rw [← CategoryTheory.Functor.map_comp, hProd, CategoryTheory.Functor.map_comp]
          simp only [Category.assoc]
      _ = pushoutTargetLeg.{u} ≫ q' := by rw [hH_src]; rfl
  have hτ1 : stdSimplex.δ (1 : Fin 3) ≫ τ = pushoutTargetLeg.{u} ≫ q₀ := by
    have hNat := LeanFormalizations.Quasicategories.simplicialJoinStdIso_naturality.{u + 1}
      (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 2))
    have hId0 : stdSimplex.map (𝟙 ⦋0⦌) = 𝟙 (Δ[0] : SSet.{u + 1}) :=
      CategoryTheory.Functor.map_id stdSimplex ⦋0⦌
    rw [hId0] at hNat
    have hNat' : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ stdSimplex.δ (0 : Fin 2)) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 1).hom =
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 0).hom ≫
          stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 2))) :=
      hNat
    have hInv : stdSimplex.δ (1 : Fin 3) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 1).inv =
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 0).inv ≫
          LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
            (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ stdSimplex.δ (0 : Fin 2)) := by
      rw [Iso.comp_inv_eq, Category.assoc, hNat', Iso.inv_hom_id_assoc]
      change stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) =
        stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 2)))
      congr 1; ext j; fin_cases j <;> rfl
    have hProd : ((𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ stdSimplex.δ (0 : Fin 2)) ≫ (v₂ ×ₘ 𝟙 Δ[1])) =
        (v₂ ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫ (𝟙 K ×ₘ stdSimplex.δ (0 : Fin 2)) := by
      simp [prod_comp]
    calc stdSimplex.δ (1 : Fin 3) ≫ τ
        = (stdSimplex.δ (1 : Fin 3) ≫
            (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 1).inv) ≫
            LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
              (v₂ ×ₘ 𝟙 (Δ[1] : SSet.{u + 1})) ≫ H := by dsimp only [τ]; simp only [Category.assoc]
      _ = (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 0).inv ≫
            (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
              (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ stdSimplex.δ (0 : Fin 2)) ≫
            LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
              (v₂ ×ₘ 𝟙 (Δ[1] : SSet.{u + 1}))) ≫ H := by rw [hInv]; simp only [Category.assoc]
      _ = (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 0).inv ≫
            LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
              (v₂ ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
            (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
              (𝟙 K ×ₘ stdSimplex.δ (0 : Fin 2)) ≫ H) := by
          rw [← CategoryTheory.Functor.map_comp, hProd, CategoryTheory.Functor.map_comp]
          simp only [Category.assoc]
      _ = pushoutTargetLeg.{u} ≫ q₀ := by rw [hH_tgt]; rfl
  have hτ0 : stdSimplex.δ (0 : Fin 3) ≫ τ = α ≫ simplicialUndercategoryProjection p₀ := by
    dsimp only [τ]
    have hInr : stdSimplex.δ (0 : Fin 3) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 1).inv =
        LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[1] := by
      rw [Iso.comp_inv_eq, LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
      change stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) =
        stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌)
      congr 1; ext j; fin_cases j <;> rfl
    rw [← Category.assoc, ← Category.assoc, hInr, Category.assoc]
    rw [← Category.assoc _ (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map _),
      LeanFormalizations.Quasicategories.simplicialJoinInr_naturality v₂ (𝟙 Δ[1]), Category.id_comp]
    exact (simplicialUndercategoryProjection_homEquiv p₀ α).symm
  have hτ0Mem : stdSimplex.δ (0 : Fin 3) ≫ τ ∈ indSaturatedClass S κ := by
    rw [hτ0]
    exact indSaturatedClass_mem_of_isEquivalenceEdge hLoc hColim hAcc hS
      (isEquivalenceEdge_postcomp hαEquiv (simplicialUndercategoryProjection p₀))
  rw [← hq₀Leg1, ← hτ1]
  exact (indSaturatedClass_twoOfThree hκ₀ hLoc hColim hAcc hS τ).1 (hτ2.symm ▸ hf1') hτ0Mem

/-- **Main closure theorem for `S''`:** Under the hypotheses of HTT Lemma 5.5.4.14 with
uncountable regular `κ`, `indSaturatedClass S κ` is strongly saturated! -/
private theorem isStronglySaturated_indSaturatedClass {C : SSet.{u + 1}} [C.Quasicategory]
    {κ : Cardinal.{u}} (hκ₀ : Cardinal.aleph0 < κ)
    (hLoc : IsLocallySmallQuasicategory.{u, u + 1} C)
    (hColim : PresheafAmbient.AdmitsSmallColimits.{u, u + 1} C)
    (hAcc : IsKappaAccessibleQuasicategory.{u + 1, u, u} C κ)
    {S : Set ((Δ[1] : SSet.{u + 1}) ⟶ C)} (hS : LocalEquivalences.IsStronglySaturated.{u + 1, u} S) :
    LocalEquivalences.IsStronglySaturated.{u + 1, u} (indSaturatedClass S κ) where
  pushout hsCol hs0 := indSaturatedClass_pushout hκ₀ hLoc hColim hAcc hS hsCol hs0
  colimit hSmall hq hBase := by
    let : FunctorToTypes.Small.{u} _ := hSmall
    exact indSaturatedClass_colimit hLoc hColim hAcc hS _ hq hBase
  twoOfThree σ := indSaturatedClass_twoOfThree hκ₀ hLoc hColim hAcc hS σ

/-! ### Section 5: Cardinal choice, `(3) ⇒ (1)`, and HTT Lemma 5.5.4.14 -/

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Lemma 5.5.4.14, `(3) ⇒ (1)`.** On a presentable quasicategory `C`, any strongly
saturated edge set `S` that is small-generated under strong saturation cuts out an accessible
arrow subcomplex `saturatedArrowSubcategory S`. -/
theorem LocalEquivalences.IsStronglySaturated.isAccessible_of_isSmallGenerated
    {C : SSet.{u + 1}} [C.Quasicategory]
    (hC : IsPresentableQuasicategory.{u, u + 1} C)
    {S : Set ((Δ[1] : SSet.{u + 1}) ⟶ C)}
    (hS : LocalEquivalences.IsStronglySaturated.{u + 1, u} S)
    (hGenS : IsSmallGeneratedStronglySaturated.{u + 1, u} S) :
    IsAccessibleQuasicategory.{u, u + 1} (saturatedArrowSubcategory S : SSet.{u + 1}) := by
  obtain ⟨⟨hLoc, κ₀, hAcc₀⟩, hColim⟩ := hC
  obtain ⟨T, hSmallT, hTS, hTClosure⟩ := hGenS
  let : Small.{u} T := hSmallT
  let E := (ihom (Δ[1] : SSet.{u + 1})).obj C
  let D := saturatedArrowSubcategory S
  let : E.Quasicategory := quasicategory_ihom _ _
  let : (D : SSet.{u + 1}).Quasicategory :=
    (inferInstance : (fullSubcategory E (saturatedArrowProperty S) : SSet.{u + 1}).Quasicategory)
  let : FunctorToTypes.Small.{u} (Δ[1] : SSet.{u + 1}) := fun d ↦ by
    let : Finite ((Δ[1] : SSet.{u + 1}).obj d) :=
      Finite.of_injective _ SSet.stdSimplex.objEquiv.injective
    infer_instance
  -- Step 1: Choose an uncountable regular cardinal `τ` sharply above `κ₀` so that `C` is
  -- `τ`-accessible and every generator `f ∈ T` has `τ`-compact endpoints in `C`.
  let ft (t : Shrink.{u} T) : (Δ[1] : SSet.{u + 1}) ⟶ C := ((equivShrink.{u} T).symm t).1
  let lam0 (t : Shrink.{u} T) : Cardinal.{u} :=
    (hAcc₀.exists_compact_rank ((arrowEndpoint C 0).app (op ⦋0⦌) (arrowVertex (ft t)))).choose
  have hlam0 (t : Shrink.{u} T) :=
    (hAcc₀.exists_compact_rank ((arrowEndpoint C 0).app (op ⦋0⦌) (arrowVertex (ft t)))).choose_spec
  let lam1 (t : Shrink.{u} T) : Cardinal.{u} :=
    (hAcc₀.exists_compact_rank ((arrowEndpoint C 1).app (op ⦋0⦌) (arrowVertex (ft t)))).choose
  have hlam1 (t : Shrink.{u} T) :=
    (hAcc₀.exists_compact_rank ((arrowEndpoint C 1).app (op ⦋0⦌) (arrowVertex (ft t)))).choose_spec
  let supLam : Cardinal.{u} := ⨆ t : Shrink.{u} T, max (lam0 t) (lam1 t)
  let μ : Cardinal.{u} := max Cardinal.aleph0 (max κ₀ supLam)
  let τ : Cardinal.{u} := Order.succ (2 ^ μ)
  have hμ₀ : Cardinal.aleph0 ≤ μ := le_max_left _ _
  have hτReg : τ.IsRegular :=
    Cardinal.isRegular_succ (le_trans hμ₀ (Cardinal.cantor μ).le)
  have hτ₀ : Cardinal.aleph0 < τ :=
    lt_of_le_of_lt (le_trans hμ₀ (Cardinal.cantor μ).le) (Order.lt_succ _)
  have hSharp : HasSharpCardinalBound κ₀ τ :=
    hasSharpCardinalBound_succ_two_pow (le_trans (le_max_left _ _) (le_max_right _ _)) hμ₀
  have hAccτ : IsKappaAccessibleQuasicategory.{u + 1, u, u} C τ :=
    hAcc₀.of_hasSharpCardinalBound hτReg hSharp
  -- Step 2: Every generator `f ∈ T` lies in `compactSaturatedProperty S τ`, hence in
  -- `indSaturatedClass S τ`. Since `indSaturatedClass S τ` is strongly saturated, `S ⊆ S''`.
  have hTSub : T ⊆ indSaturatedClass S τ := by
    intro f hf
    let t : Shrink.{u} T := equivShrink.{u} T ⟨f, hf⟩
    have hft : ft t = f :=
      congrArg Subtype.val ((equivShrink.{u} T).symm_apply_apply ⟨f, hf⟩)
    have hSupLeτ : supLam ≤ τ :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
        (le_trans (Cardinal.cantor μ).le (Order.le_succ _))
    have hMaxLe : max (lam0 t) (lam1 t) ≤ τ :=
      le_trans (le_ciSup Cardinal.bddAbove_of_small t) hSupLeτ
    have h0 : IsKappaCompactObject.{u + 1, u, u} τ
        ((arrowEndpoint C 0).app (op ⦋0⦌) (arrowVertex f)) := by
      rw [← hft]
      exact (hlam0 t).2.2.of_le hτReg (le_trans (le_max_left _ _) hMaxLe)
    have h1 : IsKappaCompactObject.{u + 1, u, u} τ
        ((arrowEndpoint C 1).app (op ⦋0⦌) (arrowVertex f)) := by
      rw [← hft]
      exact (hlam1 t).2.2.of_le hτReg (le_trans (le_max_right _ _) hMaxLe)
    apply indSaturatedClass_mem_of_compact hτReg
    refine ⟨?_, h0, h1⟩
    change edgeOfArrowVertex (arrowVertex f) ∈ S
    rw [edgeOfArrowVertex_arrowVertex]
    exact hTS hf
  have hSSub : S ⊆ indSaturatedClass S τ := by
    intro f hf
    rw [← hTClosure] at hf
    exact (stronglySaturatedClosure_subset_iff
      (isStronglySaturated_indSaturatedClass hτ₀ hLoc hColim hAccτ hS)).2 hTSub hf
  -- Step 3: Local `u`-smallness and `u`-small colimit closure of `D ⊆ E`.
  have hELoc : IsLocallySmallQuasicategory.{u, u + 1} E :=
    isLocallySmall_functor_of_small inferInstance hLoc
  have hDLoc : IsLocallySmallQuasicategory.{u, u + 1} (D : SSet.{u + 1}) := by
    intro x y
    have hi : IsIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap D.ι x y) :=
      isIso_rightMappingSpaceMap_fullSubcategory_ι (saturatedArrowProperty S) x y
    obtain ⟨S₀, hS₀small, hS₀kan, g₀, hg₀⟩ := hELoc (D.ι.app (op ⦋0⦌) x) (D.ι.app (op ⦋0⦌) y)
    exact ⟨S₀, hS₀small, hS₀kan,
      g₀ ≫ (rightMappingSpaceIso _ _).hom ≫
        inv (LeanFormalizations.Quasicategories.rightMappingSpaceMap D.ι x y) ≫
        (rightMappingSpaceIso x y).inv,
      simplicialGeometricWeakEquivalences.comp_mem _ _ hg₀
        (simplicialGeometricWeakEquivalences.of_isIso _)⟩
  have hDColim : PresheafAmbient.AdmitsSmallColimits.{u, u + 1} (D : SSet.{u + 1}) :=
    hS.admitsSmallColimits_saturatedArrowSubcategory hColim
  have hDFilt : HasSmallKappaFilteredColimits.{u + 1, u, u} (D : SSet.{u + 1}) τ :=
    ⟨inferInstance, hτReg, fun _ p ↦ hDColim p⟩
  -- Inclusion `D.ι : D ⟶ E` preserves all `u`-small colimits (because `D` is closed under
  -- `u`-small colimits in `E`).
  have hDIotaColim {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
      (c : simplicialRightCone K ⟶ (D : SSet.{u + 1})) (hc : IsColimitDiagram c) :
      IsColimitDiagram (c ≫ D.ι) := by
    let b : K ⟶ (D : SSet.{u + 1}) := simplicialRightConeDiagram.app K ≫ c
    obtain ⟨q0, hqBase0, hqCol0⟩ :=
      exists_colimitDiagram_functorSimplicialSet (b ≫ D.ι) (fun _ ↦ hColim _)
    let q : simplicialRightCone K ⟶ E := q0
    have hqBase : simplicialRightConeDiagram.app K ≫ q = b ≫ D.ι := hqBase0
    have hqCol : IsColimitDiagram q := hqCol0
    have hApexMem : edgeOfArrowVertex (q.app (op ⦋0⦌) (simplicialRightConeVertex K)) ∈ S := by
      refine hS.colimit inferInstance hqCol fun x ↦ ?_
      rw [hqBase]
      exact (mem_saturatedArrowSubcategory_vertex S _).1 ((b.app (op ⦋0⦌) x).property)
    have hRange : SSet.Subcomplex.range q ≤ D := by
      apply simplicialJoin_range_le_fullSubcategory (saturatedArrowProperty S) q
      · have hBaseInl : simplicialJoinInl K (Δ[0] : SSet.{u + 1}) ≫ q = b ≫ D.ι := hqBase
        change SSet.Subcomplex.range (simplicialJoinInl K (Δ[0] : SSet.{u + 1}) ≫ q) ≤ D
        rw [hBaseInl]
        exact (Subfunctor.range_comp_le b D.ι).trans (by rw [Subfunctor.range_ι])
      · apply range_le_fullSubcategory_of_vertices
        intro v
        have hv : v = stdSimplex.obj₀Equiv.symm 0 := stdSimplex.obj₀Equiv.injective (Fin.eq_zero _)
        subst hv
        change edgeOfArrowVertex ((simplicialRightConePoint.app K ≫ q).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0)) ∈ S
        rw [NatTrans.comp_app_apply, simplicialRightConePoint_zero]
        exact hApexMem
    let qD : simplicialRightCone K ⟶ (D : SSet.{u + 1}) := SSet.Subcomplex.lift q hRange
    have hqD_ι : qD ≫ D.ι = q := SSet.Subcomplex.lift_ι q hRange
    have hqD_base : simplicialRightConeDiagram.app K ≫ qD = b :=
      (cancel_mono D.ι).1 (by rw [Category.assoc, hqD_ι, hqBase])
    have hqD_col : IsColimitDiagram qD :=
      isColimitDiagram_of_fullSubcategory (saturatedArrowProperty S) qD (hqD_ι.symm ▸ hqCol)
    let : (D : SSet.{u + 1}).op.Quasicategory := quasicategory_op
    let : E.op.Quasicategory := quasicategory_op
    have hOpBaseEq : simplicialLeftConeDiagram.app K.op ≫ oppositeCoconeDiagram qD =
        simplicialLeftConeDiagram.app K.op ≫ oppositeCoconeDiagram c :=
      (oppositeCoconeDiagram_restrict qD).trans
        ((congrArg opFunctor.map hqD_base).trans (oppositeCoconeDiagram_restrict c).symm)
    have hOpHom : AreHomotopic (oppositeCoconeDiagram qD) (oppositeCoconeDiagram c) :=
      areHomotopic_of_isLimitDiagram_of_areHomotopic_base
        ((isColimitDiagram_iff_isLimitDiagram_opposite qD).1 hqD_col)
        ((isColimitDiagram_iff_isLimitDiagram_opposite c).1 hc)
        (hOpBaseEq ▸ AreHomotopic.refl _)
    have hOpComp : AreHomotopic (oppositeCoconeDiagram q) (oppositeCoconeDiagram (c ≫ D.ι)) := by
      rw [← hqD_ι, oppositeCoconeDiagram_postcomp, oppositeCoconeDiagram_postcomp]
      exact hOpHom.comp_right (opFunctor.map D.ι)
    exact (isColimitDiagram_iff_isLimitDiagram_opposite (c ≫ D.ι)).2
      ((isLimitDiagram_iff_of_areHomotopic hOpComp).1
        ((isColimitDiagram_iff_isLimitDiagram_opposite q).1 hqCol))
  -- Step 4: Essentially `u`-small full subcategory `B₀ ⊆ D` of `τ`-compact objects in `D`
  -- generating `D` under `u`-small `τ`-filtered colimits.
  let B₀ := fullSubcategory E (compactSaturatedProperty S τ)
  let : (B₀ : SSet.{u + 1}).Quasicategory :=
    (inferInstance : (fullSubcategory E (compactSaturatedProperty S τ) : SSet.{u + 1}).Quasicategory)
  have hB₀leD : B₀ ≤ D := by
    intro d σ hσ
    apply (mem_fullSubcategory_obj (saturatedArrowProperty S) σ).2
    intro v
    exact ((mem_fullSubcategory_obj (compactSaturatedProperty S τ) σ).1 hσ v).1
  let inc : (B₀ : SSet.{u + 1}) ⟶ (D : SSet.{u + 1}) := SSet.Subcomplex.homOfLE hB₀leD
  have hIncIota : inc ≫ D.ι = B₀.ι := SSet.Subcomplex.homOfLE_ι hB₀leD
  obtain ⟨M, hMs, hMq, fM, hfM⟩ := isEssentiallySmall_compactSaturated hLoc hAccτ S
  let : M.Quasicategory := hMq
  let : FunctorToTypes.Small.{u} M := hMs
  let g : M ⟶ (D : SSet.{u + 1}) := fM ≫ inc
  have hgFF : SimplicialMap.IsFullyFaithful g := by
    rw [SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap]
    intro x y
    let : (LeanFormalizations.Quasicategories.rightMappingSpace x y).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
    let : (LeanFormalizations.Quasicategories.rightMappingSpace
        (fM.app (op ⦋0⦌) x) (fM.app (op ⦋0⦌) y)).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
    let : (LeanFormalizations.Quasicategories.rightMappingSpace
        (g.app (op ⦋0⦌) x) (g.app (op ⦋0⦌) y)).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
    let : (LeanFormalizations.Quasicategories.rightMappingSpace
        (B₀.ι.app (op ⦋0⦌) (fM.app (op ⦋0⦌) x))
        (B₀.ι.app (op ⦋0⦌) (fM.app (op ⦋0⦌) y))).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
    have h1 := ((LeanFormalizations.Quasicategories.categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse
      fM).1 hfM).2 x y
    have h1Iso : IsIso (toKanHomotopyCategory.{u + 1}.map
        (LeanFormalizations.Quasicategories.rightMappingSpaceMap fM x y)) :=
      (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 h1
    have hB₀Iso : IsIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap B₀.ι
        (fM.app (op ⦋0⦌) x) (fM.app (op ⦋0⦌) y)) :=
      isIso_rightMappingSpaceMap_fullSubcategory_ι (compactSaturatedProperty S τ) _ _
    have hDIso : IsIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap D.ι
        (g.app (op ⦋0⦌) x) (g.app (op ⦋0⦌) y)) :=
      isIso_rightMappingSpaceMap_fullSubcategory_ι (saturatedArrowProperty S) _ _
    have hIncComp : LeanFormalizations.Quasicategories.rightMappingSpaceMap inc
          (fM.app (op ⦋0⦌) x) (fM.app (op ⦋0⦌) y) ≫
        LeanFormalizations.Quasicategories.rightMappingSpaceMap D.ι
          (g.app (op ⦋0⦌) x) (g.app (op ⦋0⦌) y) =
        LeanFormalizations.Quasicategories.rightMappingSpaceMap B₀.ι
          (fM.app (op ⦋0⦌) x) (fM.app (op ⦋0⦌) y) :=
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp inc D.ι
        (fM.app (op ⦋0⦌) x) (fM.app (op ⦋0⦌) y)).symm
    have : IsIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap inc
          (fM.app (op ⦋0⦌) x) (fM.app (op ⦋0⦌) y) ≫
        LeanFormalizations.Quasicategories.rightMappingSpaceMap D.ι
          (g.app (op ⦋0⦌) x) (g.app (op ⦋0⦌) y)) :=
      hIncComp.symm ▸ hB₀Iso
    have hIncIso : IsIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap inc
        (fM.app (op ⦋0⦌) x) (fM.app (op ⦋0⦌) y)) :=
      IsIso.of_isIso_comp_right _
        (LeanFormalizations.Quasicategories.rightMappingSpaceMap D.ι
          (g.app (op ⦋0⦌) x) (g.app (op ⦋0⦌) y))
    have hIncKanIso : IsIso (toKanHomotopyCategory.{u + 1}.map
        (LeanFormalizations.Quasicategories.rightMappingSpaceMap inc
          (fM.app (op ⦋0⦌) x) (fM.app (op ⦋0⦌) y))) :=
      (toKanHomotopyCategory.{u + 1}).map_isIso _
    apply (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
    dsimp only [g]
    rw [LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp, Functor.map_comp]
    infer_instance
  have hgComp (m : M _⦋0⦌) : IsKappaCompactObject.{u + 1, u, u} τ (g.app (op ⦋0⦌) m) := by
    let x : (D : SSet.{u + 1}) _⦋0⦌ := g.app (op ⦋0⦌) m
    have hxE : IsKappaCompactObject.{u + 1, u, u} τ (D.ι.app (op ⦋0⦌) x) := by
      have hEq : D.ι.app (op ⦋0⦌) x = B₀.ι.app (op ⦋0⦌) (fM.app (op ⦋0⦌) m) := by
        change ((fM ≫ inc ≫ D.ι).app (op ⦋0⦌)) m = _
        rw [hIncIota]; rfl
      rw [hEq]
      exact isKappaCompactObject_of_compactSaturatedProperty
        ((mem_fullSubcategory_obj_zero (compactSaturatedProperty S τ) _).1
          (fM.app (op ⦋0⦌) m).property)
    refine ⟨hDFilt, fun {K} _ hKFilt c hc ↦ ?_⟩
    have hcE : IsColimitDiagram (c ≫ D.ι) := hDIotaColim c hc
    have hTestE : IsColimitDiagram (compactTestCone (D.ι.app (op ⦋0⦌) x) (c ≫ D.ι)) :=
      hxE.2 hKFilt (c ≫ D.ι) hcE
    have hZig : LeftFibrationCovariantZigzag
        (sliceRestrictionLocal (SSet.const (X := Δ[0]) x) c)
        (sliceRestrictionLocal (SSet.const (X := Δ[0]) (D.ι.app (op ⦋0⦌) x)) (c ≫ D.ι)) := by
      apply pointSliceRestriction_zigzag_local x c D.ι rfl
      intro y
      apply (hasSimplicialHomotopyInverse_leftMappingSpaceMap_iff_rightMappingSpaceMap D.ι _ _).2
      let w := SSet.yonedaEquiv (y ≫ c)
      let : (LeanFormalizations.Quasicategories.rightMappingSpace x w).KanComplex :=
        LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x w
      let : (LeanFormalizations.Quasicategories.rightMappingSpace
          (D.ι.app (op ⦋0⦌) x) (D.ι.app (op ⦋0⦌) w)).KanComplex :=
        LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
      have : IsIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap D.ι x w) :=
        isIso_rightMappingSpaceMap_fullSubcategory_ι (saturatedArrowProperty S) x w
      exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
        ((toKanHomotopyCategory.{u + 1}).map_isIso _)
    apply (isColimitDiagram_compactTestCone_iff x c).2
    exact (LeftFibrationCovariantZigzag.geometric_restriction_iff hZig
      (simplicialRightConeDiagram.app K)).2
      ((isColimitDiagram_compactTestCone_iff (D.ι.app (op ⦋0⦌) x) (c ≫ D.ι)).1 hTestE)
  obtain ⟨fMInv, _, hfMInv⟩ := (SSet.categoricalEquivalences_iff_exists_inverse fM).1 hfM
  have hHomInv : AreHomotopic (fMInv ≫ fM) (𝟙 (B₀ : SSet.{u + 1})) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hfMInv
  refine ⟨hDLoc, τ, hDFilt, M, inferInstance, inferInstance, g, hgFF, hgComp, fun v ↦ ?_⟩
  have hvS : edgeOfArrowVertex v.val ∈ S :=
    (mem_saturatedArrowSubcategory_vertex S v.val).1 v.property
  obtain ⟨I, hSmallI, hIFilt, dB, qE, hqEBase, hqECol, ⟨eE⟩⟩ := hSSub hvS
  let : FunctorToTypes.Small.{u} I := hSmallI
  let dM : I ⟶ M := dB ≫ fMInv
  obtain ⟨cD, hcDBase, hcDCol⟩ := hDColim (dM ≫ g)
  have hcDECol : IsColimitDiagram (cD ≫ D.ι) := hDIotaColim cD hcDCol
  have hBaseHom : AreHomotopic (simplicialRightConeDiagram.app I ≫ (cD ≫ D.ι))
      (simplicialRightConeDiagram.app I ≫ qE) := by
    rw [← Category.assoc, hcDBase, hqEBase]
    change AreHomotopic ((dB ≫ fMInv) ≫ (fM ≫ inc) ≫ D.ι) (dB ≫ B₀.ι)
    have hEq : (dB ≫ fMInv) ≫ (fM ≫ inc) ≫ D.ι = dB ≫ (fMInv ≫ fM) ≫ B₀.ι := by
      rw [Category.assoc fM inc, hIncIota]
      simp only [Category.assoc]
    rw [hEq]
    have h1 := (hHomInv.comp_right B₀.ι).comp_left dB
    rw [Category.id_comp] at h1
    simpa only [Category.assoc] using h1
  obtain ⟨eAp⟩ := nonempty_iso_colimitConeApex_of_areHomotopic_base hcDECol hqECol hBaseHom
  have hApexEq : colimitConeApex (cD ≫ D.ι) =
      D.ι.app (op ⦋0⦌) (cD.app (op ⦋0⦌) (simplicialRightConeVertex I)) := by
    change (simplicialRightConePoint.app I ≫ cD ≫ D.ι).app (op ⦋0⦌) _ = _
    rw [← Category.assoc, NatTrans.comp_app_apply, NatTrans.comp_app_apply,
      ← simplicialRightConePoint_zero]
    refine congrArg (D.ι.app (op ⦋0⦌)) (congrArg (cD.app (op ⦋0⦌))
      (congrArg ((simplicialRightConePoint.app I).app (op ⦋0⦌)) ?_))
    exact stdSimplex.obj₀Equiv.injective ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
  obtain ⟨ffD⟩ := (isFullyFaithful_fullSubcategory_ι (saturatedArrowProperty S)).ordinary
  have eInE : (SSet.mapHomotopyCategory D.ι).obj
        (SSet.HomotopyCategory.mk (cD.app (op ⦋0⦌) (simplicialRightConeVertex I))) ≅
      (SSet.mapHomotopyCategory D.ι).obj (SSet.HomotopyCategory.mk v) := by
    rw [SSet.mapHomotopyCategory_obj_mk, SSet.mapHomotopyCategory_obj_mk, ← hApexEq]
    have hvEq : arrowVertex (edgeOfArrowVertex v.val) = D.ι.app (op ⦋0⦌) v :=
      arrowVertex_edgeOfArrowVertex v.val
    rw [← hvEq]
    exact eAp ≪≫ eE
  exact ⟨I, inferInstance, hIFilt, dM, cD, hcDBase, hcDCol, ⟨ffD.preimageIso eInE⟩⟩

/-- **HTT Lemma 5.5.4.14, `(3) ⇒ (2)`.** On a presentable quasicategory `C`, any strongly
saturated edge set `S` that is small-generated under strong saturation cuts out a presentable
arrow subcomplex `saturatedArrowSubcategory S`. -/
theorem LocalEquivalences.IsStronglySaturated.isPresentable_of_isSmallGenerated
    {C : SSet.{u + 1}} [C.Quasicategory]
    (hC : IsPresentableQuasicategory.{u, u + 1} C)
    {S : Set ((Δ[1] : SSet.{u + 1}) ⟶ C)}
    (hS : LocalEquivalences.IsStronglySaturated.{u + 1, u} S)
    (hGenS : IsSmallGeneratedStronglySaturated.{u + 1, u} S) :
    IsPresentableQuasicategory.{u, u + 1} (saturatedArrowSubcategory S : SSet.{u + 1}) :=
  hS.isPresentable_of_isAccessible hC.2 (hS.isAccessible_of_isSmallGenerated hC hGenS)

/-- **HTT Lemma 5.5.4.14, `(2) ⇒ (3)`.** When `C` has `u`-small colimits and
`saturatedArrowSubcategory S` is presentable, `S` is `u`-small-generated under strong
saturation. -/
theorem LocalEquivalences.IsStronglySaturated.isSmallGenerated_of_isPresentable
    {C : SSet.{v}} [C.Quasicategory]
    (hCol : PresheafAmbient.AdmitsSmallColimits.{u, v} C)
    {S : Set ((Δ[1] : SSet.{v}) ⟶ C)}
    (hS : LocalEquivalences.IsStronglySaturated.{v, u} S)
    (hPres : IsPresentableQuasicategory.{u, v} (saturatedArrowSubcategory S : SSet.{v})) :
    IsSmallGeneratedStronglySaturated.{v, u} S :=
  hS.isSmallGenerated_of_isAccessible hCol hPres.1

/-- **HTT Lemma 5.5.4.14, `(1) ↔ (2)`.** For a strongly saturated edge set `S` in a
quasicategory `C` with `u`-small colimits, accessibility and presentability of
`saturatedArrowSubcategory S` coincide. -/
theorem LocalEquivalences.IsStronglySaturated.isAccessible_iff_isPresentable
    {C : SSet.{v}} [C.Quasicategory]
    (hCol : PresheafAmbient.AdmitsSmallColimits.{u, v} C)
    {S : Set ((Δ[1] : SSet.{v}) ⟶ C)}
    (hS : LocalEquivalences.IsStronglySaturated.{v, u} S) :
    IsAccessibleQuasicategory.{u, v} (saturatedArrowSubcategory S : SSet.{v}) ↔
      IsPresentableQuasicategory.{u, v} (saturatedArrowSubcategory S : SSet.{v}) :=
  ⟨hS.isPresentable_of_isAccessible hCol, fun h ↦ h.1⟩

/-- **HTT Lemma 5.5.4.14, `(1) ↔ (3)`.** For a strongly saturated edge set `S` in a presentable
quasicategory `C`, accessibility of `saturatedArrowSubcategory S` is equivalent to small
generation of `S` under strong saturation. -/
theorem LocalEquivalences.IsStronglySaturated.isAccessible_iff_isSmallGenerated
    {C : SSet.{u + 1}} [C.Quasicategory]
    (hC : IsPresentableQuasicategory.{u, u + 1} C)
    {S : Set ((Δ[1] : SSet.{u + 1}) ⟶ C)}
    (hS : LocalEquivalences.IsStronglySaturated.{u + 1, u} S) :
    IsAccessibleQuasicategory.{u, u + 1} (saturatedArrowSubcategory S : SSet.{u + 1}) ↔
      IsSmallGeneratedStronglySaturated.{u + 1, u} S :=
  ⟨hS.isSmallGenerated_of_isAccessible hC.2, hS.isAccessible_of_isSmallGenerated hC⟩

/-- **HTT Lemma 5.5.4.14, `(2) ↔ (3)`.** For a strongly saturated edge set `S` in a presentable
quasicategory `C`, presentability of `saturatedArrowSubcategory S` is equivalent to small
generation of `S` under strong saturation. -/
theorem LocalEquivalences.IsStronglySaturated.isPresentable_iff_isSmallGenerated
    {C : SSet.{u + 1}} [C.Quasicategory]
    (hC : IsPresentableQuasicategory.{u, u + 1} C)
    {S : Set ((Δ[1] : SSet.{u + 1}) ⟶ C)}
    (hS : LocalEquivalences.IsStronglySaturated.{u + 1, u} S) :
    IsPresentableQuasicategory.{u, u + 1} (saturatedArrowSubcategory S : SSet.{u + 1}) ↔
      IsSmallGeneratedStronglySaturated.{u + 1, u} S :=
  ⟨hS.isSmallGenerated_of_isPresentable hC.2, hS.isPresentable_of_isSmallGenerated hC⟩

/-- **HTT Lemma 5.5.4.14 (April 9, 2017 edition, pp. 480–482).** For a strongly saturated edge
set `S` in a presentable quasicategory `C`, accessibility of `saturatedArrowSubcategory S`,
presentability of `saturatedArrowSubcategory S`, and small generation of `S` under strong
saturation are mutually equivalent. -/
theorem LocalEquivalences.IsStronglySaturated.isAccessible_isPresentable_isSmallGenerated_tfae
    {C : SSet.{u + 1}} [C.Quasicategory]
    (hC : IsPresentableQuasicategory.{u, u + 1} C)
    {S : Set ((Δ[1] : SSet.{u + 1}) ⟶ C)}
    (hS : LocalEquivalences.IsStronglySaturated.{u + 1, u} S) :
    List.TFAE
      [IsAccessibleQuasicategory.{u, u + 1} (saturatedArrowSubcategory S : SSet.{u + 1}),
       IsPresentableQuasicategory.{u, u + 1} (saturatedArrowSubcategory S : SSet.{u + 1}),
       IsSmallGeneratedStronglySaturated.{u + 1, u} S] := by
  tfae_have 1 → 2 := hS.isPresentable_of_isAccessible hC.2
  tfae_have 2 → 3 := hS.isSmallGenerated_of_isPresentable hC.2
  tfae_have 3 → 1 := hS.isAccessible_of_isSmallGenerated hC
  tfae_finish

end

end HigherToposTheory
