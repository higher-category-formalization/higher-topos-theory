module

public import HigherToposTheory.Chapter5.DiagramSliceConeSectionComparison
import HigherToposTheory.Chapter4.StrictCanonicalSections
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import HigherToposTheory.Chapter2.OneSidedFibrationsKanBase

/-!
# Reading the original section lift on a strict vertex fiber

Restricting the chosen diagram cylinder to a point commutes with its
section transport, after the canonical pullback identifications.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  HomotopicalAlgebra Opposite SSet
open LeanFormalizations.Quasicategories KanHomotopyCategory
open HigherToposTheory.DiagramSliceAdjunction HigherToposTheory.PresentableSectionLocalization
open scoped Simplicial SSet.modelCategoryQuillen

universe v

namespace HigherToposTheory

noncomputable section

private theorem target_point_section_comparison {X Y B : SSet.{v}} {s : X ⟶ (Δ[0] : SSet.{v})} {q : Y ⟶ B}
    {b : (Δ[0] : SSet.{v}) ⟶ B} (m : Over.mk s ⟶ Over.mk (pullback.snd q b)) :
    sectionMapOfLift m ≫ (pointSectionSpaceIso q b).hom =
      ((pointSectionSpaceIso s (𝟙 (Δ[0] : SSet.{v}))).hom ≫ pullback.fst s (𝟙 (Δ[0] : SSet.{v}))) ≫ m.left := by
  let T := sectionSpace s (𝟙 (Δ[0] : SSet.{v}))
  let pt : T ⟶ (Δ[0] : SSet.{v}) ⊗ T := lift (stdSimplex.isTerminalObj₀.from T) (𝟙 T)
  let f := (sectionSpaceHomEquiv s (𝟙 (Δ[0] : SSet.{v})) T (𝟙 T)).val
  let e₀ := (pointSectionSpaceIso s (𝟙 (Δ[0] : SSet.{v}))).hom
  let e₁ := (pointSectionSpaceIso q b).hom
  have h₀ : e₀ ≫ pullback.fst s (𝟙 (Δ[0] : SSet.{v})) = pt ≫ f := by
    simpa only [Category.id_comp] using RelativeNerve.pointSectionSpaceIso_family s (𝟙 (Δ[0] : SSet.{v})) (𝟙 T)
  have h₁ : sectionMapOfLift m ≫ e₁ ≫ pullback.fst q b = pt ≫ f ≫ m.left ≫ pullback.fst q b := by
    rw [RelativeNerve.pointSectionSpaceIso_family, ← Category.id_comp (sectionMapOfLift m),
      sectionMapOfLift_apply]
  apply pullback.hom_ext
  · change (sectionMapOfLift m ≫ e₁) ≫ pullback.fst q b =
      ((e₀ ≫ pullback.fst s (𝟙 (Δ[0] : SSet.{v}))) ≫ m.left) ≫ pullback.fst q b
    rw [Category.assoc (sectionMapOfLift m), h₁, h₀, Category.assoc, Category.assoc]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem hasSimplicialHomotopyInverse_of_pointSectionMap {X Y B : SSet.{v}}
    {s : X ⟶ (Δ[0] : SSet.{v})} {q : Y ⟶ B} {b : (Δ[0] : SSet.{v}) ⟶ B} (m : Over.mk s ⟶ Over.mk (pullback.snd q b))
    (hs : leftFibrations s) (hq : leftFibrations q)
    (h : HasSimplicialHomotopyInverse (sectionMapOfLift m)) : HasSimplicialHomotopyInverse m.left := by
  let : (Δ[0] : SSet.{v}).KanComplex := kanComplex_standardPoint
  let : Fibration s := fibration_of_isLeftFibration_of_kanComplex s ((isLeftFibration_iff_leftFibrations s).2 hs)
  let X' : KanHomotopyCategory.{v} := ⟨X, isFibrant_of_fibration s⟩
  let Y' : KanHomotopyCategory.{v} := ⟨_, kanComplex_pullback_of_leftFibrations q hq b⟩
  let U := diagramSectionKanObject s hs (𝟙 (Δ[0] : SSet.{v}))
  let V := diagramSectionKanObject q hq b
  let e₀ : U.obj ≅ X := pointSectionSpaceIso s (𝟙 (Δ[0] : SSet.{v})) ≪≫ asIso (pullback.fst s (𝟙 (Δ[0] : SSet.{v})))
  let e₁ := pointSectionSpaceIso q b
  let j : U ≅ X' := kanClassIso e₀
  let k : V ≅ Y' := kanClassIso e₁
  let f : U ⟶ V := classOf (sectionMapOfLift m)
  let g : X' ⟶ Y' := classOf m.left
  let : IsIso f := (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 h
  have he : f ≫ k.hom = j.hom ≫ g := by
    dsimp only [f, g, j, k]
    rw [kanClassIso_hom, kanClassIso_hom, ← classOf_comp, ← classOf_comp]
    exact congrArg (classOf (X := U) (Y := Y')) (target_point_section_comparison m)
  let : IsIso (j.hom ≫ g) := he ▸ inferInstanceAs (IsIso (f ≫ k.hom))
  exact (isIso_classOf_iff_hasSimplicialHomotopyInverse (X := X') (Y := Y') m.left).1
    (IsIso.of_isIso_comp_left j.hom g)

private abbrev apexProjection {C : SSet.{v}} (x : C _⦋0⦌) :=
  simplicialUndercategoryProjection (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)

/-- The restriction of the same diagram cylinder at an actual vertex. -/
@[expose] def coneCylinderAtPoint {C D K : SSet.{v}} {p : K ⟶ C} {F : C ⟶ D} {d : K ⟶ D}
    (h : SSet.Homotopy (p ≫ F) d) (i : (Δ[0] : SSet.{v}) ⟶ K) : SSet.Homotopy ((i ≫ p) ≫ F) (i ≫ d) where
  h := (i ▷ (Δ[1] : SSet.{v})) ≫ h.h
  h₀ := by
    change SSet.ι₀ ≫ _ = (i ≫ p) ≫ F
    rw [SSet.ι₀_comp_assoc, h.h₀, Category.assoc]
  h₁ := by
    change SSet.ι₁ ≫ _ = i ≫ d
    rw [SSet.ι₁_comp_assoc, h.h₁]
  rel := ((SSet.Subcomplex.isInitialBot (X := (Δ[0] : SSet.{v}))).isInitialObj
    (tensorRight (Δ[1] : SSet.{v}))).hom_ext _ _

private theorem exists_apexSectionTransportAtPoint {C D K : SSet.{v}} {p : K ⟶ C}
    {F : C ⟶ D} {d : K ⟶ D} {h : SSet.Homotopy (p ≫ F) d} (x : C _⦋0⦌)
    (L : SectionTransportLift (pullback.snd (apexProjection x) p)
      (apexProjection (F.app (op ⦋0⦌) x)) h (ambientSectionMap p F x)) (i : (Δ[0] : SSet.{v}) ⟶ K) :
    let q := apexProjection (F.app (op ⦋0⦌) x)
    let e₀ := pullbackLeftPullbackSndIso (apexProjection x) p i
    let e₁ := pullbackLeftPullbackSndIso q d i
    ∃ A : SectionTransportLift (pullback.snd (apexProjection x) (i ≫ p)) q (coneCylinderAtPoint h i)
        (ambientSectionMap (i ≫ p) F x),
      e₀.hom ≫ A.target.left = vertexFiberMap _ _ L.target.left L.target.w i ≫ e₁.hom := by
  intro q e₀ e₁
  let r := apexProjection x
  let s := pullback.snd r p
  let s' := pullback.snd r (i ≫ p)
  let j := e₀.inv ≫ pullback.fst s i
  have hjs : j ≫ s = s' ≫ i := by
    have he : e₀.hom ≫ s' = pullback.snd s i := pullbackLeftPullbackSndIso_hom_snd r p i
    rw [Category.assoc, pullback.condition, ← he]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have hjf : j ≫ ambientSectionMap p F x = ambientSectionMap (i ≫ p) F x := by
    simpa only [j, Category.assoc] using ambientSectionMap_pullback p F x i
  let A : SectionTransportLift s' q (coneCylinderAtPoint h i) (ambientSectionMap (i ≫ p) F x) :=
    { cyl := (j ▷ (Δ[1] : SSet.{v})) ≫ L.cyl
      source := by rw [SSet.ι₀_comp_assoc, L.source, hjf]
      over := by
        change ((j ▷ (Δ[1] : SSet.{v})) ≫ L.cyl) ≫ q = (s' ▷ (Δ[1] : SSet.{v})) ≫ ((i ▷ (Δ[1] : SSet.{v})) ≫ h.h)
        rw [Category.assoc, L.over, ← Category.assoc (j ▷ (Δ[1] : SSet.{v})), ← comp_whiskerRight, hjs,
          comp_whiskerRight, Category.assoc] }
  refine ⟨A, ?_⟩
  apply pullback.hom_ext
  · let m := vertexFiberMap s (pullback.snd q d) L.target.left L.target.w i
    let θ := SSet.ι₁ ≫ L.cyl
    let π := pullback.fst q (i ≫ d)
    have hL : L.target.left ≫ pullback.fst q d = θ := L.target_left_fst
    have hA : A.target.left ≫ π = j ≫ θ := by
      rw [A.target_left_fst]
      change SSet.ι₁ ≫ (j ▷ (Δ[1] : SSet.{v})) ≫ L.cyl = j ≫ θ
      rw [SSet.ι₁_comp_assoc]
    have hm : m ≫ pullback.fst (pullback.snd q d) i = pullback.fst s i ≫ L.target.left :=
      pullback.lift_fst _ _ _
    have hv : e₀.hom ≫ j = pullback.fst s i := Iso.hom_inv_id_assoc e₀ _
    have hp : e₁.hom ≫ π = pullback.fst (pullback.snd q d) i ≫ pullback.fst q d :=
      pullbackLeftPullbackSndIso_hom_fst q d i
    calc
      (e₀.hom ≫ A.target.left) ≫ π = e₀.hom ≫ j ≫ θ := by rw [Category.assoc e₀.hom, hA]
      _ = pullback.fst s i ≫ θ := by rw [← Category.assoc e₀.hom, hv]
      _ = (m ≫ e₁.hom) ≫ π := by
        rw [Category.assoc m e₁.hom, hp, ← Category.assoc m, hm, Category.assoc (pullback.fst s i), hL]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- An equivalence of the point cone map makes the corresponding strict fiber
of the original transport lift an equivalence. -/
theorem hasSimplicialHomotopyInverse_transportFiber_of_pointConeEquivalence
    {C D K : SSet.{v}} [C.Quasicategory] [D.Quasicategory]
    {p : K ⟶ C} {F : C ⟶ D} {d : K ⟶ D} {h : SSet.Homotopy (p ≫ F) d} (x : C _⦋0⦌)
    (L : SectionTransportLift (pullback.snd (simplicialUndercategoryProjection (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)) p)
      (simplicialUndercategoryProjection (SSet.const (F.app (op ⦋0⦌) x) : (Δ[0] : SSet.{v}) ⟶ D)) h (ambientSectionMap p F x)) (i : (Δ[0] : SSet.{v}) ⟶ K)
    (t : Postcomposition (coneCylinderAtPoint h i))
    (ht : IsIso (classOf (X := kanOvercategoryApexFiber (i ≫ p) x)
      (Y := kanOvercategoryApexFiber (i ≫ d) (F.app (op ⦋0⦌) x))
      (overcategoryApexFiberChange (i ≫ p) x (𝟙 (Δ[0] : SSet.{v})) F (Category.id_comp _) ≫
        vertexFiberMap _ _ t.functor t.functor_projection (SSet.const (F.app (op ⦋0⦌) x))))) :
    HasSimplicialHomotopyInverse (vertexFiberMap _ _ L.target.left L.target.w i) := by
  let r := apexProjection x
  let q := apexProjection (F.app (op ⦋0⦌) x)
  let s := pullback.snd r p
  let s' := pullback.snd r (i ≫ p)
  let u := pullback.snd q d
  have hr : leftFibrations r := (isLeftFibration_iff_leftFibrations _).1
    (isLeftFibration_simplicialUndercategoryProjection _)
  have hq : leftFibrations q := (isLeftFibration_iff_leftFibrations _).1
    (isLeftFibration_simplicialUndercategoryProjection _)
  have hs' : leftFibrations s' := leftFibrations.pullback_snd r (i ≫ p) hr
  obtain ⟨A, hA⟩ := exists_apexSectionTransportAtPoint x L i
  have hsection := (coneMap_fixedApex_isIso_iff_sectionTransport (i ≫ p) F x t A).1 ht
  have he := hasSimplicialHomotopyInverse_of_pointSectionMap A.target hs' hq hsection
  let : (Δ[0] : SSet.{v}).KanComplex := kanComplex_standardPoint
  let X : KanHomotopyCategory.{v} := ⟨_, kanComplex_pullback_of_leftFibrations s
    (leftFibrations.pullback_snd r p hr) i⟩
  let X' : KanHomotopyCategory.{v} := ⟨_, kanComplex_pullback_of_leftFibrations r hr (i ≫ p)⟩
  let Y : KanHomotopyCategory.{v} := ⟨_, kanComplex_pullback_of_leftFibrations u
    (leftFibrations.pullback_snd q d hq) i⟩
  let Y' : KanHomotopyCategory.{v} := ⟨_, kanComplex_pullback_of_leftFibrations q hq (i ≫ d)⟩
  let m : X ⟶ Y := classOf (vertexFiberMap _ _ L.target.left L.target.w i)
  let n : X' ⟶ Y' := classOf A.target.left
  let e₀ : X ≅ X' := kanClassIso (pullbackLeftPullbackSndIso r p i)
  let e₁ : Y ≅ Y' := kanClassIso (pullbackLeftPullbackSndIso q d i)
  let : IsIso n := (isIso_classOf_iff_hasSimplicialHomotopyInverse (X := X') (Y := Y') _).2 he
  have hc : e₀.hom ≫ n = m ≫ e₁.hom := by
    dsimp only [e₀, e₁, m, n]
    rw [kanClassIso_hom, kanClassIso_hom, ← classOf_comp, ← classOf_comp]
    exact congrArg (classOf (X := X) (Y := Y')) hA
  let : IsIso (m ≫ e₁.hom) := hc ▸ inferInstanceAs (IsIso (e₀.hom ≫ n))
  exact (isIso_classOf_iff_hasSimplicialHomotopyInverse (X := X) (Y := Y) _).1
    (IsIso.of_isIso_comp_right m e₁.hom)

end

end HigherToposTheory
