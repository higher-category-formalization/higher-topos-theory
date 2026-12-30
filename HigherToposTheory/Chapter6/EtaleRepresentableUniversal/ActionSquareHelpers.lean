module

public import HigherToposTheory.Chapter6.EtaleRepresentableUniversal.EtaleSliceSectionEquiv
public import HigherToposTheory.Chapter6.EtaleRepresentableUniversal.RepresentableUnitIsoCore
public import HigherToposTheory.Chapter6.EtaleRepresentableUniversal.TwoCylinderCoherence
import HigherToposTheory.Chapter1.MappingSpaces
import HigherToposTheory.Chapter1.SpacesComponents
import HigherToposTheory.Chapter1.WeakContractibility
import HigherToposTheory.Chapter2.HFinalContractibility
import HigherToposTheory.Chapter2.HFinalInvariance
import HigherToposTheory.Chapter2.SliceEquivalences
import HigherToposTheory.Chapter2.UniverseLiftLimitDiagrams
import HigherToposTheory.Chapter4.CoherentNerveUnitEquivalence
import HigherToposTheory.Chapter5.UndercategoryNerveMappingSpaces
import HigherToposTheory.Chapter7.SpacesPointClasses
import LeanFormalizations.Quasicategories.CylinderMappingFiberEquivalence
import all HigherToposTheory.Chapter5.CoherentNerveTriangles
import all HigherToposTheory.Chapter5.UndercategoryNerveMappingSpaces

/-!
# Helpers for `ActionSquarePi0`

Small self-contained lemmas connecting `spacesπ₀`, `spacesEdgeOfHom`, `triangleHomotopy`,
`leftMappingSpace`, and `etaleSliceUnderPoint`.
-/

public section

open CategoryTheory CartesianMonoidalCategory EnrichedCategory HomotopicalAlgebra Limits
  MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.SiteSheaves (uliftEdge)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.EtaleRepresentableUniversal

noncomputable section

set_option backward.isDefEq.respectTransparency false

theorem opFunctor_map_etaleSliceOpFunctor_eq {Z : SSet.{u + 1}}
    (hZ : IsInfinityTopos.{u, u + 1} Z) :
    SSet.opFunctor.map (etaleSliceOpFunctor hZ) =
      etaleSliceFunctor.{u} hZ ≫
        (SSet.opFunctorCompOpFunctorIso.app (LTop.{u} : SSet.{u + 2})).inv := by
  dsimp only [etaleSliceOpFunctor]
  rw [Functor.map_comp]
  have h : SSet.opFunctor.map
      (SSet.opFunctorCompOpFunctorIso.app ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z)).inv =
      (SSet.opFunctorCompOpFunctorIso.app ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).op).inv := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
  rw [h]
  exact (SSet.opFunctorCompOpFunctorIso.inv.naturality (etaleSliceFunctor.{u} hZ)).symm

theorem geometric_iff_homotopyInverse_kan {X Y : SSet.{u + 2}} [X.KanComplex] [Y.KanComplex]
    (f : X ⟶ Y) :
    simplicialGeometricWeakEquivalences f ↔ HasSimplicialHomotopyInverse f :=
  (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f).trans
    (LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan f)

theorem isIso_homMk_spacesEdgeOfHom_of_categoricalEquivalences {X Y : KanCat.{u + 2}}
    {f : X ⟶ Y} (hf : SSet.categoricalEquivalences f.hom) :
    IsIso (SSet.HomotopyCategory.homMk (spacesEdgeOfHom f)) := by
  have := X.property; have := Y.property
  exact isIso_homMk_spacesEdgeOfHom f
    ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan f.hom).1 hf)

theorem bijective_spacesπ₀_spacesEdgeOfHom_iff {X Y : KanCat.{u + 2}} (f : X ⟶ Y) :
    Function.Bijective (spacesπ₀.map (SSet.HomotopyCategory.homMk (spacesEdgeOfHom f))) ↔
      Function.Bijective (SSet.mapπ₀ f.hom) := by
  have hEq : (spacesπ₀.map (SSet.HomotopyCategory.homMk (spacesEdgeOfHom f)) :
      π₀ (spaces.vertexEquiv (spaces.ofKan X)).obj → π₀ (spaces.vertexEquiv (spaces.ofKan Y)).obj) =
      SSet.mapπ₀ f.hom := by
    funext c
    rw [spacesπ₀_map_homMk, spacesHom_spacesEdgeOfHom]
  rw [hEq]

theorem bijective_mapπ₀_of_hasSimplicialHomotopyInverse {X Y : SSet.{u + 2}}
    {f : X ⟶ Y} (hf : HasSimplicialHomotopyInverse f) :
    Function.Bijective (SSet.mapπ₀ f) := by
  obtain ⟨g, ⟨H1⟩, ⟨H2⟩⟩ := hf
  have hfg : SSet.mapπ₀ g ∘ SSet.mapπ₀ f = _root_.id := by
    funext c; obtain ⟨x, rfl⟩ := π₀.mk_surjective c
    change SSet.mapπ₀ (f ≫ g) (π₀.mk x) = π₀.mk x
    exact π₀.sound (SliceClassification.homEdge H1 x)
  have hgf : SSet.mapπ₀ f ∘ SSet.mapπ₀ g = _root_.id := by
    funext c; obtain ⟨y, rfl⟩ := π₀.mk_surjective c
    change SSet.mapπ₀ (g ≫ f) (π₀.mk y) = π₀.mk y
    exact π₀.sound (SliceClassification.homEdge H2 y)
  exact ⟨Function.HasLeftInverse.injective ⟨SSet.mapπ₀ g, congrFun hfg⟩,
    Function.HasRightInverse.surjective ⟨SSet.mapπ₀ g, congrFun hgf⟩⟩

theorem bijective_mapπ₀_of_categoricalEquivalences_kan {X Y : SSet.{u + 2}}
    [X.KanComplex] [Y.KanComplex] {f : X ⟶ Y} (hf : SSet.categoricalEquivalences f) :
    Function.Bijective (SSet.mapπ₀ f) :=
  bijective_mapπ₀_of_hasSimplicialHomotopyInverse
    ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan f).1 hf)

theorem isWeaklyContractible_rs_of_isFinal {Z : SSet.{u + 1}} [Z.Quasicategory]
    {t : Z _⦋0⦌} (ht : IsFinal Z t) (W : Z _⦋0⦌) :
    let A := (SSet.uliftFunctor.{u + 2, u + 1}).obj Z
    IsWeaklyContractible (printedYonedaObject (A := A) (ULift.up W) ⟶[SSet.{u + 2}]
      printedYonedaObject (A := A) (ULift.up t)) := by
  intro A
  have : A.Quasicategory := (quasicategory_ulift_iff Z).2 inferInstance
  have hFinA : IsFinal A (ULift.up t) := isFinal_ulift_iff.2 ht
  have hHFin := (SimplicialMap.isHFinal_iff_isFinal (S := A) (ULift.up t)).2 hFinA
  have hTop := (SimplicialMap.isHFinal_iff_topological (X := A) (ULift.up t)).1 hHFin
  have hSing := (TopologicalCategory.isHFinal_iff_singular _).1 hTop
  exact (HigherToposTheory.isHFinal_iff_weakEquivalence
    (C := realizationSingularCategory A) _).1 hSing (printedYonedaObject (A := A) (ULift.up W))

theorem component_eq_of_path {K : SSet.{u + 2}} (γ : (Δ[1] : SSet.{u + 2}) ⟶ K)
    {x y : (Δ[0] : SSet.{u + 2}) ⟶ K}
    (hx : stdSimplex.δ (1 : Fin 2) ≫ γ = x) (hy : stdSimplex.δ (0 : Fin 2) ≫ γ = y) :
    π₀.mk (SSet.yonedaEquiv x) = π₀.mk (SSet.yonedaEquiv y) := by
  let e : K.Edge (SSet.yonedaEquiv x) (SSet.yonedaEquiv y) :=
    SSet.Edge.mk (SSet.yonedaEquiv γ)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, hx])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, hy])
  exact π₀.sound e

theorem exists_edge_to_final {Z : SSet.{u + 1}} [Z.Quasicategory] {t : Z _⦋0⦌}
    (ht : IsFinal Z t) (W : Z _⦋0⦌) : Nonempty (Z.Edge W t) := by
  obtain ⟨hT⟩ := ((SimplicialMap.isHFinal_iff_isFinal t).2 ht).isTerminal_homotopyCategory
  obtain ⟨w, -⟩ := exists_edge_of_homotopyCategory_hom (hT.from (SSet.HomotopyCategory.mk W))
  exact ⟨w⟩

theorem compStruct_to_final {Z : SSet.{u + 1}} [Z.Quasicategory] {X W t : Z _⦋0⦌}
    (ht : IsFinal Z t) (g : Z.Edge W X) (f : Z.Edge X t) (w : Z.Edge W t) :
    Nonempty (g.CompStruct f w) := by
  obtain ⟨hT⟩ := ((SimplicialMap.isHFinal_iff_isFinal t).2 ht).isTerminal_homotopyCategory
  have hEq : SSet.HomotopyCategory.homMk g ≫ SSet.HomotopyCategory.homMk f =
      SSet.HomotopyCategory.homMk w := hT.hom_ext _ _
  exact LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hEq

theorem hoEquivRS_hoULiftHomEquiv_homMk (Z : SSet.{u + 1}) [Z.Quasicategory]
    [((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).Quasicategory]
    {W X : Z _⦋0⦌} (g : Z.Edge W X) :
    hoEquivRS ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z) (ULift.up W) (ULift.up X)
        (hoULiftHomEquiv Z W X (SSet.HomotopyCategory.homMk g)) =
      π₀.mk (SSet.unitHomEquiv _ (singularEdgePoint (edgeULiftUp g))) := by
  rw [hoULiftHomEquiv_homMk, hoEquivRS_homMk]
  rfl

/-- Map on `leftMappingSpace` induced by a simplicial map `q : C ⟶ D` with identifications of the
source and target vertices. -/
def leftMappingSpaceMap_ofEq_map {C D : SSet.{u + 2}} (q : C ⟶ D)
    {u v : C _⦋0⦌} {u' v' : D _⦋0⦌}
    (hu : q.app (op ⦋0⦌) u = u') (hv : q.app (op ⦋0⦌) v = v') :
    leftMappingSpace u v ⟶ leftMappingSpace u' v' :=
  leftMappingSpaceMap q u v ≫ eqToHom (by rw [hu, hv])

/-- A categorical equivalence `q : C ⟶ D` between quasicategories induces a `π₀`-bijection on
`leftMappingSpace`. -/
theorem bijective_mapπ₀_leftMappingSpace_of_categoricalEquivalences {C D : SSet.{u + 2}}
    [C.Quasicategory] [D.Quasicategory] {q : C ⟶ D} (hq : SSet.categoricalEquivalences q)
    {u v : C _⦋0⦌} {u' v' : D _⦋0⦌}
    (hu : q.app (op ⦋0⦌) u = u') (hv : q.app (op ⦋0⦌) v = v') :
    Function.Bijective (SSet.mapπ₀ (leftMappingSpaceMap_ofEq_map q hu hv)) := by
  dsimp only [leftMappingSpaceMap_ofEq_map]
  have hCompMap : SSet.mapπ₀ (leftMappingSpaceMap q u v ≫
      eqToHom (by rw [hu, hv] :
        leftMappingSpace (q.app (op ⦋0⦌) u) (q.app (op ⦋0⦌) v) = leftMappingSpace u' v')) =
      SSet.mapπ₀ (eqToHom (by rw [hu, hv] :
        leftMappingSpace (q.app (op ⦋0⦌) u) (q.app (op ⦋0⦌) v) = leftMappingSpace u' v')) ∘
      SSet.mapπ₀ (leftMappingSpaceMap q u v) := by
    funext c; exact mapπ₀_comp_apply _ _ c
  rw [hCompMap]
  have hEqBij : Function.Bijective
      (SSet.mapπ₀ (eqToHom (by rw [hu, hv] :
        leftMappingSpace (q.app (op ⦋0⦌) u) (q.app (op ⦋0⦌) v) = leftMappingSpace u' v'))) := by
    subst hu hv
    have hId : SSet.mapπ₀ (𝟙 (leftMappingSpace (q.app (op ⦋0⦌) u) (q.app (op ⦋0⦌) v))) = _root_.id := by
      funext c; exact mapπ₀_id_apply c
    simpa [hId] using Function.bijective_id
  refine hEqBij.comp ?_
  have hNat : SSet.mapπ₀ (leftMappingSpaceToCylinderFiber (q.app (op ⦋0⦌) u) (q.app (op ⦋0⦌) v)) ∘
        SSet.mapπ₀ (leftMappingSpaceMap q u v) =
      SSet.mapπ₀ (cylinderMappingFiberMap q u v) ∘
        SSet.mapπ₀ (leftMappingSpaceToCylinderFiber u v) := by
    funext c
    rw [Function.comp_apply, Function.comp_apply, ← mapπ₀_comp_apply, ← mapπ₀_comp_apply,
      leftMappingSpaceToCylinderFiber_naturality q u v]
  have hCyl1 : Function.Bijective (SSet.mapπ₀ (leftMappingSpaceToCylinderFiber u v)) :=
    bijective_mapπ₀_of_hasSimplicialHomotopyInverse
      (hasSimplicialHomotopyInverse_leftMappingSpaceToCylinderFiber u v)
  have hCyl2 : Function.Bijective
      (SSet.mapπ₀ (leftMappingSpaceToCylinderFiber (q.app (op ⦋0⦌) u) (q.app (op ⦋0⦌) v))) :=
    bijective_mapπ₀_of_hasSimplicialHomotopyInverse
      (hasSimplicialHomotopyInverse_leftMappingSpaceToCylinderFiber _ _)
  have hMap : Function.Bijective (SSet.mapπ₀ (cylinderMappingFiberMap q u v)) :=
    bijective_mapπ₀_of_hasSimplicialHomotopyInverse
      (hasSimplicialHomotopyInverse_cylinderMappingFiberMap q hq u v)
  have hComp : Function.Bijective
      (SSet.mapπ₀ (leftMappingSpaceToCylinderFiber (q.app (op ⦋0⦌) u) (q.app (op ⦋0⦌) v)) ∘
        SSet.mapπ₀ (leftMappingSpaceMap q u v)) := by
    rw [hNat]
    exact hMap.comp hCyl1
  exact (Function.Bijective.of_comp_iff' hCyl2 _).1 hComp

private theorem yonedaEquiv_δ_realizationSingular {A : SSet.{u + 2}}
    (G : cosimplicialThickening.obj ⦋2⦌ ⟶ realizationSingularCategory A)
    {i : Fin 3} {x y : A _⦋0⦌} (e : A.Edge x y)
    (hδ : stdSimplex.δ i ≫
        (SSet.yonedaEquiv (X := simplicialNerveFunctor.obj (realizationSingularCategory A))).symm G =
      SSet.yonedaEquiv.symm e.edge ≫ realizationSingularNerveUnit A) :
    (cosimplicialThickening.map (SimplexCategory.δ i)).comp SSet.{u + 2} G =
      SSet.yonedaEquiv (realizationSingularNerveEdge e).val := by
  have h := congrArg SSet.yonedaEquiv hδ
  change SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ i) ≫
    (SSet.yonedaEquiv (X := simplicialNerveFunctor.obj (realizationSingularCategory A))).symm G) = _ at h
  rw [nerveYoneda_pre, Equiv.apply_symm_apply] at h
  exact h

private theorem homMap_realizationSingular_eq {A : SSet.{u + 2}}
    {x y : A _⦋0⦌} (e : A.Edge x y)
    (F : cosimplicialThickening.obj ⦋1⦌ ⟶ realizationSingularCategory A)
    (hF : F = SSet.yonedaEquiv (realizationSingularNerveEdge e).val)
    (hx : F.obj coherentIntervalSource = printedYonedaObject x)
    (hy : F.obj coherentIntervalTarget = printedYonedaObject y) :
    coherentIntervalPathIso.hom ≫ RightMappingComparison.homMap F hx hy =
      singularEdgePoint e := by
  subst hF
  have h1 := (coherentNerveEdgeEquiv_realizationSingularNerveEdge e).symm.trans
    (coherentNerveEdgeEquiv_apply (realizationSingularNerveEdge e))
  exact (SSet.unitHomEquiv _).injective h1.symm

theorem triangleHomotopy_δ1_eq {A : SSet.{u + 2}}
    (G : cosimplicialThickening.obj ⦋2⦌ ⟶ realizationSingularCategory A)
    {W t : A _⦋0⦌} (h0 : G.obj ⟨⟨0⟩⟩ = printedYonedaObject W)
    (h2 : G.obj ⟨⟨2⟩⟩ = printedYonedaObject t)
    (w : A.Edge W t)
    (hδ1 : stdSimplex.δ (1 : Fin 3) ≫
        (SSet.yonedaEquiv (X := simplicialNerveFunctor.obj (realizationSingularCategory A))).symm G =
      SSet.yonedaEquiv.symm w.edge ≫ realizationSingularNerveUnit A) :
    stdSimplex.δ (1 : Fin 2) ≫ triangleHomotopy G h0 h2 =
      SSet.const (SSet.unitHomEquiv _ (singularEdgePoint w)) := by
  dsimp only [triangleHomotopy]
  rw [← Category.assoc]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const]
  have hF1 := yonedaEquiv_δ_realizationSingular G w hδ1
  have hPt := homMap_realizationSingular_eq w
    ((cosimplicialThickening.map (SimplexCategory.δ (1 : Fin 3))).comp SSet.{u + 2} G)
    hF1 h0 h2
  have hU : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ middleEdge.{u + 2}) =
      ((cosimplicialThickening.map (SimplexCategory.δ (1 : Fin 3))).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app (op ⦋0⦌)
        ((coherentIntervalPathIso.hom).app (op ⦋0⦌) PUnit.unit) := by
    refine pathSet_ext fun l ↦ ?_
    ext ⟨s⟩
    fin_cases l
    fin_cases s
    · exact iff_of_true (left_mem_pathSet _ _) (left_mem_pathSet _ _)
    · refine iff_of_false ?_ ?_
      · intro h
        have hm := (one_mem_middleEdge (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2))) 0).1 h
        exact absurd hm (by decide)
      · rintro ⟨⟨r⟩, -, hr⟩
        fin_cases r <;> exact absurd (congrArg ULift.down hr) (by decide)
    · exact iff_of_true (right_mem_pathSet _ _) (right_mem_pathSet _ _)
  rw [SSet.yonedaEquiv_comp, hU]
  exact (congrArg (SSet.unitHomEquiv _) hPt).symm.symm

private theorem eComp_natural_eqToHom {C : SmallSimplicialCategory.{u + 2}}
    {a b c a' b' c' : C} (ha : a = a') (hb : b = b') (hc : c = c') :
    ((eqToHom (by rw [ha, hb]) : (a ⟶[SSet.{u + 2}] b) ⟶ (a' ⟶[SSet.{u + 2}] b')) ⊗ₘ
      (eqToHom (by rw [hb, hc]) : (b ⟶[SSet.{u + 2}] c) ⟶ (b' ⟶[SSet.{u + 2}] c'))) ≫
        eComp SSet.{u + 2} a' b' c' =
      eComp SSet.{u + 2} a b c ≫
        (eqToHom (by rw [ha, hc]) : (a ⟶[SSet.{u + 2}] c) ⟶ (a' ⟶[SSet.{u + 2}] c')) := by
  subst ha hb hc
  simp

theorem triangleHomotopy_δ0_eq {A : SSet.{u + 2}}
    (G : cosimplicialThickening.obj ⦋2⦌ ⟶ realizationSingularCategory A)
    {W X t : A _⦋0⦌} (h0 : G.obj ⟨⟨0⟩⟩ = printedYonedaObject W)
    (h1 : G.obj ⟨⟨1⟩⟩ = printedYonedaObject X)
    (h2 : G.obj ⟨⟨2⟩⟩ = printedYonedaObject t)
    (g : A.Edge W X) (f : A.Edge X t)
    (hδ2 : stdSimplex.δ (2 : Fin 3) ≫
        (SSet.yonedaEquiv (X := simplicialNerveFunctor.obj (realizationSingularCategory A))).symm G =
      SSet.yonedaEquiv.symm g.edge ≫ realizationSingularNerveUnit A)
    (hδ0 : stdSimplex.δ (0 : Fin 3) ≫
        (SSet.yonedaEquiv (X := simplicialNerveFunctor.obj (realizationSingularCategory A))).symm G =
      SSet.yonedaEquiv.symm f.edge ≫ realizationSingularNerveUnit A) :
    stdSimplex.δ (0 : Fin 2) ≫ triangleHomotopy G h0 h2 =
      SSet.const (SSet.unitHomEquiv _ (singularEdgePoint g)) ≫
        ((ρ_ _).inv ≫ _ ◁ singularEdgePoint f ≫
          eComp SSet.{u + 2} (printedYonedaObject W) (printedYonedaObject X) (printedYonedaObject t)) := by
  dsimp only [triangleHomotopy]
  rw [← Category.assoc]
  apply SSet.yonedaEquiv.injective
  have hFg := yonedaEquiv_δ_realizationSingular G g hδ2
  have hFf := yonedaEquiv_δ_realizationSingular G f hδ0
  have hPtg := homMap_realizationSingular_eq g
    ((cosimplicialThickening.map (SimplexCategory.δ (2 : Fin 3))).comp SSet.{u + 2} G)
    hFg h0 h1
  have hPtf := homMap_realizationSingular_eq f
    ((cosimplicialThickening.map (SimplexCategory.δ (0 : Fin 3))).comp SSet.{u + 2} G)
    hFf h1 h2
  have hCompPath : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ middleEdge.{u + 2}) =
      (eComp SSet.{u + 2} (C := cosimplicialThickening.obj ⦋2⦌) ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ ⟨⟨2⟩⟩).app (op ⦋0⦌)
        (((cosimplicialThickening.map (SimplexCategory.δ (2 : Fin 3))).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app (op ⦋0⦌)
            ((coherentIntervalPathIso.hom).app (op ⦋0⦌) PUnit.unit),
          ((cosimplicialThickening.map (SimplexCategory.δ (0 : Fin 3))).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app (op ⦋0⦌)
            ((coherentIntervalPathIso.hom).app (op ⦋0⦌) PUnit.unit)) := by
    refine pathSet_ext fun l ↦ ?_
    ext ⟨s⟩
    fin_cases l
    fin_cases s
    · exact iff_of_true (left_mem_pathSet _ _) (Or.inl (SimplicialThickening.Path.left _))
    · refine iff_of_true ?_ (Or.inl (SimplicialThickening.Path.right _))
      exact (one_mem_middleEdge (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2))) 0).2 rfl
    · exact iff_of_true (right_mem_pathSet _ _) (Or.inr (SimplicialThickening.Path.right _))
  rw [SSet.yonedaEquiv_comp, hCompPath]
  let p₁ : ((⟨⟨0⟩⟩ : cosimplicialThickening.obj ⦋2⦌) ⟶[SSet.{u + 2}] ⟨⟨1⟩⟩) _⦋0⦌ :=
    ((cosimplicialThickening.map (SimplexCategory.δ (2 : Fin 3))).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app (op ⦋0⦌)
      ((coherentIntervalPathIso.hom).app (op ⦋0⦌) PUnit.unit)
  let p₂ : ((⟨⟨1⟩⟩ : cosimplicialThickening.obj ⦋2⦌) ⟶[SSet.{u + 2}] ⟨⟨2⟩⟩) _⦋0⦌ :=
    ((cosimplicialThickening.map (SimplexCategory.δ (0 : Fin 3))).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app (op ⦋0⦌)
      ((coherentIntervalPathIso.hom).app (op ⦋0⦌) PUnit.unit)
  have hGComp : ((G.map ⟨⟨0⟩⟩ ⟨⟨2⟩⟩).app (op ⦋0⦌))
      ((eComp SSet.{u + 2} (C := cosimplicialThickening.obj ⦋2⦌) ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ ⟨⟨2⟩⟩).app (op ⦋0⦌)
        (p₁, p₂)) =
      (eComp SSet.{u + 2} (G.obj ⟨⟨0⟩⟩) (G.obj ⟨⟨1⟩⟩) (G.obj ⟨⟨2⟩⟩)).app (op ⦋0⦌)
        ((G.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app (op ⦋0⦌) p₁, (G.map ⟨⟨1⟩⟩ ⟨⟨2⟩⟩).app (op ⦋0⦌) p₂) :=
    congrArg (fun m :
        (((⟨⟨0⟩⟩ : cosimplicialThickening.obj ⦋2⦌) ⟶[SSet.{u + 2}] ⟨⟨1⟩⟩) ⊗
          ((⟨⟨1⟩⟩ : cosimplicialThickening.obj ⦋2⦌) ⟶[SSet.{u + 2}] ⟨⟨2⟩⟩)) ⟶
        (G.obj ⟨⟨0⟩⟩ ⟶[SSet.{u + 2}] G.obj ⟨⟨2⟩⟩) ↦
        m.app (op ⦋0⦌) (p₁, p₂)) (G.map_comp ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ ⟨⟨2⟩⟩)
  have hNat := congrArg (fun m :
      ((G.obj ⟨⟨0⟩⟩ ⟶[SSet.{u + 2}] G.obj ⟨⟨1⟩⟩) ⊗ (G.obj ⟨⟨1⟩⟩ ⟶[SSet.{u + 2}] G.obj ⟨⟨2⟩⟩)) ⟶
        (printedYonedaObject W ⟶[SSet.{u + 2}] printedYonedaObject t) ↦
      m.app (op ⦋0⦌)
        ((G.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app (op ⦋0⦌) p₁, (G.map ⟨⟨1⟩⟩ ⟨⟨2⟩⟩).app (op ⦋0⦌) p₂))
    (eComp_natural_eqToHom h0 h1 h2)
  have hRhs : SSet.yonedaEquiv
      (SSet.const (SSet.unitHomEquiv _ (singularEdgePoint g)) ≫
        (ρ_ _).inv ≫ _ ◁ singularEdgePoint f ≫
          eComp SSet.{u + 2} (printedYonedaObject W) (printedYonedaObject X) (printedYonedaObject t)) =
      (eComp SSet.{u + 2} (printedYonedaObject W) (printedYonedaObject X) (printedYonedaObject t)).app (op ⦋0⦌)
        (SSet.unitHomEquiv _ (singularEdgePoint g),
          SSet.unitHomEquiv _ (singularEdgePoint f)) := by
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    rfl
  rw [hRhs]
  change (eqToHom (by rw [h0, h2]) : _ ⟶ (printedYonedaObject W ⟶[SSet.{u + 2}] printedYonedaObject t)).app
      (op ⦋0⦌) ((G.map ⟨⟨0⟩⟩ ⟨⟨2⟩⟩).app (op ⦋0⦌)
        ((eComp SSet.{u + 2} (C := cosimplicialThickening.obj ⦋2⦌) ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ ⟨⟨2⟩⟩).app (op ⦋0⦌) (p₁, p₂))) = _
  rw [hGComp]
  refine hNat.symm.trans ?_
  refine congrArg ((eComp SSet.{u + 2} (printedYonedaObject W) (printedYonedaObject X)
    (printedYonedaObject t)).app (op ⦋0⦌)) ?_
  exact Prod.ext (congrArg (SSet.unitHomEquiv _) hPtg) (congrArg (SSet.unitHomEquiv _) hPtf)

end

end HigherToposTheory.EtaleRepresentableUniversal
