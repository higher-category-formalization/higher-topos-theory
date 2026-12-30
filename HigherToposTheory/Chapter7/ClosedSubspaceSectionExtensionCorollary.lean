module

public import HigherToposTheory.Chapter5.AdjunctionEquivalences
public import HigherToposTheory.Chapter7.ClosedSubspaceSectionExtension
public import HigherToposTheory.Chapter7.InverseImageSheaves

import HigherToposTheory.Chapter1.EnrichedDiagramFree
import HigherToposTheory.Chapter1.EnrichedFinality
import HigherToposTheory.Chapter1.SimplicialNerveHomotopyCategory
import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences
import HigherToposTheory.Chapter5.StrictArrowDiagrams
import HigherToposTheory.Chapter6.LocalModelStructure.ObjectwiseRestriction
import HigherToposTheory.Chapter7.BaseChangeRealization
import HigherToposTheory.Chapter7.BasisSheafEquivalence
import HigherToposTheory.Chapter7.PresheafRectificationFullyFaithful
import HigherToposTheory.Chapter7.RelativeRealizationSheafUnit
import HigherToposTheory.Chapter7.RelativeSingularSheafification
import HigherToposTheory.Chapter7.RelativeSingularSheafificationMapping
import HigherToposTheory.Chapter7.RelativeSingularToposCorollary
import all HigherToposTheory.Chapter1.SimplicialNerveHomotopyCategory
import all HigherToposTheory.Chapter5.StrictArrowDiagrams
import all HigherToposTheory.Chapter7.BasisSheafEquivalence
import all HigherToposTheory.Chapter7.ClosedSubspaceSectionExtension
import all HigherToposTheory.Chapter7.RelativeRealizationSheafUnit
import all HigherToposTheory.Chapter7.RelativeSingularToposEquivalence

/-!
# Unconditional HTT Corollary 7.1.5.5: Extension of sections over closed subspaces

Formalizes **[HTT Corollary 7.1.5.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=725)**
(April 9, 2017, printed pp. 707–708) unconditionally for sheaves of spaces on a paracompact
Hausdorff space `X` and a closed subset `Y ⊆ X`:

> Let `X` be a paracompact Hausdorff topological space, `Y ⊆ X` a closed subset with inclusion
> `i : Y ↪ X`, `F ∈ Shv(X)`, and `η₀` a global section of `i^* F`. Then there exists an open
> subset `U ⊆ X` containing `Y` and a section `η ∈ F(U)` whose image under the restriction map
> `F(U) ⟶ (i^* F)(U ∩ Y) = (i^* F)(Y)` lies in the path component of `η₀`.

This module discharges all remaining upstream hypotheses of
`exists_open_section_samePathComponent_of_cellularRepresentation` in
`HigherToposTheory.Chapter7.ClosedSubspaceSectionExtension` (which already incorporates the
source-proof correction of Hub `#3673` intersecting each ambient locally finite union with an open
lift of `U_v`):

1. **Cellular presentation of `F`** (via HTT Lemmas 7.1.4.1 and 7.1.4.2): every `F ∈ Shv(ULift X)`
   is equivalent to `relativeSingularSheaf D.obj` for ordered-simplex support data `D` whose
   presheaf `D.presheaf` is projectively cofibrant and whose relative-realization unit
   `D.presheaf ⟶ Sing_X(|D.presheaf|_X)` is a pointwise weak equivalence.
2. **Universal-arrow identification of `i^* F`** (via HTT Corollary 7.1.4.4 for `Y`, HTT
   Proposition 7.1.5.1, and the rectification equivalence `strictPresheafNerveComparison` on
   `paracompactOpens X`): the canonical restriction morphism
   `relativeSingularSheaf D.obj ⟶ i_* (closedPullbackRelativeSingularSheaf hY D.obj)` is a
   universal arrow for `i_*` in `Ho(Shv(X))`, hence uniquely identifies `i^* F` with
   `closedPullbackRelativeSingularSheaf hY D.obj` compatibly with the adjunction unit and
   `relativeSingularClosedRestrict`.
3. **Unconditional HTT Corollary 7.1.5.5**:
   - `nonempty_cellularClosedPullbackRepresentation_of_universal`: constructs a
     `CellularClosedPullbackRepresentation` for any universal arrow `u : F ⟶ i_* G`.
   - `exists_open_section_samePathComponent_of_isLeftAdjoint`: unconditional HTT Corollary 7.1.5.5
     for any left adjoint `L` of `i_*` and any adjunction unit `u : F ⟶ i_* (L F)`.
   - `exists_open_section_samePathComponent_sheafPullback`: unconditional HTT Corollary 7.1.5.5
     specialized to `sheafPullback i` and its canonical adjunction unit `sheafPullbackUnitEdge`.
-/

public section

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory HomotopicalAlgebra Limits
  MonoidalCategory CartesianMonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
  TopologicalSpace Topology
open HigherToposTheory.BaseChangeRealization
open HigherToposTheory.SpacesOverBaseModel
open HigherToposTheory.SplitUniverseQuillen
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem mapHomotopyCategory_comp_eq {A B C : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    mapHomotopyCategory (f ≫ g) = mapHomotopyCategory f ⋙ mapHomotopyCategory g :=
  congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp f g)

private theorem evalAtVertex_pre_local {A B C : SSet.{u}} (i : A ⟶ B) (a : A _⦋0⦌) :
    (pre i).app C ≫ evalAtVertex a C = evalAtVertex (i.app (op ⦋0⦌) a) C := by
  rw [comp_evalAtVertex, show (pre i).app C = 𝟙 _ ≫ (pre i).app C from (Category.id_comp _).symm,
    MonoidalClosed.uncurry_pre_app, ← Category.assoc, lift_whiskerRight, SSet.const_comp,
    ← comp_evalAtVertex, Category.id_comp]

private theorem bijective_mapπ₀_of_simplicialGeometricWeakEquivalences
    {K L : SSet.{u}} [K.KanComplex] [L.KanComplex] (f : K ⟶ L)
    (hf : simplicialGeometricWeakEquivalences f) :
    Function.Bijective (mapπ₀ f) := by
  have hInv : HasSimplicialHomotopyInverse f :=
    (LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan f).1
      ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f).1 hf)
  let e := spacesEdgeOfHom (X := (⟨K, inferInstance⟩ : KanCat.{u}))
    (Y := (⟨L, inferInstance⟩ : KanCat.{u})) (ObjectProperty.homMk f)
  have hIso : IsIso (homMk e) := isIso_homMk_spacesEdgeOfHom _ hInv
  have hIsoπ₀ : IsIso (spacesπ₀.map (homMk e)) := spacesπ₀.map_isIso (homMk e)
  have heq : (spacesπ₀.map (homMk e) : K.π₀ → L.π₀) = mapπ₀ f := by
    funext c
    exact (spacesπ₀_map_homMk e c).trans (by rw [spacesHom_spacesEdgeOfHom]; rfl)
  rw [← heq]
  exact (isIso_iff_bijective (spacesπ₀.map (homMk e))).1 hIsoπ₀

private theorem mapHomotopyCategory_obj_mk {A B : SSet.{u}} (F : A ⟶ B) (x : A _⦋0⦌) :
    (mapHomotopyCategory F).obj (HomotopyCategory.mk x) = HomotopyCategory.mk (F.app (op ⦋0⦌) x) :=
  rfl

private theorem mapHomotopyCategory_map_homMk {A B : SSet.{u}} (F : A ⟶ B)
    {x y : A _⦋0⦌} (e : Edge x y) :
    (mapHomotopyCategory F).map (homMk e) =
      eqToHom (mapHomotopyCategory_obj_mk F x) ≫ homMk (e.map F) ≫
        eqToHom (mapHomotopyCategory_obj_mk F y).symm :=
  (Category.id_comp _).symm.trans (Category.comp_id _).symm

private theorem eqToHom_mapHomotopyCategory_homMk_eq {A B : SSet.{u}} (F : A ⟶ B)
    {x y : A _⦋0⦌} {x' y' : B _⦋0⦌} (hx : F.app (op ⦋0⦌) x = x') (hy : F.app (op ⦋0⦌) y = y')
    (e : Edge x y) (e' : Edge x' y') (he : (e.map F).edge = e'.edge) :
    eqToHom ((mapHomotopyCategory_obj_mk F x).trans (congrArg HomotopyCategory.mk hx)).symm ≫
      (mapHomotopyCategory F).map (homMk e) ≫
      eqToHom ((mapHomotopyCategory_obj_mk F y).trans (congrArg HomotopyCategory.mk hy)) =
      homMk e' := by
  rw [mapHomotopyCategory_map_homMk]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  have key : ∀ {a b a' b' : B _⦋0⦌} (ha : a = a') (hb : b = b') (e₁ : Edge a b) (e₂ : Edge a' b'),
      e₁.edge = e₂.edge →
      eqToHom (congrArg HomotopyCategory.mk ha).symm ≫ homMk e₁ ≫
        eqToHom (congrArg HomotopyCategory.mk hb) = homMk e₂ := by
    rintro _ _ _ _ rfl rfl e₁ e₂ h; obtain rfl := Edge.ext h; simp
  exact key hx hy (e.map F) e' he

private theorem mapHomotopyCategory_comp_map {A B C : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C)
    {x y : A _⦋0⦌} (m : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) :
    (mapHomotopyCategory g).map ((mapHomotopyCategory f).map m) =
      (mapHomotopyCategory (f ≫ g)).map m := by
  have h := CategoryTheory.Functor.congr_hom (mapHomotopyCategory_comp_eq f g).symm m
  simpa only [Functor.comp_map, eqToHom_refl, Category.id_comp, Category.comp_id] using h

private theorem isProjectivelyFibrant_iff_kanValues' {J : Type u} [SmallCategory J]
    (F : J ⥤ SSet.{u}) :
    letI := kanQuillenModelCategory.{u}
    letI := projectiveKanQuillenModelCategory J
    IsFibrant F ↔ ∀ V, (F.obj V).KanComplex := by
  let := kanQuillenModelCategory.{u}
  let := projectiveKanQuillenModelCategory J
  rw [isFibrant_iff, fibration_iff, projectiveKanQuillenModelCategory_fibrations_eq_hornRlp]
  refine forall_congr' fun V ↦ ?_
  have hT : IsTerminal ((⊤_ (J ⥤ SSet.{u})).obj V) :=
    terminalIsTerminal.isTerminalObj ((evaluation J SSet.{u}).obj V)
  exact ((modelCategoryQuillen.fibration_iff ((terminal.from F).app V)).symm).trans
    (isFibrant_iff_of_isTerminal _ hT).symm

/-! ### Section 1: Functoriality of strict Kan presheaf diagrams in `Fun(L(N(C)), spaces)` -/

section StrictKanPresheafFunctoriality

variable {C D : Type u} [SmallCategory C] [SmallCategory D]

/-- The strict arrow functor `C × ULift (Fin 2) ⥤ SSet.{u}` associated to a natural transformation
`α : F ⟶ G`. -/
private def kanArrowFunctor {F G : C ⥤ SSet.{u}} (α : F ⟶ G) :
    C × ULift.{u} (Fin 2) ⥤ SSet.{u} where
  obj p := if p.2.down = 0 then F.obj p.1 else G.obj p.1
  map {p q} f :=
    if hp : p.2.down = 0 then
      if hq : q.2.down = 0 then
        eqToHom (ite_eq_left hp) ≫ F.map f.1 ≫ eqToHom (ite_eq_left hq).symm
      else
        eqToHom (ite_eq_left hp) ≫ F.map f.1 ≫ α.app q.1 ≫ eqToHom (ite_eq_right hq).symm
    else
      have hq : q.2.down ≠ 0 := by
        intro hq0
        have hle : p.2.down ≤ q.2.down := ULift.up_le.1 (leOfHom f.2)
        rw [hq0] at hle
        exact hp (Fin.le_zero_iff.1 hle)
      eqToHom (ite_eq_right hp) ≫ G.map f.1 ≫ eqToHom (ite_eq_right hq).symm
  map_id p := by
    by_cases hp : p.2.down = 0 <;> simp [hp]
  map_comp {p q r} f g := by
    by_cases hp : p.2.down = 0
    · by_cases hq : q.2.down = 0
      · by_cases hr : r.2.down = 0
        · simp [hp, hq, hr]
        · simp [hp, hq, hr, Category.assoc]
      · have hr : r.2.down ≠ 0 := by
          intro hr0
          have hle : q.2.down ≤ r.2.down := ULift.up_le.1 (leOfHom g.2)
          rw [hr0] at hle
          exact hq (Fin.le_zero_iff.1 hle)
        simp only [hp, hq, hr, ↓reduceDIte, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
          Category.id_comp]
        rw [← α.naturality_assoc g.1, ← F.map_comp_assoc]
        rfl
    · have hq : q.2.down ≠ 0 := by
        intro hq0
        have hle : p.2.down ≤ q.2.down := ULift.up_le.1 (leOfHom f.2)
        rw [hq0] at hle
        exact hp (Fin.le_zero_iff.1 hle)
      have hr : r.2.down ≠ 0 := by
        intro hr0
        have hle : q.2.down ≤ r.2.down := ULift.up_le.1 (leOfHom g.2)
        rw [hr0] at hle
        exact hq (Fin.le_zero_iff.1 hle)
      simp [hp, hq, hr, Category.assoc]

private theorem kanArrowFunctor_kan {F G : C ⥤ SSet.{u}}
    (hF : ∀ c, (F.obj c).KanComplex) (hG : ∀ c, (G.obj c).KanComplex) (α : F ⟶ G) :
    ∀ p, ((kanArrowFunctor α).obj p).KanComplex := fun p ↦ by
  dsimp only [kanArrowFunctor]
  split_ifs
  · exact hF p.1
  · exact hG p.1

/-- The vertex of `Fun(L(N(C)), spaces.{u})` corresponding to an objectwise Kan functor
`F : C ⥤ SSet.{u}`. -/
private abbrev strictKanDiagramVertex (F : C ⥤ SSet.{u}) (hF : ∀ c, (F.obj c).KanComplex) :
    ((ihom (SSet.uliftFunctor.{u + 1, u}.obj (nerve C))).obj spaces.{u}) _⦋0⦌ :=
  functionSpaceVertexEquiv _ spaces.{u} (strictKanDiagramNerve F hF)

private theorem prodIntervalIncl_zero_kanArrowFunctor {F G : C ⥤ SSet.{u}} (α : F ⟶ G) :
    prodIntervalIncl C 0 ⋙ kanArrowFunctor α = F :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ by
    change eqToHom rfl ≫ F.map _ ≫ eqToHom rfl = _
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl

private theorem prodIntervalIncl_one_kanArrowFunctor {F G : C ⥤ SSet.{u}} (α : F ⟶ G) :
    prodIntervalIncl C 1 ⋙ kanArrowFunctor α = G :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ by
    change eqToHom rfl ≫ G.map _ ≫ eqToHom rfl = _
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl

/-- The edge in `Fun(L(N(C)), spaces.{u})` associated to a natural transformation `α : F ⟶ G`
between objectwise Kan functors. -/
private def strictKanArrowEdge {F G : C ⥤ SSet.{u}}
    (hF : ∀ c, (F.obj c).KanComplex) (hG : ∀ c, (G.obj c).KanComplex) (α : F ⟶ G) :
    Edge (strictKanDiagramVertex F hF) (strictKanDiagramVertex G hG) :=
  let H := strictKanArrowDiagram (kanArrowFunctor α) (kanArrowFunctor_kan hF hG α)
  Edge.mk (SSet.yonedaEquiv (curry H))
    ((cylinder_endpoint_vertex H 1).trans (congrArg (functionSpaceVertexEquiv _ spaces.{u})
      ((ι₀_strictKanArrowDiagram _ _).trans
        (strictKanDiagramNerve_eq_of_eq (prodIntervalIncl_zero_kanArrowFunctor α) _ hF))))
    ((cylinder_endpoint_vertex H 0).trans (congrArg (functionSpaceVertexEquiv _ spaces.{u})
      ((ι₁_strictKanArrowDiagram _ _).trans
        (strictKanDiagramNerve_eq_of_eq (prodIntervalIncl_one_kanArrowFunctor α) _ hG))))

/-- Evaluating `strictKanArrowEdge hF hG α` at `c : C` gives the edge `spacesEdgeOfHom (α.app c)`. -/
private theorem strictKanArrowEdge_evalAtVertex {F G : C ⥤ SSet.{u}}
    (hF : ∀ c, (F.obj c).KanComplex) (hG : ∀ c, (G.obj c).KanComplex) (α : F ⟶ G) (c : C) :
    ((strictKanArrowEdge hF hG α).map (evalAtVertex (liftedNerveVertex c) spaces.{u})).edge =
      (spacesEdgeOfHom (X := (strictKanDiagram F hF).obj c) (Y := (strictKanDiagram G hG).obj c)
        (ObjectProperty.homMk (α.app c))).edge := by
  let H := strictKanArrowDiagram (kanArrowFunctor α) (kanArrowFunctor_kan hF hG α)
  apply SSet.yonedaEquiv.symm.injective
  rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
  have h1 : SSet.yonedaEquiv.symm (strictKanArrowEdge hF hG α).edge = curry H :=
    Equiv.symm_apply_apply _ _
  rw [h1, comp_evalAtVertex, uncurry_curry]
  change lift (SSet.const (liftedNerveVertex c)) (𝟙 Δ[1]) ≫
    (nerveProdIntervalIso C).hom ≫
      strictKanDiagramNerve (kanArrowFunctor α) (kanArrowFunctor_kan hF hG α) = _
  rw [← Category.assoc, lift_vertex_nerveProdIntervalIso]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  change (ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋1⦌)
    (ComposableArrows.mk₁ (prodIntervalArrow c) ⋙ strictKanDiagram (kanArrowFunctor α) _) = _
  congr 1
  refine ComposableArrows.ext₁ rfl rfl ?_
  apply ObjectProperty.hom_ext
  change eqToHom _ ≫ F.map (𝟙 c) ≫ α.app c ≫ eqToHom _ = 𝟙 _ ≫ α.app c ≫ 𝟙 _
  simp [F.map_id]

/-- Pointwise weak equivalences between objectwise Kan functors induce isomorphisms in
`Ho(Fun(L(N(C)), spaces.{u}))`. -/
private theorem isIso_homMk_strictKanArrowEdge_of_weakEquiv {F G : C ⥤ SSet.{u}}
    (hF : ∀ c, (F.obj c).KanComplex) (hG : ∀ c, (G.obj c).KanComplex) (α : F ⟶ G)
    (hα : ∀ c, simplicialGeometricWeakEquivalences (α.app c)) :
    letI : ((ihom (SSet.uliftFunctor.{u + 1, u}.obj (nerve C))).obj spaces.{u}).Quasicategory :=
      functorSimplicialSet_quasicategory _ _
    IsIso (homMk (strictKanArrowEdge hF hG α)) := by
  let : ((ihom (SSet.uliftFunctor.{u + 1, u}.obj (nerve C))).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  refine (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_homMk_iff _).2 fun v ↦ ?_
  obtain ⟨c⟩ := v
  obtain ⟨c₀, rfl⟩ := nerveEquiv.symm.surjective (c : ComposableArrows C 0)
  let : (F.obj c₀).KanComplex := hF c₀
  let : (G.obj c₀).KanComplex := hG c₀
  have hInv : HasSimplicialHomotopyInverse (α.app c₀) :=
    (LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan (α.app c₀)).1
      ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map (α.app c₀)).1
        (hα c₀))
  exact isIso_homMk_of_edge_eq _ _ (strictKanArrowEdge_evalAtVertex hF hG α c₀).symm
    (isIso_homMk_spacesEdgeOfHom _ hInv)

/-- Reindexing `strictKanArrowEdge` along a functor `G : D ⥤ C`. -/
private theorem strictKanArrowEdge_precomp (G : D ⥤ C) {F₁ F₂ : C ⥤ SSet.{u}}
    (h₁ : ∀ c, (F₁.obj c).KanComplex) (h₂ : ∀ c, (F₂.obj c).KanComplex) (α : F₁ ⟶ F₂) :
    ((strictKanArrowEdge h₁ h₂ α).map
        ((pre (SSet.uliftFunctor.{u + 1, u}.map (nerveMap G))).app spaces.{u})).edge =
      (strictKanArrowEdge (fun d ↦ h₁ (G.obj d)) (fun d ↦ h₂ (G.obj d))
        (Functor.whiskerLeft G α)).edge := by
  apply SSet.yonedaEquiv.symm.injective
  rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
  change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (curry _)) ≫ _ =
    SSet.yonedaEquiv.symm (SSet.yonedaEquiv (curry _))
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  apply uncurry_injective
  rw [MonoidalClosed.uncurry_pre_app, uncurry_curry, uncurry_curry]
  change (SSet.uliftFunctor.{u + 1, u}.map (nerveMap G) ▷ (Δ[1] : SSet.{u + 1})) ≫
    strictKanArrowDiagram (kanArrowFunctor α) (kanArrowFunctor_kan h₁ h₂ α) =
    strictKanArrowDiagram (kanArrowFunctor (Functor.whiskerLeft G α)) _
  rw [strictKanArrowDiagram_restrict]
  rfl

/-- The 2-simplex functor `C × ULift (Fin 3) ⥤ SSet.{u}` for composable natural transformations
`α : F ⟶ G` and `β : G ⟶ H`. -/
private def kanTriangleFunctor {F G H : C ⥤ SSet.{u}} (α : F ⟶ G) (β : G ⟶ H) :
    C × ULift.{u} (Fin 3) ⥤ SSet.{u} where
  obj p := match p.2.down with
    | ⟨0, _⟩ => F.obj p.1
    | ⟨1, _⟩ => G.obj p.1
    | ⟨2, _⟩ => H.obj p.1
  map {p q} f := match p, q, f with
    | ⟨_, ⟨⟨0, _⟩⟩⟩, ⟨_, ⟨⟨0, _⟩⟩⟩, f => F.map f.1
    | ⟨_, ⟨⟨0, _⟩⟩⟩, ⟨_, ⟨⟨1, _⟩⟩⟩, f => F.map f.1 ≫ α.app _
    | ⟨_, ⟨⟨0, _⟩⟩⟩, ⟨_, ⟨⟨2, _⟩⟩⟩, f => F.map f.1 ≫ α.app _ ≫ β.app _
    | ⟨_, ⟨⟨1, _⟩⟩⟩, ⟨_, ⟨⟨1, _⟩⟩⟩, f => G.map f.1
    | ⟨_, ⟨⟨1, _⟩⟩⟩, ⟨_, ⟨⟨2, _⟩⟩⟩, f => G.map f.1 ≫ β.app _
    | ⟨_, ⟨⟨2, _⟩⟩⟩, ⟨_, ⟨⟨2, _⟩⟩⟩, f => H.map f.1
    | ⟨_, ⟨⟨1, _⟩⟩⟩, ⟨_, ⟨⟨0, _⟩⟩⟩, f =>
        absurd (Fin.le_def.1 (ULift.up_le.1 (leOfHom f.2))) (Nat.not_succ_le_zero 0)
    | ⟨_, ⟨⟨2, _⟩⟩⟩, ⟨_, ⟨⟨0, _⟩⟩⟩, f =>
        absurd (Fin.le_def.1 (ULift.up_le.1 (leOfHom f.2))) (Nat.not_succ_le_zero 1)
    | ⟨_, ⟨⟨2, _⟩⟩⟩, ⟨_, ⟨⟨1, _⟩⟩⟩, f =>
        absurd (Fin.le_def.1 (ULift.up_le.1 (leOfHom f.2))) (Nat.not_succ_le_self 1)
  map_id p := by
    rcases p with ⟨c, ⟨a⟩⟩
    fin_cases a
    · exact F.map_id c
    · exact G.map_id c
    · exact H.map_id c
  map_comp {p q r} f g := by
    rcases p with ⟨p1, ⟨a⟩⟩
    rcases q with ⟨q1, ⟨b⟩⟩
    rcases r with ⟨r1, ⟨c⟩⟩
    have hle1 : a ≤ b := ULift.up_le.1 (leOfHom f.2)
    have hle2 : b ≤ c := ULift.up_le.1 (leOfHom g.2)
    fin_cases a <;> fin_cases b <;> fin_cases c
    all_goals try exact absurd hle1 (by decide)
    all_goals try exact absurd hle2 (by decide)
    · exact F.map_comp f.1 g.1
    · change F.map (f.1 ≫ g.1) ≫ α.app r1 = F.map f.1 ≫ F.map g.1 ≫ α.app r1
      rw [F.map_comp, Category.assoc]
    · change F.map (f.1 ≫ g.1) ≫ α.app r1 ≫ β.app r1 = F.map f.1 ≫ F.map g.1 ≫ α.app r1 ≫ β.app r1
      rw [F.map_comp, Category.assoc]
    · change F.map (f.1 ≫ g.1) ≫ α.app r1 = (F.map f.1 ≫ α.app q1) ≫ G.map g.1
      rw [F.map_comp, Category.assoc, Category.assoc, α.naturality g.1]
    · change F.map (f.1 ≫ g.1) ≫ α.app r1 ≫ β.app r1 = (F.map f.1 ≫ α.app q1) ≫ G.map g.1 ≫ β.app r1
      rw [F.map_comp, Category.assoc, Category.assoc, ← α.naturality_assoc g.1]
    · change F.map (f.1 ≫ g.1) ≫ α.app r1 ≫ β.app r1 = (F.map f.1 ≫ α.app q1 ≫ β.app q1) ≫ H.map g.1
      rw [F.map_comp, Category.assoc, Category.assoc, Category.assoc, ← β.naturality g.1,
        ← α.naturality_assoc g.1]
    · exact G.map_comp f.1 g.1
    · change G.map (f.1 ≫ g.1) ≫ β.app r1 = G.map f.1 ≫ G.map g.1 ≫ β.app r1
      rw [G.map_comp, Category.assoc]
    · change G.map (f.1 ≫ g.1) ≫ β.app r1 = (G.map f.1 ≫ β.app q1) ≫ H.map g.1
      rw [G.map_comp, Category.assoc, Category.assoc, β.naturality g.1]
    · exact H.map_comp f.1 g.1

private theorem kanTriangleFunctor_kan {F G H : C ⥤ SSet.{u}}
    (hF : ∀ c, (F.obj c).KanComplex) (hG : ∀ c, (G.obj c).KanComplex)
    (hH : ∀ c, (H.obj c).KanComplex) (α : F ⟶ G) (β : G ⟶ H) :
    ∀ p, ((kanTriangleFunctor α β).obj p).KanComplex := fun p ↦ by
  rcases p with ⟨c, ⟨a⟩⟩
  fin_cases a
  · exact hF c
  · exact hG c
  · exact hH c

/-- `N(C) × Δ[2] ≅ N(C × [2])` in the universe of `spaces`. -/
private def nerveProdTriangleIso (C : Type u) [SmallCategory C] :
    SSet.uliftFunctor.{u + 1, u}.obj (nerve C) ⊗ (Δ[2] : SSet.{u + 1}) ≅
      (SSet.uliftFunctor.{u + 1, u}).obj (nerve (C × ULift.{u} (Fin 3))) :=
  let lift2 : ULift.{u + 1} (Fin 3) ⥤ ULift.{u} (Fin 3) :=
    (show Monotone (fun i : ULift.{u + 1} (Fin 3) ↦ ULift.up.{u} i.down) from fun _ _ h ↦ h).functor
  let low2 : ULift.{u} (Fin 3) ⥤ ULift.{u + 1} (Fin 3) :=
    (show Monotone (fun i : ULift.{u} (Fin 3) ↦ ULift.up.{u + 1} i.down) from fun _ _ h ↦ h).functor
  NatIso.ofComponents (fun n ↦ Equiv.toIso
    { toFun x := ULift.up (x.1.down.prod' ((stdSimplex.isoNerve 2).hom.app n x.2 ⋙ lift2))
      invFun x := (ULift.up (x.down ⋙ CategoryTheory.Prod.fst _ _),
        (stdSimplex.isoNerve 2).inv.app n (x.down ⋙ CategoryTheory.Prod.snd _ _ ⋙ low2))
      left_inv x := Prod.ext rfl ((stdSimplex.isoNerve.{u + 1} 2).hom_inv_id_app_apply n x.2)
      right_inv x := by
        have h := (stdSimplex.isoNerve.{u + 1} 2).inv_hom_id_app_apply n
          (x.down ⋙ CategoryTheory.Prod.snd _ _ ⋙ low2)
        exact congrArg (fun y : ComposableArrows (ULift.{u + 1} (Fin 3)) n.unop.len ↦
          (ULift.up ((x.down ⋙ CategoryTheory.Prod.fst _ _).prod' (y ⋙ lift2)) :
            ((SSet.uliftFunctor.{u + 1, u}).obj (nerve (C × ULift.{u} (Fin 3)))).obj n)) h })
    fun _ ↦ rfl

/-- `strictKanArrowEdge` respects composition in the homotopy category of `Fun(L(N(C)), spaces)`. -/
private theorem homMk_strictKanArrowEdge_comp {F G H : C ⥤ SSet.{u}}
    (hF : ∀ c, (F.obj c).KanComplex) (hG : ∀ c, (G.obj c).KanComplex)
    (hH : ∀ c, (H.obj c).KanComplex) (α : F ⟶ G) (β : G ⟶ H) :
    letI : ((ihom (SSet.uliftFunctor.{u + 1, u}.obj (nerve C))).obj spaces.{u}).Quasicategory :=
      functorSimplicialSet_quasicategory _ _
    homMk (strictKanArrowEdge hF hG α) ≫ homMk (strictKanArrowEdge hG hH β) =
      homMk (strictKanArrowEdge hF hH (α ≫ β)) := by
  let : ((ihom (SSet.uliftFunctor.{u + 1, u}.obj (nerve C))).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let T := kanTriangleFunctor α β
  have hT := kanTriangleFunctor_kan hF hG hH α β
  let σ : (Δ[2] : SSet.{u + 1}) ⟶
      (ihom (SSet.uliftFunctor.{u + 1, u}.obj (nerve C))).obj spaces.{u} :=
    curry ((nerveProdTriangleIso C).hom ≫ strictKanDiagramNerve T hT)
  have hface : ∀ (j : Fin 3) (K : C × ULift.{u} (Fin 2) ⥤ SSet.{u})
      (hK : ∀ p, (K.obj p).KanComplex)
      (hEq : ((𝟭 C).prod (show ULift.{u} (Fin 2) ⥤ ULift.{u} (Fin 3) from
        (show Monotone (fun i : ULift.{u} (Fin 2) ↦ ULift.up.{u} (j.succAbove i.down)) from
          fun _ _ h ↦ j.succAbove_le_succAbove_iff.2 h).functor)) ⋙ T = K),
      stdSimplex.δ j ≫ σ = curry (strictKanArrowDiagram K hK) := by
    intro j K hK hEq
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_curry, ← Category.assoc]
    have hnat : ((SSet.uliftFunctor.{u + 1, u}.obj (nerve C)) ◁ stdSimplex.δ j) ≫
        (nerveProdTriangleIso C).hom =
        (nerveProdIntervalIso C).hom ≫ SSet.uliftFunctor.{u + 1, u}.map (nerveMap
          ((𝟭 C).prod (show ULift.{u} (Fin 2) ⥤ ULift.{u} (Fin 3) from
            (show Monotone (fun i : ULift.{u} (Fin 2) ↦ ULift.up.{u} (j.succAbove i.down)) from
              fun _ _ h ↦ j.succAbove_le_succAbove_iff.2 h).functor))) := by
      ext ⟨n⟩ ⟨⟨c⟩, τ⟩
      apply congrArg ULift.up
      refine CategoryTheory.Functor.ext (fun i ↦ rfl) (fun {x y} h ↦ ?_)
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      exact CategoryTheory.Prod.hom_ext rfl (Subsingleton.elim _ _)
    rw [hnat, Category.assoc, strictKanDiagramNerve_restrict]
    unfold strictKanArrowDiagram
    congr 1
    exact strictKanDiagramNerve_eq_of_eq hEq _ hK
  have hd2 : ((ihom (SSet.uliftFunctor.{u + 1, u}.obj (nerve C))).obj spaces.{u}).δ 2
      (SSet.yonedaEquiv σ) = (strictKanArrowEdge hF hG α).edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, hface 2 (kanArrowFunctor α) (kanArrowFunctor_kan hF hG α)]
    · rfl
    · refine CategoryTheory.Functor.ext (fun p ↦ ?_) (fun {p q} f ↦ ?_)
      · rcases p with ⟨c, ⟨i⟩⟩; fin_cases i <;> rfl
      · rcases p with ⟨c, ⟨i⟩⟩; rcases q with ⟨d, ⟨k⟩⟩
        have hle : i ≤ k := ULift.up_le.1 (leOfHom f.2)
        fin_cases i <;> fin_cases k
        · simp [T, kanTriangleFunctor, kanArrowFunctor, Fin.succAbove]
        · simp [T, kanTriangleFunctor, kanArrowFunctor, Fin.succAbove]
        · exact absurd hle (by decide)
        · simp [T, kanTriangleFunctor, kanArrowFunctor, Fin.succAbove]
  have hd0 : ((ihom (SSet.uliftFunctor.{u + 1, u}.obj (nerve C))).obj spaces.{u}).δ 0
      (SSet.yonedaEquiv σ) = (strictKanArrowEdge hG hH β).edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, hface 0 (kanArrowFunctor β) (kanArrowFunctor_kan hG hH β)]
    · rfl
    · refine CategoryTheory.Functor.ext (fun p ↦ ?_) (fun {p q} f ↦ ?_)
      · rcases p with ⟨c, ⟨i⟩⟩; fin_cases i <;> rfl
      · rcases p with ⟨c, ⟨i⟩⟩; rcases q with ⟨d, ⟨k⟩⟩
        have hle : i ≤ k := ULift.up_le.1 (leOfHom f.2)
        fin_cases i <;> fin_cases k
        · simp [T, kanTriangleFunctor, kanArrowFunctor]
        · simp [T, kanTriangleFunctor, kanArrowFunctor]
        · exact absurd hle (by decide)
        · simp [T, kanTriangleFunctor, kanArrowFunctor]
  have hd1 : ((ihom (SSet.uliftFunctor.{u + 1, u}.obj (nerve C))).obj spaces.{u}).δ 1
      (SSet.yonedaEquiv σ) = (strictKanArrowEdge hF hH (α ≫ β)).edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp,
      hface 1 (kanArrowFunctor (α ≫ β)) (kanArrowFunctor_kan hF hH (α ≫ β))]
    · rfl
    · refine CategoryTheory.Functor.ext (fun p ↦ ?_) (fun {p q} f ↦ ?_)
      · rcases p with ⟨c, ⟨i⟩⟩; fin_cases i <;> rfl
      · rcases p with ⟨c, ⟨i⟩⟩; rcases q with ⟨d, ⟨k⟩⟩
        have hle : i ≤ k := ULift.up_le.1 (leOfHom f.2)
        fin_cases i <;> fin_cases k
        · simp [T, kanTriangleFunctor, kanArrowFunctor, Fin.succAbove]
        · simp [T, kanTriangleFunctor, kanArrowFunctor, Fin.succAbove]
        · exact absurd hle (by decide)
        · simp [T, kanTriangleFunctor, kanArrowFunctor, Fin.succAbove]
  exact HomotopyCategory.homMk_comp_homMk
    { simplex := SSet.yonedaEquiv σ, d₂ := hd2, d₀ := hd0, d₁ := hd1 }

set_option maxHeartbeats 800000 in
/-- On a `simplicialNerveEdge f`, `BivariateKanData.toFunSpaces` produces the `strictKanArrowEdge`
of the induced natural transformation `D.diagramAt a ⟶ D.diagramAt b`. -/
private theorem bivariate_toFunSpaces_simplicialNerveEdge
    {A : Type (u + 1)} [EnrichedCategory SSet.{u} A] (D : BivariateKanData A C)
    {a b : A} (f : ForgetEnrichment.of SSet.{u} a ⟶ ForgetEnrichment.of SSet.{u} b) :
    let α : D.diagramAt a ⟶ D.diagramAt b :=
      { app := fun c ↦ ((eHomEquiv SSet.{u}).symm
            (ForgetEnrichment.homTo SSet.{u} f ≫ D.mapA c)).hom
        naturality := fun {c d} g ↦ by
          change ((D.mapC a g ≫
              (eHomEquiv SSet.{u}).symm (ForgetEnrichment.homTo SSet.{u} f ≫ D.mapA d))).hom =
            (((eHomEquiv SSet.{u}).symm (ForgetEnrichment.homTo SSet.{u} f ≫ D.mapA c) ≫
              D.mapC b g)).hom
          congr 1
          apply (eHomEquiv SSet.{u}).injective
          have h1 : eHomEquiv SSet.{u}
              ((eHomEquiv SSet.{u}).symm (ForgetEnrichment.homTo SSet.{u} f ≫ D.mapA c) ≫
                D.mapC b g) =
              ForgetEnrichment.homTo SSet.{u} f ≫ D.mapA c ≫
                eHomWhiskerLeft SSet.{u} (D.obj a c) (D.mapC b g) := by
            rw [eHomEquiv_comp_eHomWhiskerLeft, Equiv.apply_symm_apply, Category.assoc]; rfl
          have h2 : eHomEquiv SSet.{u}
              (D.mapC a g ≫
                (eHomEquiv SSet.{u}).symm (ForgetEnrichment.homTo SSet.{u} f ≫ D.mapA d)) =
              ForgetEnrichment.homTo SSet.{u} f ≫ D.mapA d ≫
                eHomWhiskerRight SSet.{u} (D.mapC a g) (D.obj b d) := by
            rw [eHomEquiv_comp_eHomWhiskerRight, Equiv.apply_symm_apply, Category.assoc]; rfl
          exact h2.trans ((congrArg (ForgetEnrichment.homTo SSet.{u} f ≫ ·) (D.nat g).symm).trans h1.symm) }
    ((simplicialNerveEdge f).map D.toFunSpaces).edge =
      (strictKanArrowEdge (D.diagramAt_kan a) (D.diagramAt_kan b) α).edge := by
  intro α
  apply SSet.yonedaEquiv.symm.injective
  rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
  change SSet.yonedaEquiv.symm (simplicialNerveEdge f).edge ≫ D.toFunSpaces =
    SSet.yonedaEquiv.symm (SSet.yonedaEquiv (curry _))
  rw [Equiv.symm_apply_apply]
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_curry, BivariateKanData.toFunSpaces, uncurry_curry]
  ext ⟨n⟩ ⟨⟨c⟩, τ⟩
  induction n using SimplexCategory.rec with | _ n => ?_
  let hK := kanArrowFunctor_kan (D.diagramAt_kan a) (D.diagramAt_kan b) α
  have hobj (k : SimplicialThickening (ULift.{u} (Fin (n + 1)))) :
      (((SSet.uliftFunctor.{u + 1, u}.obj (nerve C) ◁
          SSet.yonedaEquiv.symm (simplicialNerveEdge f).edge ≫ D.toSpacesUncurry).app
          (op ⦋n⦌) (⟨c⟩, τ)).obj k) =
        ((strictKanArrowDiagram (kanArrowFunctor α) hK).app (op ⦋n⦌) (⟨c⟩, τ)).obj k := by
    rcases k with ⟨⟨k⟩⟩
    change D.obj (ForgetEnrichment.to SSet.{u}
        ((ComposableArrows.mk₁ f).obj ((stdSimplex.objEquiv τ).toOrderHom k))) (c.obj k) =
      (strictKanDiagram (kanArrowFunctor α) hK).obj
        (c.obj k, ULift.up ((stdSimplex.objEquiv τ).toOrderHom k))
    generalize (stdSimplex.objEquiv τ).toOrderHom k = m
    fin_cases m <;> rfl
  refine EnrichedFunctor.ext SSet.{u} hobj fun i j ↦ ?_
  · ext d : 2
    ext p
    have hij : i.as.down ≤ j.as.down := pathDownLE (i := i) (j := j) (p.obj 0)
    let ti := (stdSimplex.objEquiv τ).toOrderHom i.as.down
    let tj := (stdSimplex.objEquiv τ).toOrderHom j.as.down
    have htij : ti ≤ tj := (stdSimplex.objEquiv τ).toOrderHom.monotone hij
    let chainR := (c.prod' ((stdSimplex.isoNerve 1).hom.app (op ⦋n⦌) τ ⋙
        (show Monotone (fun k : ULift.{u + 1} (Fin 2) ↦ ULift.up.{u} k.down) from fun _ _ h ↦ h).functor)) ⋙
        strictKanDiagram (kanArrowFunctor α) hK
    have hord_rhs := congrFun (congrArg (fun φ : (i ⟶[SSet.{u}] j) ⟶ _ ↦ (φ.app d : _ → _))
      (ordinaryChainSimplex_map chainR i j hij)) p
    let chainL : Fin (n + 1) ⥤ ForgetEnrichment SSet.{u} A :=
      (stdSimplex.objEquiv τ).toOrderHom.monotone.functor ⋙ ComposableArrows.mk₁ f
    have hL := congrFun (congrArg (fun φ : (i ⟶[SSet.{u}] j) ⟶ _ ↦ (φ.app d : _ → _))
      (ordinaryChainSimplex_map chainL i j hij)) p
    have hs_eq : (SSet.yonedaEquiv.symm (simplicialNerveEdge f).edge).app (op ⦋n⦌) τ =
        ordinaryChainSimplex chainL := by
      have hnat := ConcreteCategory.congr_hom
        ((ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u} A)).naturality
          (stdSimplex.objEquiv τ).op) (ComposableArrows.mk₁ f)
      change (SimplicialNerve (ForgetEnrichment SSet.{u} A)).map (stdSimplex.objEquiv τ).op
        ((ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u} A)).app (op ⦋1⦌)
          (ComposableArrows.mk₁ f)) = _
      rw [← ConcreteCategory.comp_apply, ← hnat, ConcreteCategory.comp_apply,
        ordinaryToSimplicialNerve_app]
      rfl
    have hEqHom :
        ((((SSet.uliftFunctor.{u + 1, u}.obj (nerve C) ◁
            SSet.yonedaEquiv.symm (simplicialNerveEdge f).edge ≫ D.toSpacesUncurry).app
            (op ⦋n⦌) (⟨c⟩, τ)).obj i) ⟶[SSet.{u}]
          (((SSet.uliftFunctor.{u + 1, u}.obj (nerve C) ◁
            SSet.yonedaEquiv.symm (simplicialNerveEdge f).edge ≫ D.toSpacesUncurry).app
            (op ⦋n⦌) (⟨c⟩, τ)).obj j)) =
        (((strictKanArrowDiagram (kanArrowFunctor α) hK).app (op ⦋n⦌) (⟨c⟩, τ)).obj i ⟶[SSet.{u}]
          ((strictKanArrowDiagram (kanArrowFunctor α) hK).app (op ⦋n⦌) (⟨c⟩, τ)).obj j) :=
      congrArg₂ (fun x y : KanCat.{u} ↦ (x ⟶[SSet.{u}] y)) (hobj i) (hobj j)
    have hE_chain :
        (D.obj (ForgetEnrichment.to SSet.{u} (chainL.obj i.as.down)) (c.obj i.as.down) ⟶[SSet.{u}]
          D.obj (ForgetEnrichment.to SSet.{u} (chainL.obj j.as.down)) (c.obj j.as.down)) =
        (((strictKanArrowDiagram (kanArrowFunctor α) hK).app (op ⦋n⦌) (⟨c⟩, τ)).obj i ⟶[SSet.{u}]
          ((strictKanArrowDiagram (kanArrowFunctor α) hK).app (op ⦋n⦌) (⟨c⟩, τ)).obj j) :=
      congrArg₂ (fun x y : KanCat.{u} ↦ (x ⟶[SSet.{u}] y)) (hobj i) (hobj j)
    have hLHS_eq :
        ((((SSet.uliftFunctor.{u + 1, u}.obj (nerve C) ◁
            SSet.yonedaEquiv.symm (simplicialNerveEdge f).edge ≫ D.toSpacesUncurry).app
            (op ⦋n⦌) (⟨c⟩, τ)).map i j ≫ eqToHom hEqHom).app d) p =
        (eHomEquiv SSet.{u} (chainL.map (homOfLE hij)) ≫ D.mapA (c.obj i.as.down) ≫
          eHomWhiskerLeft SSet.{u} _ (D.mapC _ (c.map (homOfLE hij))) ≫
          eqToHom hE_chain).app d PUnit.unit := by
      have hsub : ∀ (s : (originalNerve.{u, u + 1} A) _⦋n⦌) (hs : s = ordinaryChainSimplex chainL)
          (hE : (D.obj (ForgetEnrichment.to SSet.{u} (s.obj i)) (c.obj i.as.down) ⟶[SSet.{u}]
            D.obj (ForgetEnrichment.to SSet.{u} (s.obj j)) (c.obj j.as.down)) =
            (((strictKanArrowDiagram (kanArrowFunctor α) hK).app (op ⦋n⦌) (⟨c⟩, τ)).obj i ⟶[SSet.{u}]
              ((strictKanArrowDiagram (kanArrowFunctor α) hK).app (op ⦋n⦌) (⟨c⟩, τ)).obj j)),
          (((D.simplex c s).map i j ≫ eqToHom hE).app d) p =
          (eHomEquiv SSet.{u} (chainL.map (homOfLE hij)) ≫ D.mapA (c.obj i.as.down) ≫
            eHomWhiskerLeft SSet.{u} _ (D.mapC _ (c.map (homOfLE hij))) ≫
            eqToHom hE_chain).app d PUnit.unit := by
        rintro s rfl hE
        have : hE_chain = hE := Subsingleton.elim _ _
        subst this
        change ((eqToHom hE_chain).app d)
          (((D.mapA (c.obj i.as.down) ≫ eHomWhiskerLeft SSet.{u} _
              (D.mapC _ (c.map (homOfLE hij)))).app d)
            (((ordinaryChainSimplex chainL).map i j).app d p)) = _
        rw [hL]
        rfl
      exact hsub _ hs_eq hEqHom
    have hRHS_eq :
        (((strictKanArrowDiagram (kanArrowFunctor α) hK).app (op ⦋n⦌) (⟨c⟩, τ)).map i j).app d p =
        (eHomEquiv SSet.{u} ((strictKanDiagram (kanArrowFunctor α) hK).map
          (c.map (homOfLE hij), homOfLE (ULift.up_le.2 htij)))).app d PUnit.unit :=
      hord_rhs
    change ((((SSet.uliftFunctor.{u + 1, u}.obj (nerve C) ◁
        SSet.yonedaEquiv.symm (simplicialNerveEdge f).edge ≫ D.toSpacesUncurry).app
        (op ⦋n⦌) (⟨c⟩, τ)).map i j ≫ eqToHom hEqHom).app d) p =
      (((strictKanArrowDiagram (kanArrowFunctor α) hK).app (op ⦋n⦌) (⟨c⟩, τ)).map i j).app d p
    rw [hLHS_eq, hRHS_eq]
    have hnerve (k : Fin (n + 1)) :
        ((((nerveProdIntervalIso C).hom.app (op ⦋n⦌)) (⟨c⟩, τ)).down.obj k).2.down =
          (stdSimplex.objEquiv τ).toOrderHom k :=
      rfl
    have hkan_hom : ∀ {X Y X' Y' : KanCat.{u}} (hX : X' = X) (hY : Y = Y') (g : X ⟶ Y),
        (eqToHom hX ≫ g ≫ eqToHom hY).hom =
          eqToHom (congrArg ObjectProperty.FullSubcategory.obj hX) ≫ g.hom ≫
            eqToHom (congrArg ObjectProperty.FullSubcategory.obj hY) := by
      rintro _ _ _ _ rfl rfl g; simp
    have hEqTri : ∀ {X₁ X₂ Y₁ Y₂ : SSet.{u}} (h₁ h₁' : X₁ = X₂) (h₂ h₂' : Y₁ = Y₂) (g : X₂ ⟶ Y₁),
        eqToHom h₁ ≫ g ≫ eqToHom h₂ = eqToHom h₁' ≫ g ≫ eqToHom h₂' := fun _ _ _ _ _ ↦ rfl
    -- Now case-split on `(ti, tj) ∈ {(0, 0), (0, 1), (1, 1)}`.
    generalize hti : (stdSimplex.objEquiv τ).toOrderHom i.as.down = ti' at htij ⊢
    generalize htj : (stdSimplex.objEquiv τ).toOrderHom j.as.down = tj' at htij ⊢
    fin_cases ti' <;> fin_cases tj'
    · -- (0, 0)
      have hmapL : chainL.map (homOfLE hij) =
          eqToHom (by simp [chainL, hti]) ≫ 𝟙 (ForgetEnrichment.of SSet.{u} a) ≫
            eqToHom (by simp [chainL, htj]) := by
        dsimp only [chainL]
        simp only [Functor.comp_map]
        have : ∀ {x y : Fin 2} (hxy : x ⟶ y) (hx : x = 0) (hy : y = 0),
            (ComposableArrows.mk₁ f).map hxy =
              eqToHom (by subst hx; rfl) ≫ 𝟙 _ ≫ eqToHom (by subst hy; rfl) := by
          rintro _ _ hxy rfl rfl
          obtain rfl : hxy = 𝟙 0 := Subsingleton.elim _ _
          simp
        exact this _ hti htj
      have hcomp : ∀ (x y : ForgetEnrichment SSet.{u} A) (hx : x = ForgetEnrichment.of SSet.{u} a)
          (hy : y = ForgetEnrichment.of SSet.{u} a)
          (w₁ w₂ : KanCat.{u})
          (hw₁ : D.obj a (c.obj i.as.down) = w₁)
          (hw₂ : D.obj a (c.obj j.as.down) = w₂)
          (hE : (D.obj (ForgetEnrichment.to SSet.{u} x) (c.obj i.as.down) ⟶[SSet.{u}]
            D.obj (ForgetEnrichment.to SSet.{u} y) (c.obj j.as.down)) = (w₁ ⟶[SSet.{u}] w₂))
          (k : x ⟶ y) (hk : k = eqToHom hx ≫ 𝟙 _ ≫ eqToHom hy.symm),
          (eHomEquiv SSet.{u} k ≫ D.mapA (c.obj i.as.down) ≫
            eHomWhiskerLeft SSet.{u} (D.obj (ForgetEnrichment.to SSet.{u} x) (c.obj i.as.down))
              (D.mapC (ForgetEnrichment.to SSet.{u} y) (c.map (homOfLE hij))) ≫
            eqToHom hE).app d PUnit.unit =
          (eHomEquiv SSet.{u} (eqToHom hw₁.symm ≫
            D.mapC a (c.map (homOfLE hij)) ≫ eqToHom hw₂)).app d PUnit.unit := by
        intro x y hx hy w₁ w₂ hw₁ hw₂ hE k hk
        subst hk hw₁ hw₂; cases hx; cases hy
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id, eHomEquiv_id]
        rw [← Category.assoc, D.mapA_id]
        change (eId SSet.{u} (D.obj a (c.obj i.as.down)) ≫
          eHomWhiskerLeft SSet.{u} (D.obj a (c.obj i.as.down))
            (D.mapC a (c.map (homOfLE hij)))).app d PUnit.unit = _
        rw [eId_comp_eHomWhiskerLeft_kan]
      have h00 := hcomp _ _ (by simp [chainL, hti]) (by simp [chainL, htj]) _ _
        ((congrArg (fun x ↦ D.obj (ForgetEnrichment.to SSet.{u} x) (c.obj i.as.down))
          (show chainL.obj i.as.down = ForgetEnrichment.of SSet.{u} a by simp [chainL, hti])).symm.trans
          (hobj i))
        ((congrArg (fun x ↦ D.obj (ForgetEnrichment.to SSet.{u} x) (c.obj j.as.down))
          (show chainL.obj j.as.down = ForgetEnrichment.of SSet.{u} a by simp [chainL, htj])).symm.trans
          (hobj j))
        hE_chain _ hmapL
      refine h00.trans ?_
      refine congrArg (fun φ ↦ ((eHomEquiv SSet.{u} φ).app d : _ → _) PUnit.unit) ?_
      apply ObjectProperty.hom_ext
      rw [hkan_hom]
      dsimp only [strictKanDiagram, kanArrowFunctor, BivariateKanData.diagramAt]
      rw [ObjectProperty.homMk_hom]
      split_ifs with h1 h2
      · rfl
      · exact absurd ((hnerve j.as.down).trans htj) h2
      · exact absurd ((hnerve i.as.down).trans hti) h1
    · -- (0, 1)
      have hmapL : chainL.map (homOfLE hij) =
          eqToHom (by simp [chainL, hti]) ≫ f ≫ eqToHom (by simp [chainL, htj]) := by
        dsimp only [chainL]
        simp only [Functor.comp_map]
        have : ∀ {x y : Fin 2} (hxy : x ⟶ y) (hx : x = 0) (hy : y = 1),
            (ComposableArrows.mk₁ f).map hxy =
              eqToHom (by subst hx; rfl) ≫ f ≫ eqToHom (by subst hy; rfl) := by
          rintro _ _ hxy rfl rfl
          simp [ComposableArrows.mk₁]
        exact this _ hti htj
      have hcomp : ∀ (x y : ForgetEnrichment SSet.{u} A) (hx : x = ForgetEnrichment.of SSet.{u} a)
          (hy : y = ForgetEnrichment.of SSet.{u} b)
          (w₁ w₂ : KanCat.{u})
          (hw₁ : D.obj a (c.obj i.as.down) = w₁)
          (hw₂ : D.obj b (c.obj j.as.down) = w₂)
          (hE : (D.obj (ForgetEnrichment.to SSet.{u} x) (c.obj i.as.down) ⟶[SSet.{u}]
            D.obj (ForgetEnrichment.to SSet.{u} y) (c.obj j.as.down)) = (w₁ ⟶[SSet.{u}] w₂))
          (k : x ⟶ y) (hk : k = eqToHom hx ≫ f ≫ eqToHom hy.symm),
          (eHomEquiv SSet.{u} k ≫ D.mapA (c.obj i.as.down) ≫
            eHomWhiskerLeft SSet.{u} (D.obj (ForgetEnrichment.to SSet.{u} x) (c.obj i.as.down))
              (D.mapC (ForgetEnrichment.to SSet.{u} y) (c.map (homOfLE hij))) ≫
            eqToHom hE).app d PUnit.unit =
          (eHomEquiv SSet.{u} (eqToHom hw₁.symm ≫
            D.mapC a (c.map (homOfLE hij)) ≫
            (eHomEquiv SSet.{u}).symm (ForgetEnrichment.homTo SSet.{u} f ≫
              D.mapA (c.obj j.as.down)) ≫ eqToHom hw₂)).app d PUnit.unit := by
        intro x y hx hy w₁ w₂ hw₁ hw₂ hE k hk
        subst hk hw₁ hw₂; cases hx; cases hy
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        have hnat : ForgetEnrichment.homTo SSet.{u} f ≫ D.mapA (c.obj i.as.down) ≫
            eHomWhiskerLeft SSet.{u} (D.obj a (c.obj i.as.down)) (D.mapC b (c.map (homOfLE hij))) =
            eHomEquiv SSet.{u} (D.mapC a (c.map (homOfLE hij)) ≫
              (eHomEquiv SSet.{u}).symm (ForgetEnrichment.homTo SSet.{u} f ≫
                D.mapA (c.obj j.as.down))) := by
          rw [eHomEquiv_comp_eHomWhiskerRight, Equiv.apply_symm_apply, Category.assoc]
          exact congrArg (ForgetEnrichment.homTo SSet.{u} f ≫ ·) (D.nat (c.map (homOfLE hij)))
        exact congrArg (fun φ : 𝟙_ SSet.{u} ⟶ _ ↦ φ.app d PUnit.unit) hnat
      have h01 := hcomp _ _ (by simp [chainL, hti]) (by simp [chainL, htj]) _ _
        ((congrArg (fun x ↦ D.obj (ForgetEnrichment.to SSet.{u} x) (c.obj i.as.down))
          (show chainL.obj i.as.down = ForgetEnrichment.of SSet.{u} a by simp [chainL, hti])).symm.trans
          (hobj i))
        ((congrArg (fun x ↦ D.obj (ForgetEnrichment.to SSet.{u} x) (c.obj j.as.down))
          (show chainL.obj j.as.down = ForgetEnrichment.of SSet.{u} b by simp [chainL, htj])).symm.trans
          (hobj j))
        hE_chain _ hmapL
      refine h01.trans ?_
      refine congrArg (fun φ ↦ ((eHomEquiv SSet.{u} φ).app d : _ → _) PUnit.unit) ?_
      apply ObjectProperty.hom_ext
      rw [← Category.assoc (D.mapC a _), hkan_hom]
      dsimp only [strictKanDiagram, kanArrowFunctor, BivariateKanData.diagramAt]
      rw [ObjectProperty.homMk_hom]
      split_ifs with h1 h2
      · have h01' : (1 : Fin 2) = 0 := htj.symm.trans ((hnerve j.as.down).symm.trans h2)
        exact absurd h01' (by decide)
      · rw [ObjectProperty.FullSubcategory.comp_hom]
        change eqToHom _ ≫ ((D.mapC a (c.map (homOfLE hij))).hom ≫ α.app (c.obj j.as.down)) ≫ eqToHom _ =
          eqToHom _ ≫ (D.mapC a (c.map (homOfLE hij))).hom ≫ α.app (c.obj j.as.down) ≫ eqToHom _
        rw [← Category.assoc ((D.mapC a (c.map (homOfLE hij))).hom) (α.app (c.obj j.as.down))]
      · exact absurd ((hnerve i.as.down).trans hti) h1
    · dsimp only [ti, tj] at htij
      rw [hti, htj] at htij
      exact absurd htij (by decide)
    · -- (1, 1)
      have hmapL : chainL.map (homOfLE hij) =
          eqToHom (by simp [chainL, hti]) ≫ 𝟙 (ForgetEnrichment.of SSet.{u} b) ≫
            eqToHom (by simp [chainL, htj]) := by
        dsimp only [chainL]
        simp only [Functor.comp_map]
        have : ∀ {x y : Fin 2} (hxy : x ⟶ y) (hx : x = 1) (hy : y = 1),
            (ComposableArrows.mk₁ f).map hxy =
              eqToHom (by subst hx; rfl) ≫ 𝟙 _ ≫ eqToHom (by subst hy; rfl) := by
          rintro _ _ hxy rfl rfl
          obtain rfl : hxy = 𝟙 1 := Subsingleton.elim _ _
          simp
        exact this _ hti htj
      have hcomp : ∀ (x y : ForgetEnrichment SSet.{u} A) (hx : x = ForgetEnrichment.of SSet.{u} b)
          (hy : y = ForgetEnrichment.of SSet.{u} b)
          (w₁ w₂ : KanCat.{u})
          (hw₁ : D.obj b (c.obj i.as.down) = w₁)
          (hw₂ : D.obj b (c.obj j.as.down) = w₂)
          (hE : (D.obj (ForgetEnrichment.to SSet.{u} x) (c.obj i.as.down) ⟶[SSet.{u}]
            D.obj (ForgetEnrichment.to SSet.{u} y) (c.obj j.as.down)) = (w₁ ⟶[SSet.{u}] w₂))
          (k : x ⟶ y) (hk : k = eqToHom hx ≫ 𝟙 _ ≫ eqToHom hy.symm),
          (eHomEquiv SSet.{u} k ≫ D.mapA (c.obj i.as.down) ≫
            eHomWhiskerLeft SSet.{u} (D.obj (ForgetEnrichment.to SSet.{u} x) (c.obj i.as.down))
              (D.mapC (ForgetEnrichment.to SSet.{u} y) (c.map (homOfLE hij))) ≫
            eqToHom hE).app d PUnit.unit =
          (eHomEquiv SSet.{u} (eqToHom hw₁.symm ≫
            D.mapC b (c.map (homOfLE hij)) ≫ eqToHom hw₂)).app d PUnit.unit := by
        intro x y hx hy w₁ w₂ hw₁ hw₂ hE k hk
        subst hk hw₁ hw₂; cases hx; cases hy
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id, eHomEquiv_id]
        rw [← Category.assoc, D.mapA_id]
        change (eId SSet.{u} (D.obj b (c.obj i.as.down)) ≫
          eHomWhiskerLeft SSet.{u} (D.obj b (c.obj i.as.down))
            (D.mapC b (c.map (homOfLE hij)))).app d PUnit.unit = _
        rw [eId_comp_eHomWhiskerLeft_kan]
      have h11 := hcomp _ _ (by simp [chainL, hti]) (by simp [chainL, htj]) _ _
        ((congrArg (fun x ↦ D.obj (ForgetEnrichment.to SSet.{u} x) (c.obj i.as.down))
          (show chainL.obj i.as.down = ForgetEnrichment.of SSet.{u} b by simp [chainL, hti])).symm.trans
          (hobj i))
        ((congrArg (fun x ↦ D.obj (ForgetEnrichment.to SSet.{u} x) (c.obj j.as.down))
          (show chainL.obj j.as.down = ForgetEnrichment.of SSet.{u} b by simp [chainL, htj])).symm.trans
          (hobj j))
        hE_chain _ hmapL
      refine h11.trans ?_
      refine congrArg (fun φ ↦ ((eHomEquiv SSet.{u} φ).app d : _ → _) PUnit.unit) ?_
      apply ObjectProperty.hom_ext
      rw [hkan_hom]
      dsimp only [strictKanDiagram, kanArrowFunctor, BivariateKanData.diagramAt]
      rw [ObjectProperty.homMk_hom]
      split_ifs with h1 _
      · have h10' : (1 : Fin 2) = 0 := hti.symm.trans ((hnerve i.as.down).symm.trans h1)
        exact absurd h10' (by decide)
      · have h10' : (1 : Fin 2) = 0 := hti.symm.trans ((hnerve i.as.down).symm.trans h1)
        exact absurd h10' (by decide)
      · exact hEqTri _ _ _ _ _

end StrictKanPresheafFunctoriality

/-! ### Section 2: Simplicial adjunction `|q^* -|_Y ⊣ q_* Sing_Y(-)` and closed pullback restriction -/

section ClosedPullbackAdjunction

/-- Pointwise cotensor of a simplicial presheaf by a simplicial set `K`. -/
private def presheafCotensor {C : Type u} [Category.{u} C]
    (K : SSet.{u}) (G : C ⥤ SSet.{u}) : C ⥤ SSet.{u} :=
  G ⋙ ihom K

/-- Adjunction equivalence `(presheafTensor P K ⟶ G) ≃ (P ⟶ presheafCotensor K G)`. -/
private def presheafTensorCotensorEquiv {C : Type u} [Category.{u} C]
    (P G : C ⥤ SSet.{u}) (K : SSet.{u}) :
    (presheafTensor P K ⟶ G) ≃ (P ⟶ presheafCotensor K G) where
  toFun α :=
    { app := fun c ↦ MonoidalClosed.curry ((β_ K (P.obj c)).hom ≫ α.app c)
      naturality := fun {c d} f ↦ by
        apply MonoidalClosed.uncurry_injective
        dsimp only [presheafCotensor, Functor.comp_obj, Functor.comp_map]
        rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_right,
          MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
        have hbr : (K ◁ P.map f) ≫ (β_ K (P.obj d)).hom =
            (β_ K (P.obj c)).hom ≫ (P.map f ▷ K) :=
          (BraidedCategory.braiding_naturality_right K (P.map f)).symm
        rw [← Category.assoc, hbr, Category.assoc]
        exact congrArg ((β_ K (P.obj c)).hom ≫ ·) (α.naturality f) }
  invFun β :=
    { app := fun c ↦ (β_ (P.obj c) K).hom ≫ MonoidalClosed.uncurry (β.app c)
      naturality := fun {c d} f ↦ by
        have h := congrArg MonoidalClosed.uncurry (β.naturality f)
        dsimp only [presheafCotensor, Functor.comp_obj, Functor.comp_map] at h
        rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_right] at h
        have hbr : (P.map f ▷ K) ≫ (β_ (P.obj d) K).hom =
            (β_ (P.obj c) K).hom ≫ (K ◁ P.map f) :=
          (BraidedCategory.braiding_naturality_left (P.map f) K).symm
        change (P.map f ▷ K) ≫ (β_ (P.obj d) K).hom ≫ MonoidalClosed.uncurry (β.app d) =
          ((β_ (P.obj c) K).hom ≫ MonoidalClosed.uncurry (β.app c)) ≫ G.map f
        rw [← Category.assoc, hbr, Category.assoc, h, Category.assoc] }
  left_inv α := by
    apply NatTrans.ext; funext c
    change (β_ (P.obj c) K).hom ≫ MonoidalClosed.uncurry (MonoidalClosed.curry ((β_ K (P.obj c)).hom ≫ α.app c)) = _
    rw [MonoidalClosed.uncurry_curry, ← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]
  right_inv β := by
    apply NatTrans.ext; funext c
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_curry, ← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]

/-- Simplicial adjunction isomorphism for `pullbackPresheaf p ⊣ pushforwardPresheaf p`:
`Map(q^* P, G) ≅ Map(P, q_* G)`. -/
private def pullbackPresheafMappingSpaceIso {X Y : TopCat.{u}} (p : X ⟶ Y)
    (P : (paracompactOpens Y)ᵒᵖ ⥤ SSet.{u}) (G : (paracompactOpens X)ᵒᵖ ⥤ SSet.{u}) :
    simplicialPresheafMappingSpace ((pullbackPresheaf p).obj P) G ≅
      simplicialPresheafMappingSpace P ((pushforwardPresheaf p).obj G) :=
  NatIso.ofComponents (fun n ↦ Equiv.toIso
    ((presheafTensorCotensorEquiv ((pullbackPresheaf p).obj P) G (stdSimplex.obj n.unop)).trans
      (((pullbackPresheafAdjunction p).homEquiv P (presheafCotensor (stdSimplex.obj n.unop) G)).trans
        (presheafTensorCotensorEquiv P ((pushforwardPresheaf p).obj G) (stdSimplex.obj n.unop)).symm)))
    fun {m n} θ ↦ by
      apply ConcreteCategory.hom_ext; intro α
      apply (presheafTensorCotensorEquiv P ((pushforwardPresheaf p).obj G) (stdSimplex.obj n.unop)).injective
      rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
      change (presheafTensorCotensorEquiv P ((pushforwardPresheaf p).obj G) (stdSimplex.obj n.unop))
          ((presheafTensorCotensorEquiv P ((pushforwardPresheaf p).obj G) (stdSimplex.obj n.unop)).symm
            ((pullbackPresheafAdjunction p).homEquiv P (presheafCotensor (stdSimplex.obj n.unop) G)
              (presheafTensorCotensorEquiv ((pullbackPresheaf p).obj P) G (stdSimplex.obj n.unop)
                ((simplicialPresheafMappingSpace ((pullbackPresheaf p).obj P) G).map θ α)))) =
        presheafTensorCotensorEquiv P ((pushforwardPresheaf p).obj G) (stdSimplex.obj n.unop)
          ((simplicialPresheafMappingSpace P ((pushforwardPresheaf p).obj G)).map θ
            ((presheafTensorCotensorEquiv P ((pushforwardPresheaf p).obj G) (stdSimplex.obj m.unop)).symm
              ((pullbackPresheafAdjunction p).homEquiv P (presheafCotensor (stdSimplex.obj m.unop) G)
                (presheafTensorCotensorEquiv ((pullbackPresheaf p).obj P) G (stdSimplex.obj m.unop) α))))
      rw [Equiv.apply_symm_apply]
      let preθ : presheafCotensor (SSet.stdSimplex.obj m.unop) G ⟶
          presheafCotensor (SSet.stdSimplex.obj n.unop) G :=
        Functor.whiskerLeft G (MonoidalClosed.pre (SSet.stdSimplex.map θ.unop))
      have hL : presheafTensorCotensorEquiv ((pullbackPresheaf p).obj P) G (SSet.stdSimplex.obj n.unop)
          ((simplicialPresheafMappingSpace ((pullbackPresheaf p).obj P) G).map θ α) =
          presheafTensorCotensorEquiv ((pullbackPresheaf p).obj P) G (SSet.stdSimplex.obj m.unop) α ≫ preθ := by
        apply NatTrans.ext; funext V
        apply MonoidalClosed.uncurry_injective
        change MonoidalClosed.uncurry (MonoidalClosed.curry
            ((β_ (SSet.stdSimplex.obj n.unop) (((pullbackPresheaf p).obj P).obj V)).hom ≫
              (((simplicialPresheafMappingSpace ((pullbackPresheaf p).obj P) G).map θ α).app V))) =
          MonoidalClosed.uncurry (MonoidalClosed.curry
              ((β_ (SSet.stdSimplex.obj m.unop) (((pullbackPresheaf p).obj P).obj V)).hom ≫ α.app V) ≫
            (MonoidalClosed.pre (SSet.stdSimplex.map θ.unop)).app (G.obj V))
        rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_curry]
        ext d ⟨t, x⟩; rfl
      have hR : ∀ (β : P ⟶ presheafCotensor (SSet.stdSimplex.obj m.unop) ((pushforwardPresheaf p).obj G)),
          presheafTensorCotensorEquiv P ((pushforwardPresheaf p).obj G) (SSet.stdSimplex.obj n.unop)
            ((simplicialPresheafMappingSpace P ((pushforwardPresheaf p).obj G)).map θ
              ((presheafTensorCotensorEquiv P ((pushforwardPresheaf p).obj G) (SSet.stdSimplex.obj m.unop)).symm β)) =
          β ≫ (pushforwardPresheaf p).map preθ := by
        intro β
        apply NatTrans.ext; funext U
        apply MonoidalClosed.uncurry_injective
        change MonoidalClosed.uncurry (MonoidalClosed.curry
            ((β_ (SSet.stdSimplex.obj n.unop) (P.obj U)).hom ≫
              (((simplicialPresheafMappingSpace P ((pushforwardPresheaf p).obj G)).map θ
                ((presheafTensorCotensorEquiv P ((pushforwardPresheaf p).obj G)
                  (SSet.stdSimplex.obj m.unop)).symm β)).app U))) =
          MonoidalClosed.uncurry (β.app U ≫
            (MonoidalClosed.pre (SSet.stdSimplex.map θ.unop)).app (((pushforwardPresheaf p).obj G).obj U))
        rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_pre_app]
        ext d ⟨t, x⟩; rfl
      rw [hL, hR, (pullbackPresheafAdjunction p).homEquiv_naturality_right]

/-- On `0`-simplices, `pullbackPresheafMappingSpaceIso` agrees with
`(pullbackPresheafAdjunction p).homEquiv`. -/
private theorem pullbackPresheafMappingSpaceIso_zero {X Y : TopCat.{u}} (p : X ⟶ Y)
    (P : (paracompactOpens Y)ᵒᵖ ⥤ SSet.{u}) (G : (paracompactOpens X)ᵒᵖ ⥤ SSet.{u})
    (f : (pullbackPresheaf p).obj P ⟶ G) :
    letI := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens X)
    letI := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens Y)
    (eHomEquiv SSet.{u}).symm ((SSet.unitHomEquiv _).symm
      ((pullbackPresheafMappingSpaceIso p P G).hom.app (op ⦋0⦌)
        ((eHomEquiv SSet.{u} f).app (op ⦋0⦌) PUnit.unit))) =
      (pullbackPresheafAdjunction p).homEquiv P G f := by
  let := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens X)
  let := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens Y)
  let ι₀ : G ⟶ presheafCotensor (stdSimplex.obj ⦋0⦌) G :=
    { app := fun V ↦ MonoidalClosed.curry (CartesianMonoidalCategory.snd (stdSimplex.obj ⦋0⦌) (G.obj V))
      naturality := fun {V W} k ↦ by
        apply MonoidalClosed.uncurry_injective
        dsimp only [presheafCotensor, Functor.comp_obj, Functor.comp_map]
        rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_right,
          MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
        ext d ⟨t, x⟩; rfl }
  let f₀ : presheafTensor ((pullbackPresheaf p).obj P) (stdSimplex.obj ⦋0⦌) ⟶ G :=
    (eHomEquiv SSet.{u} f).app (op ⦋0⦌) PUnit.unit
  have hcur : presheafTensorCotensorEquiv ((pullbackPresheaf p).obj P) G (stdSimplex.obj ⦋0⦌) f₀ =
      f ≫ ι₀ := by
    apply NatTrans.ext; funext V
    apply MonoidalClosed.uncurry_injective
    change MonoidalClosed.uncurry (MonoidalClosed.curry
        ((β_ (stdSimplex.obj ⦋0⦌) (((pullbackPresheaf p).obj P).obj V)).hom ≫ f₀.app V)) =
      MonoidalClosed.uncurry (f.app V ≫
        MonoidalClosed.curry (CartesianMonoidalCategory.snd (stdSimplex.obj ⦋0⦌) (G.obj V)))
    rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_natural_left,
      MonoidalClosed.uncurry_curry]
    ext d ⟨t, x⟩; rfl
  have hnat := (pullbackPresheafAdjunction p).homEquiv_naturality_right f ι₀
  apply NatTrans.ext; funext U; ext d x
  change ((β_ (P.obj U) (stdSimplex.obj ⦋0⦌)).hom ≫ MonoidalClosed.uncurry
    ((((pullbackPresheafAdjunction p).homEquiv P (presheafCotensor (stdSimplex.obj ⦋0⦌) G)
      (presheafTensorCotensorEquiv ((pullbackPresheaf p).obj P) G (stdSimplex.obj ⦋0⦌) f₀)).app U))).app d
    (x, stdSimplex.const 0 0 d) = _
  rw [hcur, hnat]
  change (MonoidalClosed.uncurry ((((pullbackPresheafAdjunction p).homEquiv P G f).app U) ≫
    ι₀.app ((openFσPreimageOp p).obj U))).app d (stdSimplex.const 0 0 d, x) = _
  rw [MonoidalClosed.uncurry_natural_left]
  change (MonoidalClosed.uncurry (ι₀.app ((openFσPreimageOp p).obj U))).app d
    (stdSimplex.const 0 0 d, (((pullbackPresheafAdjunction p).homEquiv P G f).app U).app d x) = _
  rw [MonoidalClosed.uncurry_curry]
  rfl

/-- Composite simplicial adjunction isomorphism
`Map_{Top_{/X}}(|q^* P|_X, E) ≅ Map_{PSh(B_Y)}(P, q_* Sing_X(E))`. -/
private def compAdjMappingSpaceIso {X Y : TopCat.{u}} (p : X ⟶ Y)
    (P : (paracompactOpens Y)ᵒᵖ ⥤ SSet.{u}) (E : Over X) :
    letI := spacesOverBaseEnrichedOrdinaryCategory X
    letI := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens Y)
    ((relativeRealizationFunctor X (paracompactOpens X)).obj ((pullbackPresheaf p).obj P) ⟶[SSet.{u}] E) ≅
      (P ⟶[SSet.{u}] (pushforwardPresheaf p).obj
        (relativeSingularBasisPresheaf (paracompactOpens X) E)) :=
  letI := spacesOverBaseEnrichedOrdinaryCategory X
  letI := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens X)
  letI := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens Y)
  RelativeRealization.mappingSpaceIso E ((pullbackPresheaf p).obj P) ≪≫
    pullbackPresheafMappingSpaceIso p P (relativeSingularBasisPresheaf (paracompactOpens X) E)

/-- On `0`-simplices, `compAdjMappingSpaceIso` agrees with the ordinary composite adjunction
`((pullbackPresheafAdjunction p).comp (relativeRealizationAdjunction X _)).homEquiv`. -/
private theorem compAdjMappingSpaceIso_zero {X Y : TopCat.{u}} (p : X ⟶ Y)
    (P : (paracompactOpens Y)ᵒᵖ ⥤ SSet.{u}) (E : Over X)
    (f : (relativeRealizationFunctor X (paracompactOpens X)).obj ((pullbackPresheaf p).obj P) ⟶ E) :
    letI := spacesOverBaseEnrichedOrdinaryCategory X
    letI := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens X)
    letI := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens Y)
    (eHomEquiv SSet.{u} (C := (paracompactOpens Y)ᵒᵖ ⥤ SSet.{u})).symm
      ((SSet.unitHomEquiv (P ⟶[SSet.{u}] (pushforwardPresheaf p).obj
          (relativeSingularBasisPresheaf (paracompactOpens X) E))).symm
        ((compAdjMappingSpaceIso p P E).hom.app (op ⦋0⦌)
          ((eHomEquiv SSet.{u} f).app (op ⦋0⦌) PUnit.unit))) =
      ((pullbackPresheafAdjunction p).comp
        (relativeRealizationAdjunction X (paracompactOpens X))).homEquiv P E f := by
  let := spacesOverBaseEnrichedOrdinaryCategory X
  let := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens X)
  let := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens Y)
  have h1 : (RelativeRealization.mappingSpaceIso E ((pullbackPresheaf p).obj P)).hom.app (op ⦋0⦌)
      ((eHomEquiv SSet.{u} f).app (op ⦋0⦌) PUnit.unit) =
      (eHomEquiv SSet.{u} ((relativeRealizationAdjunction X (paracompactOpens X)).homEquiv
        ((pullbackPresheaf p).obj P) E f)).app (op ⦋0⦌) PUnit.unit := by
    have heq := relativeRealization_enrichedAdjunctionHom_eq X (paracompactOpens X)
      ((pullbackPresheaf p).obj P) E
    have h2 : eHomEquiv SSet.{u} f ≫
        (RelativeRealization.mappingSpaceIso E ((pullbackPresheaf p).obj P)).hom =
        eHomEquiv SSet.{u} ((relativeRealizationAdjunction X (paracompactOpens X)).homEquiv
          ((pullbackPresheaf p).obj P) E f) := by
      rw [← heq]
      rw [(relativeRealizationAdjunction X (paracompactOpens X)).homEquiv_unit]
      unfold enrichedAdjunctionHom eHomWhiskerRight
      rw [← Category.assoc]
      have hG : eHomEquiv SSet.{u} f ≫
          (relativeSingularOnBasisEnrichedFunctor X (paracompactOpens X)).map _ _ =
          eHomEquiv SSet.{u} ((enrichedUnderlying
            (relativeSingularOnBasisEnrichedFunctor X (paracompactOpens X))).map f) := rfl
      rw [hG, eHomEquiv_comp]
      apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; rintro ⟨⟩; rfl
    exact congrArg (fun φ : 𝟙_ SSet.{u} ⟶ _ ↦ φ.app (op ⦋0⦌) PUnit.unit) h2
  change (eHomEquiv SSet.{u} (C := (paracompactOpens Y)ᵒᵖ ⥤ SSet.{u})).symm
    ((SSet.unitHomEquiv _).symm
      ((pullbackPresheafMappingSpaceIso p P _).hom.app (op ⦋0⦌)
        ((RelativeRealization.mappingSpaceIso E ((pullbackPresheaf p).obj P)).hom.app (op ⦋0⦌)
          ((eHomEquiv SSet.{u} f).app (op ⦋0⦌) PUnit.unit)))) = _
  rw [h1]
  exact pullbackPresheafMappingSpaceIso_zero p P _ _

/-- Canonical isomorphism between `closedPullbackOver Y q` and `(pullbackOver i_top).obj q` in
`Over (TopCat.of Y)`. -/
private def closedPullbackOverIsoPullbackOver {X : TopCat.{u}} (Y : Set X) (q : Over X) :
    let i_top : TopCat.of Y ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
    closedPullbackOver Y q ≅ (pullbackOver i_top).obj q := by
  intro i_top
  refine Over.isoMk (TopCat.isoOfHomeo
    { toFun := fun (z : ↥(q.hom ⁻¹' Y)) ↦
        (⟨(z.1, ⟨q.hom z.1, z.2⟩), rfl⟩ : pullbackOverSpace i_top q)
      invFun := fun (p : pullbackOverSpace i_top q) ↦
        (⟨p.1.1, show q.hom p.1.1 ∈ Y from p.2.symm ▸ p.1.2.2⟩ : ↥(q.hom ⁻¹' Y))
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun (p : pullbackOverSpace i_top q) ↦
        Subtype.ext (Prod.ext rfl (Subtype.ext (show q.hom p.1.1 = p.1.2.1 from p.2)))
      continuous_toFun :=
        (continuous_subtype_val.prodMk
          ((q.hom.hom.continuous.comp continuous_subtype_val).subtype_mk _)).subtype_mk _
      continuous_invFun := (continuous_fst.comp continuous_subtype_val).subtype_mk _ }) ?_
  ext z
  rfl

/-- Canonical restriction natural transformation on basis presheaves:
`Sing_X(q)|_{B_X} ⟶ i_* (Sing_Y(q ×_X Y)|_{B_Y})`. -/
private def closedPullbackBasisNatTrans {X : TopCat.{u}} (Y : Set X) (q : Over X) :
    let i_top : TopCat.of Y ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
    relativeSingularBasisPresheaf (paracompactOpens X) q ⟶
      (pushforwardPresheaf i_top).obj
        (relativeSingularBasisPresheaf (paracompactOpens (TopCat.of Y))
          (closedPullbackOver Y q)) :=
  let i_top : TopCat.of Y ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  singPullbackNatTrans i_top q ≫
    (pushforwardPresheaf i_top).map
      (Functor.whiskerLeft (RelativeRealization.inclusion (paracompactOpens (TopCat.of Y))).op
        ((relativeSingularPresheafFunctor (TopCat.of Y)).map
          (closedPullbackOverIsoPullbackOver Y q).inv))

/-- When `Y ⊆ U`, `closedPullbackBasisNatTrans` agrees with `relativeSingularClosedRestrict`. -/
private theorem closedPullbackBasisNatTrans_app_top {X : TopCat.{u}} {Y : Set X}
    (q : Over X) (U : paracompactOpens X) (hYU : Y ⊆ (U.1 : Set X))
    (htop : (openFσPreimage (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(TopCat.of Y, X))) U).1 = ⊤) :
    (closedPullbackBasisNatTrans Y q).app (op U) ≫
      eqToHom (congrArg (relativeSingularSet (closedPullbackOver Y q)) htop) =
      relativeSingularClosedRestrict hYU q := by
  ext n s
  apply Subtype.ext
  ext ⟨⟨y, hy⟩, t⟩
  apply Subtype.ext
  have heq : ∀ (W : Opens (TopCat.of Y)) (hW : W = ⊤)
      (a : (relativeSingularSet (closedPullbackOver Y q) W).obj n),
      (((eqToHom (congrArg (relativeSingularSet (closedPullbackOver Y q)) hW)).app n a).1
        (⟨y, hy⟩, t)).1 = (a.1 (⟨y, hW.symm ▸ hy⟩, t)).1 := by
    rintro W rfl a; rfl
  exact heq ((openFσPreimage (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩) U).1) htop
    (((closedPullbackBasisNatTrans Y q).app (op U)).app n s)

end ClosedPullbackAdjunction

/-! ### Section 3: Basis-sheaf full faithfulness and the universal closed pullback edge -/

section UniversalClosedPullback

variable {X : TopCat.{u}} [T2Space X] [ParacompactSpace X]

/-- The inverse of `paracompactNerveReindex X`, sending `Fun(N(liftedBᵒᵖ), spaces)` to
`Fun(L(N(Bᵒᵖ)), spaces)`. -/
private def paracompactNerveUnindex (X : TopCat.{u}) :
    (ihom (nerve (liftedParacompactOpens X)ᵒᵖ)).obj spaces.{u} ⟶
      (ihom (SSet.uliftFunctor.{u + 1, u}.obj (nerve (paracompactOpens X)ᵒᵖ))).obj spaces.{u} :=
  (pre (nerveOpLiftIso (liftedParacompactOpensIso X)).inv).app spaces.{u}

private def paracompactNerveReindexIso (X : TopCat.{u}) :
    (ihom (SSet.uliftFunctor.{u + 1, u}.obj (nerve (paracompactOpens X)ᵒᵖ))).obj spaces.{u} ≅
      (ihom (nerve (liftedParacompactOpens X)ᵒᵖ)).obj spaces.{u} where
  hom := paracompactNerveReindex X
  inv := paracompactNerveUnindex X
  hom_inv_id := by
    change (pre _).app spaces.{u} ≫ (pre _).app spaces.{u} = 𝟙 _
    rw [← NatTrans.comp_app, ← pre_map, Iso.inv_hom_id, pre_id, NatTrans.id_app]
  inv_hom_id := by
    change (pre _).app spaces.{u} ≫ (pre _).app spaces.{u} = 𝟙 _
    rw [← NatTrans.comp_app, ← pre_map, Iso.hom_inv_id, pre_id, NatTrans.id_app]

/-- The composite functor `Shv(ULift X) ⟶ Fun(L(N(paracompactOpens X)ᵒᵖ), spaces)` restricting a
sheaf to the open `F_σ` basis. -/
private def sheafToBasisPresheaf (X : TopCat.{u}) [T2Space X] [ParacompactSpace X] :
    (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) ⟶
      (ihom (SSet.uliftFunctor.{u + 1, u}.obj (nerve (paracompactOpens X)ᵒᵖ))).obj spaces.{u} :=
  paracompactSheafBasisRestriction X ≫ (paracompactBasisSheaves X).ι ≫
    (paracompactNerveReindexIso X).inv

private theorem sheafToBasisPresheaf_fullyFaithful (X : TopCat.{u}) [T2Space X]
    [ParacompactSpace X] :
    (mapHomotopyCategory (sheafToBasisPresheaf X)).Full ∧
      (mapHomotopyCategory (sheafToBasisPresheaf X)).Faithful := by
  let : ((ihom (nerve (liftedParacompactOpens X)ᵒᵖ)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : ((ihom (SSet.uliftFunctor.{u + 1, u}.obj (nerve (paracompactOpens X)ᵒᵖ))).obj
      spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨h1⟩ := fullyFaithful_homotopyCategory_of_trivialKanFibrations _
    (trivialKanFibrations_paracompactSheafBasisRestriction X)
  have h2 := (isFullyFaithful_fullSubcategory_ι
    (basisSheafObjects (liftedParacompactOpens X) spaces.{u})).ordinary.some
  have : (mapHomotopyCategory (paracompactNerveReindexIso X).inv).IsEquivalence :=
    (SimplicialMap.IsCategoricalEquivalence.of_isIso
      (paracompactNerveReindexIso X).inv).isEquivalence_mapHomotopyCategory
  have h3 : (mapHomotopyCategory (paracompactNerveReindexIso X).inv).FullyFaithful :=
    Functor.FullyFaithful.ofFullyFaithful _
  have hcomp : (mapHomotopyCategory (sheafToBasisPresheaf X)).FullyFaithful := by
    unfold sheafToBasisPresheaf
    rw [mapHomotopyCategory_comp_eq, mapHomotopyCategory_comp_eq]
    exact h1.comp (h2.comp h3)
  exact ⟨hcomp.full, hcomp.faithful⟩

private theorem sheafToBasisPresheaf_relativeSingularSheaf (q : Over X) :
    (sheafToBasisPresheaf X).app (op ⦋0⦌) (relativeSingularSheaf q) =
      strictKanDiagramVertex (relativeSingularBasisPresheaf (paracompactOpens X) q)
        (relativeSingularBasisPresheaf_kan q) := by
  change ((pre (nerveOpLiftIso (liftedParacompactOpensIso X)).inv).app spaces.{u}).app (op ⦋0⦌)
    (((pre (basisInclusion (liftedParacompactOpens X))).app spaces.{u}).app (op ⦋0⦌)
      (relativeSingularSheaf q).val) = _
  rw [show (relativeSingularSheaf q).val =
      functionSpaceVertexEquiv _ spaces.{u} (sheafDiagram (relativeSingularSheaf q)) from
        (Equiv.apply_symm_apply _ _).symm,
    functionSpaceVertexEquiv_pre, functionSpaceVertexEquiv_pre]
  congr 1
  dsimp only [relativeSingularSheaf]
  rw [basisInclusion_comp_sheafDiagram_sheafOfBasis]
  dsimp only [relativeSingularBasisDiagram, strictPresheafDiagram]
  rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- `sheafToBasisPresheaf` intertwines `sheafDirectImage` along `i : Y ↪ X` with precomposition
along `openFσPreimageOp i_top`. -/
private theorem sheafToBasisPresheaf_directImage (Y : Set X) [ParacompactSpace (TopCat.of Y)] :
    sheafDirectImage
        (uliftContinuousMap.{u, u + 1} (⟨Subtype.val, continuous_subtype_val⟩ : C(TopCat.of Y, X)))
        spaces.{u} ≫ sheafToBasisPresheaf X =
      sheafToBasisPresheaf (TopCat.of Y) ≫
        (pre (SSet.uliftFunctor.{u + 1, u}.map (nerveMap (openFσPreimageOp
          (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(TopCat.of Y, X))))))).app
            spaces.{u} := by
  dsimp only [sheafToBasisPresheaf, paracompactNerveReindexIso, paracompactNerveUnindex,
    paracompactSheafBasisRestriction, paracompactBasisSheaves]
  rw [Category.assoc, ← Category.assoc (sheafBasisRestriction _ _),
    sheafBasisRestriction_ι, ← Category.assoc, sheafDirectImage_ι_assoc,
    ← Category.assoc (sheafBasisRestriction _ _), ← Category.assoc (sheafBasisRestriction _ _),
    sheafBasisRestriction_ι, Category.assoc, Category.assoc, Category.assoc,
    Category.assoc]
  congr 1

/-- Evaluating `sheafToBasisPresheaf X` at a basis open `U` equals `sheafEvaluation` at the
corresponding lifted open. -/
private theorem sheafToBasisPresheaf_evalAtVertex (U : paracompactOpens X) :
    sheafToBasisPresheaf X ≫ evalAtVertex (liftedNerveVertex (op U)) spaces.{u} =
      sheafEvaluation spaces.{u} ((liftedParacompactOpensIso X).symm U).1 := by
  dsimp only [sheafToBasisPresheaf, paracompactNerveReindexIso, paracompactNerveUnindex,
    paracompactSheafBasisRestriction, paracompactBasisSheaves]
  rw [← Category.assoc (sheafBasisRestriction _ _), sheafBasisRestriction_ι,
    Category.assoc, Category.assoc, evalAtVertex_pre_local, evalAtVertex_pre_local, sheafEvaluation]
  exact congrArg (fun x ↦ (sheavesOfSpace (ULift.{u + 1} X) spaces.{u}).ι ≫
    evalAtVertex x spaces.{u}) (ComposableArrows.ext₀ rfl)

private theorem sheafToBasisPresheaf_directImage_relativeSingularSheaf (Y : Set X)
    [ParacompactSpace (TopCat.of Y)] (E : Over (TopCat.of Y)) :
    (sheafToBasisPresheaf X).app (op ⦋0⦌)
      ((sheafDirectImage
        (uliftContinuousMap.{u, u + 1} (⟨Subtype.val, continuous_subtype_val⟩ : C(TopCat.of Y, X)))
        spaces.{u}).app (op ⦋0⦌)
        (relativeSingularSheaf (X := TopCat.of Y) E)) =
      strictKanDiagramVertex ((pushforwardPresheaf
          (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(TopCat.of Y, X)))).obj
          (relativeSingularBasisPresheaf (paracompactOpens (TopCat.of Y)) E))
        (fun _ ↦ relativeSingularBasisPresheaf_kan E _) := by
  have hcomp := ConcreteCategory.congr_hom
    (NatTrans.congr_app (sheafToBasisPresheaf_directImage (X := X) Y) (op ⦋0⦌))
    (relativeSingularSheaf (X := TopCat.of Y) E)
  change (sheafToBasisPresheaf X).app (op ⦋0⦌)
    ((sheafDirectImage
      (uliftContinuousMap.{u, u + 1} (⟨Subtype.val, continuous_subtype_val⟩ : C(TopCat.of Y, X)))
      spaces.{u}).app (op ⦋0⦌) (relativeSingularSheaf (X := TopCat.of Y) E)) =
    ((pre (SSet.uliftFunctor.{u + 1, u}.map (nerveMap (openFσPreimageOp
      (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(TopCat.of Y, X))))))).app
        spaces.{u}).app (op ⦋0⦌)
      ((sheafToBasisPresheaf (TopCat.of Y)).app (op ⦋0⦌)
        (relativeSingularSheaf (X := TopCat.of Y) E)) at hcomp
  refine hcomp.trans ?_
  rw [sheafToBasisPresheaf_relativeSingularSheaf (X := TopCat.of Y)]
  apply (functionSpaceVertexEquiv _ spaces.{u}).symm.injective
  rw [functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    strictKanDiagramNerve_restrict]
  exact strictKanDiagramNerve_eq_of_eq rfl _ _

/-- The canonical closed-subspace restriction morphism in `Ho(Shv(ULift X))` from
`relativeSingularSheaf q` to `i_* (closedPullbackRelativeSingularSheaf hY q)`. -/
private theorem exists_closedPullbackSheafEdge {Y : Set X} (hY : IsClosed Y) (q : Over X) :
    letI : ParacompactSpace (TopCat.of Y) := hY.isClosedEmbedding_subtypeVal.paracompactSpace
    ∃ ρ : Edge (relativeSingularSheaf q)
        ((sheafDirectImage
          (uliftContinuousMap.{u, u + 1} (⟨Subtype.val, continuous_subtype_val⟩ : C(TopCat.of Y, X)))
          spaces.{u}).app (op ⦋0⦌)
          (closedPullbackRelativeSingularSheaf hY q)),
      letI : ((ihom (SSet.uliftFunctor.{u + 1, u}.obj (nerve (paracompactOpens X)ᵒᵖ))).obj
          spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
      (mapHomotopyCategory (sheafToBasisPresheaf X)).map (homMk ρ) =
        eqToHom (congrArg HomotopyCategory.mk (sheafToBasisPresheaf_relativeSingularSheaf q)) ≫
          homMk (strictKanArrowEdge (relativeSingularBasisPresheaf_kan q)
            (fun _U ↦ relativeSingularBasisPresheaf_kan (closedPullbackOver Y q) _)
            (closedPullbackBasisNatTrans Y q)) ≫
          eqToHom (congrArg HomotopyCategory.mk
            (sheafToBasisPresheaf_directImage_relativeSingularSheaf (X := X) Y
              (closedPullbackOver Y q))).symm := by
  let : ParacompactSpace (TopCat.of Y) := hY.isClosedEmbedding_subtypeVal.paracompactSpace
  let : ((ihom (SSet.uliftFunctor.{u + 1, u}.obj (nerve (paracompactOpens X)ᵒᵖ))).obj
      spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hfull := (sheafToBasisPresheaf_fullyFaithful X).1
  let tgt : (mapHomotopyCategory (sheafToBasisPresheaf X)).obj
        (HomotopyCategory.mk (relativeSingularSheaf q)) ⟶
      (mapHomotopyCategory (sheafToBasisPresheaf X)).obj
        (HomotopyCategory.mk ((sheafDirectImage
          (uliftContinuousMap.{u, u + 1} (⟨Subtype.val, continuous_subtype_val⟩ : C(TopCat.of Y, X)))
          spaces.{u}).app (op ⦋0⦌) (closedPullbackRelativeSingularSheaf hY q))) :=
    eqToHom (congrArg HomotopyCategory.mk (sheafToBasisPresheaf_relativeSingularSheaf q)) ≫
      homMk (strictKanArrowEdge (relativeSingularBasisPresheaf_kan q)
        (fun _U ↦ relativeSingularBasisPresheaf_kan (closedPullbackOver Y q) _)
        (closedPullbackBasisNatTrans Y q)) ≫
      eqToHom (congrArg HomotopyCategory.mk
        (sheafToBasisPresheaf_directImage_relativeSingularSheaf (X := X) Y
          (closedPullbackOver Y q))).symm
  obtain ⟨m, hm⟩ := hfull.map_surjective tgt
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Edge (relativeSingularSheaf q)
      ((sheafDirectImage
        (uliftContinuousMap.{u, u + 1} (⟨Subtype.val, continuous_subtype_val⟩ : C(TopCat.of Y, X)))
        spaces.{u}).app (op ⦋0⦌)
        (closedPullbackRelativeSingularSheaf hY q)), homMk ρ = m :=
    exists_edge_of_homotopyCategory_hom m
  exact ⟨ρ, hρ.symm ▸ hm⟩

/-- The chosen closed-subspace restriction edge
`relativeSingularSheaf q ⟶ i_* (closedPullbackRelativeSingularSheaf hY q)`. -/
private def closedPullbackSheafEdge {Y : Set X} (hY : IsClosed Y) (q : Over X) :
    Edge (relativeSingularSheaf q)
      ((sheafDirectImage
        (uliftContinuousMap.{u, u + 1} (⟨Subtype.val, continuous_subtype_val⟩ : C(TopCat.of Y, X)))
        spaces.{u}).app (op ⦋0⦌)
        (closedPullbackRelativeSingularSheaf hY q)) :=
  (exists_closedPullbackSheafEdge hY q).choose

set_option maxHeartbeats 600000 in
/-- On any open `F_σ`-neighborhood `U ⊇ Y`, `closedPullbackSheafEdge` agrees on `π₀` with
`relativeSingularClosedRestrict hYU q`. -/
private theorem closedPullbackSheafEdge_π₀ {Y : Set X} (hY : IsClosed Y) (q : Over X)
    (U : Opens (ULift.{u + 1} X)) (hU : U ∈ liftedParacompactOpens X)
    (hYU : Y ⊆ (Homeomorph.ulift.opensCongr U : Set X))
    (hpre : preimageOpens
      (uliftContinuousMap.{u, u + 1} (⟨Subtype.val, continuous_subtype_val⟩ : C(TopCat.of Y, X)))
      U = ⊤)
    (η : (sheafSections (relativeSingularSheaf q) U) _⦋0⦌) :
    π₀.mk ((eqToHom (by rw [sheafSections, sheafValue_sheafDirectImage, hpre]) :
        sheafSections ((sheafDirectImage _ spaces.{u}).app (op ⦋0⦌)
          (closedPullbackRelativeSingularSheaf hY q)) U ⟶
          sheafSections (closedPullbackRelativeSingularSheaf hY q) ⊤).app (op ⦋0⦌)
      ((spacesHom (sheafValueMap (closedPullbackSheafEdge hY q) U)).hom.app (op ⦋0⦌) η)) =
    π₀.mk ((eqToHom (sheafSections_relativeSingularSheaf q hU) ≫
      relativeSingularClosedRestrict hYU q ≫
      eqToHom (sheafSections_closedPullbackRelativeSingularSheaf_top hY q).symm).app
        (op ⦋0⦌) η) := by
  let i_top : TopCat.of Y ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let i : C(ULift.{u + 1} (TopCat.of Y), ULift.{u + 1} X) :=
    uliftContinuousMap.{u, u + 1} (⟨Subtype.val, continuous_subtype_val⟩ : C(TopCat.of Y, X))
  let : ((ihom (SSet.uliftFunctor.{u + 1, u}.obj (nerve (paracompactOpens X)ᵒᵖ))).obj
      spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  let U₀ : paracompactOpens X := ⟨Homeomorph.ulift.opensCongr U, hU⟩
  have hUeq : ((liftedParacompactOpensIso X).symm U₀).1 = U :=
    OrderIso.symm_apply_apply _ U
  have hspec := (exists_closedPullbackSheafEdge hY q).choose_spec
  let ev := evalAtVertex (liftedNerveVertex (op U₀)) spaces.{u}
  have hev_eq : sheafToBasisPresheaf X ≫ ev = sheafEvaluation spaces.{u} U := by
    rw [sheafToBasisPresheaf_evalAtVertex U₀, hUeq]
  have hmap := congrArg (fun φ ↦ (mapHomotopyCategory ev).map φ) hspec
  rw [mapHomotopyCategory_comp_map, Functor.map_comp, Functor.map_comp] at hmap
  change (mapHomotopyCategory (sheafToBasisPresheaf X ≫ ev)).map
      (homMk (closedPullbackSheafEdge hY q)) = _ at hmap
  have hEv_obj (H : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
      (sheafToBasisPresheaf X ≫ ev).app (op ⦋0⦌) H = sheafValue H U := by
    rw [hev_eq]; exact sheafEvaluation_app_vertex H U
  have hev_edge : homMk (sheafValueMap (closedPullbackSheafEdge hY q) U) =
      eqToHom (congrArg HomotopyCategory.mk (hEv_obj _)).symm ≫
        (mapHomotopyCategory (sheafToBasisPresheaf X ≫ ev)).map
          (homMk (closedPullbackSheafEdge hY q)) ≫
        eqToHom (congrArg HomotopyCategory.mk (hEv_obj _)) := by
    have h1 : ((closedPullbackSheafEdge hY q).map (sheafToBasisPresheaf X ≫ ev)).edge =
        (sheafValueMap (closedPullbackSheafEdge hY q) U).edge := by
      rw [Edge.map_edge, hev_eq]; rfl
    have hkey : ∀ {x y x' y' : spaces.{u} _⦋0⦌} (hx : x = x') (hy : y = y') (e : Edge x y)
        (e' : Edge x' y'), e.edge = e'.edge →
        homMk e' = eqToHom (congrArg HomotopyCategory.mk hx).symm ≫ homMk e ≫
          eqToHom (congrArg HomotopyCategory.mk hy) := by
      rintro _ _ _ _ rfl rfl e e' he; obtain rfl := Edge.ext he; simp
    exact hkey (hEv_obj _) (hEv_obj _) _ _ h1
  have hmap_eq : ∀ {a b : ((ihom (SSet.uliftFunctor.{u + 1, u}.obj
      (nerve (paracompactOpens X)ᵒᵖ))).obj spaces.{u}) _⦋0⦌} (hab : a = b),
      (mapHomotopyCategory ev).map (eqToHom (congrArg HomotopyCategory.mk hab)) =
        eqToHom (congrArg (fun z ↦ HomotopyCategory.mk (ev.app (op ⦋0⦌) z)) hab) := by
    rintro _ _ rfl; simp
  have hSrc_ev : ev.app (op ⦋0⦌) (strictKanDiagramVertex
      (relativeSingularBasisPresheaf (paracompactOpens X) q) (relativeSingularBasisPresheaf_kan q)) =
      spaces.ofKan ⟨relativeSingularSet q U₀.1, relativeSingularSet_kanComplex q U₀.1⟩ := by
    change (strictKanDiagramNerve _ _).app (op ⦋0⦌) (liftedNerveVertex (op U₀)) = _
    exact strictKanDiagramNerve_vertex _ _ (op U₀)
  have hTgt_ev : ev.app (op ⦋0⦌) (strictKanDiagramVertex ((pushforwardPresheaf i_top).obj
        (relativeSingularBasisPresheaf (paracompactOpens (TopCat.of Y)) (closedPullbackOver Y q)))
      (fun V ↦ relativeSingularBasisPresheaf_kan (closedPullbackOver Y q) _)) =
      spaces.ofKan ⟨relativeSingularSet (closedPullbackOver Y q) (openFσPreimage i_top U₀).1,
        relativeSingularSet_kanComplex _ _⟩ := by
    change (strictKanDiagramNerve _ _).app (op ⦋0⦌) (liftedNerveVertex (op U₀)) = _
    exact strictKanDiagramNerve_vertex _ _ (op U₀)
  have hmid_edge := strictKanArrowEdge_evalAtVertex (relativeSingularBasisPresheaf_kan q)
    (fun V ↦ relativeSingularBasisPresheaf_kan (closedPullbackOver Y q) _)
    (closedPullbackBasisNatTrans Y q) (op U₀)
  have hkey_mid : ∀ {x y x' y' : spaces.{u} _⦋0⦌} (hx : x = x') (hy : y = y') (e : Edge x y)
      (e' : Edge x' y'), e.edge = e'.edge →
      homMk e = eqToHom (congrArg HomotopyCategory.mk hx) ≫ homMk e' ≫
        eqToHom (congrArg HomotopyCategory.mk hy).symm := by
    rintro _ _ _ _ rfl rfl e e' he; obtain rfl := Edge.ext he; simp
  have hmid_hom : (mapHomotopyCategory ev).map
      (homMk (strictKanArrowEdge (relativeSingularBasisPresheaf_kan q)
        (fun V ↦ relativeSingularBasisPresheaf_kan (closedPullbackOver Y q) _)
        (closedPullbackBasisNatTrans Y q))) =
      eqToHom (congrArg HomotopyCategory.mk hSrc_ev) ≫
        homMk (spacesEdgeOfHom
          (X := ⟨relativeSingularSet q U₀.1, relativeSingularSet_kanComplex q U₀.1⟩)
          (Y := ⟨relativeSingularSet (closedPullbackOver Y q) (openFσPreimage i_top U₀).1,
            relativeSingularSet_kanComplex _ _⟩)
          (ObjectProperty.homMk ((closedPullbackBasisNatTrans Y q).app (op U₀)))) ≫
        eqToHom (congrArg HomotopyCategory.mk hTgt_ev).symm :=
    hkey_mid hSrc_ev hTgt_ev _ _ hmid_edge
  have hEqY : sheafValue ((sheafDirectImage i spaces.{u}).app (op ⦋0⦌)
      (closedPullbackRelativeSingularSheaf hY q)) U =
      sheafValue (closedPullbackRelativeSingularSheaf hY q) ⊤ := by
    rw [sheafValue_sheafDirectImage, hpre]
  have hSrc_all : sheafValue (relativeSingularSheaf q) U =
      spaces.ofKan ⟨relativeSingularSet q U₀.1, relativeSingularSet_kanComplex q U₀.1⟩ := by
    rw [← hEv_obj (relativeSingularSheaf q), ← hSrc_ev]
    exact congrArg (ev.app (op ⦋0⦌)) (sheafToBasisPresheaf_relativeSingularSheaf q)
  let : ParacompactSpace (TopCat.of Y) := hY.isClosedEmbedding_subtypeVal.paracompactSpace
  have hTgt_all : spaces.ofKan ⟨relativeSingularSet (closedPullbackOver Y q)
        (openFσPreimage i_top U₀).1, relativeSingularSet_kanComplex _ _⟩ =
      sheafValue (closedPullbackRelativeSingularSheaf hY q) ⊤ := by
    rw [← hEqY, ← hEv_obj _, ← hTgt_ev]
    exact (congrArg (ev.app (op ⦋0⦌))
      (sheafToBasisPresheaf_directImage_relativeSingularSheaf (X := X) Y (closedPullbackOver Y q))).symm
  have hEdge_all : homMk (sheafValueMap (closedPullbackSheafEdge hY q) U) ≫
      eqToHom (congrArg HomotopyCategory.mk hEqY) =
      eqToHom (congrArg HomotopyCategory.mk hSrc_all) ≫
        homMk (spacesEdgeOfHom
          (X := ⟨relativeSingularSet q U₀.1, relativeSingularSet_kanComplex q U₀.1⟩)
          (Y := ⟨relativeSingularSet (closedPullbackOver Y q) (openFσPreimage i_top U₀).1,
            relativeSingularSet_kanComplex _ _⟩)
          (ObjectProperty.homMk ((closedPullbackBasisNatTrans Y q).app (op U₀)))) ≫
        eqToHom (congrArg HomotopyCategory.mk hTgt_all) := by
    rw [hmap, hmap_eq (sheafToBasisPresheaf_relativeSingularSheaf q),
      hmap_eq (sheafToBasisPresheaf_directImage_relativeSingularSheaf (X := X) Y
        (closedPullbackOver Y q)).symm, hmid_hom] at hev_edge
    have h := congrArg (· ≫ eqToHom (congrArg HomotopyCategory.mk hEqY)) hev_edge
    simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans] using h
  have hcast_π₀ : ∀ {a b : spaces.{u} _⦋0⦌} (hab : a = b) (x : (spaces.vertexEquiv a).obj _⦋0⦌),
      spacesπ₀.map (eqToHom (congrArg HomotopyCategory.mk hab)) (π₀.mk x) =
        π₀.mk ((eqToHom (congrArg (fun z ↦ (spaces.vertexEquiv z).obj) hab)).app (op ⦋0⦌) x) := by
    rintro a _ rfl x; simp
  have hval' := congrArg (fun φ ↦ spacesπ₀.map φ (π₀.mk η)) hEdge_all
  simp only [Functor.map_comp, ConcreteCategory.comp_apply] at hval'
  rw [spacesπ₀_map_homMk (sheafValueMap (closedPullbackSheafEdge hY q) U), mapπ₀_mk,
    hcast_π₀ hEqY, hcast_π₀ hSrc_all, spacesπ₀_map_homMk (spacesEdgeOfHom _),
    spacesHom_spacesEdgeOfHom, mapπ₀_mk, hcast_π₀ hTgt_all] at hval'
  have htop : (openFσPreimage i_top U₀).1 = ⊤ := by
    ext y; exact ⟨fun _ ↦ trivial, fun _ ↦ hYU y.2⟩
  have hrest := closedPullbackBasisNatTrans_app_top q U₀ hYU htop
  refine hval'.trans ?_
  have hTop_eq : (eqToHom (congrArg (fun z ↦ (spaces.vertexEquiv z).obj) hTgt_all) :
      relativeSingularSet (closedPullbackOver Y q) (openFσPreimage i_top U₀).1 ⟶
        sheafSections (closedPullbackRelativeSingularSheaf hY q) ⊤) =
      eqToHom (congrArg (relativeSingularSet (closedPullbackOver Y q)) htop) ≫
        eqToHom (sheafSections_closedPullbackRelativeSingularSheaf_top hY q).symm := by
    simp only [eqToHom_trans]
  have hSrc_eq : (eqToHom (congrArg (fun z ↦ (spaces.vertexEquiv z).obj) hSrc_all) :
      sheafSections (relativeSingularSheaf q) U ⟶ relativeSingularSet q U₀.1) =
      eqToHom (sheafSections_relativeSingularSheaf q hU) := rfl
  rw [hSrc_eq, hTop_eq]
  change π₀.mk ((eqToHom (sheafSections_relativeSingularSheaf q hU) ≫
      (closedPullbackBasisNatTrans Y q).app (op U₀) ≫
      eqToHom (congrArg (relativeSingularSet (closedPullbackOver Y q)) htop) ≫
      eqToHom (sheafSections_closedPullbackRelativeSingularSheaf_top hY q).symm).app
        (op ⦋0⦌) η) = _
  rw [← Category.assoc ((closedPullbackBasisNatTrans Y q).app (op U₀)), hrest]

set_option maxHeartbeats 400000 in
/-- Two morphisms `g₁, g₂ : P_fib ⟶ G` (with `P_fib` bifibrant and `G` objectwise Kan) whose
restrictions along a trivial cofibration `i_P : P ⟶ P_fib` coincide induce the same morphism in
`Ho(Fun(L(N(Bᵒᵖ)), spaces.{u}))`. -/
private theorem homMk_strictKanArrowEdge_eq_of_precomp_trivialCofibration
    {B : Type u} [Preorder B]
    {P P_fib G : Bᵒᵖ ⥤ SSet.{u}}
    (i_P : P ⟶ P_fib)
    [letI := kanQuillenModelCategory.{u}; letI := projectiveKanQuillenModelCategory Bᵒᵖ; IsCofibrant P]
    [letI := kanQuillenModelCategory.{u}; letI := projectiveKanQuillenModelCategory Bᵒᵖ; Cofibration i_P]
    [letI := kanQuillenModelCategory.{u}; letI := projectiveKanQuillenModelCategory Bᵒᵖ; WeakEquivalence i_P]
    (hPfib_kan : ∀ U, (P_fib.obj U).KanComplex)
    (hG : ∀ U, (G.obj U).KanComplex)
    (g₁ g₂ : P_fib ⟶ G) (hEq : i_P ≫ g₁ = i_P ≫ g₂) :
    letI : ((ihom (SSet.uliftFunctor.{u + 1, u}.obj (nerve Bᵒᵖ))).obj spaces.{u}).Quasicategory :=
      functorSimplicialSet_quasicategory _ _
    homMk (strictKanArrowEdge hPfib_kan hG g₁) = homMk (strictKanArrowEdge hPfib_kan hG g₂) := by
  let := kanQuillenModelCategory.{u}
  let := projectiveKanQuillenModelCategory Bᵒᵖ
  let := simplicialPresheafEnrichedOrdinaryCategory B
  let := forgetEnrichmentModelCategory (Bᵒᵖ ⥤ SSet.{u})
  let : ((ihom (SSet.uliftFunctor.{u + 1, u}.obj (nerve Bᵒᵖ))).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have hPfib_cof : IsCofibrant P_fib := isCofibrant_of_cofibration i_P
  have hPfib_fib : IsFibrant P_fib := (isProjectivelyFibrant_iff_kanValues' P_fib).2 hPfib_kan
  have hG_fib : IsFibrant G := (isProjectivelyFibrant_iff_kanValues' G).2 hG
  let P_fibBif : BifibrantCategory (Bᵒᵖ ⥤ SSet.{u}) :=
    ⟨P_fib, (isCofibrant_forgetEnrichment_iff _ _).2 hPfib_cof,
      (isFibrant_forgetEnrichment_iff _ _).2 hPfib_fib⟩
  let facG := factorizationData (cofibrations (Bᵒᵖ ⥤ SSet.{u}))
    (trivialFibrations (Bᵒᵖ ⥤ SSet.{u})) (initial.to G)
  let QG := facG.Z
  let pG : QG ⟶ G := facG.p
  have hpG_tf : trivialFibrations (Bᵒᵖ ⥤ SSet.{u}) pG := facG.hp
  have hpG_fib : Fibration pG := (fibration_iff _).2 hpG_tf.1
  have hpG_weq : WeakEquivalence pG := (weakEquivalence_iff _).2 hpG_tf.2
  have hQG_cof : IsCofibrant QG := by
    rw [isCofibrant_iff, Subsingleton.elim (initial.to QG) facG.i, cofibration_iff]
    exact facG.hi
  have hQG_fib : IsFibrant QG := isFibrant_of_fibration pG
  have hQG_kan : ∀ U, (QG.obj U).KanComplex := (isProjectivelyFibrant_iff_kanValues' QG).1 hQG_fib
  let QGBif : BifibrantCategory (Bᵒᵖ ⥤ SSet.{u}) :=
    ⟨QG, (isCofibrant_forgetEnrichment_iff _ _).2 hQG_cof,
      (isFibrant_forgetEnrichment_iff _ _).2 hQG_fib⟩
  have hPfib_init : Cofibration (initial.to P_fib) := (isCofibrant_iff P_fib).1 hPfib_cof
  have sqG₁ : CommSq (initial.to QG) (initial.to P_fib) pG g₁ := ⟨Subsingleton.elim _ _⟩
  have sqG₂ : CommSq (initial.to QG) (initial.to P_fib) pG g₂ := ⟨Subsingleton.elim _ _⟩
  let h₁ : P_fib ⟶ QG := sqG₁.lift
  let h₂ : P_fib ⟶ QG := sqG₂.lift
  have hh₁ : h₁ ≫ pG = g₁ := sqG₁.fac_right
  have hh₂ : h₂ ≫ pG = g₂ := sqG₂.fac_right
  let hAx := forgetEnrichmentHomAxioms (Bᵒᵖ ⥤ SSet.{u})
    (projectiveKanQuillen_isSimplicialModelCategory B)
  have : IsCofibrant ((ForgetEnrichment.equiv SSet.{u}).inverse.obj P) :=
    (isCofibrant_forgetEnrichment_iff (Bᵒᵖ ⥤ SSet.{u}) P).2 inferInstance
  have : IsCofibrant ((ForgetEnrichment.equiv SSet.{u}).inverse.obj P_fib) :=
    (isCofibrant_forgetEnrichment_iff (Bᵒᵖ ⥤ SSet.{u}) P_fib).2 hPfib_cof
  have : IsFibrant ((ForgetEnrichment.equiv SSet.{u}).inverse.obj QG) :=
    (isFibrant_forgetEnrichment_iff (Bᵒᵖ ⥤ SSet.{u}) QG).2 hQG_fib
  have : IsFibrant ((ForgetEnrichment.equiv SSet.{u}).inverse.obj G) :=
    (isFibrant_forgetEnrichment_iff (Bᵒᵖ ⥤ SSet.{u}) G).2 hG_fib
  have : WeakEquivalence ((ForgetEnrichment.equiv SSet.{u}).inverse.map i_P) :=
    ⟨(weakEquivalence_iff i_P).1 inferInstance⟩
  have : WeakEquivalence ((ForgetEnrichment.equiv SSet.{u}).inverse.map pG) :=
    ⟨(weakEquivalence_iff pG).1 hpG_weq⟩
  have hPreG_inv : HasSimplicialHomotopyInverse (simplicialPresheafMappingPrecomp QG i_P) :=
    HigherToposTheory.HomAxioms.hasSimplicialHomotopyInverse_eHomWhiskerRight hAx
      ((ForgetEnrichment.equiv SSet.{u}).inverse.map i_P)
      ((ForgetEnrichment.equiv SSet.{u}).inverse.obj QG)
  have hPostG_inv : HasSimplicialHomotopyInverse (simplicialPresheafMappingPostcomp P pG) :=
    HigherToposTheory.HomAxioms.hasSimplicialHomotopyInverse_eHomWhiskerLeft hAx
      ((ForgetEnrichment.equiv SSet.{u}).inverse.obj P)
      ((ForgetEnrichment.equiv SSet.{u}).inverse.map pG)
  have hPreG : simplicialGeometricWeakEquivalences (simplicialPresheafMappingPrecomp QG i_P) :=
    simplicialGeometricWeakEquivalences_of_homotopyInverse hPreG_inv
  have hPostG : simplicialGeometricWeakEquivalences (simplicialPresheafMappingPostcomp P pG) :=
    simplicialGeometricWeakEquivalences_of_homotopyInverse hPostG_inv
  have hKan1 : (simplicialPresheafMappingSpace P_fib QG).KanComplex :=
    (simplicialPresheafSimplicialTensorCotensor B).kanComplex_hom
      (projectiveKanQuillen_isModelCompatible B) P_fib QG
  have hKan2 : (simplicialPresheafMappingSpace P G).KanComplex :=
    (simplicialPresheafSimplicialTensorCotensor B).kanComplex_hom
      (projectiveKanQuillen_isModelCompatible B) P G
  have hbijG := bijective_mapπ₀_of_simplicialGeometricWeakEquivalences _
    (simplicialGeometricWeakEquivalences.comp_mem _ _ hPreG hPostG)
  have hπG : π₀.mk ((eHomEquiv SSet.{u} h₁).app (op ⦋0⦌) PUnit.unit) =
      π₀.mk ((eHomEquiv SSet.{u} h₂).app (op ⦋0⦌) PUnit.unit) := by
    apply hbijG.1
    rw [mapπ₀_mk, mapπ₀_mk]
    congr 1
    apply NatTrans.ext; funext U; apply NatTrans.ext; funext d
    apply ConcreteCategory.hom_ext; rintro ⟨x, t⟩
    change (i_P.app U ≫ h₁.app U ≫ pG.app U).app d x =
      (i_P.app U ≫ h₂.app U ≫ pG.app U).app d x
    have h' : i_P ≫ h₁ ≫ pG = i_P ≫ h₂ ≫ pG := by rw [hh₁, hh₂, hEq]
    exact congrFun (congrArg (fun φ : P ⟶ G ↦ ((φ.app U).app d : _ → _)) h') x
  let H₁ : ForgetEnrichment.of SSet.{u} P_fibBif ⟶ ForgetEnrichment.of SSet.{u} QGBif :=
    ForgetEnrichment.homOf SSet.{u} (eHomEquiv SSet.{u} h₁)
  let H₂ : ForgetEnrichment.of SSet.{u} P_fibBif ⟶ ForgetEnrichment.of SSet.{u} QGBif :=
    ForgetEnrichment.homOf SSet.{u} (eHomEquiv SSet.{u} h₂)
  have hNerve : homMk (simplicialNerveEdge H₁) = homMk (simplicialNerveEdge H₂) :=
    (homMk_simplicialNerveEdge_eq_iff H₁ H₂).2 hπG
  have hRectObj (Z : BifibrantCategory (Bᵒᵖ ⥤ SSet.{u})) (hZ : ∀ U, (Z.val.obj U).KanComplex) :
      (strictPresheafNerveComparison B).app (op ⦋0⦌)
        (simplicialNerveVertex (ForgetEnrichment.of SSet.{u} Z)) =
      strictKanDiagramVertex Z.val hZ := by
    apply (functionSpaceVertexEquiv _ spaces.{u}).symm.injective
    rw [Equiv.symm_apply_apply]
    exact ((projectivePresheafBivariateData B).toFunSpaces_vertex Z).trans
      (strictKanDiagramNerve_eq_of_eq rfl _ hZ)
  have hstep (k : P_fib ⟶ QG) :
      homMk (strictKanArrowEdge hPfib_kan hQG_kan k) =
      eqToHom (congrArg HomotopyCategory.mk (hRectObj P_fibBif hPfib_kan)).symm ≫
        (mapHomotopyCategory (strictPresheafNerveComparison B)).map
          (homMk (simplicialNerveEdge
            (ForgetEnrichment.homOf SSet.{u} (eHomEquiv SSet.{u} k) :
              ForgetEnrichment.of SSet.{u} P_fibBif ⟶ ForgetEnrichment.of SSet.{u} QGBif))) ≫
        eqToHom (congrArg HomotopyCategory.mk (hRectObj QGBif hQG_kan)) := by
    have hedge := bivariate_toFunSpaces_simplicialNerveEdge (projectivePresheafBivariateData B)
      (ForgetEnrichment.homOf SSet.{u} (eHomEquiv SSet.{u} k) :
        ForgetEnrichment.of SSet.{u} P_fibBif ⟶ ForgetEnrichment.of SSet.{u} QGBif)
    have hkey : ∀ {x y x' y' : ((ihom (SSet.uliftFunctor.{u + 1, u}.obj (nerve Bᵒᵖ))).obj
        spaces.{u}) _⦋0⦌} (hx : x = x') (hy : y = y') (e : Edge x y) (e' : Edge x' y'),
        e.edge = e'.edge →
        homMk e' = eqToHom (congrArg HomotopyCategory.mk hx).symm ≫ homMk e ≫
          eqToHom (congrArg HomotopyCategory.mk hy) := by
      rintro _ _ _ _ rfl rfl e e' he; obtain rfl := Edge.ext he; simp
    exact hkey (hRectObj P_fibBif hPfib_kan) (hRectObj QGBif hQG_kan) _ _
      (hedge.trans (by congr 1))
  have hRect_eq : homMk (strictKanArrowEdge hPfib_kan hQG_kan h₁) =
      homMk (strictKanArrowEdge hPfib_kan hQG_kan h₂) := by
    rw [hstep h₁, hstep h₂, hNerve]
  rw [← hh₁, ← hh₂, ← homMk_strictKanArrowEdge_comp, ← homMk_strictKanArrowEdge_comp, hRect_eq]

private theorem strictKanArrowEdge_eq_of_eq {C : Type u} [SmallCategory C]
    {F₁ F₂ G₁ G₂ : C ⥤ SSet.{u}}
    (hF₁ : ∀ c, (F₁.obj c).KanComplex) (hF₂ : ∀ c, (F₂.obj c).KanComplex)
    (hG₁ : ∀ c, (G₁.obj c).KanComplex) (hG₂ : ∀ c, (G₂.obj c).KanComplex)
    (α₁ : F₁ ⟶ G₁) (α₂ : F₂ ⟶ G₂) (hF : F₁ = F₂) (hG : G₁ = G₂)
    (hα : ∀ c, α₁.app c ≫ eqToHom (congrArg (fun H : C ⥤ SSet.{u} ↦ H.obj c) hG) =
      eqToHom (congrArg (fun H : C ⥤ SSet.{u} ↦ H.obj c) hF) ≫ α₂.app c) :
    (strictKanArrowEdge hF₁ hG₁ α₁).edge = (strictKanArrowEdge hF₂ hG₂ α₂).edge := by
  subst hF hG
  have : α₁ = α₂ := by
    apply NatTrans.ext; funext c
    simpa using hα c
  subst this
  rfl

set_option maxHeartbeats 600000 in
private theorem singPresheafFunctor_simplicialNerveEdge (Z : TopCat.{u})
    (A E : letI := spacesOverBaseEnrichedOrdinaryCategory Z
           letI := spacesOverBaseModelCategory Z (paracompactOpens Z)
           letI := forgetEnrichmentModelCategory (Over Z)
           BifibrantCategory (Over Z))
    (f : letI := spacesOverBaseEnrichedOrdinaryCategory Z
         letI := spacesOverBaseModelCategory Z (paracompactOpens Z)
         letI := forgetEnrichmentModelCategory (Over Z)
         ForgetEnrichment.of SSet.{u} A ⟶ ForgetEnrichment.of SSet.{u} E) :
    letI := spacesOverBaseEnrichedOrdinaryCategory Z
    letI := spacesOverBaseModelCategory Z (paracompactOpens Z)
    letI := forgetEnrichmentModelCategory (Over Z)
    let f_over : A.val ⟶ E.val := (eHomEquiv SSet.{u}).symm (ForgetEnrichment.homTo SSet.{u} f)
    let fSing : relativeSingularBasisPresheaf (paracompactOpens Z) A.val ⟶
        relativeSingularBasisPresheaf (paracompactOpens Z) E.val :=
      Functor.whiskerLeft (RelativeRealization.inclusion (paracompactOpens Z)).op
        ((relativeSingularPresheafFunctor Z).map f_over)
    ((simplicialNerveEdge f).map (singPresheafFunctor Z (paracompactOpens Z))).edge =
      (strictKanArrowEdge (relativeSingularBasisPresheaf_kan A.val)
        (relativeSingularBasisPresheaf_kan E.val) fSing).edge := by
  let B_Z := paracompactOpens Z
  let := spacesOverBaseEnrichedOrdinaryCategory Z
  let := spacesOverBaseModelCategory Z B_Z
  let := forgetEnrichmentModelCategory (Over Z)
  intro f_over fSing
  have hedge := bivariate_toFunSpaces_simplicialNerveEdge (relativeSingularBivariateData Z B_Z) f
  have hdiag (W : BifibrantCategory (Over Z)) :
      (relativeSingularBivariateData Z B_Z).diagramAt W =
        relativeSingularBasisPresheaf B_Z W.val := by
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun {U V} g ↦ ?_)
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  have h1 : ((simplicialNerveEdge f).map (singPresheafFunctor Z B_Z)).edge =
      ((simplicialNerveEdge f).map (relativeSingularBivariateData Z B_Z).toFunSpaces).edge := rfl
  refine h1.trans (hedge.trans (strictKanArrowEdge_eq_of_eq _ _ _ _ _ _ (hdiag A) (hdiag E)
    fun U ↦ ?_))
  have hA : congrArg (fun H : B_Zᵒᵖ ⥤ SSet.{u} ↦ H.obj U) (hdiag A) = rfl := rfl
  have hE : congrArg (fun H : B_Zᵒᵖ ⥤ SSet.{u} ↦ H.obj U) (hdiag E) = rfl := rfl
  rw [hA, hE, eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
  change ((eHomEquiv SSet.{u}).symm
      (ForgetEnrichment.homTo SSet.{u} f ≫ (relativeSingularBivariateData Z B_Z).mapA U)).hom =
    (ObjectProperty.homMk (fSing.app U) :
      (relativeSingularBivariateData Z B_Z).obj A U ⟶
        (relativeSingularBivariateData Z B_Z).obj E U).hom
  congr 1
  apply (eHomEquiv SSet.{u}).injective
  rw [Equiv.apply_symm_apply]
  apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; rintro ⟨⟩
  apply SSet.yonedaEquiv.symm.injective
  apply MonoidalClosed.uncurry_injective
  change MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (MonoidalClosed.curry
      (((relativeSingularEnrichedMap (B := B_Z) A.val E.val).app n
        ((ForgetEnrichment.homTo SSet.{u} f).app n PUnit.unit)).app U)))) =
    MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (MonoidalClosed.curry
      (CartesianMonoidalCategory.fst _ (stdSimplex.obj n.unop) ≫ fSing.app U))))
  rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry,
    Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry]
  apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; rintro ⟨s, c⟩
  apply Subtype.ext; ext ⟨u, t⟩
  have hf : ForgetEnrichment.homTo SSet.{u} f = eHomEquiv SSet.{u} f_over :=
    (Equiv.apply_symm_apply _ _).symm
  rw [hf]
  rfl

set_option maxHeartbeats 1200000 in
/-- Helper for `isUniversal_closedPullbackSheafEdge_bifibrant`: parametrization of
`Hom(relativeSingularSheaf A, relativeSingularSheaf E)` by enriched morphisms `A ⟶ E` in
`BifibrantCategory (Over Z)` via `singSheafFunctor` and its action on `sheafToBasisPresheaf`. -/
private theorem singSheaf_hom_param (Z : TopCat.{u}) [T2Space Z] [ParacompactSpace Z]
    (A E : letI := spacesOverBaseEnrichedOrdinaryCategory Z
           letI := spacesOverBaseModelCategory Z (paracompactOpens Z)
           letI := forgetEnrichmentModelCategory (Over Z)
           BifibrantCategory (Over Z)) :
    letI := spacesOverBaseEnrichedOrdinaryCategory Z
    letI := spacesOverBaseModelCategory Z (paracompactOpens Z)
    letI := forgetEnrichmentModelCategory (Over Z)
    ∃ (φ : (ForgetEnrichment.of SSet.{u} A ⟶ ForgetEnrichment.of SSet.{u} E) →
        (HomotopyCategory.mk (relativeSingularSheaf (X := Z) A.val) ⟶
          HomotopyCategory.mk (relativeSingularSheaf (X := Z) E.val))),
      Function.Surjective φ ∧
      (∀ f₁ f₂, φ f₁ = φ f₂ ↔
        π₀.mk ((ForgetEnrichment.homTo SSet.{u} f₁).app (op ⦋0⦌) PUnit.unit) =
        π₀.mk ((ForgetEnrichment.homTo SSet.{u} f₂).app (op ⦋0⦌) PUnit.unit)) ∧
      (∀ f,
        eqToHom ((mapHomotopyCategory_obj_mk (sheafToBasisPresheaf Z) _).trans
          (congrArg HomotopyCategory.mk (sheafToBasisPresheaf_relativeSingularSheaf (X := Z) A.val))).symm ≫
          (mapHomotopyCategory (sheafToBasisPresheaf Z)).map (φ f) ≫
          eqToHom ((mapHomotopyCategory_obj_mk (sheafToBasisPresheaf Z) _).trans
            (congrArg HomotopyCategory.mk (sheafToBasisPresheaf_relativeSingularSheaf (X := Z) E.val))) =
        homMk (strictKanArrowEdge (relativeSingularBasisPresheaf_kan A.val)
          (relativeSingularBasisPresheaf_kan E.val)
          (Functor.whiskerLeft (RelativeRealization.inclusion (paracompactOpens Z)).op
            ((relativeSingularPresheafFunctor Z).map
              ((eHomEquiv SSet.{u}).symm (ForgetEnrichment.homTo SSet.{u} f)))))) := by
  let B_Z := paracompactOpens Z
  let : ((ihom (SSet.uliftFunctor.{u + 1, u}.obj (nerve B_Zᵒᵖ))).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let := spacesOverBaseEnrichedOrdinaryCategory Z
  let := spacesOverBaseModelCategory Z B_Z
  let := forgetEnrichmentModelCategory (Over Z)
  have hffZ := sheafToBasisPresheaf_fullyFaithful Z
  let : (mapHomotopyCategory (sheafToBasisPresheaf Z)).Full := hffZ.1
  let : (mapHomotopyCategory (sheafToBasisPresheaf Z)).Faithful := hffZ.2
  have hSingObj (W : BifibrantCategory (Over Z)) :
      (sheafToBasisPresheaf Z).app (op ⦋0⦌)
        ((singSheafFunctor Z).app (op ⦋0⦌)
          (simplicialNerveVertex (ForgetEnrichment.of SSet.{u} W))) =
      strictKanDiagramVertex (relativeSingularBasisPresheaf B_Z W.val)
        (relativeSingularBasisPresheaf_kan W.val) := by
    change ((paracompactNerveReindexIso Z).inv.app (op ⦋0⦌)
      ((paracompactBasisSheaves Z).ι.app (op ⦋0⦌)
        ((singSheafFunctor Z ≫ paracompactSheafBasisRestriction Z).app
          (op ⦋0⦌) _))) = _
    rw [singSheafFunctor_comp_restriction]
    have hcancel : ∀ x, (paracompactNerveReindexIso Z).inv.app (op ⦋0⦌)
        ((paracompactNerveReindex Z).app (op ⦋0⦌) x) = x := fun x ↦ by
      change ((paracompactNerveReindexIso Z).hom ≫
        (paracompactNerveReindexIso Z).inv).app (op ⦋0⦌) x = x
      rw [Iso.hom_inv_id]; rfl
    change (paracompactNerveReindexIso Z).inv.app (op ⦋0⦌)
      ((paracompactNerveReindex Z).app (op ⦋0⦌)
        ((singPresheafFunctor Z B_Z).app (op ⦋0⦌)
          (simplicialNerveVertex (ForgetEnrichment.of SSet.{u} W)))) = _
    rw [hcancel]
    apply (functionSpaceVertexEquiv _ spaces.{u}).symm.injective
    rw [Equiv.symm_apply_apply]
    exact (relativeSingularBivariateData Z B_Z).toFunSpaces_vertex W
  let singIso (W : BifibrantCategory (Over Z)) :
      (mapHomotopyCategory (singSheafFunctor Z)).obj
        (HomotopyCategory.mk (simplicialNerveVertex (ForgetEnrichment.of SSet.{u} W))) ≅
      HomotopyCategory.mk (relativeSingularSheaf (X := Z) W.val) :=
    Functor.preimageIso (mapHomotopyCategory (sheafToBasisPresheaf Z))
      (eqToIso ((congrArg (mapHomotopyCategory (sheafToBasisPresheaf Z)).obj
            (mapHomotopyCategory_obj_mk (singSheafFunctor Z) _)).trans
          ((mapHomotopyCategory_obj_mk (sheafToBasisPresheaf Z) _).trans
            (congrArg HomotopyCategory.mk (hSingObj W)))) ≪≫
        eqToIso ((mapHomotopyCategory_obj_mk (sheafToBasisPresheaf Z) _).trans
          (congrArg HomotopyCategory.mk
            (sheafToBasisPresheaf_relativeSingularSheaf (X := Z) W.val))).symm)
  have : (mapHomotopyCategory (singSheafFunctor Z)).IsEquivalence :=
    (isCategoricalEquivalence_singSheafFunctor_of_paracompact Z).isEquivalence_mapHomotopyCategory
  have hSingFF : (mapHomotopyCategory (singSheafFunctor Z)).FullyFaithful :=
    Functor.FullyFaithful.ofFullyFaithful _
  refine ⟨fun f ↦ (singIso A).inv ≫
      (mapHomotopyCategory (singSheafFunctor Z)).map (homMk (simplicialNerveEdge f)) ≫
      (singIso E).hom, ?_, ?_, ?_⟩
  · intro g
    obtain ⟨m, hm⟩ := hSingFF.full.map_surjective ((singIso A).hom ≫ g ≫ (singIso E).inv)
    obtain ⟨f, rfl⟩ := homMk_simplicialNerveEdge_surjective
      (ForgetEnrichment.of SSet.{u} A) (ForgetEnrichment.of SSet.{u} E) m
    refine ⟨f, ?_⟩
    dsimp only at hm ⊢
    rw [hm]
    simp [Category.assoc]
  · intro f₁ f₂
    have hiff1 : (singIso A).inv ≫
          (mapHomotopyCategory (singSheafFunctor Z)).map (homMk (simplicialNerveEdge f₁)) ≫
          (singIso E).hom =
        (singIso A).inv ≫
          (mapHomotopyCategory (singSheafFunctor Z)).map (homMk (simplicialNerveEdge f₂)) ≫
          (singIso E).hom ↔
        homMk (simplicialNerveEdge f₁) = homMk (simplicialNerveEdge f₂) := by
      constructor
      · intro h
        apply hSingFF.faithful.map_injective
        have h' := congrArg (fun ψ ↦ (singIso A).hom ≫ ψ ≫ (singIso E).inv) h
        simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
          Iso.hom_inv_id, Category.comp_id] using h'
      · intro h; simp only [h]
    rw [hiff1, homMk_simplicialNerveEdge_eq_iff]
    rfl
  · intro f
    let f_over : A.val ⟶ E.val := (eHomEquiv SSet.{u}).symm (ForgetEnrichment.homTo SSet.{u} f)
    let fSing : relativeSingularBasisPresheaf B_Z A.val ⟶ relativeSingularBasisPresheaf B_Z E.val :=
      Functor.whiskerLeft (RelativeRealization.inclusion B_Z).op
        ((relativeSingularPresheafFunctor Z).map f_over)
    rw [Functor.map_comp, Functor.map_comp]
    have hSI (W : BifibrantCategory (Over Z)) :
        (mapHomotopyCategory (sheafToBasisPresheaf Z)).map (singIso W).hom =
          eqToHom ((congrArg (mapHomotopyCategory (sheafToBasisPresheaf Z)).obj
              (mapHomotopyCategory_obj_mk (singSheafFunctor Z) _)).trans
            ((mapHomotopyCategory_obj_mk (sheafToBasisPresheaf Z) _).trans
              (congrArg HomotopyCategory.mk (hSingObj W)))) ≫
          eqToHom ((mapHomotopyCategory_obj_mk (sheafToBasisPresheaf Z) _).trans
            (congrArg HomotopyCategory.mk
              (sheafToBasisPresheaf_relativeSingularSheaf (X := Z) W.val))).symm :=
      Functor.map_preimage _ _
    have hSI_inv (W : BifibrantCategory (Over Z)) :
        (mapHomotopyCategory (sheafToBasisPresheaf Z)).map (singIso W).inv =
          eqToHom ((mapHomotopyCategory_obj_mk (sheafToBasisPresheaf Z) _).trans
            (congrArg HomotopyCategory.mk
              (sheafToBasisPresheaf_relativeSingularSheaf (X := Z) W.val))) ≫
          eqToHom ((congrArg (mapHomotopyCategory (sheafToBasisPresheaf Z)).obj
              (mapHomotopyCategory_obj_mk (singSheafFunctor Z) _)).trans
            ((mapHomotopyCategory_obj_mk (sheafToBasisPresheaf Z) _).trans
              (congrArg HomotopyCategory.mk (hSingObj W)))).symm := by
      have h := congrArg (mapHomotopyCategory (sheafToBasisPresheaf Z)).map (singIso W).hom_inv_id
      rw [Functor.map_comp, CategoryTheory.Functor.map_id, hSI] at h
      calc (mapHomotopyCategory (sheafToBasisPresheaf Z)).map (singIso W).inv
          = (eqToHom ((mapHomotopyCategory_obj_mk (sheafToBasisPresheaf Z) _).trans
              (congrArg HomotopyCategory.mk
                (sheafToBasisPresheaf_relativeSingularSheaf (X := Z) W.val))) ≫
            eqToHom ((congrArg (mapHomotopyCategory (sheafToBasisPresheaf Z)).obj
                (mapHomotopyCategory_obj_mk (singSheafFunctor Z) _)).trans
              ((mapHomotopyCategory_obj_mk (sheafToBasisPresheaf Z) _).trans
                (congrArg HomotopyCategory.mk (hSingObj W)))).symm) ≫
            (eqToHom ((congrArg (mapHomotopyCategory (sheafToBasisPresheaf Z)).obj
                (mapHomotopyCategory_obj_mk (singSheafFunctor Z) _)).trans
              ((mapHomotopyCategory_obj_mk (sheafToBasisPresheaf Z) _).trans
                (congrArg HomotopyCategory.mk (hSingObj W)))) ≫
              eqToHom ((mapHomotopyCategory_obj_mk (sheafToBasisPresheaf Z) _).trans
                (congrArg HomotopyCategory.mk
                  (sheafToBasisPresheaf_relativeSingularSheaf (X := Z) W.val))).symm) ≫
            (mapHomotopyCategory (sheafToBasisPresheaf Z)).map (singIso W).inv := by
              simp
        _ = _ := by rw [h, Category.comp_id]
    rw [hSI_inv, hSI]
    simp only [Category.assoc, eqToHom_trans_assoc]
    have hcomp : singSheafFunctor Z ≫ sheafToBasisPresheaf Z = singPresheafFunctor Z B_Z := by
      dsimp only [sheafToBasisPresheaf]
      rw [← Category.assoc, singSheafFunctor_comp_restriction, ← Category.assoc, singBasisFunctor_ι,
        Category.assoc]
      exact (congrArg (singPresheafFunctor Z B_Z ≫ ·)
        (paracompactNerveReindexIso Z).hom_inv_id).trans (Category.comp_id _)
    have hmap : (mapHomotopyCategory (sheafToBasisPresheaf Z)).map
        ((mapHomotopyCategory (singSheafFunctor Z)).map (homMk (simplicialNerveEdge f))) =
        eqToHom ((congrArg (mapHomotopyCategory (sheafToBasisPresheaf Z)).obj
            (mapHomotopyCategory_obj_mk (singSheafFunctor Z) _)).trans
          ((mapHomotopyCategory_obj_mk (sheafToBasisPresheaf Z) _).trans
            ((congrArg HomotopyCategory.mk
              (ConcreteCategory.congr_hom (NatTrans.congr_app hcomp (op ⦋0⦌)) _)).trans
              (mapHomotopyCategory_obj_mk (singPresheafFunctor Z B_Z) _).symm))) ≫
        (mapHomotopyCategory (singPresheafFunctor Z B_Z)).map
          (homMk (simplicialNerveEdge f)) ≫
        eqToHom ((congrArg (mapHomotopyCategory (sheafToBasisPresheaf Z)).obj
            (mapHomotopyCategory_obj_mk (singSheafFunctor Z) _)).trans
          ((mapHomotopyCategory_obj_mk (sheafToBasisPresheaf Z) _).trans
            ((congrArg HomotopyCategory.mk
              (ConcreteCategory.congr_hom (NatTrans.congr_app hcomp (op ⦋0⦌)) _)).trans
              (mapHomotopyCategory_obj_mk (singPresheafFunctor Z B_Z) _).symm))).symm := by
      rw [mapHomotopyCategory_comp_map]
      have h := CategoryTheory.Functor.congr_hom (congrArg mapHomotopyCategory hcomp)
        (homMk (simplicialNerveEdge f))
      simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans] using h
    rw [hmap]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    have heq_edge : ((simplicialNerveEdge f).map (singPresheafFunctor Z B_Z)).edge =
        (strictKanArrowEdge (relativeSingularBasisPresheaf_kan A.val)
          (relativeSingularBasisPresheaf_kan E.val) fSing).edge :=
      singPresheafFunctor_simplicialNerveEdge Z A E f
    have hObjW (W : BifibrantCategory (Over Z)) :
        (singPresheafFunctor Z B_Z).app (op ⦋0⦌)
          (simplicialNerveVertex (ForgetEnrichment.of SSet.{u} W)) =
        strictKanDiagramVertex (relativeSingularBasisPresheaf B_Z W.val)
          (relativeSingularBasisPresheaf_kan W.val) := by
      have hc := ConcreteCategory.congr_hom (NatTrans.congr_app hcomp (op ⦋0⦌))
        (simplicialNerveVertex (ForgetEnrichment.of SSet.{u} W))
      exact hc.symm.trans (hSingObj W)
    exact eqToHom_mapHomotopyCategory_homMk_eq (singPresheafFunctor Z B_Z) (hObjW A) (hObjW E)
      (simplicialNerveEdge f) _ heq_edge

set_option maxHeartbeats 2400000 in
/-- **Universal-arrow characterization of `closedPullbackSheafEdge` on bifibrant targets**
(using HTT Proposition 7.1.5.1, HTT Corollary 7.1.4.4, and `strictPresheafNerveComparison`). -/
private theorem isUniversal_closedPullbackSheafEdge_bifibrant {Y : Set X} (hY : IsClosed Y)
    [ParacompactSpace (TopCat.of Y)]
    (P : (paracompactOpens X)ᵒᵖ ⥤ SSet.{u})
    [hPcof : letI := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ; IsCofibrant P]
    (hPunit : letI := spacesOverBaseEnrichedOrdinaryCategory X
      letI := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens X)
      ∀ U : (paracompactOpens X)ᵒᵖ,
        simplicialGeometricWeakEquivalences
          (((relativeRealizationAdjunction X (paracompactOpens X)).unit.app P).app U))
    (E : letI := spacesOverBaseEnrichedOrdinaryCategory (TopCat.of Y)
         letI := spacesOverBaseModelCategory (TopCat.of Y) (paracompactOpens (TopCat.of Y))
         letI := forgetEnrichmentModelCategory (Over (TopCat.of Y))
         BifibrantCategory (Over (TopCat.of Y))) :
    Function.Bijective (fun g : HomotopyCategory.mk
        (closedPullbackRelativeSingularSheaf hY
          ((relativeRealizationFunctor X (paracompactOpens X)).obj P)) ⟶
        HomotopyCategory.mk (relativeSingularSheaf (X := TopCat.of Y) E.val) ↦
      homMk (closedPullbackSheafEdge hY ((relativeRealizationFunctor X (paracompactOpens X)).obj P)) ≫
        (mapHomotopyCategory (sheafDirectImage
          (uliftContinuousMap.{u, u + 1} (⟨Subtype.val, continuous_subtype_val⟩ : C(TopCat.of Y, X)))
          spaces.{u})).map g) := by
  let i_top : TopCat.of Y ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let i : C(ULift.{u + 1} (TopCat.of Y), ULift.{u + 1} X) :=
    uliftContinuousMap.{u, u + 1} (⟨Subtype.val, continuous_subtype_val⟩ : C(TopCat.of Y, X))
  let q_X := (relativeRealizationFunctor X (paracompactOpens X)).obj P
  let q_Y := closedPullbackOver Y q_X
  let B_X := paracompactOpens X
  let B_Y := paracompactOpens (TopCat.of Y)
  let : ((ihom (SSet.uliftFunctor.{u + 1, u}.obj (nerve B_Xᵒᵖ))).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : ((ihom (SSet.uliftFunctor.{u + 1, u}.obj (nerve B_Yᵒᵖ))).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let := kanQuillenModelCategory.{u}
  let := spacesOverBaseEnrichedOrdinaryCategory (TopCat.of Y)
  let := spacesOverBaseModelCategory (TopCat.of Y) B_Y
  let := forgetEnrichmentModelCategory (Over (TopCat.of Y))
  let := simplicialPresheafEnrichedOrdinaryCategory B_X
  let := projectiveKanQuillenModelCategory B_Xᵒᵖ
  let := forgetEnrichmentModelCategory (B_Xᵒᵖ ⥤ SSet.{u})
  -- Step A: `|q^* P|_Y` is bifibrant in `Over (TopCat.of Y)`, and HTT Proposition 7.1.5.1 gives a
  -- weak equivalence `η : |q^* P|_Y ⟶ q_Y` in `Over (TopCat.of Y)`.
  let qStarP := (pullbackPresheaf i_top).obj P
  let realQStarP : Over (TopCat.of Y) := (relativeRealizationFunctor (TopCat.of Y) B_Y).obj qStarP
  have hQStarP_cof :
      letI := projectiveKanQuillenModelCategory B_Yᵒᵖ
      IsCofibrant qStarP := by
    let := projectiveKanQuillenModelCategory B_Yᵒᵖ
    exact (pullbackPresheaf_isQuillenAdjunction i_top).isCofibrant_obj P
  have hReal_cof : IsCofibrant realQStarP := by
    let : ModelCategory (B_Yᵒᵖ ⥤ SSet.{u}) := projectiveKanQuillenModelCategory B_Yᵒᵖ
    exact (relativeRealization_isQuillenAdjunction (TopCat.of Y) B_Y).isCofibrant_obj qStarP
  have hReal_fib : IsFibrant realQStarP := isFibrant_spacesOverBaseModelCategory (TopCat.of Y) B_Y _
  let realQStarPBif : BifibrantCategory (Over (TopCat.of Y)) :=
    ⟨realQStarP, (isCofibrant_forgetEnrichment_iff _ _).2 hReal_cof,
      (isFibrant_forgetEnrichment_iff _ _).2 hReal_fib⟩
  let η : realQStarP ⟶ q_Y :=
    baseChangeComparison i_top P ≫ (closedPullbackOverIsoPullbackOver Y q_X).inv
  have hη_weq : WeakEquivalence η := by
    have hbc : WeakEquivalence (baseChangeComparison i_top P) :=
      isWeakEquivalence_baseChangeComparison i_top P
    infer_instance
  have hη_sing : ∀ U : B_Yᵒᵖ, simplicialGeometricWeakEquivalences
      (((relativeSingularPresheafFunctor (TopCat.of Y)).map η).app (op U.unop.1)) := by
    have h := (weakEquivalence_iff η).1 hη_weq
    rw [spacesOverBaseModelCategory_weakEquivalences] at h
    exact fun U ↦ h U.unop
  -- Step B: Fibrant replacement `i_P : P ⟶ P_fib` and cofibrant replacement `p_E : Q_E ⟶ q_* Sing_Y(E)`
  -- in `projectiveKanQuillenModelCategory B_Xᵒᵖ`.
  let Sg_X := relativeSingularBasisPresheaf B_X q_X
  let Sg_Y_E := relativeSingularBasisPresheaf B_Y E.val
  let qStarSgE := (pushforwardPresheaf i_top).obj Sg_Y_E
  have hSgX_fib : IsFibrant Sg_X :=
    (isProjectivelyFibrant_iff_kanValues' Sg_X).2 (relativeSingularBasisPresheaf_kan q_X)
  have hqStarSgE_fib : IsFibrant qStarSgE :=
    (isProjectivelyFibrant_iff_kanValues' qStarSgE).2
      (fun U ↦ relativeSingularBasisPresheaf_kan E.val _)
  let facP := factorizationData (trivialCofibrations (B_Xᵒᵖ ⥤ SSet.{u}))
    (fibrations (B_Xᵒᵖ ⥤ SSet.{u})) (terminal.from P)
  let P_fib : B_Xᵒᵖ ⥤ SSet.{u} := facP.Z
  let i_P : P ⟶ P_fib := facP.i
  have hiP_tc : trivialCofibrations (B_Xᵒᵖ ⥤ SSet.{u}) i_P := facP.hi
  have hiP_cof : Cofibration i_P := (cofibration_iff _).2 hiP_tc.1
  have hiP_weq : WeakEquivalence i_P := (weakEquivalence_iff _).2 hiP_tc.2
  have hPfib_cof : IsCofibrant P_fib := isCofibrant_of_cofibration i_P
  have hPfib_fib : IsFibrant P_fib := by
    rw [isFibrant_iff, Subsingleton.elim (terminal.from P_fib) facP.p, fibration_iff]
    exact facP.hp
  have hPfib_kan : ∀ U, (P_fib.obj U).KanComplex :=
    (isProjectivelyFibrant_iff_kanValues' P_fib).1 hPfib_fib
  let P_fibBif : BifibrantCategory (B_Xᵒᵖ ⥤ SSet.{u}) :=
    ⟨P_fib, (isCofibrant_forgetEnrichment_iff _ _).2 hPfib_cof,
      (isFibrant_forgetEnrichment_iff _ _).2 hPfib_fib⟩
  let unit_P : P ⟶ Sg_X := (relativeRealizationAdjunction X B_X).unit.app P
  have hSgX_term : Fibration (terminal.from Sg_X) := (isFibrant_iff Sg_X).1 hSgX_fib
  have sq_wP : CommSq unit_P i_P (terminal.from Sg_X) (terminal.from P_fib) :=
    ⟨Subsingleton.elim _ _⟩
  let w_P : P_fib ⟶ Sg_X := sq_wP.lift
  have hiPwP : i_P ≫ w_P = unit_P := sq_wP.fac_left
  have hwP_weq : ∀ U, simplicialGeometricWeakEquivalences (w_P.app U) := by
    have hunit_weq : WeakEquivalence unit_P := by
      rw [weakEquivalence_iff, projectiveKanQuillenModelCategory_geometricWeakEquivalences]
      exact hPunit
    have hw : WeakEquivalence w_P := weakEquivalence_of_precomp_of_fac hiPwP
    rwa [weakEquivalence_iff, projectiveKanQuillenModelCategory_geometricWeakEquivalences] at hw
  let facE := factorizationData (cofibrations (B_Xᵒᵖ ⥤ SSet.{u}))
    (trivialFibrations (B_Xᵒᵖ ⥤ SSet.{u})) (initial.to qStarSgE)
  let Q_E : B_Xᵒᵖ ⥤ SSet.{u} := facE.Z
  let p_E : Q_E ⟶ qStarSgE := facE.p
  have hpE_tf : trivialFibrations (B_Xᵒᵖ ⥤ SSet.{u}) p_E := facE.hp
  have hpE_fib : Fibration p_E := (fibration_iff _).2 hpE_tf.1
  have hpE_weq : WeakEquivalence p_E := (weakEquivalence_iff _).2 hpE_tf.2
  have hQE_cof : IsCofibrant Q_E := by
    rw [isCofibrant_iff, Subsingleton.elim (initial.to Q_E) facE.i, cofibration_iff]
    exact facE.hi
  have hQE_fib : IsFibrant Q_E := isFibrant_of_fibration p_E
  have hQE_kan : ∀ U, (Q_E.obj U).KanComplex :=
    (isProjectivelyFibrant_iff_kanValues' Q_E).1 hQE_fib
  let Q_EBif : BifibrantCategory (B_Xᵒᵖ ⥤ SSet.{u}) :=
    ⟨Q_E, (isCofibrant_forgetEnrichment_iff _ _).2 hQE_cof,
      (isFibrant_forgetEnrichment_iff _ _).2 hQE_fib⟩
  have hpE_geom : ∀ U, simplicialGeometricWeakEquivalences (p_E.app U) := by
    have h := (weakEquivalence_iff p_E).1 hpE_weq
    rwa [projectiveKanQuillenModelCategory_geometricWeakEquivalences] at h
  -- Step C: Left and right parametrizations via HTT 7.1.4.4 and `strictPresheafNerveComparison`.
  let ηSing : relativeSingularBasisPresheaf B_Y realQStarP ⟶
      relativeSingularBasisPresheaf B_Y q_Y :=
    Functor.whiskerLeft (RelativeRealization.inclusion B_Y).op
      ((relativeSingularPresheafFunctor (TopCat.of Y)).map η)
  have hηSing_iso : IsIso (homMk (strictKanArrowEdge (relativeSingularBasisPresheaf_kan realQStarP)
      (relativeSingularBasisPresheaf_kan q_Y) ηSing)) :=
    isIso_homMk_strictKanArrowEdge_of_weakEquiv _ _ ηSing hη_sing
  have hffY := sheafToBasisPresheaf_fullyFaithful (TopCat.of Y)
  have hffX := sheafToBasisPresheaf_fullyFaithful X
  let : (mapHomotopyCategory (sheafToBasisPresheaf (TopCat.of Y))).Full := hffY.1
  let : (mapHomotopyCategory (sheafToBasisPresheaf (TopCat.of Y))).Faithful := hffY.2
  let : (mapHomotopyCategory (sheafToBasisPresheaf X)).Full := hffX.1
  let : (mapHomotopyCategory (sheafToBasisPresheaf X)).Faithful := hffX.2
  let ηShvIso : HomotopyCategory.mk (relativeSingularSheaf (X := TopCat.of Y) realQStarP) ≅
      HomotopyCategory.mk (closedPullbackRelativeSingularSheaf hY q_X) :=
    Functor.preimageIso (mapHomotopyCategory (sheafToBasisPresheaf (TopCat.of Y)))
      (eqToIso ((mapHomotopyCategory_obj_mk (sheafToBasisPresheaf (TopCat.of Y)) _).trans
          (congrArg HomotopyCategory.mk (sheafToBasisPresheaf_relativeSingularSheaf realQStarP))) ≪≫
        asIso (homMk (strictKanArrowEdge (relativeSingularBasisPresheaf_kan realQStarP)
          (relativeSingularBasisPresheaf_kan q_Y) ηSing)) ≪≫
        eqToIso ((mapHomotopyCategory_obj_mk (sheafToBasisPresheaf (TopCat.of Y)) _).trans
          (congrArg HomotopyCategory.mk (sheafToBasisPresheaf_relativeSingularSheaf q_Y))).symm)
  obtain ⟨φLeft, hφLeft_surj, hφLeft_eq_iff, hφLeft_basis⟩ :=
    singSheaf_hom_param (TopCat.of Y) realQStarPBif E
  let leftMap : (ForgetEnrichment.of SSet.{u} realQStarPBif ⟶ ForgetEnrichment.of SSet.{u} E) →
      (HomotopyCategory.mk (closedPullbackRelativeSingularSheaf hY q_X) ⟶
        HomotopyCategory.mk (relativeSingularSheaf (X := TopCat.of Y) E.val)) :=
    fun f ↦ ηShvIso.inv ≫ φLeft f
  have hLeft_surj : Function.Surjective leftMap := by
    intro g
    obtain ⟨f, hf⟩ := hφLeft_surj (ηShvIso.hom ≫ g)
    exact ⟨f, by dsimp only [leftMap]; rw [hf, Iso.inv_hom_id_assoc]⟩
  have hLeft_eq_iff : ∀ f₁ f₂, leftMap f₁ = leftMap f₂ ↔
      π₀.mk ((ForgetEnrichment.homTo SSet.{u} f₁).app (op ⦋0⦌) PUnit.unit) =
      π₀.mk ((ForgetEnrichment.homTo SSet.{u} f₂).app (op ⦋0⦌) PUnit.unit) := by
    intro f₁ f₂
    rw [← hφLeft_eq_iff]
    constructor
    · intro h; simpa only [leftMap, Iso.hom_inv_id_assoc] using congrArg (ηShvIso.hom ≫ ·) h
    · intro h; simp only [leftMap, h]
  have hLeft_basis (f : ForgetEnrichment.of SSet.{u} realQStarPBif ⟶ ForgetEnrichment.of SSet.{u} E) :
      let f_over : realQStarP ⟶ E.val := (eHomEquiv SSet.{u}).symm (ForgetEnrichment.homTo SSet.{u} f)
      let fSing : relativeSingularBasisPresheaf B_Y realQStarP ⟶ Sg_Y_E :=
        Functor.whiskerLeft (RelativeRealization.inclusion B_Y).op
          ((relativeSingularPresheafFunctor (TopCat.of Y)).map f_over)
      eqToHom ((mapHomotopyCategory_obj_mk (sheafToBasisPresheaf (TopCat.of Y)) _).trans
          (congrArg HomotopyCategory.mk (sheafToBasisPresheaf_relativeSingularSheaf realQStarP))).symm ≫
        (mapHomotopyCategory (sheafToBasisPresheaf (TopCat.of Y))).map (ηShvIso.hom ≫ leftMap f) ≫
        eqToHom ((mapHomotopyCategory_obj_mk (sheafToBasisPresheaf (TopCat.of Y)) _).trans
          (congrArg HomotopyCategory.mk (sheafToBasisPresheaf_relativeSingularSheaf E.val))) =
      homMk (strictKanArrowEdge (relativeSingularBasisPresheaf_kan realQStarP)
        (relativeSingularBasisPresheaf_kan E.val) fSing) := by
    intro f_over fSing
    dsimp only [leftMap]
    rw [Iso.hom_inv_id_assoc]
    exact hφLeft_basis f
  have hwP_iso : IsIso (homMk (strictKanArrowEdge hPfib_kan (relativeSingularBasisPresheaf_kan q_X) w_P)) :=
    isIso_homMk_strictKanArrowEdge_of_weakEquiv hPfib_kan _ w_P hwP_weq
  have hpE_iso : IsIso (homMk (strictKanArrowEdge hQE_kan
      (fun U ↦ relativeSingularBasisPresheaf_kan E.val _) p_E)) :=
    isIso_homMk_strictKanArrowEdge_of_weakEquiv hQE_kan _ p_E hpE_geom
  have : (mapHomotopyCategory (strictPresheafNerveComparison B_X)).IsEquivalence :=
    (PresheafRectification.isCategoricalEquivalence_strictPresheafNerveComparison
      B_X).isEquivalence_mapHomotopyCategory
  have hRectFF : (mapHomotopyCategory (strictPresheafNerveComparison B_X)).FullyFaithful :=
    Functor.FullyFaithful.ofFullyFaithful _
  have hRectObj (Z : BifibrantCategory (B_Xᵒᵖ ⥤ SSet.{u})) (hZ : ∀ U, (Z.val.obj U).KanComplex) :
      (strictPresheafNerveComparison B_X).app (op ⦋0⦌)
        (simplicialNerveVertex (ForgetEnrichment.of SSet.{u} Z)) =
      strictKanDiagramVertex Z.val hZ := by
    apply (functionSpaceVertexEquiv _ spaces.{u}).symm.injective
    rw [Equiv.symm_apply_apply]
    exact ((projectivePresheafBivariateData B_X).toFunSpaces_vertex Z).trans
      (strictKanDiagramNerve_eq_of_eq rfl _ hZ)
  have hTgt_E := sheafToBasisPresheaf_directImage_relativeSingularSheaf Y E.val
  let rightFromBif : (ForgetEnrichment.of SSet.{u} P_fibBif ⟶ ForgetEnrichment.of SSet.{u} Q_EBif) →
      (HomotopyCategory.mk (relativeSingularSheaf q_X) ⟶
        HomotopyCategory.mk ((sheafDirectImage i spaces.{u}).app (op ⦋0⦌)
          (relativeSingularSheaf (X := TopCat.of Y) E.val))) :=
    fun α ↦
      (mapHomotopyCategory (sheafToBasisPresheaf X)).preimage
        (eqToHom ((mapHomotopyCategory_obj_mk (sheafToBasisPresheaf X) _).trans
            (congrArg HomotopyCategory.mk (sheafToBasisPresheaf_relativeSingularSheaf q_X))) ≫
          inv (homMk (strictKanArrowEdge hPfib_kan (relativeSingularBasisPresheaf_kan q_X) w_P)) ≫
          eqToHom ((mapHomotopyCategory_obj_mk (strictPresheafNerveComparison B_X) _).trans
            (congrArg HomotopyCategory.mk (hRectObj P_fibBif hPfib_kan))).symm ≫
          (mapHomotopyCategory (strictPresheafNerveComparison B_X)).map (homMk (simplicialNerveEdge α)) ≫
          eqToHom ((mapHomotopyCategory_obj_mk (strictPresheafNerveComparison B_X) _).trans
            (congrArg HomotopyCategory.mk (hRectObj Q_EBif hQE_kan))) ≫
          homMk (strictKanArrowEdge hQE_kan (fun U ↦ relativeSingularBasisPresheaf_kan E.val _) p_E) ≫
          eqToHom ((mapHomotopyCategory_obj_mk (sheafToBasisPresheaf X) _).trans
            (congrArg HomotopyCategory.mk hTgt_E)).symm)
  have hRight_surj : Function.Surjective rightFromBif := by
    intro h
    let target :=
      eqToHom ((mapHomotopyCategory_obj_mk (strictPresheafNerveComparison B_X) _).trans
        (congrArg HomotopyCategory.mk (hRectObj P_fibBif hPfib_kan))) ≫
      homMk (strictKanArrowEdge hPfib_kan (relativeSingularBasisPresheaf_kan q_X) w_P) ≫
      eqToHom ((mapHomotopyCategory_obj_mk (sheafToBasisPresheaf X) _).trans
        (congrArg HomotopyCategory.mk (sheafToBasisPresheaf_relativeSingularSheaf q_X))).symm ≫
      (mapHomotopyCategory (sheafToBasisPresheaf X)).map h ≫
      eqToHom ((mapHomotopyCategory_obj_mk (sheafToBasisPresheaf X) _).trans
        (congrArg HomotopyCategory.mk hTgt_E)) ≫
      inv (homMk (strictKanArrowEdge hQE_kan (fun U ↦ relativeSingularBasisPresheaf_kan E.val _) p_E)) ≫
      eqToHom ((mapHomotopyCategory_obj_mk (strictPresheafNerveComparison B_X) _).trans
        (congrArg HomotopyCategory.mk (hRectObj Q_EBif hQE_kan))).symm
    obtain ⟨m, hm⟩ := hRectFF.full.map_surjective target
    obtain ⟨α, rfl⟩ := homMk_simplicialNerveEdge_surjective
      (ForgetEnrichment.of SSet.{u} P_fibBif) (ForgetEnrichment.of SSet.{u} Q_EBif) m
    refine ⟨α, ?_⟩
    apply (mapHomotopyCategory (sheafToBasisPresheaf X)).map_injective
    dsimp only [rightFromBif]
    rw [Functor.map_preimage, hm]
    dsimp only [target]
    simp [Category.assoc]
  have hRight_eq_iff : ∀ α₁ α₂, rightFromBif α₁ = rightFromBif α₂ ↔
      π₀.mk ((ForgetEnrichment.homTo SSet.{u} α₁).app (op ⦋0⦌) PUnit.unit) =
      π₀.mk ((ForgetEnrichment.homTo SSet.{u} α₂).app (op ⦋0⦌) PUnit.unit) := by
    intro α₁ α₂
    have hiff1 : rightFromBif α₁ = rightFromBif α₂ ↔
        homMk (simplicialNerveEdge α₁) = homMk (simplicialNerveEdge α₂) := by
      constructor
      · intro h
        apply hRectFF.faithful.map_injective
        have h' := congrArg (mapHomotopyCategory (sheafToBasisPresheaf X)).map h
        dsimp only [rightFromBif] at h'
        rw [Functor.map_preimage, Functor.map_preimage] at h'
        have h'' := congrArg (fun φ ↦
          eqToHom ((mapHomotopyCategory_obj_mk (strictPresheafNerveComparison B_X) _).trans
            (congrArg HomotopyCategory.mk (hRectObj P_fibBif hPfib_kan))) ≫
            homMk (strictKanArrowEdge hPfib_kan (relativeSingularBasisPresheaf_kan q_X) w_P) ≫
            eqToHom ((mapHomotopyCategory_obj_mk (sheafToBasisPresheaf X) _).trans
              (congrArg HomotopyCategory.mk
                (sheafToBasisPresheaf_relativeSingularSheaf q_X))).symm ≫
            φ ≫ eqToHom ((mapHomotopyCategory_obj_mk (sheafToBasisPresheaf X) _).trans
              (congrArg HomotopyCategory.mk hTgt_E)) ≫
            inv (homMk (strictKanArrowEdge hQE_kan
              (fun U ↦ relativeSingularBasisPresheaf_kan E.val _) p_E)) ≫
            eqToHom ((mapHomotopyCategory_obj_mk (strictPresheafNerveComparison B_X) _).trans
              (congrArg HomotopyCategory.mk (hRectObj Q_EBif hQE_kan))).symm) h'
        simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
          Category.id_comp, IsIso.hom_inv_id_assoc, IsIso.inv_hom_id_assoc, IsIso.hom_inv_id,
          Category.comp_id] using h''
      · intro h; simp only [rightFromBif, h]
    rw [hiff1, homMk_simplicialNerveEdge_eq_iff]
    rfl
  let hAxX := forgetEnrichmentHomAxioms (B_Xᵒᵖ ⥤ SSet.{u})
    (projectiveKanQuillen_isSimplicialModelCategory B_X)
  have : IsCofibrant ((ForgetEnrichment.equiv SSet.{u}).inverse.obj P) :=
    (isCofibrant_forgetEnrichment_iff (B_Xᵒᵖ ⥤ SSet.{u}) P).2 hPcof
  have : IsCofibrant ((ForgetEnrichment.equiv SSet.{u}).inverse.obj P_fib) :=
    (isCofibrant_forgetEnrichment_iff (B_Xᵒᵖ ⥤ SSet.{u}) P_fib).2 hPfib_cof
  have : IsFibrant ((ForgetEnrichment.equiv SSet.{u}).inverse.obj Q_E) :=
    (isFibrant_forgetEnrichment_iff (B_Xᵒᵖ ⥤ SSet.{u}) Q_E).2 hQE_fib
  have : IsFibrant ((ForgetEnrichment.equiv SSet.{u}).inverse.obj qStarSgE) :=
    (isFibrant_forgetEnrichment_iff (B_Xᵒᵖ ⥤ SSet.{u}) qStarSgE).2 hqStarSgE_fib
  have : WeakEquivalence ((ForgetEnrichment.equiv SSet.{u}).inverse.map i_P) :=
    ⟨(weakEquivalence_iff i_P).1 hiP_weq⟩
  have : WeakEquivalence ((ForgetEnrichment.equiv SSet.{u}).inverse.map p_E) :=
    ⟨(weakEquivalence_iff p_E).1 hpE_weq⟩
  have hMap_pre : simplicialGeometricWeakEquivalences (simplicialPresheafMappingPrecomp Q_E i_P) :=
    simplicialGeometricWeakEquivalences_of_homotopyInverse
      (HigherToposTheory.HomAxioms.hasSimplicialHomotopyInverse_eHomWhiskerRight hAxX
        ((ForgetEnrichment.equiv SSet.{u}).inverse.map i_P)
        ((ForgetEnrichment.equiv SSet.{u}).inverse.obj Q_E))
  have hMap_post : simplicialGeometricWeakEquivalences (simplicialPresheafMappingPostcomp P p_E) :=
    simplicialGeometricWeakEquivalences_of_homotopyInverse
      (HigherToposTheory.HomAxioms.hasSimplicialHomotopyInverse_eHomWhiskerLeft hAxX
        ((ForgetEnrichment.equiv SSet.{u}).inverse.obj P)
        ((ForgetEnrichment.equiv SSet.{u}).inverse.map p_E))
  have hMap_comp_weq : simplicialGeometricWeakEquivalences
      (simplicialPresheafMappingPrecomp Q_E i_P ≫ simplicialPresheafMappingPostcomp P p_E) :=
    simplicialGeometricWeakEquivalences.comp_mem _ _ hMap_pre hMap_post
  have hKan_PfibQE : (simplicialPresheafMappingSpace P_fib Q_E).KanComplex :=
    (simplicialPresheafSimplicialTensorCotensor B_X).kanComplex_hom
      (projectiveKanQuillen_isModelCompatible B_X) P_fib Q_E
  have hKan_PqSgE : (simplicialPresheafMappingSpace P qStarSgE).KanComplex :=
    (simplicialPresheafSimplicialTensorCotensor B_X).kanComplex_hom
      (projectiveKanQuillen_isModelCompatible B_X) P qStarSgE
  have hMap_π₀_bij : Function.Bijective (mapπ₀
      (simplicialPresheafMappingPrecomp Q_E i_P ≫ simplicialPresheafMappingPostcomp P p_E)) :=
    bijective_mapπ₀_of_simplicialGeometricWeakEquivalences _ hMap_comp_weq
  have hAdj_π₀_bij : Function.Bijective (mapπ₀ (compAdjMappingSpaceIso i_top P E.val).hom) := by
    refine Function.bijective_iff_has_inverse.2
      ⟨mapπ₀ (compAdjMappingSpaceIso i_top P E.val).inv, fun x ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨x, rfl⟩ := π₀.mk_surjective x
      rw [mapπ₀_mk, mapπ₀_mk]
      change π₀.mk (((compAdjMappingSpaceIso i_top P E.val).hom ≫
        (compAdjMappingSpaceIso i_top P E.val).inv).app (op ⦋0⦌) x) = π₀.mk x
      rw [Iso.hom_inv_id]; rfl
    · obtain ⟨y, rfl⟩ := π₀.mk_surjective y
      rw [mapπ₀_mk, mapπ₀_mk]
      change π₀.mk (((compAdjMappingSpaceIso i_top P E.val).inv ≫
        (compAdjMappingSpaceIso i_top P E.val).hom).app (op ⦋0⦌) y) = π₀.mk y
      rw [Iso.inv_hom_id]; rfl
  -- Step D: Commutativity of the comparison square via `baseChangeComparison_homEquiv`.
  have hComm : ∀ (f : ForgetEnrichment.of SSet.{u} realQStarPBif ⟶ ForgetEnrichment.of SSet.{u} E)
      (α : ForgetEnrichment.of SSet.{u} P_fibBif ⟶ ForgetEnrichment.of SSet.{u} Q_EBif),
      mapπ₀ (simplicialPresheafMappingPrecomp Q_E i_P ≫ simplicialPresheafMappingPostcomp P p_E)
        (π₀.mk ((ForgetEnrichment.homTo SSet.{u} α).app (op ⦋0⦌) PUnit.unit)) =
      mapπ₀ (compAdjMappingSpaceIso i_top P E.val).hom
        (π₀.mk ((ForgetEnrichment.homTo SSet.{u} f).app (op ⦋0⦌) PUnit.unit)) →
      homMk (closedPullbackSheafEdge hY q_X) ≫
        (mapHomotopyCategory (sheafDirectImage i spaces.{u})).map (leftMap f) =
      rightFromBif α := by
    intro f α hπ
    let f_over : realQStarP ⟶ E.val := (eHomEquiv SSet.{u}).symm (ForgetEnrichment.homTo SSet.{u} f)
    let f_adj : P ⟶ qStarSgE :=
      ((pullbackPresheafAdjunction i_top).comp (relativeRealizationAdjunction (TopCat.of Y) B_Y)).homEquiv
        P E.val f_over
    have hqStar_term : Fibration (terminal.from qStarSgE) := (isFibrant_iff qStarSgE).1 hqStarSgE_fib
    have sq1 : CommSq f_adj i_P (terminal.from qStarSgE) (terminal.from P_fib) :=
      ⟨Subsingleton.elim _ _⟩
    have hPfib_init : Cofibration (initial.to P_fib) := (isCofibrant_iff P_fib).1 hPfib_cof
    have sq2 : CommSq (initial.to Q_E) (initial.to P_fib) p_E sq1.lift := ⟨Subsingleton.elim _ _⟩
    let β_nat : P_fib ⟶ Q_E := sq2.lift
    have hβ_fac : i_P ≫ β_nat ≫ p_E = f_adj := by rw [sq2.fac_right, sq1.fac_left]
    let β : ForgetEnrichment.of SSet.{u} P_fibBif ⟶ ForgetEnrichment.of SSet.{u} Q_EBif :=
      ForgetEnrichment.homOf SSet.{u} (eHomEquiv SSet.{u} β_nat)
    have hαβ : rightFromBif α = rightFromBif β := by
      rw [hRight_eq_iff]
      apply hMap_π₀_bij.1
      rw [hπ, show ForgetEnrichment.homTo SSet.{u} f = eHomEquiv SSet.{u} f_over from
        (Equiv.apply_symm_apply _ _).symm,
        show ForgetEnrichment.homTo SSet.{u} β = eHomEquiv SSet.{u} β_nat from rfl,
        mapπ₀_mk, mapπ₀_mk]
      congr 1
      have hL := compAdjMappingSpaceIso_zero i_top P E.val f_over
      have hR : (eHomEquiv SSet.{u} (C := B_Xᵒᵖ ⥤ SSet.{u})).symm
          ((SSet.unitHomEquiv (P ⟶[SSet.{u}] qStarSgE)).symm
            (((simplicialPresheafMappingPrecomp Q_E i_P ≫ simplicialPresheafMappingPostcomp P p_E).app
              (op ⦋0⦌)) ((eHomEquiv SSet.{u} β_nat).app (op ⦋0⦌) PUnit.unit))) = i_P ≫ β_nat ≫ p_E := by
        apply NatTrans.ext; funext U; ext d x; rfl
      have heq := hL.trans (hβ_fac.symm.trans hR.symm)
      have := congrArg (fun φ ↦ (SSet.unitHomEquiv (P ⟶[SSet.{u}] qStarSgE)) (eHomEquiv SSet.{u} φ)) heq
      dsimp only [qStarSgE, Sg_Y_E, B_Y, B_X] at this ⊢
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
      exact this
    rw [hαβ]
    apply (mapHomotopyCategory (sheafToBasisPresheaf X)).map_injective
    dsimp only [rightFromBif]
    rw [Functor.map_preimage, Functor.map_comp,
      show closedPullbackSheafEdge hY q_X = (exists_closedPullbackSheafEdge hY q_X).choose from rfl,
      (exists_closedPullbackSheafEdge hY q_X).choose_spec]
    suffices hCore :
        homMk (strictKanArrowEdge hPfib_kan (relativeSingularBasisPresheaf_kan q_X) w_P) ≫
          homMk (strictKanArrowEdge (relativeSingularBasisPresheaf_kan q_X)
            (fun U ↦ relativeSingularBasisPresheaf_kan q_Y _) (closedPullbackBasisNatTrans Y q_X)) ≫
          eqToHom ((mapHomotopyCategory_obj_mk (sheafToBasisPresheaf X) _).trans
            (congrArg HomotopyCategory.mk
              (sheafToBasisPresheaf_directImage_relativeSingularSheaf (X := X) Y q_Y))).symm ≫
          (mapHomotopyCategory (sheafToBasisPresheaf X)).map
            ((mapHomotopyCategory (sheafDirectImage i spaces.{u})).map (leftMap f)) ≫
          eqToHom ((mapHomotopyCategory_obj_mk (sheafToBasisPresheaf X) _).trans
            (congrArg HomotopyCategory.mk hTgt_E)) =
        eqToHom ((mapHomotopyCategory_obj_mk (strictPresheafNerveComparison B_X) _).trans
            (congrArg HomotopyCategory.mk (hRectObj P_fibBif hPfib_kan))).symm ≫
          (mapHomotopyCategory (strictPresheafNerveComparison B_X)).map (homMk (simplicialNerveEdge β)) ≫
          eqToHom ((mapHomotopyCategory_obj_mk (strictPresheafNerveComparison B_X) _).trans
            (congrArg HomotopyCategory.mk (hRectObj Q_EBif hQE_kan))) ≫
          homMk (strictKanArrowEdge hQE_kan (fun U ↦ relativeSingularBasisPresheaf_kan E.val _) p_E) by
      have h' := congrArg (fun φ ↦
        eqToHom ((mapHomotopyCategory_obj_mk (sheafToBasisPresheaf X) _).trans
            (congrArg HomotopyCategory.mk (sheafToBasisPresheaf_relativeSingularSheaf q_X))) ≫
          inv (homMk (strictKanArrowEdge hPfib_kan (relativeSingularBasisPresheaf_kan q_X) w_P)) ≫
          φ ≫ eqToHom ((mapHomotopyCategory_obj_mk (sheafToBasisPresheaf X) _).trans
            (congrArg HomotopyCategory.mk hTgt_E)).symm) hCore
      simpa only [Category.assoc, IsIso.inv_hom_id_assoc, eqToHom_trans_assoc, eqToHom_trans,
        eqToHom_refl, Category.comp_id] using h'
    have hRHS : eqToHom ((mapHomotopyCategory_obj_mk (strictPresheafNerveComparison B_X) _).trans
            (congrArg HomotopyCategory.mk (hRectObj P_fibBif hPfib_kan))).symm ≫
          (mapHomotopyCategory (strictPresheafNerveComparison B_X)).map (homMk (simplicialNerveEdge β)) ≫
          eqToHom ((mapHomotopyCategory_obj_mk (strictPresheafNerveComparison B_X) _).trans
            (congrArg HomotopyCategory.mk (hRectObj Q_EBif hQE_kan))) =
        homMk (strictKanArrowEdge hPfib_kan hQE_kan β_nat) := by
      have hedge := bivariate_toFunSpaces_simplicialNerveEdge (projectivePresheafBivariateData B_X) β
      exact eqToHom_mapHomotopyCategory_homMk_eq (strictPresheafNerveComparison B_X)
        (hRectObj P_fibBif hPfib_kan) (hRectObj Q_EBif hQE_kan) (simplicialNerveEdge β)
        (strictKanArrowEdge hPfib_kan hQE_kan β_nat) (hedge.trans (by congr 1))
    rw [reassoc_of% hRHS, homMk_strictKanArrowEdge_comp]
    let preI := (pre (SSet.uliftFunctor.{u + 1, u}.map (nerveMap (openFσPreimageOp i_top)))).app spaces.{u}
    have hDir : (mapHomotopyCategory (sheafToBasisPresheaf X)).map
        ((mapHomotopyCategory (sheafDirectImage i spaces.{u})).map (leftMap f)) =
        eqToHom ((mapHomotopyCategory_obj_mk (sheafToBasisPresheaf X) _).trans
          ((congrArg HomotopyCategory.mk (ConcreteCategory.congr_hom
            (NatTrans.congr_app (sheafToBasisPresheaf_directImage (X := X) Y) (op ⦋0⦌)) _)).trans
            ((mapHomotopyCategory_obj_mk preI _).symm.trans
              (congrArg (mapHomotopyCategory preI).obj
                (mapHomotopyCategory_obj_mk (sheafToBasisPresheaf (TopCat.of Y)) _).symm)))) ≫
        (mapHomotopyCategory preI).map
          ((mapHomotopyCategory (sheafToBasisPresheaf (TopCat.of Y))).map (leftMap f)) ≫
        eqToHom ((mapHomotopyCategory_obj_mk (sheafToBasisPresheaf X) _).trans
          ((congrArg HomotopyCategory.mk (ConcreteCategory.congr_hom
            (NatTrans.congr_app (sheafToBasisPresheaf_directImage (X := X) Y) (op ⦋0⦌)) _)).trans
            ((mapHomotopyCategory_obj_mk preI _).symm.trans
              (congrArg (mapHomotopyCategory preI).obj
                (mapHomotopyCategory_obj_mk (sheafToBasisPresheaf (TopCat.of Y)) _).symm)))).symm := by
      rw [mapHomotopyCategory_comp_map, mapHomotopyCategory_comp_map]
      have h := CategoryTheory.Functor.congr_hom
        (congrArg mapHomotopyCategory (sheafToBasisPresheaf_directImage (X := X) Y)) (leftMap f)
      simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans] using h
    rw [hDir]
    let fSing : relativeSingularBasisPresheaf B_Y realQStarP ⟶ Sg_Y_E :=
      Functor.whiskerLeft (RelativeRealization.inclusion B_Y).op
        ((relativeSingularPresheafFunctor (TopCat.of Y)).map f_over)
    have hPreEq := congrArg (mapHomotopyCategory preI).map (hLeft_basis f)
    have hvPre : ∀ {F : B_Yᵒᵖ ⥤ SSet.{u}} (hF : ∀ c, (F.obj c).KanComplex),
        preI.app (op ⦋0⦌) (strictKanDiagramVertex F hF) =
          strictKanDiagramVertex ((pushforwardPresheaf i_top).obj F)
            (fun c ↦ hF ((openFσPreimageOp i_top).obj c)) := by
      intro F hF
      dsimp only [preI, strictKanDiagramVertex]
      rw [functionSpaceVertexEquiv_pre, strictKanDiagramNerve_restrict]
      congr 1
    have hPreArrow : ∀ {F₁ F₂ : B_Yᵒᵖ ⥤ SSet.{u}} (h₁ : ∀ c, (F₁.obj c).KanComplex)
        (h₂ : ∀ c, (F₂.obj c).KanComplex) (τ : F₁ ⟶ F₂),
        (mapHomotopyCategory preI).map (homMk (strictKanArrowEdge h₁ h₂ τ)) =
          eqToHom ((mapHomotopyCategory_obj_mk preI _).trans (congrArg HomotopyCategory.mk (hvPre h₁))) ≫
          homMk (strictKanArrowEdge (fun c ↦ h₁ ((openFσPreimageOp i_top).obj c))
            (fun c ↦ h₂ ((openFσPreimageOp i_top).obj c))
            ((pushforwardPresheaf i_top).map τ)) ≫
          eqToHom ((mapHomotopyCategory_obj_mk preI _).trans (congrArg HomotopyCategory.mk (hvPre h₂))).symm := by
      intro F₁ F₂ h₁ h₂ τ
      have hedge := strictKanArrowEdge_precomp (openFσPreimageOp i_top) h₁ h₂ τ
      have h0 := eqToHom_mapHomotopyCategory_homMk_eq preI (hvPre h₁) (hvPre h₂)
        (strictKanArrowEdge h₁ h₂ τ)
        (strictKanArrowEdge (fun c ↦ h₁ ((openFσPreimageOp i_top).obj c))
          (fun c ↦ h₂ ((openFσPreimageOp i_top).obj c)) ((pushforwardPresheaf i_top).map τ)) hedge
      have h1 := congrArg (fun φ ↦
        eqToHom ((mapHomotopyCategory_obj_mk preI _).trans (congrArg HomotopyCategory.mk (hvPre h₁))) ≫
          φ ≫
        eqToHom ((mapHomotopyCategory_obj_mk preI _).trans (congrArg HomotopyCategory.mk (hvPre h₂))).symm) h0
      simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
        Category.id_comp, Category.comp_id] using h1
    let unitComp : P ⟶ (pushforwardPresheaf i_top).obj
        (relativeSingularBasisPresheaf B_Y realQStarP) :=
      ((pullbackPresheafAdjunction i_top).comp
        (relativeRealizationAdjunction (TopCat.of Y) B_Y)).unit.app P
    have hBaseChangeEq : unitComp ≫ (pushforwardPresheaf i_top).map ηSing =
        unit_P ≫ closedPullbackBasisNatTrans Y q_X := by
      have hbc := baseChangeComparison_homEquiv i_top P
      have h1 := ((pullbackPresheafAdjunction i_top).comp
        (relativeRealizationAdjunction (TopCat.of Y) B_Y)).homEquiv_naturality_right
        (baseChangeComparison i_top P) (closedPullbackOverIsoPullbackOver Y q_X).inv
      rw [hbc, ((pullbackPresheafAdjunction i_top).comp
        (relativeRealizationAdjunction (TopCat.of Y) B_Y)).homEquiv_unit] at h1
      exact h1
    have hFAdjEq : unitComp ≫ (pushforwardPresheaf i_top).map fSing = f_adj :=
      (((pullbackPresheafAdjunction i_top).comp
        (relativeRealizationAdjunction (TopCat.of Y) B_Y)).homEquiv_unit P E.val f_over).symm
    have hRealSg_fib : IsFibrant ((pushforwardPresheaf i_top).obj
        (relativeSingularBasisPresheaf B_Y realQStarP)) :=
      (isProjectivelyFibrant_iff_kanValues' _).2
        (fun U ↦ relativeSingularBasisPresheaf_kan realQStarP _)
    have hRealSg_term : Fibration (terminal.from ((pushforwardPresheaf i_top).obj
        (relativeSingularBasisPresheaf B_Y realQStarP))) :=
      (isFibrant_iff _).1 hRealSg_fib
    have sq_uC : CommSq unitComp i_P (terminal.from _) (terminal.from P_fib) :=
      ⟨Subsingleton.elim _ _⟩
    let w_uC : P_fib ⟶ (pushforwardPresheaf i_top).obj
        (relativeSingularBasisPresheaf B_Y realQStarP) := sq_uC.lift
    have hiP_wuC : i_P ≫ w_uC = unitComp := sq_uC.fac_left
    have hEqA : homMk (strictKanArrowEdge hPfib_kan
          (fun U ↦ relativeSingularBasisPresheaf_kan q_Y _)
          (w_P ≫ closedPullbackBasisNatTrans Y q_X)) =
        homMk (strictKanArrowEdge hPfib_kan
          (fun U ↦ relativeSingularBasisPresheaf_kan q_Y _)
          (w_uC ≫ (pushforwardPresheaf i_top).map ηSing)) :=
      homMk_strictKanArrowEdge_eq_of_precomp_trivialCofibration i_P hPfib_kan _ _ _ (by
        rw [← Category.assoc, hiPwP, ← Category.assoc, hiP_wuC, hBaseChangeEq])
    have hEqB : homMk (strictKanArrowEdge hPfib_kan
          (fun U ↦ relativeSingularBasisPresheaf_kan E.val _)
          (w_uC ≫ (pushforwardPresheaf i_top).map fSing)) =
        homMk (strictKanArrowEdge hPfib_kan
          (fun U ↦ relativeSingularBasisPresheaf_kan E.val _)
          (β_nat ≫ p_E)) :=
      homMk_strictKanArrowEdge_eq_of_precomp_trivialCofibration i_P hPfib_kan _ _ _ (by
        rw [← Category.assoc, hiP_wuC, hFAdjEq, hβ_fac])
    rw [← Category.assoc (homMk (strictKanArrowEdge hPfib_kan _ w_P)),
      homMk_strictKanArrowEdge_comp, hEqA, ← homMk_strictKanArrowEdge_comp,
      ← hEqB, ← homMk_strictKanArrowEdge_comp, Category.assoc]
    congr 1
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp,
      hPreArrow (relativeSingularBasisPresheaf_kan realQStarP)
        (relativeSingularBasisPresheaf_kan E.val) fSing] at hPreEq
    have hη_basis : (mapHomotopyCategory (sheafToBasisPresheaf (TopCat.of Y))).map ηShvIso.hom =
        eqToHom ((mapHomotopyCategory_obj_mk (sheafToBasisPresheaf (TopCat.of Y)) _).trans
          (congrArg HomotopyCategory.mk (sheafToBasisPresheaf_relativeSingularSheaf realQStarP))) ≫
          homMk (strictKanArrowEdge (relativeSingularBasisPresheaf_kan realQStarP)
            (relativeSingularBasisPresheaf_kan q_Y) ηSing) ≫
          eqToHom ((mapHomotopyCategory_obj_mk (sheafToBasisPresheaf (TopCat.of Y)) _).trans
            (congrArg HomotopyCategory.mk (sheafToBasisPresheaf_relativeSingularSheaf q_Y))).symm :=
      Functor.map_preimage _ _
    rw [hη_basis, Functor.map_comp, Functor.map_comp, Functor.map_comp,
      hPreArrow (relativeSingularBasisPresheaf_kan realQStarP)
        (relativeSingularBasisPresheaf_kan q_Y) ηSing] at hPreEq
    simp only [eqToHom_map, Category.assoc, eqToHom_trans_assoc] at hPreEq
    have hclean := congrArg (fun φ ↦
      eqToHom ((mapHomotopyCategory_obj_mk preI _).trans
        (congrArg HomotopyCategory.mk (hvPre (relativeSingularBasisPresheaf_kan realQStarP)))).symm ≫
      φ ≫
      eqToHom ((mapHomotopyCategory_obj_mk preI _).trans
        (congrArg HomotopyCategory.mk (hvPre (relativeSingularBasisPresheaf_kan E.val))))) hPreEq
    simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id] using hclean
  constructor
  · intro g₁ g₂ hEq
    obtain ⟨f₁, rfl⟩ := hLeft_surj g₁
    obtain ⟨f₂, rfl⟩ := hLeft_surj g₂
    obtain ⟨c₁, hc₁⟩ := hMap_π₀_bij.2 (mapπ₀ (compAdjMappingSpaceIso i_top P E.val).hom
      (π₀.mk ((ForgetEnrichment.homTo SSet.{u} f₁).app (op ⦋0⦌) PUnit.unit)))
    obtain ⟨c₂, hc₂⟩ := hMap_π₀_bij.2 (mapπ₀ (compAdjMappingSpaceIso i_top P E.val).hom
      (π₀.mk ((ForgetEnrichment.homTo SSet.{u} f₂).app (op ⦋0⦌) PUnit.unit)))
    obtain ⟨a₁, ha₁⟩ := simplicialHomClassFunctor_map_surjective
      (ForgetEnrichment.of SSet.{u} P_fibBif) (ForgetEnrichment.of SSet.{u} Q_EBif) c₁
    obtain ⟨a₂, ha₂⟩ := simplicialHomClassFunctor_map_surjective
      (ForgetEnrichment.of SSet.{u} P_fibBif) (ForgetEnrichment.of SSet.{u} Q_EBif) c₂
    rw [← ha₁] at hc₁
    rw [← ha₂] at hc₂
    have heq₁ := hComm f₁ a₁ hc₁
    have heq₂ := hComm f₂ a₂ hc₂
    dsimp only at hEq
    rw [heq₁, heq₂] at hEq
    have ha_eq := (hRight_eq_iff a₁ a₂).1 hEq
    have hf_eq := hAdj_π₀_bij.1 (hc₁.symm.trans ((congrArg _ ha_eq).trans hc₂))
    exact (hLeft_eq_iff f₁ f₂).2 hf_eq
  · intro h
    obtain ⟨a, rfl⟩ := hRight_surj h
    obtain ⟨cf, hcf⟩ := hAdj_π₀_bij.2
      (mapπ₀ (simplicialPresheafMappingPrecomp Q_E i_P ≫ simplicialPresheafMappingPostcomp P p_E)
        (π₀.mk ((ForgetEnrichment.homTo SSet.{u} a).app (op ⦋0⦌) PUnit.unit)))
    obtain ⟨f, hf⟩ := simplicialHomClassFunctor_map_surjective
      (ForgetEnrichment.of SSet.{u} realQStarPBif) (ForgetEnrichment.of SSet.{u} E) cf
    rw [← hf] at hcf
    exact ⟨leftMap f, hComm f a hcf.symm⟩

/-- **Universal-arrow characterization of `closedPullbackSheafEdge`** for arbitrary `H ∈ Shv(ULift Y)`. -/
private theorem isUniversal_closedPullbackSheafEdge {Y : Set X} (hY : IsClosed Y)
    (P : (paracompactOpens X)ᵒᵖ ⥤ SSet.{u})
    [hPcof : letI := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ; IsCofibrant P]
    (hPunit : letI := spacesOverBaseEnrichedOrdinaryCategory X
      letI := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens X)
      ∀ U : (paracompactOpens X)ᵒᵖ,
        simplicialGeometricWeakEquivalences
          (((relativeRealizationAdjunction X (paracompactOpens X)).unit.app P).app U))
    (H : (sheavesOfSpace (ULift.{u + 1} (TopCat.of Y)) spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    Function.Bijective (fun g : HomotopyCategory.mk
        (closedPullbackRelativeSingularSheaf hY
          ((relativeRealizationFunctor X (paracompactOpens X)).obj P)) ⟶
        HomotopyCategory.mk H ↦
      homMk (closedPullbackSheafEdge hY ((relativeRealizationFunctor X (paracompactOpens X)).obj P)) ≫
        (mapHomotopyCategory (sheafDirectImage
          (uliftContinuousMap.{u, u + 1} (⟨Subtype.val, continuous_subtype_val⟩ : C(TopCat.of Y, X)))
          spaces.{u})).map g) := by
  let : ParacompactSpace (TopCat.of Y) := hY.isClosedEmbedding_subtypeVal.paracompactSpace
  let i : C(ULift.{u + 1} (TopCat.of Y), ULift.{u + 1} X) :=
    uliftContinuousMap.{u, u + 1} (⟨Subtype.val, continuous_subtype_val⟩ : C(TopCat.of Y, X))
  let q_X := (relativeRealizationFunctor X (paracompactOpens X)).obj P
  let B_Y := paracompactOpens (TopCat.of Y)
  let := spacesOverBaseEnrichedOrdinaryCategory (TopCat.of Y)
  let := spacesOverBaseModelCategory (TopCat.of Y) B_Y
  let := forgetEnrichmentModelCategory (Over (TopCat.of Y))
  have hEqY := (isCategoricalEquivalence_singSheafFunctor_of_paracompact
    (TopCat.of Y)).isEquivalence_mapHomotopyCategory
  obtain ⟨vE, ⟨eH⟩⟩ := hEqY.essSurj.mem_essImage (HomotopyCategory.mk H)
  induction vE using HomotopyCategory.rec with
  | mk vE =>
    let E : BifibrantCategory (Over (TopCat.of Y)) :=
      ForgetEnrichment.to SSet.{u} (simplicialNerveVertexEquiv _ vE)
    have hSingEq : (sheafToBasisPresheaf (TopCat.of Y)).app (op ⦋0⦌)
        ((singSheafFunctor (TopCat.of Y)).app (op ⦋0⦌) vE) =
        (sheafToBasisPresheaf (TopCat.of Y)).app (op ⦋0⦌)
          (relativeSingularSheaf (X := TopCat.of Y) E.val) := by
      rw [sheafToBasisPresheaf_relativeSingularSheaf (X := TopCat.of Y)]
      have hvE : vE = (simplicialNerveVertexEquiv _).symm (ForgetEnrichment.of SSet.{u} E) :=
        (Equiv.symm_apply_apply _ vE).symm
      change ((paracompactNerveReindexIso (TopCat.of Y)).inv.app (op ⦋0⦌)
        (((paracompactBasisSheaves (TopCat.of Y)).ι.app (op ⦋0⦌)
          ((singSheafFunctor (TopCat.of Y) ≫ paracompactSheafBasisRestriction (TopCat.of Y)).app
            (op ⦋0⦌) vE)))) = _
      rw [singSheafFunctor_comp_restriction]
      have hcancel : ∀ x, (paracompactNerveReindexIso (TopCat.of Y)).inv.app (op ⦋0⦌)
          ((paracompactNerveReindex (TopCat.of Y)).app (op ⦋0⦌) x) = x := fun x ↦ by
        change ((paracompactNerveReindexIso (TopCat.of Y)).hom ≫
          (paracompactNerveReindexIso (TopCat.of Y)).inv).app (op ⦋0⦌) x = x
        rw [Iso.hom_inv_id]; rfl
      change (paracompactNerveReindexIso (TopCat.of Y)).inv.app (op ⦋0⦌)
        ((paracompactNerveReindex (TopCat.of Y)).app (op ⦋0⦌)
          ((singPresheafFunctor (TopCat.of Y) B_Y).app (op ⦋0⦌) vE)) = _
      rw [hcancel, hvE]
      apply (functionSpaceVertexEquiv _ spaces.{u}).symm.injective
      rw [Equiv.symm_apply_apply]
      exact (relativeSingularBivariateData (TopCat.of Y) B_Y).toFunSpaces_vertex E
    have hffY := sheafToBasisPresheaf_fullyFaithful (TopCat.of Y)
    have : (mapHomotopyCategory (sheafToBasisPresheaf (TopCat.of Y))).Full := hffY.1
    have : (mapHomotopyCategory (sheafToBasisPresheaf (TopCat.of Y))).Faithful := hffY.2
    let eSing : HomotopyCategory.mk ((singSheafFunctor (TopCat.of Y)).app (op ⦋0⦌) vE) ≅
        HomotopyCategory.mk (relativeSingularSheaf (X := TopCat.of Y) E.val) :=
      Functor.preimageIso (mapHomotopyCategory (sheafToBasisPresheaf (TopCat.of Y)))
        (eqToIso (congrArg HomotopyCategory.mk hSingEq))
    let e : HomotopyCategory.mk (relativeSingularSheaf (X := TopCat.of Y) E.val) ≅
        HomotopyCategory.mk H := eSing.symm ≪≫ eH
    have hbij := isUniversal_closedPullbackSheafEdge_bifibrant hY P hPunit E
    have hcomp_eq : (fun g : HomotopyCategory.mk (closedPullbackRelativeSingularSheaf hY q_X) ⟶
          HomotopyCategory.mk H ↦
        homMk (closedPullbackSheafEdge hY q_X) ≫
          (mapHomotopyCategory (sheafDirectImage i spaces.{u})).map g) =
        (fun ψ ↦ ψ ≫ (mapHomotopyCategory (sheafDirectImage i spaces.{u})).map e.hom) ∘
        (fun g : HomotopyCategory.mk (closedPullbackRelativeSingularSheaf hY q_X) ⟶
            HomotopyCategory.mk (relativeSingularSheaf (X := TopCat.of Y) E.val) ↦
          homMk (closedPullbackSheafEdge hY q_X) ≫
            (mapHomotopyCategory (sheafDirectImage i spaces.{u})).map g) ∘
        (fun g ↦ g ≫ e.inv) := by
      funext g
      dsimp only [Function.comp_apply]
      rw [Category.assoc, ← Functor.map_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [hcomp_eq]
    refine Function.Bijective.comp ?_ (Function.Bijective.comp hbij ?_)
    · exact ⟨fun a b h ↦ by simpa using congrArg (· ≫ (mapHomotopyCategory _).map e.inv) h,
        fun b ↦ ⟨b ≫ (mapHomotopyCategory _).map e.inv, by
          dsimp only
          rw [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id,
            CategoryTheory.Functor.map_id, Category.comp_id]⟩⟩
    · exact ⟨fun a b h ↦ by simpa using congrArg (· ≫ e.hom) h,
        fun b ↦ ⟨b ≫ e.hom, by simp⟩⟩

end UniversalClosedPullback

/-! ### Section 4: Cellular presentation of arbitrary sheaves and unconditional HTT Corollary 7.1.5.5 -/

section Corollary7155Unconditional

variable {X : TopCat.{u}} [T2Space X] [ParacompactSpace X]

set_option maxHeartbeats 1200000 in
/-- Every sheaf `F ∈ Shv(ULift X)` on a paracompact Hausdorff space `X` admits ordered-simplex
support data `D : OrderedSupportData (paracompactOpens X) V` whose presheaf `D.presheaf` is
projectively cofibrant, whose relative-realization unit `D.presheaf ⟶ Sing_X(|D.presheaf|_X)` is
a pointwise weak equivalence, and whose relative singular sheaf `relativeSingularSheaf D.obj` is
equivalent to `F` in `Shv(ULift X)`. -/
private theorem exists_orderedSupportData_of_sheaf
    (F : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    ∃ (V : Type u) (_ : LinearOrder V) (D : OrderedSupportData (paracompactOpens X) V),
      (letI := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ; IsCofibrant D.presheaf) ∧
      (letI := spacesOverBaseEnrichedOrdinaryCategory X
       letI := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens X)
       ∀ U : (paracompactOpens X)ᵒᵖ,
         simplicialGeometricWeakEquivalences
           (((relativeRealizationAdjunction X (paracompactOpens X)).unit.app D.presheaf).app U)) ∧
      Nonempty (HomotopyCategory.mk (relativeSingularSheaf D.obj) ≅ HomotopyCategory.mk F) := by
  classical
  let B := paracompactOpens X
  let : SemilatticeInf B := basisOpensSemilatticeInf (intersection_mem_paracompactOpens X)
  let : OrderBot B :=
    { bot := ⟨⊥, isOpen_empty, fun _ ↦ ∅, fun _ ↦ isClosed_empty, (Set.iUnion_const ∅).symm⟩
      bot_le := fun _ _ h ↦ h.elim }
  let : OrderTop B :=
    { top := ⟨⊤, univ_mem_paracompactOpenBasis⟩
      le_top := fun _ _ _ ↦ trivial }
  -- Step 1: Present `F` by a strict Kan sheaf `G_B` on `B = paracompactOpens X`.
  obtain ⟨G, hG, hs, ⟨iF⟩⟩ := exists_strictSheaf_iso F
  let G_B : Bᵒᵖ ⥤ SSet.{u} := posetSubIncl (fun V : Opens X ↦ V ∈ B) ⋙ G
  have hG_B : ∀ V, (G_B.obj V).KanComplex := fun V ↦ hG _
  have hG_B_diag : strictPresheafDiagram (liftedParacompactOpensIso X) G_B hG_B =
      basisInclusion (liftedParacompactOpens X) ≫ strictPresheafDiagramOfSpace G hG := by
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro a; rfl
  have hinf_lifted : ∀ V ∈ liftedParacompactOpens X, ∀ W ∈ liftedParacompactOpens X,
      V ⊓ W ∈ liftedParacompactOpens X := by
    intro V hV W hW
    change (Homeomorph.ulift.opensCongr (V ⊓ W) : Set X) ∈ paracompactOpenBasis X
    rw [map_inf]
    have := intersection_mem_paracompactOpens X ({⟨Homeomorph.ulift.opensCongr V, hV⟩,
      ⟨Homeomorph.ulift.opensCongr W, hW⟩} : Finset (paracompactOpens X))
    simpa [RealizedCoveringNerve.intersection] using this
  have hG_B_sheaf : IsSimplicialPresheafSheaf (basisOpensCover (B := B)) G_B := by
    rw [isSimplicialPresheafSheaf_iff_isLimitDiagram_posetCone (liftedParacompactOpensIso X)
      (basisOpensCover (B := B)) G_B hG_B]
    intro U S hS hU hcov
    let S' : Set (Opens (ULift.{u + 1} X)) := {W | ∃ V ∈ S, W ≤ V.1}
    have hS'_cov : IsCoveringSieve U.1 S' := by
      refine ⟨fun W₁ W₂ hle ⟨V, hV, hW⟩ ↦ ⟨V, hV, hle.trans hW⟩,
        fun W ⟨V, hV, hW⟩ ↦ hW.trans (hU V hV), fun x hx ↦ ?_⟩
      obtain ⟨V₀, hV₀, hxV₀⟩ := hcov ⟨x.down, hx⟩
      let V : liftedParacompactOpens X := (liftedParacompactOpensIso X).symm V₀
      exact Set.mem_iUnion₂.2 ⟨V.1, ⟨V, hV₀, le_rfl⟩, by
        change x.down ∈ Homeomorph.ulift.opensCongr V.1
        have : Homeomorph.ulift.opensCongr V.1 = V₀.1 :=
          congrArg Subtype.val ((liftedParacompactOpensIso X).apply_symm_apply V₀)
        rw [this]; exact hxV₀⟩
    have hlim' : IsLimitDiagram (posetCone (· ∈ S') U.1 ≫ strictPresheafDiagramOfSpace G hG) :=
      hs U.1 S' hS'_cov
    let subS : Set (Opens (ULift.{u + 1} X)) :=
      {W | ∃ hW : W ∈ liftedParacompactOpens X, ⟨W, hW⟩ ∈ S}
    have hlim_sub : IsLimitDiagram (posetCone (· ∈ subS) U.1 ≫ strictPresheafDiagramOfSpace G hG) :=
      (isLimitDiagram_posetCone_iff_of_subset (strictPresheafDiagramOfSpace G hG)
        (Q₁ := (· ∈ S'))
        (fun W _ ⟨hW, hWS⟩ ↦ ⟨⟨W, hW⟩, hWS, le_rfl⟩)
        (fun W _ ⟨V, hVS, hWV⟩ ↦ ⟨⟨V.1, hU V hVS, ⟨V.2, hVS⟩, hWV⟩,
          .inr fun W₁ h₁ W₂ h₂ ↦ by
            obtain ⟨hW₁B, hW₁S⟩ := h₁.2.1
            obtain ⟨hW₂B, hW₂S⟩ := h₂.2.1
            refine ⟨W₁ ⊓ W₂, ⟨inf_le_left.trans h₁.1, ⟨hinf_lifted W₁ hW₁B W₂ hW₂B,
              hS (show W₁ ⊓ W₂ ≤ W₁ from inf_le_left) hW₁S⟩, le_inf h₁.2.2 h₂.2.2⟩,
              inf_le_left, inf_le_right⟩⟩)).2 hlim'
    let eSub : nerve (posetSubBelow (· ∈ S) U)ᵒᵖ ≅ nerve (posetSubBelow (· ∈ subS) U.1)ᵒᵖ :=
      { hom := nerveMap
          { obj := fun W ↦ op ⟨W.unop.1.1, W.unop.2.1, W.unop.1.2, W.unop.2.2⟩
            map := fun f ↦ (homOfLE (leOfHom f.unop)).op }
        inv := nerveMap
          { obj := fun W ↦ op ⟨⟨W.unop.1, W.unop.2.2.1⟩, W.unop.2.1, W.unop.2.2.2⟩
            map := fun f ↦ (homOfLE (leOfHom f.unop)).op }
        hom_inv_id := by
          apply nerve_thin_hom_ext; intro _
          exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
        inv_hom_id := by
          apply nerve_thin_hom_ext; intro _
          exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _) }
    have hConeEq : (simplicialJoinBifunctor.map
          ((𝟙 (Δ[0] : SSet.{u + 1}), eSub.hom) :
            ((Δ[0] : SSet.{u + 1}), nerve (posetSubBelow (· ∈ S) U)ᵒᵖ) ⟶
            ((Δ[0] : SSet.{u + 1}), nerve (posetSubBelow (· ∈ subS) U.1)ᵒᵖ)) :
          simplicialJoin _ _ ⟶ simplicialJoin _ _) ≫
          posetCone (· ∈ subS) U.1 =
        posetCone (· ∈ S) U ≫ basisInclusion (liftedParacompactOpens X) := by
      apply nerve_join_hom_ext
      · intro y
        rw [← Category.assoc, joinInl_map, Category.id_comp, posetCone_inl, ← Category.assoc,
          posetCone_inl, SSet.const_comp]; rfl
      · intro y
        rw [← Category.assoc, joinInr_map, Category.assoc, posetCone_inr, ← Category.assoc,
          posetCone_inr]; rfl
    have hConeF : simplicialJoinBifunctor.map
          ((𝟙 (Δ[0] : SSet.{u + 1}), eSub.hom) :
            ((Δ[0] : SSet.{u + 1}), nerve (posetSubBelow (· ∈ S) U)ᵒᵖ) ⟶
            ((Δ[0] : SSet.{u + 1}), nerve (posetSubBelow (· ∈ subS) U.1)ᵒᵖ)) ≫
          (posetCone (· ∈ subS) U.1 ≫ strictPresheafDiagramOfSpace G hG) =
        posetCone (· ∈ S) U ≫ strictPresheafDiagram (liftedParacompactOpensIso X) G_B hG_B := by
      rw [hG_B_diag]
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hConeEq).trans (Category.assoc _ _ _))
    exact Eq.mp (congrArg IsLimitDiagram hConeF)
      ((isLimitDiagram_restrict_iff_of_op_cofinal
        (isCofinal_of_isIso (SSet.opFunctor.mapIso eSub).hom) _).1 hlim_sub)
  have hG_B_hs : RelativeSingularSheafification.IsHomotopySheaf (basisOpensCover (B := B)) G_B :=
    (RelativeSingularSheafification.isHomotopySheaf_iff_of_kanValues _ G_B hG_B).2 hG_B_sheaf
  have hBot : IsWeaklyContractible (G_B.obj (op ⊥)) := by
    let botL : liftedParacompactOpens X := (liftedParacompactOpensIso X).symm ⊥
    have hlim_bot : IsLimitDiagram (posetCone (· ∈ (∅ : Set (liftedParacompactOpens X))) botL ≫
        strictPresheafDiagram (liftedParacompactOpensIso X) G_B hG_B) :=
      (isSimplicialPresheafSheaf_iff_isLimitDiagram_posetCone (liftedParacompactOpensIso X)
        (basisOpensCover (B := B)) G_B hG_B).1 hG_B_sheaf botL ∅ (fun _ _ _ h ↦ h.elim)
        (fun _ h ↦ h.elim) (fun x ↦ x.2.elim)
    have : IsEmpty (posetSubBelow (· ∈ (∅ : Set (liftedParacompactOpens X))) botL) :=
      ⟨fun x ↦ x.2.2⟩
    have hfin : IsFinal spaces.{u} (spaces.ofKan ((strictKanDiagram G_B hG_B).obj (op ⊥))) := by
      have h := (isFinal_iff_isLimitDiagram_posetCone_empty
        (· ∈ (∅ : Set (liftedParacompactOpens X)))
        (strictPresheafDiagram (liftedParacompactOpensIso X) G_B hG_B) botL).2 hlim_bot
      have hv : (strictPresheafDiagram (liftedParacompactOpensIso X) G_B hG_B).app (op ⦋0⦌)
          (posetOpVertex botL) = spaces.ofKan ((strictKanDiagram G_B hG_B).obj (op ⊥)) := by
        rw [strictPresheafDiagram_vertex]
        simp [botL]
      rwa [hv] at h
    obtain ⟨htermA⟩ := (SimplicialMap.isHFinal_of_isFinal hfin).isTerminal_homotopyCategory
    obtain ⟨htermB⟩ :=
      (SimplicialMap.isHFinal_of_isFinal isFinal_onePointSpace.{u}).isTerminal_homotopyCategory
    let e := htermA.uniqueUpToIso htermB
    let p : (strictKanDiagram G_B hG_B).obj (op ⊥) ⟶ onePointSpace.{u} :=
      ObjectProperty.homMk
        { app := fun _ ↦ TypeCat.ofHom fun _ ↦ PUnit.unit
          naturality := fun _ _ _ ↦ rfl }
    have hp : homMk (spacesEdgeOfHom p) = e.hom := htermB.hom_ext _ _
    have hIso : IsIso (homMk (spacesEdgeOfHom p)) := hp ▸ e.isIso_hom
    have hweq : simplicialGeometricWeakEquivalences p.hom :=
      (LocalModelStructure.isIso_homMk_spacesEdgeOfHom_iff p).1 hIso
    have hIso0 : (Δ[0] : SSet.{u}) ≅ onePointSpace.{u}.obj :=
      { hom := { app := fun _ ↦ TypeCat.ofHom fun _ ↦ PUnit.unit, naturality := fun _ _ _ ↦ rfl }
        inv :=
          { app := fun _ ↦ TypeCat.ofHom fun _ ↦
              SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk (OrderHom.const _ (0 : Fin 1)))
            naturality := fun _ _ _ ↦ by
              apply ConcreteCategory.hom_ext
              intro _
              apply SSet.stdSimplex.objEquiv.injective
              apply SimplexCategory.Hom.ext
              ext x
              exact Fin.val_eq_of_eq (Subsingleton.elim (α := Fin 1) _ _) }
        hom_inv_id := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
        inv_hom_id := by ext _ _; rfl }
    have hWC0 : IsWeaklyContractible (Δ[0] : SSet.{u}) :=
      (isWeaklyContractible_iff_isIso_toKanHomotopyCategory_map (Δ[0] : SSet.{u})).2 (by
        rw [SSet.stdSimplex.isTerminalObj₀.hom_ext (SSet.stdSimplex.isTerminalObj₀.from Δ[0])
          (𝟙 (Δ[0] : SSet.{u}))]
        infer_instance)
    exact (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences hweq).2
      ((isWeaklyContractible_iff_of_iso hIso0).1 hWC0)
  -- Step 2: Apply HTT Lemma 7.1.4.1 to `G_B`, extract `D = OrderedSupportData.ofCellularModel M`.
  obtain ⟨M, _⟩ := exists_cellularOrderedSimplexModel_of_orderTop G_B hBot
  let D : OrderedSupportData B M.V := OrderedSupportData.ofCellularModel M
  let eD : M.F' ≅ D.presheaf := OrderedSupportData.presheafIsoOfCellularModel M
  let := kanQuillenModelCategory.{u}
  let := projectiveKanQuillenModelCategory Bᵒᵖ
  have hDcof : IsCofibrant D.presheaf := by
    have : IsCofibrant M.F' := M.isCofibrant
    have : Cofibration eD.hom := (cofibration_iff _).2 ((cofibrations _).of_isIso eD.hom)
    exact isCofibrant_of_cofibration eD.hom
  -- Step 3: `D.presheaf` is a homotopy sheaf on `B`, so HTT Lemma 7.1.4.2 applies!
  have hMF''_hs : RelativeSingularSheafification.IsHomotopySheaf (basisOpensCover (B := B)) M.F'' :=
    (RelativeSingularSheafification.isHomotopySheaf_iff_of_weakEquivalence _ M.toF (fun W ↦
      (weakEquivalence_iff _).1 ((diagramWeakEquivalences_iff _).1 M.weakEquiv_toF W))).2 hG_B_hs
  have hMF'_hs : RelativeSingularSheafification.IsHomotopySheaf (basisOpensCover (B := B)) M.F' :=
    (RelativeSingularSheafification.isHomotopySheaf_iff_of_weakEquivalence _ M.toF' (fun W ↦
      (weakEquivalence_iff _).1 ((diagramWeakEquivalences_iff _).1 M.weakEquiv_toF' W))).1 hMF''_hs
  have hD_hs : RelativeSingularSheafification.IsHomotopySheaf (basisOpensCover (B := B)) D.presheaf :=
    (RelativeSingularSheafification.isHomotopySheaf_iff_of_weakEquivalence _ eD.hom (fun W ↦
      simplicialGeometricWeakEquivalences.of_isIso (eD.hom.app W))).1 hMF'_hs
  have hD_unit_weq :
      letI := spacesOverBaseEnrichedOrdinaryCategory X
      letI := simplicialPresheafEnrichedOrdinaryCategory B
      WeakEquivalence ((relativeRealizationAdjunction X B).unit.app D.presheaf) :=
    RelativeSingularSheafification.isWeakEquivalence_relativeRealization_unit_of_isHomotopySheaf_paracompactOpens
      D.presheaf hD_hs
  have hD_unit :
      letI := spacesOverBaseEnrichedOrdinaryCategory X
      letI := simplicialPresheafEnrichedOrdinaryCategory B
      ∀ U : Bᵒᵖ, simplicialGeometricWeakEquivalences
        (((relativeRealizationAdjunction X B).unit.app D.presheaf).app U) := by
    let := spacesOverBaseEnrichedOrdinaryCategory X
    let := simplicialPresheafEnrichedOrdinaryCategory B
    have h := (weakEquivalence_iff _).1 hD_unit_weq
    rwa [projectiveKanQuillenModelCategory_geometricWeakEquivalences] at h
  -- Step 4: Chain the basis-diagram homotopy `G_B ~ Sing_X(|D.presheaf|_X)`.
  let SD : Bᵒᵖ ⥤ SSet.{u} := D.presheaf ⋙ SSet.toTop ⋙ TopCat.toSSet
  let SF'' : Bᵒᵖ ⥤ SSet.{u} := M.F'' ⋙ SSet.toTop ⋙ TopCat.toSSet
  let SG : Bᵒᵖ ⥤ SSet.{u} := G_B ⋙ SSet.toTop ⋙ TopCat.toSSet
  let SgD : Bᵒᵖ ⥤ SSet.{u} := relativeSingularBasisPresheaf B D.obj
  let SSgD : Bᵒᵖ ⥤ SSet.{u} := SgD ⋙ SSet.toTop ⋙ TopCat.toSSet
  have hSD_kan : ∀ V, (SD.obj V).KanComplex := fun _ ↦ singularSet_kanComplex _
  have hSF''_kan : ∀ V, (SF''.obj V).KanComplex := fun _ ↦ singularSet_kanComplex _
  have hSG_kan : ∀ V, (SG.obj V).KanComplex := fun _ ↦ singularSet_kanComplex _
  have hSgD_kan : ∀ V, (SgD.obj V).KanComplex := relativeSingularBasisPresheaf_kan D.obj
  have hSSgD_kan : ∀ V, (SSgD.obj V).KanComplex := fun _ ↦ singularSet_kanComplex _
  let u_G : G_B ⟶ SG := Functor.whiskerLeft G_B sSetTopAdj.unit
  let w₁ : SF'' ⟶ SG := Functor.whiskerRight M.toF (SSet.toTop ⋙ TopCat.toSSet)
  let w₂ : SF'' ⟶ SD := Functor.whiskerRight (M.toF' ≫ eD.hom) (SSet.toTop ⋙ TopCat.toSSet)
  let w₃ : SD ⟶ SSgD :=
    letI := spacesOverBaseEnrichedOrdinaryCategory X
    letI := simplicialPresheafEnrichedOrdinaryCategory B
    Functor.whiskerRight ((relativeRealizationAdjunction X B).unit.app D.presheaf)
      (SSet.toTop ⋙ TopCat.toSSet)
  let u_SgD : SgD ⟶ SSgD := Functor.whiskerLeft SgD sSetTopAdj.unit
  have ha1 := RelativeSingularNotHypercomplete.areHomotopic_strictPresheafDiagram_of_weakEquiv
    (liftedParacompactOpensIso X) hG_B hSG_kan u_G (fun V ↦ simplicialGeometricWeakEquivalences_unit _)
  have ha2 := RelativeSingularNotHypercomplete.areHomotopic_strictPresheafDiagram_of_weakEquiv
    (liftedParacompactOpensIso X) hSF''_kan hSG_kan w₁ (fun V ↦ by
      have hw : simplicialGeometricWeakEquivalences (M.toF.app V) :=
        (weakEquivalence_iff _).1 ((diagramWeakEquivalences_iff _).1 M.weakEquiv_toF V)
      exact (singular_map_weakEquivalence_iff _).2 hw)
  have ha3 := RelativeSingularNotHypercomplete.areHomotopic_strictPresheafDiagram_of_weakEquiv
    (liftedParacompactOpensIso X) hSF''_kan hSD_kan w₂ (fun V ↦ by
      have hw1 : simplicialGeometricWeakEquivalences (M.toF'.app V) :=
        (weakEquivalence_iff _).1 ((diagramWeakEquivalences_iff _).1 M.weakEquiv_toF' V)
      have hw2 : simplicialGeometricWeakEquivalences (eD.hom.app V) :=
        simplicialGeometricWeakEquivalences.of_isIso _
      exact (singular_map_weakEquivalence_iff _).2
        (simplicialGeometricWeakEquivalences.comp_mem _ _ hw1 hw2))
  have ha4 := RelativeSingularNotHypercomplete.areHomotopic_strictPresheafDiagram_of_weakEquiv
    (liftedParacompactOpensIso X) hSD_kan hSSgD_kan w₃ (fun V ↦
      (singular_map_weakEquivalence_iff _).2 (hD_unit V))
  have ha5 := RelativeSingularNotHypercomplete.areHomotopic_strictPresheafDiagram_of_weakEquiv
    (liftedParacompactOpensIso X) hSgD_kan hSSgD_kan u_SgD
    (fun V ↦ simplicialGeometricWeakEquivalences_unit _)
  have hchain : AreHomotopic
      (basisInclusion (liftedParacompactOpens X) ≫ sheafDiagram (sheafOfDiagram _ hs))
      (basisInclusion (liftedParacompactOpens X) ≫ sheafDiagram (relativeSingularSheaf D.obj)) := by
    dsimp only [relativeSingularSheaf]
    rw [sheafDiagram_sheafOfDiagram, ← hG_B_diag, basisInclusion_comp_sheafDiagram_sheafOfBasis]
    exact ha1.trans (ha2.symm.trans (ha3.trans (ha4.trans ha5.symm)))
  obtain ⟨iB⟩ := RelativeSingularNotHypercomplete.nonempty_iso_of_areHomotopic_basis
    (isBasis_liftedParacompactOpens X) hinf_lifted hchain
  exact ⟨M.V, M.linearOrderV, D, hDcof, hD_unit, ⟨(iF ≪≫ iB).symm⟩⟩

set_option maxHeartbeats 1200000 in
/-- **Unconditional cellular pullback representation for any universal arrow `u : F ⟶ i_* G`.**
Let `X` be a paracompact Hausdorff space, `Y ⊆ X` a closed subset, `F ∈ Shv(ULift X)`,
`G ∈ Shv(ULift Y)`, and `u : F ⟶ i_* G` a morphism exhibiting `G` as `i^* F` (i.e., a universal
arrow from `F` to `i_*` in `Ho(Shv(X))`). Then `(F, G, u)` admits a
`CellularClosedPullbackRepresentation`. -/
theorem nonempty_cellularClosedPullbackRepresentation_of_universal
    {Y : Set X} (hY : IsClosed Y)
    (F : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (G : (sheavesOfSpace (ULift.{u + 1} (TopCat.of Y)) spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (u : SSet.Edge F
      ((sheafDirectImage
        (uliftContinuousMap.{u, u + 1} (⟨Subtype.val, continuous_subtype_val⟩ : C(TopCat.of Y, X)))
        spaces.{u}).app (op ⦋0⦌) G))
    (hu : ∀ H : (sheavesOfSpace (ULift.{u + 1} (TopCat.of Y)) spaces.{u} : SSet.{u + 1}) _⦋0⦌,
      Function.Bijective (fun g : HomotopyCategory.mk G ⟶ HomotopyCategory.mk H ↦
        homMk u ≫ (mapHomotopyCategory (sheafDirectImage
          (uliftContinuousMap.{u, u + 1}
            (⟨Subtype.val, continuous_subtype_val⟩ : C(TopCat.of Y, X)))
          spaces.{u})).map g)) :
    Nonempty (CellularClosedPullbackRepresentation hY F G u) := by
  let i : C(ULift.{u + 1} (TopCat.of Y), ULift.{u + 1} X) :=
    uliftContinuousMap.{u, u + 1} (⟨Subtype.val, continuous_subtype_val⟩ : C(TopCat.of Y, X))
  obtain ⟨V, _, D, hDcof, hDunit, ⟨eF⟩⟩ := exists_orderedSupportData_of_sheaf F
  obtain ⟨toF, htoF⟩ : ∃ e : Edge (relativeSingularSheaf D.obj) F, homMk e = eF.hom :=
    exists_edge_of_homotopyCategory_hom eF.hom
  let ρ := closedPullbackSheafEdge hY D.obj
  have hρ_univ := isUniversal_closedPullbackSheafEdge hY D.presheaf hDunit
  obtain ⟨g_hom, hg_hom⟩ := (hu (closedPullbackRelativeSingularSheaf hY D.obj)).2
    (eF.inv ≫ homMk ρ)
  dsimp only at hg_hom
  obtain ⟨fromIStarF, hfrom⟩ :
      ∃ e : Edge G (closedPullbackRelativeSingularSheaf hY D.obj), homMk e = g_hom :=
    exists_edge_of_homotopyCategory_hom g_hom
  obtain ⟨g_inv, hg_inv⟩ := (hρ_univ G).2 (eF.hom ≫ homMk u)
  dsimp only at hg_inv
  have hIsoG : IsIso (homMk fromIStarF) := by
    refine ⟨g_inv, ?_, ?_⟩
    · apply (hu G).1
      dsimp only
      rw [Functor.map_comp, ← Category.assoc, hfrom, hg_hom, Category.assoc]
      change eF.inv ≫ homMk (closedPullbackSheafEdge hY
          ((relativeRealizationFunctor X (paracompactOpens X)).obj D.presheaf)) ≫ _ = _
      rw [hg_inv, Iso.inv_hom_id_assoc]
      have hid : (mapHomotopyCategory (sheafDirectImage i spaces.{u})).map
          (𝟙 (HomotopyCategory.mk G)) = 𝟙 _ := CategoryTheory.Functor.map_id _ _
      rw [hid]
      exact (Category.comp_id _).symm
    · apply (hρ_univ (closedPullbackRelativeSingularSheaf hY D.obj)).1
      dsimp only
      rw [Functor.map_comp, ← Category.assoc, hg_inv, Category.assoc, hfrom, hg_hom,
        Iso.hom_inv_id_assoc]
      have hid : (mapHomotopyCategory (sheafDirectImage i spaces.{u})).map
          (𝟙 (HomotopyCategory.mk (closedPullbackRelativeSingularSheaf hY D.obj))) = 𝟙 _ :=
        CategoryTheory.Functor.map_id _ _
      rw [hid]
      exact (Category.comp_id _).symm
  have hIsoTop : IsIso (homMk (sheafValueMap fromIStarF ⊤)) :=
    isIso_homMk_of_edge_eq (fromIStarF.map (sheafEvaluation spaces.{u} ⊤))
      (sheafValueMap fromIStarF ⊤) rfl
      ((mapHomotopyCategory (sheafEvaluation spaces.{u} ⊤)).map_isIso (homMk fromIStarF))
  have hTri : homMk toF ≫ homMk u ≫
      (mapHomotopyCategory (sheafDirectImage i spaces.{u})).map (homMk fromIStarF) = homMk ρ := by
    rw [htoF, hfrom, hg_hom, Iso.hom_inv_id_assoc]
  refine ⟨⟨V, D, toF, fromIStarF, hIsoTop, fun U hU hYU hpre η ↦ ?_⟩⟩
  have hEv_obj (H : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
      (sheafEvaluation spaces.{u} U).app (op ⦋0⦌) H = sheafValue H U :=
    sheafEvaluation_app_vertex H U
  have hEv_hom {H₁ H₂ : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
      (f : Edge H₁ H₂) :
      (mapHomotopyCategory (sheafEvaluation spaces.{u} U)).map (homMk f) =
        eqToHom (congrArg HomotopyCategory.mk (hEv_obj H₁)) ≫
          homMk (sheafValueMap f U) ≫
          eqToHom (congrArg HomotopyCategory.mk (hEv_obj H₂)).symm := by
    have hkey : ∀ {x y x' y' : spaces.{u} _⦋0⦌} (hx : x = x') (hy : y = y') (e : Edge x y)
        (e' : Edge x' y'), e.edge = e'.edge →
        homMk e = eqToHom (congrArg HomotopyCategory.mk hx) ≫ homMk e' ≫
          eqToHom (congrArg HomotopyCategory.mk hy).symm := by
      rintro _ _ _ _ rfl rfl e e' he; obtain rfl := Edge.ext he; simp
    exact hkey (hEv_obj H₁) (hEv_obj H₂) (f.map (sheafEvaluation spaces.{u} U))
      (sheafValueMap f U) rfl
  have hDirEv : sheafDirectImage i spaces.{u} ≫ sheafEvaluation spaces.{u} U =
      sheafEvaluation spaces.{u} (preimageOpens i U) :=
    sheafDirectImage_sheafEvaluation i spaces.{u} U
  have hEqG : sheafValue ((sheafDirectImage i spaces.{u}).app (op ⦋0⦌) G) U = sheafValue G ⊤ := by
    rw [sheafValue_sheafDirectImage, hpre]
  have hEqY' : sheafValue ((sheafDirectImage i spaces.{u}).app (op ⦋0⦌)
      (closedPullbackRelativeSingularSheaf hY D.obj)) U =
      sheafValue (closedPullbackRelativeSingularSheaf hY D.obj) ⊤ := by
    rw [sheafValue_sheafDirectImage, hpre]
  have hDirEv_hom :
      eqToHom (congrArg HomotopyCategory.mk (hEv_obj ((sheafDirectImage i spaces.{u}).app
          (op ⦋0⦌) G))).symm ≫
        (mapHomotopyCategory (sheafEvaluation spaces.{u} U)).map
          ((mapHomotopyCategory (sheafDirectImage i spaces.{u})).map (homMk fromIStarF)) ≫
        eqToHom (congrArg HomotopyCategory.mk (hEv_obj ((sheafDirectImage i spaces.{u}).app
          (op ⦋0⦌) (closedPullbackRelativeSingularSheaf hY D.obj)))) =
      eqToHom (congrArg HomotopyCategory.mk hEqG) ≫
        homMk (sheafValueMap fromIStarF ⊤) ≫
        eqToHom (congrArg HomotopyCategory.mk hEqY').symm := by
    rw [mapHomotopyCategory_comp_map]
    have h1 : (fromIStarF.map (sheafDirectImage i spaces.{u} ≫ sheafEvaluation spaces.{u} U)).edge =
        (sheafValueMap fromIStarF ⊤).edge := by
      rw [Edge.map_edge, hDirEv, hpre]; rfl
    have hobj (H : (sheavesOfSpace (ULift.{u + 1} (TopCat.of Y)) spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
        (sheafDirectImage i spaces.{u} ≫ sheafEvaluation spaces.{u} U).app (op ⦋0⦌) H =
          sheafValue H ⊤ := by
      rw [hDirEv, hpre]; exact sheafEvaluation_app_vertex H ⊤
    have hkey : ∀ {x y x' y' : spaces.{u} _⦋0⦌} (hx : x = x') (hy : y = y') (e : Edge x y)
        (e' : Edge x' y'), e.edge = e'.edge →
        homMk e = eqToHom (congrArg HomotopyCategory.mk hx) ≫ homMk e' ≫
          eqToHom (congrArg HomotopyCategory.mk hy).symm := by
      rintro _ _ _ _ rfl rfl e e' he; obtain rfl := Edge.ext he; simp
    have h2 := hkey (hobj G) (hobj (closedPullbackRelativeSingularSheaf hY D.obj))
      (fromIStarF.map (sheafDirectImage i spaces.{u} ≫ sheafEvaluation spaces.{u} U))
      (sheafValueMap fromIStarF ⊤) h1
    change eqToHom _ ≫ homMk (fromIStarF.map (sheafDirectImage i spaces.{u} ≫
        sheafEvaluation spaces.{u} U)) ≫ eqToHom _ = _
    rw [h2]
    simp [Category.assoc]
  have hcast_π₀ : ∀ {a b : spaces.{u} _⦋0⦌} (hab : a = b) (x : (spaces.vertexEquiv a).obj _⦋0⦌),
      spacesπ₀.map (eqToHom (congrArg HomotopyCategory.mk hab)) (π₀.mk x) =
        π₀.mk ((eqToHom (congrArg (fun z ↦ (spaces.vertexEquiv z).obj) hab)).app (op ⦋0⦌) x) := by
    rintro a _ rfl x; simp
  have hEv_simp :
      homMk (sheafValueMap toF U) ≫ homMk (sheafValueMap u U) ≫
        eqToHom (congrArg HomotopyCategory.mk hEqG) ≫
        homMk (sheafValueMap fromIStarF ⊤) ≫
        eqToHom (congrArg HomotopyCategory.mk hEqY').symm =
      homMk (sheafValueMap ρ U) := by
    have h1 := congrArg (fun φ ↦ eqToHom (congrArg HomotopyCategory.mk (hEv_obj _)).symm ≫
      (mapHomotopyCategory (sheafEvaluation spaces.{u} U)).map φ ≫
      eqToHom (congrArg HomotopyCategory.mk (hEv_obj _))) hTri
    rw [Functor.map_comp, Functor.map_comp, hEv_hom toF, hEv_hom u, hEv_hom ρ] at h1
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp,
      Category.comp_id] at h1
    rw [← hDirEv_hom]
    simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp,
      Category.comp_id] using h1
  have hFinal := congrArg (fun φ ↦ spacesπ₀.map
    (φ ≫ eqToHom (congrArg HomotopyCategory.mk hEqY')) (π₀.mk η)) hEv_simp
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
    Functor.map_comp, ConcreteCategory.comp_apply] at hFinal
  rw [spacesπ₀_map_homMk (sheafValueMap toF U), mapπ₀_mk,
    spacesπ₀_map_homMk (sheafValueMap u U), mapπ₀_mk, hcast_π₀ hEqG,
    spacesπ₀_map_homMk (sheafValueMap fromIStarF ⊤), mapπ₀_mk,
    spacesπ₀_map_homMk (sheafValueMap ρ U), mapπ₀_mk, hcast_π₀ hEqY'] at hFinal
  exact (mapπ₀_mk _ _).trans (hFinal.trans (closedPullbackSheafEdge_π₀ hY D.obj U hU hYU hpre η))

/-- A chosen adjunction unit edge `F ⟶ i_* (i^* F)` for `sheafPullback i ⊣ sheafDirectImage i`. -/
def sheafPullbackUnitEdge {A B : Type (u + 1)} [TopologicalSpace A] [TopologicalSpace B]
    [Small.{u} A] [Small.{u} B] (p : C(A, B))
    (F : (sheavesOfSpace B spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    SSet.Edge F ((sheafDirectImage p spaces.{u}).app (op ⦋0⦌)
      ((sheafPullback p).app (op ⦋0⦌) F)) :=
  (exists_edge_of_homotopyCategory_hom
    ((IsQuasicategoryLeftAdjoint.nonempty_adjunction
      (sheafPullback_isLeftAdjoint p)).some.unit.app (HomotopyCategory.mk F))).choose

/-- `sheafPullbackUnitEdge p F` represents the adjunction unit of `sheafPullback p ⊣ sheafDirectImage p`. -/
theorem homMk_sheafPullbackUnitEdge {A B : Type (u + 1)} [TopologicalSpace A] [TopologicalSpace B]
    [Small.{u} A] [Small.{u} B] (p : C(A, B))
    (F : (sheavesOfSpace B spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    homMk (sheafPullbackUnitEdge p F) =
      (IsQuasicategoryLeftAdjoint.nonempty_adjunction
        (sheafPullback_isLeftAdjoint p)).some.unit.app (HomotopyCategory.mk F) :=
  (exists_edge_of_homotopyCategory_hom _).choose_spec

/-- Any adjunction unit `u : F ⟶ i_* (L F)` for a left adjoint `L ⊣ i_*` is a universal arrow in
`Ho(Shv(X))`. -/
theorem isUniversal_of_adjunctionUnit {A B : Type (u + 1)} [TopologicalSpace A] [TopologicalSpace B]
    (p : C(A, B))
    {L : (sheavesOfSpace B spaces.{u} : SSet.{u + 1}) ⟶
      (sheavesOfSpace A spaces.{u} : SSet.{u + 1})}
    (adj : mapHomotopyCategory L ⊣ mapHomotopyCategory (sheafDirectImage p spaces.{u}))
    (F : (sheavesOfSpace B spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (u : SSet.Edge F ((sheafDirectImage p spaces.{u}).app (op ⦋0⦌) (L.app (op ⦋0⦌) F)))
    (hu : homMk u = adj.unit.app (HomotopyCategory.mk F))
    (H : (sheavesOfSpace A spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    Function.Bijective (fun g : HomotopyCategory.mk (L.app (op ⦋0⦌) F) ⟶ HomotopyCategory.mk H ↦
      homMk u ≫ (mapHomotopyCategory (sheafDirectImage p spaces.{u})).map g) := by
  have heq : (fun g : HomotopyCategory.mk (L.app (op ⦋0⦌) F) ⟶ HomotopyCategory.mk H ↦
      homMk u ≫ (mapHomotopyCategory (sheafDirectImage p spaces.{u})).map g) =
      adj.homEquiv (HomotopyCategory.mk F) (HomotopyCategory.mk H) := by
    funext g
    rw [hu, adj.homEquiv_unit]
  rw [heq]
  exact (adj.homEquiv (HomotopyCategory.mk F) (HomotopyCategory.mk H)).bijective

/-- **HTT Corollary 7.1.5.5 (for any left adjoint `L ⊣ i_*`)**
([April 9, 2017, printed p. 707, PDF p. 725](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=725)):
Let `X` be a paracompact Hausdorff topological space, `Y ⊆ X` a closed subset with inclusion
`i : Y ↪ X`, `L : Shv(X) ⟶ Shv(Y)` any left adjoint to `i_*` with homotopy-category adjunction
`adj : L ⊣ i_*`, `F ∈ Shv(X)`, `u : F ⟶ i_* (L F)` an edge representing the adjunction unit, and
`η₀` a global section of `L F`. Then there exists an open subset `U ⊆ X` containing `Y` and a
section `η ∈ F(U)` whose image under the restriction map `F(U) ⟶ (L F)(U ∩ Y) = (L F)(Y)` lies in
the path component of `η₀`. -/
theorem exists_open_section_samePathComponent_of_isLeftAdjoint
    {Y : Set X} (hY : IsClosed Y)
    {L : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) ⟶
      (sheavesOfSpace (ULift.{u + 1} (TopCat.of Y)) spaces.{u} : SSet.{u + 1})}
    (adj : mapHomotopyCategory L ⊣ mapHomotopyCategory (sheafDirectImage
      (uliftContinuousMap.{u, u + 1} (⟨Subtype.val, continuous_subtype_val⟩ : C(TopCat.of Y, X)))
      spaces.{u}))
    (F : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (u : SSet.Edge F
      ((sheafDirectImage
        (uliftContinuousMap.{u, u + 1} (⟨Subtype.val, continuous_subtype_val⟩ : C(TopCat.of Y, X)))
        spaces.{u}).app (op ⦋0⦌) (L.app (op ⦋0⦌) F)))
    (hu : homMk u = adj.unit.app (HomotopyCategory.mk F))
    (η₀ : (sheafSections (L.app (op ⦋0⦌) F) ⊤) _⦋0⦌) :
    ∃ (U : Opens (ULift.{u + 1} X))
      (hpre : preimageOpens
        (uliftContinuousMap.{u, u + 1} (⟨Subtype.val, continuous_subtype_val⟩ : C(TopCat.of Y, X)))
        U = ⊤)
      (η : (sheafSections F U) _⦋0⦌),
      π₀.mk ((eqToHom (by
        rw [sheafSections, sheafValue_sheafDirectImage, hpre]) :
          sheafSections ((sheafDirectImage _ spaces.{u}).app (op ⦋0⦌) (L.app (op ⦋0⦌) F)) U ⟶
            sheafSections (L.app (op ⦋0⦌) F) ⊤).app (op ⦋0⦌)
        ((spacesHom (sheafValueMap u U)).hom.app (op ⦋0⦌) η)) = π₀.mk η₀ := by
  obtain ⟨R⟩ := nonempty_cellularClosedPullbackRepresentation_of_universal hY F (L.app (op ⦋0⦌) F) u
    (isUniversal_of_adjunctionUnit _ adj F u hu)
  exact exists_open_section_samePathComponent_of_cellularRepresentation hY R η₀

/-- **HTT Corollary 7.1.5.5**
([April 9, 2017, printed p. 707, PDF p. 725](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=725)):
Let `X` be a paracompact Hausdorff topological space, `Y ⊆ X` a closed subset with inclusion
`i : Y ↪ X`, `F ∈ Shv(X)`, and `η₀` a global section of `i^* F = (sheafPullback i) F`. Then there
exists an open subset `U ⊆ X` containing `Y` and a section `η ∈ F(U)` whose image under the
restriction map `F(U) ⟶ (i^* F)(U ∩ Y) = (i^* F)(Y)` (induced by `sheafPullbackUnitEdge i F`) lies
in the path component of `η₀`. -/
theorem exists_open_section_samePathComponent_sheafPullback
    {Y : Set X} (hY : IsClosed Y)
    (F : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (η₀ : (sheafSections ((sheafPullback
      (uliftContinuousMap.{u, u + 1} (⟨Subtype.val, continuous_subtype_val⟩ : C(TopCat.of Y, X)))).app
        (op ⦋0⦌) F) ⊤) _⦋0⦌) :
    let i := uliftContinuousMap.{u, u + 1}
      (⟨Subtype.val, continuous_subtype_val⟩ : C(TopCat.of Y, X))
    ∃ (U : Opens (ULift.{u + 1} X))
      (hpre : preimageOpens i U = ⊤)
      (η : (sheafSections F U) _⦋0⦌),
      π₀.mk ((eqToHom (by
        rw [sheafSections, sheafValue_sheafDirectImage, hpre]) :
          sheafSections ((sheafDirectImage i spaces.{u}).app (op ⦋0⦌)
              ((sheafPullback i).app (op ⦋0⦌) F)) U ⟶
            sheafSections ((sheafPullback i).app (op ⦋0⦌) F) ⊤).app (op ⦋0⦌)
        ((spacesHom (sheafValueMap (sheafPullbackUnitEdge i F) U)).hom.app (op ⦋0⦌) η)) =
      π₀.mk η₀ :=
  exists_open_section_samePathComponent_of_isLeftAdjoint hY
    (IsQuasicategoryLeftAdjoint.nonempty_adjunction (sheafPullback_isLeftAdjoint _)).some F
    (sheafPullbackUnitEdge _ F) (homMk_sheafPullbackUnitEdge _ F) η₀

end Corollary7155Unconditional

end

end HigherToposTheory
