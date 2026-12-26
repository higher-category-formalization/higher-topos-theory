module

public import HigherToposTheory.Chapter6.ConnectivityBaseChange
public import HigherToposTheory.Chapter6.GeometricMorphismComposition
import HigherToposTheory.Chapter6.SpacesUniversalColimits
public import HigherToposTheory.Chapter6.SmallUniversalColimits
import HigherToposTheory.Chapter1.SpacesComponents
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter5.QuasicategoryAdjunctionTransport
import HigherToposTheory.Chapter5.RightExact
import HigherToposTheory.Chapter7.SpacesPointClasses
import all HigherToposTheory.Chapter7.SkyscraperSheaves
import all HigherToposTheory.Chapter7.SpacesEffectiveEpimorphisms
import HigherToposTheory.Chapter5.PresheafLimitsColimits
import HigherToposTheory.Chapter6.GroupoidResolutionAugmentation
import HigherToposTheory.Chapter4.SpacesLimitExistence
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms
import HigherToposTheory.Chapter7.PresheafHomotopyDimension
import HigherToposTheory.Chapter2.LowKanTruncation
import all HigherToposTheory.Chapter5.DiagramsIntoTruncated
import HigherToposTheory.Chapter6.SlicePullbacks
import all HigherToposTheory.Chapter6.SubterminalPresheaves
import all HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import all HigherToposTheory.Chapter5.LocalizationUniversalProperty
import all HigherToposTheory.Chapter6.SlicePullbackSquares
import all HigherToposTheory.Chapter6.UniversalColimitsLocalization
import all HigherToposTheory.Chapter6.VanishingHomotopyTruncatedMaps
import all HigherToposTheory.Chapter7.ClosedSubtoposSubterminals

/-!
# Connectivity in an ∞-topos

Every ∞-topos has the exactness properties `ConnectivityAmbient`, so the comparison of connectivity
with diagonals and base change apply to it. The last property is the one that needs work: a morphism
`f` is an effective epimorphism as soon as precomposition with `f` is injective on homotopy classes
of maps to `0`-truncated objects. For diagrams of spaces this follows from the quotient of the set
of components of the target by the image of `f`, and it passes to left exact localizations.

On the way we show that small colimits of diagrams of spaces are universal and that effective
epimorphisms of such diagrams are detected pointwise.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint
  exists_edge_of_homotopyCategory_hom)
open HigherToposTheory.EquivalenceCylinderBoundaryReduction (IsEquivalenceCylinder)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory

noncomputable section

/-- A monomorphism can be cancelled in the homotopy category. -/
theorem IsTruncatedMorphism.homMk_cancel {C : SSet.{u}} [C.Quasicategory] {M b : C _⦋0⦌}
    {m : Edge M b} (hm : IsTruncatedMorphism (-1) m) {w : C _⦋0⦌}
    {φ ψ : HomotopyCategory.mk w ⟶ HomotopyCategory.mk M} (h : φ ≫ homMk m = ψ ≫ homMk m) :
    φ = ψ := by
  let : (simplicialOvercategory (SSet.const b : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨f, hf⟩ := exists_edge_of_homotopyCategory_hom (φ ≫ homMk m)
  obtain ⟨k, rfl⟩ := exists_sourceHom_eq (f := f) φ hf.symm
  obtain ⟨l, rfl⟩ := exists_sourceHom_eq (f := f) ψ (h.symm.trans hf.symm)
  rw [(subterminalHom_subsingleton
    ((isTruncatedMorphism_iff_isTruncatedObject_overcategory (-1) m).1 hm) _).elim k l]

private theorem isTruncatedMorphism_of_edge_eq {C : SSet.{u}} [C.Quasicategory] {k : ℤ}
    {a b a' b' : C _⦋0⦌} {f : Edge a b} {f' : Edge a' b'} (h : f.edge = f'.edge)
    (hf : IsTruncatedMorphism k f) :
    IsTruncatedMorphism k f' := by
  obtain rfl : a = a' := f.src_eq.symm.trans ((congrArg _ h).trans f'.src_eq)
  obtain rfl : b = b' := f.tgt_eq.symm.trans ((congrArg _ h).trans f'.tgt_eq)
  exact Edge.ext h ▸ hf

/-- The pullback of a point of a discrete object, with its behaviour under left exact functors. -/
private theorem exists_pullback_point {C : SSet.{u}} [C.Quasicategory]
    (hC : IsCartesianFibration (arrowEndpoint C 1)) {P T t : C _⦋0⦌} (χ : Edge P T) (τ : Edge t T)
    (ht : IsFinal C t) (hT : IsTruncatedObject 0 T) :
    ∃ (M : C _⦋0⦌) (m : Edge M P) (u : Edge M t), IsTruncatedMorphism (-1) m ∧
      homMk m ≫ homMk χ = homMk u ≫ homMk τ ∧
      (∀ (w : C _⦋0⦌) (φ : HomotopyCategory.mk w ⟶ HomotopyCategory.mk P)
        (ψ : HomotopyCategory.mk w ⟶ HomotopyCategory.mk t),
        φ ≫ homMk χ = ψ ≫ homMk τ → ∃ k, k ≫ homMk m = φ) ∧
      ∀ {D : SSet.{u}} [D.Quasicategory] (L : C ⟶ D), IsLeftExact L → ∀ (w : D _⦋0⦌)
        (φ : HomotopyCategory.mk w ⟶ HomotopyCategory.mk (L.app _ P))
        (ψ : HomotopyCategory.mk w ⟶ HomotopyCategory.mk (L.app _ t)),
        φ ≫ homMk (χ.map L) = ψ ≫ homMk (τ.map L) → ∃ k, k ≫ homMk (m.map L) = φ := by
  obtain ⟨S⟩ := nonempty_slicePullback hC χ
  let x := overcategoryVertex τ
  let s := S.objectSquare x
  have hx : (simplicialOvercategoryProjection (SSet.const T)).app (op ⦋0⦌) x = t :=
    simplicialOvercategoryProjection_overcategoryVertex τ
  let m := overVertexEdgeStruct P (S.functor.app (op ⦋0⦌) x)
  let u := (S.edge x).ofEq rfl hx
  have hm : SSet.yonedaEquiv.symm m.edge =
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ s :=
    S.yonedaEquiv_symm_overVertexEdgeStruct_functor x
  have hu : SSet.yonedaEquiv.symm u.edge =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ s :=
    (S.objectSquare_zero x).symm
  have hχ : SSet.yonedaEquiv.symm χ.edge =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ s :=
    (S.objectSquare_one x).symm
  have hτ : SSet.yonedaEquiv.symm τ.edge =
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ s := by
    rw [← S.yonedaEquiv_symm_overVertexEdgeStruct x, overVertexEdgeStruct_overcategoryVertex]
  refine ⟨_, m, u, ?_, homMk_comp_eq_of_square hm hu hχ hτ, fun w φ ψ h ↦ ?_,
    fun L hL w φ ψ h ↦ ?_⟩
  · let F := IntervalCorrespondence.intervalEdge x ≫ S.square
    have hF (i : Fin 2) :
        SSet.yonedaEquiv.symm
            (arrowVertexEdge (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i))).edge =
          lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ s := by
      rw [arrowVertexEdge_edge_of_eq F (stdSimplex.obj₀Equiv.symm i)
        ((SSet.yonedaEquiv_symm_zero _).trans (SSet.const_comp _ _).symm), Equiv.symm_apply_apply]
      rfl
    have key := ((isCartesianEdge_arrowTarget_iff_isLimitDiagram _).1
      (S.isCartesianEdge_square x)).isTruncatedMorphism_of_pullback (k := -1)
        (isTruncatedMorphism_of_edge_eq (SSet.yonedaEquiv.symm.injective (hτ.trans (hF 1).symm))
          (isTruncatedMorphism_neg_one_of_isFinal ht hT τ))
    exact isTruncatedMorphism_of_edge_eq
      (SSet.yonedaEquiv.symm.injective ((hF 0).trans hm.symm)) key
  · obtain ⟨k, hk, -⟩ := (S.isPullbackSquare_objectSquare x).exists_hom hm hu hχ hτ φ ψ h
    exact ⟨k, hk⟩
  · have hs : IsPullbackSquare (s ≫ L) := by
      have h := hL.isLimitDiagram_postcomp
        (inferInstance : (Λ[2, 2] : SSet.{u}).Finite) (S.isPullbackSquare_objectSquare x)
      rwa [Category.assoc] at h
    have aux {a b : C _⦋0⦌} {f : Edge a b} {g : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]}
        (h : SSet.yonedaEquiv.symm f.edge = g ≫ s) :
        SSet.yonedaEquiv.symm (f.map L).edge = g ≫ s ≫ L := by
      rw [← Category.assoc, ← h, SSet.yonedaEquiv_symm_comp]
      rfl
    obtain ⟨k, hk, -⟩ := hs.exists_hom (aux hm) (aux hu) (aux hχ) (aux hτ) φ ψ h
    exact ⟨k, hk⟩

/-! ### Discrete diagrams of spaces -/

/-- The diagram of discrete spaces given by a functor to sets. -/
private def setDiagram {K : SSet.{u + 1}} (Ψ : K.HomotopyCategory ⥤ Type u) :
    K ⟶ spaces.{u} :=
  nerveAdjunction.unit.app K ≫ discreteSpacesDiagram Ψ

private theorem setDiagram_edge {K : SSet.{u + 1}} (Ψ : K.HomotopyCategory ⥤ Type u)
    {x y : K _⦋0⦌} (e : Edge x y) :
    (e.map (setDiagram Ψ)).edge =
      (spacesEdgeOfHom (discreteKanFunctor.map (Ψ.map (homMk e)))).edge := by
  change discreteSpaces.app _ (((nerveAdjunction.unit.app K).app _ e.edge) ⋙ Ψ) = _
  rw [unit_edge]
  change (ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋1⦌)
    (((ComposableArrows.mk₁ (homMk e) : ComposableArrows _ 1) ⋙ Ψ) ⋙ discreteKanFunctor) =
      (ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋1⦌) _
  exact congrArg _ (ComposableArrows.ext₁ rfl rfl (by simp))

private theorem setDiagram_vertex {K : SSet.{u + 1}} (Ψ : K.HomotopyCategory ⥤ Type u)
    (x : K _⦋0⦌) : (setDiagram Ψ).app (op ⦋0⦌) x =
      spaces.ofKan (discreteKan (Ψ.obj (HomotopyCategory.mk x))) :=
  ((Edge.id x).map (setDiagram Ψ)).src_eq.symm.trans
    ((congrArg _ (setDiagram_edge Ψ (Edge.id x))).trans (Edge.src_eq _))

private theorem isTruncatedObject_setDiagram_vertex {K : SSet.{u + 1}}
    (Ψ : K.HomotopyCategory ⥤ Type u) (x : K _⦋0⦌) :
    IsTruncatedObject 0 ((setDiagram Ψ).app (op ⦋0⦌) x) := by
  rw [setDiagram_vertex]
  exact (isTruncatedObject_spaces_iff 0 _).2 (isHomotopyTruncated_zero_const _)

/-- **Maps from a diagram of spaces to a diagram of sets.** They are given by natural maps on path
components. -/
private theorem exists_edge_setDiagram {K : SSet.{u + 1}} (Ψ : K.HomotopyCategory ⥤ Type u)
    (a : K ⟶ spaces.{u}) (φ : mapHomotopyCategory a ⋙ spacesπ₀ ⟶ Ψ) :
    ∃ e : Edge (functionSpaceVertexEquiv K spaces.{u} a)
        (functionSpaceVertexEquiv K spaces.{u} (setDiagram Ψ)),
      ∀ x c, discretePointEquiv (setDiagram_vertex Ψ x)
        (spacesπ₀.map (homMk (functionSpaceEdgeValue e x)) c) =
          φ.app (HomotopyCategory.mk x) c := by
  choose t ht using fun x ↦ (bijective_spacesπ₀_map (x := a.app (op ⦋0⦌) x)
    (setDiagram_vertex Ψ x)).2 fun c ↦
      (discretePointEquiv (setDiagram_vertex Ψ x)).symm (φ.app (HomotopyCategory.mk x) c)
  have ht' (x) (c) : discretePointEquiv (setDiagram_vertex Ψ x) (spacesπ₀.map (t x) c) =
      φ.app (HomotopyCategory.mk x) c :=
    ((Equiv.symm_apply_eq _).1 (congrFun (ht x) c).symm).symm
  suffices h : _ by
    obtain ⟨e, he⟩ := exists_edge_functionSpace_of_natural a (setDiagram Ψ)
      (isTruncatedObject_setDiagram_vertex Ψ) t h
    exact ⟨e, fun x c ↦ by rw [he, ht']⟩
  refine fun x y e ↦ (bijective_spacesπ₀_map (setDiagram_vertex Ψ y)).1 (funext fun c ↦ ?_)
  · apply (discretePointEquiv (setDiagram_vertex Ψ y)).injective
    simp only [Functor.map_comp]
    refine (ht' y _).trans (Eq.trans ?_ (discretePointEquiv_map (setDiagram_vertex Ψ x)
      (setDiagram_vertex Ψ y) (Ψ.map (homMk e)) (e.map (setDiagram Ψ)) (setDiagram_edge Ψ e)
        (spacesπ₀.map (t x) c)).symm)
    refine Eq.trans ?_ (congrArg (Ψ.map (homMk e)) (ht' x c).symm)
    exact ConcreteCategory.congr_hom (φ.naturality (homMk e)) c


/-! ### Path components of the values of a diagram -/

section Values

variable {K : SSet.{u + 1}}

/-- The path components of the value of a diagram of spaces at a vertex. -/
private def componentsAt (x : K _⦋0⦌) :
    HomotopyCategory ((ihom K).obj spaces.{u}) ⥤ Type u :=
  mapHomotopyCategory (evalAtVertex x spaces.{u}) ⋙ spacesπ₀

private def componentsAtEquiv (a : K ⟶ spaces.{u}) (x : K _⦋0⦌) :
    (componentsAt x).obj (HomotopyCategory.mk (functionSpaceVertexEquiv K spaces.{u} a)) ≃
      spacesπ₀.obj (HomotopyCategory.mk (a.app (op ⦋0⦌) x)) :=
  Equiv.cast (congrArg (fun a ↦ spacesπ₀.obj (HomotopyCategory.mk a))
    (eval_functionSpaceVertex a x))

private theorem componentsAtEquiv_map {a b : K ⟶ spaces.{u}}
    (g : Edge (functionSpaceVertexEquiv K spaces.{u} a) (functionSpaceVertexEquiv K spaces.{u} b))
    (x : K _⦋0⦌) (c) : componentsAtEquiv b x ((componentsAt x).map (homMk g) c) =
      spacesπ₀.map (homMk (functionSpaceEdgeValue g x)) (componentsAtEquiv a x c) := by
  have key {y z y' z' : spaces.{u} _⦋0⦌} (e : Edge y z) (hy : y = y') (hz : z = z')
      (c : spacesπ₀.obj (HomotopyCategory.mk y)) :
      Equiv.cast (congrArg (fun a ↦ spacesπ₀.obj (HomotopyCategory.mk a)) hz)
        (spacesπ₀.map (homMk e) c) = spacesπ₀.map (homMk (e.ofEq hy hz))
          (Equiv.cast (congrArg (fun a ↦ spacesπ₀.obj (HomotopyCategory.mk a)) hy) c) := by
    subst hy hz
    rfl
  exact key (g.map (evalAtVertex x spaces.{u})) _ _ c

/-- Every morphism of diagrams of spaces has a Čech nerve. -/
theorem exists_isCechNerveOf_functorSpaces {F G : ((ihom K).obj spaces.{u}) _⦋0⦌} (f : Edge F G) :
    ∃ V : AugmentedSimplicialObjectIn ((ihom K).obj spaces.{u}), IsCechNerveOf V f := by
  let : ((ihom K).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  refine exists_isCechNerveOf_of_hasZeroTruncationLimits
    (GroupoidResolution.hasZeroTruncationLimits_of_smallLimits fun J hJ D ↦ ?_) f
  let : FunctorToTypes.Small.{u} J := fun d ↦ by
    have := hJ d
    exact @small_lift (J.obj d) this
  exact exists_limitDiagram_functorSimplicialSet D fun a ↦ by
    obtain ⟨c, hc, _, hLim⟩ := exists_limitDiagram_spaces (D ≫ evalAtVertex a spaces.{u})
    exact ⟨c, hc, hLim⟩

/-- **Effective epimorphisms of diagrams of spaces are detected pointwise.** No size condition on
`K` is needed. The converse is `IsEffectiveEpimorphism.map_evalAtVertex`. -/
theorem isEffectiveEpimorphism_functorSpaces_of_forall
    {F G : ((ihom K).obj spaces.{u}) _⦋0⦌} (f : Edge F G)
    (h : ∀ x, IsEffectiveEpimorphism (f.map (evalAtVertex x spaces.{u}))) :
    IsEffectiveEpimorphism f := by
  let : ((ihom K).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨V, hV⟩ := exists_isCechNerveOf_functorSpaces f
  refine ⟨V, hV, ?_⟩
  unfold IsSimplicialResolution
  rw [augmentedSimplicialObjectConeEquiv_apply]
  refine (@isColimitDiagram_functorSpaces_iff _ _ small_simplexCategoryNerve_op _).2 fun x ↦ ?_
  have hle := presheaves.isLeftExact_value K x
  have hV' : IsCechNerveOf (V ≫ evalAtVertex x spaces.{u}) (f.map (evalAtVertex x _)) := by
    refine ⟨isCechNerve_comp_of_isLeftExactAt hV.1 (hle.isLeftExactAt _) (hle.isLeftExactAt _), ?_⟩
    change (evalAtVertex x _).app (op ⦋1⦌) (V.app (op ⦋1⦌) augmentationEdge) = _
    rw [hV.2]
    rfl
  have hres := (h x).isSimplicialResolution hV'
  unfold IsSimplicialResolution at hres
  rw [augmentedSimplicialObjectConeEquiv_apply] at hres
  exact (congrArg IsColimitDiagram (Category.assoc _ _ _)).mpr hres

/-- Effective epimorphisms of diagrams of spaces are detected on path components. -/
private theorem isEffectiveEpimorphism_of_surjective
    {F G : ((ihom K).obj spaces.{u}) _⦋0⦌} (f : Edge F G)
    (h : ∀ x, Function.Surjective ((componentsAt x).map (homMk f))) :
    IsEffectiveEpimorphism f :=
  isEffectiveEpimorphism_functorSpaces_of_forall f fun x ↦
    (isEffectiveEpimorphism_spaces_iff_surjective_mapπ₀ _).2 fun c ↦
      let ⟨b, hb⟩ := h x c
      ⟨b, (spacesπ₀_map_homMk _ _).symm.trans hb⟩

/-- Morphisms into a diagram of sets are determined by their values on path components. -/
private theorem hom_setDiagram_ext {F : ((ihom K).obj spaces.{u}) _⦋0⦌}
    {Ψ : K.HomotopyCategory ⥤ Type u}
    {φ ψ : HomotopyCategory.mk F ⟶
      HomotopyCategory.mk (functionSpaceVertexEquiv K spaces.{u} (setDiagram Ψ))}
    (h : ∀ x c, (componentsAt x).map φ c = (componentsAt x).map ψ c) : φ = ψ := by
  let : ((ihom K).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨a, rfl⟩ := (functionSpaceVertexEquiv K spaces.{u}).surjective F
  obtain ⟨f, rfl⟩ := exists_edge_of_homotopyCategory_hom φ
  obtain ⟨g, rfl⟩ := exists_edge_of_homotopyCategory_hom ψ
  refine homMk_eq_of_functionSpaceEdgeValue (isTruncatedObject_setDiagram_vertex Ψ) fun x ↦
    (bijective_spacesπ₀_map (setDiagram_vertex Ψ x)).1 (funext fun c ↦ ?_)
  obtain ⟨c, rfl⟩ := (componentsAtEquiv a x).surjective c
  exact (componentsAtEquiv_map f x c).symm.trans
    ((congrArg _ (h x c)).trans (componentsAtEquiv_map g x c))

/-- A monomorphism of spaces is injective on path components. -/
private theorem injective_spacesπ₀_map {y z : spaces.{u} _⦋0⦌} {m : Edge y z}
    (hm : IsTruncatedMorphism (-1) m) : Function.Injective (spacesπ₀.map (homMk m)) := by
  have key {y : spaces.{u} _⦋0⦌} (e : Edge (spaces.ofKan onePointSpace) y) :
      spacesπ₀.map (homMk e) (π₀.mk (X := onePointSpace.obj) PUnit.unit) =
        π₀.mk ((spacesHom e).hom.app (op ⦋0⦌) PUnit.unit) := spacesπ₀_map_homMk _ _
  have hr (c : spacesπ₀.obj (HomotopyCategory.mk y)) :
      ∃ e : Edge (spaces.ofKan onePointSpace) y,
        spacesπ₀.map (homMk e) (π₀.mk (X := onePointSpace.obj) PUnit.unit) = c := by
    obtain ⟨c, rfl⟩ := π₀.mk_surjective c
    obtain ⟨e, he⟩ := exists_edge_onePointSpace _ c
    exact ⟨e, (key e).trans (congrArg π₀.mk he)⟩
  intro c d hcd
  obtain ⟨e, rfl⟩ := hr c
  obtain ⟨f, rfl⟩ := hr d
  suffices h : homMk e = homMk f by rw [h]
  refine hm.homMk_cancel ?_
  obtain ⟨e', he'⟩ := exists_edge_of_homotopyCategory_hom (homMk e ≫ homMk m)
  obtain ⟨f', hf'⟩ := exists_edge_of_homotopyCategory_hom (homMk f ≫ homMk m)
  change Edge (spaces.ofKan onePointSpace) z at e' f'
  refine he'.symm.trans (Eq.trans ?_ hf')
  apply homMk_eq_of_π₀_mk_eq
  refine (key e').symm.trans (Eq.trans ?_ (key f'))
  have h (g : HomotopyCategory.mk (spaces.ofKan onePointSpace) ⟶ HomotopyCategory.mk y) (c) :
      spacesπ₀.map (homMk m) (spacesπ₀.map g c) = spacesπ₀.map (g ≫ homMk m) c :=
    (Functor.map_comp_apply spacesπ₀ g (homMk m) c).symm
  exact (congrArg (fun g ↦ spacesπ₀.map g _) he').trans
    (((h _ _).symm.trans (hcd.trans (h _ _))).trans
      (congrArg (fun g ↦ spacesπ₀.map g _) hf').symm)

/-- A monomorphism of diagrams of spaces is injective on path components. -/
private theorem injective_componentsAt {M P : ((ihom K).obj spaces.{u}) _⦋0⦌} {m : Edge M P}
    (hm : IsTruncatedMorphism (-1) m) (x : K _⦋0⦌) :
    Function.Injective ((componentsAt x).map (homMk m)) := by
  let : ((ihom K).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  exact injective_spacesπ₀_map ((presheaves.isLeftExact_value K x).isTruncatedMorphism_map
    (fun _ hJ p ↦ presheaves.finiteLimits_functorSpace K hJ p) (-1) m hm)

end Values

/-! ### Collapsing the image of a morphism -/

section Collapse

variable {J : Type v} [Category.{v} J] {Φ' Φ : J ⥤ Type u} (γ : Φ' ⟶ Φ)

/-- The functor of sets obtained from `Φ` by collapsing the image of `γ` to a base point, which is
added if the image is empty. -/
private def collapse : J ⥤ Type u where
  obj X := Quot fun a b : Option (Φ.obj X) ↦ a = none ∧ ∃ v, b = some (γ.app X v)
  map {X Y} f := ↾Quot.map (Option.map (Φ.map f)) (by
    rintro _ _ ⟨rfl, v, rfl⟩
    exact ⟨rfl, Φ'.map f v, congrArg some (NatTrans.naturality_apply γ f v).symm⟩)
  map_id X := by
    ext a
    obtain ⟨a | a, rfl⟩ := Quot.exists_rep a
    · rfl
    · exact congrArg (Quot.mk _ ∘ some) (ConcreteCategory.congr_hom (Φ.map_id X) a)
  map_comp f g := by
    ext a
    obtain ⟨a | a, rfl⟩ := Quot.exists_rep a
    · rfl
    · exact congrArg (Quot.mk _ ∘ some) (ConcreteCategory.congr_hom (Φ.map_comp f g) a)

private def collapseMk : Φ ⟶ collapse γ where
  app X := ↾fun a ↦ Quot.mk _ (some a)

private def collapsePoint (Ω : J ⥤ Type u) : Ω ⟶ collapse γ where
  app X := ↾fun _ ↦ Quot.mk _ none

private theorem collapseMk_eq_iff (X : J) (a : Φ.obj X) (Ω : J ⥤ Type u) (o : Ω.obj X) :
    (collapseMk γ).app X a = (collapsePoint γ Ω).app X o ↔ ∃ v, γ.app X v = a := by
  constructor
  · intro h
    let f : (collapse γ).obj X → Prop := Quot.lift
      (fun a : Option (Φ.obj X) ↦ a.elim True fun a ↦ ∃ v, γ.app X v = a) (by
        rintro _ _ ⟨rfl, v, rfl⟩
        exact propext ⟨fun _ ↦ ⟨v, rfl⟩, fun _ ↦ trivial⟩)
    exact (congrArg f h).mpr trivial
  · rintro ⟨v, rfl⟩
    exact (Quot.sound ⟨rfl, v, rfl⟩).symm

end Collapse

/-- **The discrete quotient by an image.** For a morphism `g : V ⟶ P` of diagrams of spaces there
are a `0`-truncated object `T` with a point `τ` and a morphism `χ : P ⟶ T` which is constant on `V`,
such that `V` maps to the pullback of the point by an effective epimorphism. The value of `T` at `x`
is the quotient of the set `π₀ (P x)` by the image of `π₀ (V x)`. -/
theorem exists_discrete_quotient {K : SSet.{u + 1}} [K.Quasicategory]
    {V P : ((ihom K).obj spaces.{u}) _⦋0⦌} (g : Edge V P) :
    ∃ (T t : ((ihom K).obj spaces.{u}) _⦋0⦌) (χ : Edge P T) (τ : Edge t T)
      (u : HomotopyCategory.mk V ⟶ HomotopyCategory.mk t), IsFinal _ t ∧ IsTruncatedObject 0 T ∧
      homMk g ≫ homMk χ = u ≫ homMk τ ∧
      ∀ (M : ((ihom K).obj spaces.{u}) _⦋0⦌) (m : Edge M P) (u' : Edge M t),
        IsTruncatedMorphism (-1) m → homMk m ≫ homMk χ = homMk u' ≫ homMk τ →
        ∀ p : Edge V M, homMk p ≫ homMk m = homMk g → IsEffectiveEpimorphism p := by
  let : ((ihom K).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨a, rfl⟩ := (functionSpaceVertexEquiv K spaces.{u}).surjective V
  obtain ⟨b, rfl⟩ := (functionSpaceVertexEquiv K spaces.{u}).surjective P
  obtain ⟨t, ht, -⟩ := exists_isFinal_functionSpace.{u} K
  obtain ⟨t, rfl⟩ := (functionSpaceVertexEquiv K spaces.{u}).surjective t
  let γ : mapHomotopyCategory a ⋙ spacesπ₀ ⟶ mapHomotopyCategory b ⋙ spacesπ₀ :=
    { app := fun X ↦ spacesπ₀.map (homMk (functionSpaceEdgeValue g (HomotopyCategory.objEquiv X)))
      naturality := fun X Y f ↦ by
        obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom f
        exact (spacesπ₀.map_comp _ _).symm.trans ((congrArg spacesπ₀.map
          (functionSpaceEdgeValue_naturality g e)).trans (spacesπ₀.map_comp _ _)) }
  let Ψ := collapse γ
  obtain ⟨χ, hχ⟩ := exists_edge_setDiagram Ψ b (collapseMk γ)
  obtain ⟨τ, hτ⟩ := exists_edge_setDiagram Ψ t (collapsePoint γ _)
  obtain ⟨v, h₁, h₀⟩ := ht.exists_hom (functionSpaceVertexEquiv K spaces.{u} a)
  let W (x : K _⦋0⦌) := (componentsAtEquiv (setDiagram Ψ) x).trans
    (discretePointEquiv (setDiagram_vertex Ψ x))
  have hWχ (x c) : W x ((componentsAt x).map (homMk χ) c) =
      (collapseMk γ).app (HomotopyCategory.mk x) (componentsAtEquiv b x c) :=
    (congrArg _ (componentsAtEquiv_map χ x c)).trans (hχ x _)
  have hWτ (x c) : W x ((componentsAt x).map (homMk τ) c) =
      (collapsePoint γ (mapHomotopyCategory t ⋙ spacesπ₀)).app (HomotopyCategory.mk x)
        (componentsAtEquiv t x c) :=
    (congrArg _ (componentsAtEquiv_map τ x c)).trans (hτ x _)
  have hiff (x : K _⦋0⦌) (c) (o) :
      (componentsAt x).map (homMk χ) c = (componentsAt x).map (homMk τ) o ↔
      ∃ v, (componentsAt x).map (homMk g) v = c := by
    rw [← (W x).injective.eq_iff, hWχ, hWτ]
    refine (collapseMk_eq_iff γ (HomotopyCategory.mk x) (componentsAtEquiv b x c)
      (mapHomotopyCategory t ⋙ spacesπ₀) (componentsAtEquiv t x o)).trans ?_
    constructor
    · rintro ⟨v, hv⟩
      obtain ⟨v, rfl⟩ := (componentsAtEquiv a x).surjective v
      exact ⟨v, (componentsAtEquiv b x).injective ((componentsAtEquiv_map g x v).trans hv)⟩
    · rintro ⟨v, rfl⟩
      exact ⟨componentsAtEquiv a x v, (componentsAtEquiv_map g x v).symm⟩
  refine ⟨_, _, χ, τ, homMk (Edge.mk v h₁ h₀), ht, isTruncatedObject_functionSpaceVertexEquiv _
    (isTruncatedObject_setDiagram_vertex Ψ), hom_setDiagram_ext fun x c ↦ ?_,
    fun M m u' hm hu p hp ↦ isEffectiveEpimorphism_of_surjective p fun x z ↦ ?_⟩
  · rw [Functor.map_comp_apply, Functor.map_comp_apply]
    exact (hiff x _ _).2 ⟨c, rfl⟩
  · have h := ConcreteCategory.congr_hom (congrArg (componentsAt x).map hu) z
    rw [Functor.map_comp_apply, Functor.map_comp_apply] at h
    obtain ⟨v, hv⟩ := (hiff x _ _).1 h
    refine ⟨v, injective_componentsAt hm x (Eq.trans ?_ hv)⟩
    rw [← Functor.map_comp_apply, hp]

/-! ### Left exact localizations of diagrams of spaces -/

/-- A left exact localization has the finite limits of the original quasicategory. -/
theorem IsQuasicategoryLeftAdjoint.exists_isLimitDiagram_of_leftExact {A X : SSet.{u}}
    [A.Quasicategory] [X.Quasicategory] {L : A ⟶ X} {R : X ⟶ A}
    (hAdj : IsQuasicategoryLeftAdjoint L R) (hR : SimplicialMap.IsFullyFaithful R)
    (hL : IsLeftExact L) {K : SSet.{u}} [K.Finite] (d : K ⟶ X)
    (hd : ∃ c, IsInfinityLimit (d ≫ R) c) :
    ∃ q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ X,
      simplicialJoinInr _ _ ≫ q = d ∧ IsLimitDiagram q := by
  let : A.op.Quasicategory := quasicategory_op
  let : X.op.Quasicategory := quasicategory_op
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hAdj.op
  obtain ⟨x, hx⟩ := hd
  let c := simplicialOvercategoryVertexEquiv (d ≫ R) x
  let i := simplicialJoinInr (Δ[0] : SSet.{u}) K
  let : Mono i := LeanFormalizations.Quasicategories.mono_inr _ _
  let ε := (d ▷ (Δ[1] : SSet.{u})) ≫ η.opCounit.h
  have hEnd₀ : SSet.ι₀ ≫ ε = i ≫ (c.val ≫ L) := by
    dsimp only [ε]
    rw [SSet.ι₀_comp_assoc, η.opCounit.h₀, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ L) c.property.symm
  have hε := η.isEquivalenceCylinder_whisker_opCounit hη hR d
  obtain ⟨E, hE₀, hEbase, hEinv⟩ :=
    LeanFormalizations.Quasicategories.exists_equivalenceCylinder_extension_of_mono
      i (c.val ≫ L) ε hEnd₀ ((isIso_homMk_iff_nonempty_invStruct _).1 hε)
  have hE : IsEquivalenceCylinder E := (isIso_homMk_iff_nonempty_invStruct _).2 hEinv
  have hImage : IsLimitDiagram (SSet.ι₀ ≫ E) := by
    rw [hE₀]
    exact hL.isLimitDiagram_postcomp (inferInstance : K.Finite)
      ((isInfinityLimit_iff_isLimitDiagram (d ≫ R) x).1 hx)
  refine ⟨SSet.ι₁ ≫ E, ?_, (limitDiagram_iff_of_equivalenceCylinder E hE).1 hImage⟩
  change i ≫ (SSet.ι₁ ≫ E) = d
  rw [← SSet.ι₁_comp_assoc, hEbase]
  dsimp only [ε]
  rw [SSet.ι₁_comp_assoc, η.opCounit.h₁, Category.comp_id]

private theorem exists_isInfinityColimit_functorSpaces {J K : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} J] (p : J ⟶ (ihom K).obj spaces.{u}) :
    ∃ c, IsInfinityColimit p c := by
  obtain ⟨q, hq, hc⟩ := exists_colimitDiagram_functorSpaces p
  refine ⟨(simplicialUndercategoryVertexEquiv p).symm ⟨q, hq⟩,
    (isInfinityColimit_iff_isColimitDiagram p _).2 ?_⟩
  rwa [Equiv.apply_symm_apply]

/-- **Small colimits of diagrams of spaces are universal.** Pullbacks and small colimits of diagrams
are computed pointwise, and small colimits in `spaces` are universal (HTT Lemma 6.1.3.14). -/
theorem functorSpaces_hasSmallUniversalColimits (K : SSet.{u + 1}) :
    HasSmallUniversalColimits.{u + 1, u} ((ihom K).obj spaces.{u}) := by
  intro J _
  let D := (ihom K).obj spaces.{u}
  let : D.Quasicategory := functorSimplicialSet_quasicategory _ _
  have hD : IsCartesianFibration (arrowEndpoint D 1) :=
    isCartesianFibration_arrowTarget_iff_cospanLimits.2 fun p ↦
      presheaves.finiteLimits_functorSpace K inferInstance p
  have hS : HasUniversalColimitsOfShape J spaces.{u} := spaces_hasSmallUniversalColimits_original J
  refine (hasUniversalColimitsOfShape_iff_cartesianTransformation hD
    exists_isInfinityColimit_functorSpaces).2 fun α hα h ↦ ?_
  refine (isColimitDiagram_functorSpaces_iff _).2 fun x ↦ ?_
  have hx := (hasUniversalColimitsOfShape_iff_cartesianTransformation hS.1
    exists_isInfinityColimit_spaces).1 hS (α ≫ (ihom Δ[1]).map (evalAtVertex x spaces.{u}))
      (hα.postcomp_of_preservesPullbacks fun c hc ↦
        (presheaves.isLeftExact_value K x).isLimitDiagram_postcomp inferInstance hc)
  have e (i : Fin 2) : (α ≫ (ihom Δ[1]).map (evalAtVertex x spaces.{u})) ≫
      arrowEndpoint spaces.{u} i = (α ≫ arrowEndpoint D i) ≫ evalAtVertex x spaces.{u} :=
    (Category.assoc _ _ _).trans
      ((congrArg (α ≫ ·) (LeanFormalizations.Quasicategories.arrowEndpoint_postcomp i _)).trans
        (Category.assoc _ _ _).symm)
  exact (congrArg IsColimitDiagram (e 0)).mp (hx ((congrArg IsColimitDiagram (e 1)).mpr
    ((isColimitDiagram_functorSpaces_iff _).1 h x)))

section Localization

variable {K X : SSet.{u + 1}} [K.Quasicategory] [X.Quasicategory]
  {L : (ihom K).obj spaces.{u} ⟶ X} {R : X ⟶ (ihom K).obj spaces.{u}}

/-- In a left exact localization, injectivity on maps to discrete objects implies that an
edge is an effective epimorphism when its right-adjoint image admits a discrete quotient
by its image. -/
theorem isEffectiveEpimorphism_of_injective_of_discreteQuotient {D Y : SSet.{v}}
    [D.Quasicategory] [Y.Quasicategory] {F : D ⟶ Y} {G : Y ⟶ D}
    (hAdj : IsQuasicategoryLeftAdjoint F G) (hR : SimplicialMap.IsFullyFaithful G)
    (hL : IsLeftExact F) (hD : IsCartesianFibration (arrowEndpoint D 1))
    (hlim : ∀ ⦃J : SSet.{v}⦄, J.Finite → ∀ p : J ⟶ D, ∃ c, IsInfinityLimit p c)
    {a b : Y _⦋0⦌} (f : Edge a b)
    (h : ∀ T : Y _⦋0⦌, IsTruncatedObject 0 T → Function.Injective
      fun φ : HomotopyCategory.mk b ⟶ HomotopyCategory.mk T ↦ homMk f ≫ φ)
    (hq : ∃ (T t : D _⦋0⦌) (χ : Edge (G.app _ b) T) (τ : Edge t T)
      (u : HomotopyCategory.mk (G.app _ a) ⟶ HomotopyCategory.mk t),
      IsFinal D t ∧ IsTruncatedObject 0 T ∧ homMk (f.map G) ≫ homMk χ = u ≫ homMk τ ∧
      ∀ (M : D _⦋0⦌) (m : Edge M (G.app _ b)) (u' : Edge M t),
        IsTruncatedMorphism (-1) m → homMk m ≫ homMk χ = homMk u' ≫ homMk τ →
        ∀ p : Edge (G.app _ a) M, homMk p ≫ homMk m = homMk (f.map G) →
          IsEffectiveEpimorphism p) : IsEffectiveEpimorphism f := by
  -- The localization of `G f` is equivalent to `f`.
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hAdj
  obtain ⟨ff⟩ := hR.ordinary
  let := ff.full
  let := ff.faithful
  let adj := ordinaryAdjunction η hη
  let i (x : Y _⦋0⦌) : HomotopyCategory.mk (F.app _ (G.app _ x)) ≅ HomotopyCategory.mk x :=
    @asIso _ _ _ _ (adj.counit.app (HomotopyCategory.mk x))
      (show IsIso (adj.counit.app (HomotopyCategory.mk x)) from inferInstance)
  have hi : homMk ((f.map G).map F) ≫ (i b).hom = (i a).hom ≫ homMk f :=
    adj.counit.naturality (homMk f)
  let g := f.map G
  suffices hg : IsEffectiveEpimorphism (g.map F) from
    (isEffectiveEpimorphism_iff_of_areHomotopic (areHomotopic_of_commSq (i a) (i b) hi)).1 hg
  have h' (T : Y _⦋0⦌) (hT : IsTruncatedObject 0 T)
      {φ ψ : HomotopyCategory.mk (F.app _ (G.app _ b)) ⟶ HomotopyCategory.mk T}
      (hφ : homMk (g.map F) ≫ φ = homMk (g.map F) ≫ ψ) : φ = ψ := by
    refine (cancel_epi (i b).inv).1 (h T hT ?_)
    have hi' : homMk f ≫ (i b).inv = (i a).inv ≫ homMk (g.map F) := by
      rw [Iso.comp_inv_eq, Category.assoc, hi, Iso.inv_hom_id_assoc]
    dsimp only
    rw [← Category.assoc, ← Category.assoc, hi', Category.assoc, Category.assoc, hφ]
  -- Factor `g` through the pullback of the base point of the quotient by its image.
  obtain ⟨T, t, χ, τ, u, ht, hT, hu, hM⟩ := hq
  obtain ⟨M, m, v, hm, hv, hpull, hpullL⟩ := exists_pullback_point hD χ τ ht hT
  obtain ⟨p, hp⟩ := hpull _ _ _ hu
  obtain ⟨p, rfl⟩ := exists_edge_of_homotopyCategory_hom p
  change Edge (G.app _ a) M at p
  have hpL : IsEffectiveEpimorphism (p.map F) :=
    hAdj.isEffectiveEpimorphism_map hL (hM M m v hm hv p hp)
  have hmL := hL.isTruncatedMorphism_map hlim (-1) m hm
  -- The localized quotient is constant, so the localized monomorphism is split.
  obtain ⟨w, hw₁, hw₀⟩ := ht.exists_hom (G.app _ b)
  let w : Edge (G.app _ b) t := Edge.mk w hw₁ hw₀
  obtain ⟨hterm⟩ := ((isTruncatedObject_neg_two_iff_isHFinal _).1
    ((isTruncatedObject_neg_two_iff_isFinal _).2 ht)).isTerminal_homotopyCategory
  have hconst : homMk (χ.map F) = homMk (w.map F) ≫ homMk (τ.map F) := by
    refine h' _ (hL.isTruncatedObject_map hlim 0 hT) ?_
    have hu' : homMk g ≫ homMk χ = homMk g ≫ homMk w ≫ homMk τ := by
      rw [hu, ← Category.assoc, hterm.hom_ext u (homMk g ≫ homMk w)]
    have := congrArg (mapHomotopyCategory F).map hu'
    simp only [Functor.map_comp] at this
    exact this
  obtain ⟨k, hk⟩ := hpullL F hL _ (𝟙 _) (homMk (w.map F)) ((Category.id_comp _).trans hconst)
  have hiso : IsIso (homMk (m.map F)) := ⟨k, hmL.homMk_cancel (by
    rw [Category.assoc, hk, Category.id_comp, Category.comp_id]), hk⟩
  refine (isEffectiveEpimorphism_iff_of_areHomotopic (areHomotopic_of_commSq (Iso.refl _)
    (asIso (homMk (m.map F))) ?_)).1 hpL
  exact ((mapHomotopyCategory F).map_comp (homMk p) (homMk m)).symm.trans
    ((congrArg (mapHomotopyCategory F).map hp).trans (Category.id_comp _).symm)

private theorem isEffectiveEpimorphism_of_injective_localization
    (hAdj : IsQuasicategoryLeftAdjoint L R) (hR : SimplicialMap.IsFullyFaithful R)
    (hL : IsLeftExact L) {a b : X _⦋0⦌} (f : Edge a b)
    (h : ∀ T : X _⦋0⦌, IsTruncatedObject 0 T → Function.Injective
      fun φ : HomotopyCategory.mk b ⟶ HomotopyCategory.mk T ↦ homMk f ≫ φ) :
    IsEffectiveEpimorphism f := by
  let : ((ihom K).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : FunctorToTypes.Small.{u} (simplexCategoryNerve.{u + 1}).op := small_simplexCategoryNerve_op
  exact isEffectiveEpimorphism_of_injective_of_discreteQuotient hAdj hR hL
    (functorSpaces_hasSmallUniversalColimits K (simplexCategoryNerve.{u + 1}).op).1
    (fun _ hJ p ↦ presheaves.finiteLimits_functorSpace K hJ p) f h
    (exists_discrete_quotient (f.map R))

/-- **Left exact localizations of `Fun(K, spaces)`.** They have all the exactness properties of
`ConnectivityAmbient`. The size of `K` plays no role, and accessibility is not used. -/
private theorem connectivityAmbient_of_localization
    (hAdj : IsQuasicategoryLeftAdjoint L R) (hR : SimplicialMap.IsFullyFaithful R)
    (hL : IsLeftExact L) : ConnectivityAmbient X := by
  let D := (ihom K).obj spaces.{u}
  let : D.Quasicategory := functorSimplicialSet_quasicategory _ _
  let : FunctorToTypes.Small.{u} (simplexCategoryNerve.{u + 1}).op := small_simplexCategoryNerve_op
  have hU := hAdj.hasUniversalColimitsOfShape_of_leftExact hR hL
    exists_isInfinityColimit_functorSpaces
    (functorSpaces_hasSmallUniversalColimits K (simplexCategoryNerve.{u + 1}).op)
  obtain ⟨t, ht, -⟩ := exists_isFinal_functionSpace.{u} K
  refine ⟨inferInstance, hU.1, ⟨_, hL.isFinal_image ht⟩, fun J _ d ↦
    hAdj.exists_isLimitDiagram_of_leftExact hR hL d
      (presheaves.finiteLimits_functorSpace K inferInstance _), fun p ↦ ?_, hU,
    fun f h ↦ isEffectiveEpimorphism_of_injective_localization hAdj hR hL f h⟩
  obtain ⟨c, hc⟩ := exists_isInfinityColimit_functorSpaces (p ≫ R)
  obtain ⟨-, -, -, E, -, -, -, hq, hcol⟩ := hAdj.localizationColimit hR p _
    (simplicialUndercategoryVertexEquiv _ c).property
    ((isInfinityColimit_iff_isColimitDiagram _ c).1 hc)
  refine ⟨(simplicialUndercategoryVertexEquiv p).symm ⟨_, hq⟩,
    (isInfinityColimit_iff_isColimitDiagram p _).2 ?_⟩
  rwa [Equiv.apply_symm_apply]

end Localization

/-- **The exactness properties of an ∞-topos.** Here the common ambient universe is the level
`u + 1` of `spaces.{u}`. -/
theorem IsInfinityTopos.connectivityAmbient {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) : ConnectivityAmbient X := by
  obtain ⟨C, hC, L, R, hAdj, hR, hL, -⟩ := hX
  let e : PresheafAmbient.presheaves.{u, u + 1} C ≅ printedPresheaves C :=
    uliftFunctorSelfIso.{u + 1} _
  let K : SSet.{u + 1} := (SSet.uliftFunctor.{u + 1, u}).obj C.op
  let : C.op.Quasicategory := quasicategory_op
  let : K.Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff C.op).2 inferInstance
  let D := (ihom K).obj spaces.{u}
  let : D.Quasicategory := functorSimplicialSet_quasicategory _ _
  let : X.Quasicategory := by obtain ⟨M, -, -⟩ := hAdj; exact M.targetQuasicategory
  let : (PresheafAmbient.presheaves.{u, u + 1} C).Quasicategory := by
    obtain ⟨M, -, -⟩ := hAdj; exact M.sourceQuasicategory
  change PresheafAmbient.presheaves.{u, u + 1} C ≅ D at e
  have he : IsLeftExact e.inv := isLeftExact_of_isIso e.inv
  refine connectivityAmbient_of_localization (K := K) (L := e.inv ≫ L) (R := R ≫ e.hom)
    (hAdj.of_endpointIso e.symm (Iso.refl X) (by simp) (by simp)) ?_ (he.comp hL)
  exact hR.comp ((SimplicialFunctor.isGeometricEquivalence_iff _).1
    (SimplicialMap.IsCategoricalEquivalence.of_isIso e.hom)).1

end

end HigherToposTheory
