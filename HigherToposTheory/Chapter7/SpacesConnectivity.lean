module

public import HigherToposTheory.Chapter6.ConnectivityBaseChange
public import HigherToposTheory.Chapter7.SpacesPointClasses

import HigherToposTheory.Chapter7.LocalSurjectivityOnSections
import all HigherToposTheory.Chapter7.PullbackSquareFibres
import HigherToposTheory.Chapter7.SheafPullbackSections
import all HigherToposTheory.Chapter7.SpacesEffectiveEpimorphisms

/-!
# Connective maps of spaces

A morphism of an ∞-category with enough exactness is `n`-connective when it is an effective
epimorphism and its relative homotopy groups are trivial below degree `n` (HTT Definition 6.5.1.10).
For the ∞-category of spaces this file translates the definition to maps of Kan complexes.

## Main results

* `isNConnective_spacesEdgeOfHom_iff`: a Kan fibration between Kan complexes is `n`-connective in
  `spaces` exactly when it has the right lifting property against `∂Δᵏ ⟶ Δᵏ` for all `k ≤ n`. This
  is the lifting property used in the proof of HTT Example 7.2.1.4.
* `isNConnective_spacesEdgeOfHom_iff_of_weakEquivalences`: connectivity depends only on the map up
  to weak homotopy equivalence.
* `hasSimplicialHomotopyInverse_of_isIso_homMk`, `isIso_homMk_spacesEdgeOfHom_of_weakEquivalence`:
  equivalences of `spaces` are homotopy equivalences, and weak homotopy equivalences between Kan
  complexes are equivalences of `spaces`.

The relative homotopy groups of `p` are sphere objects of a slice. Their triviality is tested on the
homotopy fibres over the points of the target, where it says that spheres bound, and for a Kan
fibration the homotopy fibres are the strict fibres.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint HasSimplicialHomotopyInverse
  isIso_toKanHomotopyCategory_map_iff_of_kan)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

private theorem small_of_finite (K : SSet.{u + 1}) [K.Finite] : FunctorToTypes.Small.{u} K := by
  intro d
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (K.obj d)
  exact Small.mk' (e.trans (Equiv.ulift : ULift.{u} (Fin n) ≃ Fin n).symm)

/-- The map on path components induced by a morphism of the homotopy category of spaces. -/
private def componentMap {x y : spaces.{u} _⦋0⦌} (θ : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y)
    (c : π₀ (spaces.vertexEquiv x).obj) : π₀ (spaces.vertexEquiv y).obj :=
  spacesπ₀.map θ c

private theorem componentMap_homMk {x y : spaces.{u} _⦋0⦌} (e : Edge x y)
    (c : π₀ (spaces.vertexEquiv x).obj) : componentMap (homMk e) c = mapπ₀ (spacesHom e).hom c :=
  spacesπ₀_map_homMk e c

private theorem componentMap_comp {x y z : spaces.{u} _⦋0⦌}
    (θ : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y)
    (η : HomotopyCategory.mk y ⟶ HomotopyCategory.mk z) (c : π₀ (spaces.vertexEquiv x).obj) :
    componentMap (θ ≫ η) c = componentMap η (componentMap θ c) :=
  Functor.map_comp_apply spacesπ₀ θ η c

/-- The ∞-category of spaces has the exactness properties of an ∞-topos which enter the theory of
connective morphisms. -/
private theorem ambient_spaces : ConnectivityAmbient spaces.{u} where
  quasicategory := inferInstance
  isCartesianFibration := spaces_arrowTarget_isCartesianFibration
  exists_isFinal := ⟨_, isFinal_onePointSpace⟩
  exists_isLimitDiagram K _ d := by
    have := small_of_finite K
    obtain ⟨q, hq, -, hlim⟩ := exists_limitDiagram_spaces d
    exact ⟨q, hq, hlim⟩
  exists_isInfinityColimit p := by
    have : FunctorToTypes.Small.{u} (simplexCategoryNerve.{u + 1}).op :=
      small_simplexCategoryNerve_op
    obtain ⟨q, hq, hc⟩ := exists_colimitDiagram_spaces p
    refine ⟨(simplicialUndercategoryVertexEquiv p).symm ⟨q, hq⟩,
      (isInfinityColimit_iff_isColimitDiagram p _).2 ?_⟩
    rwa [Equiv.apply_symm_apply]
  hasUniversalColimitsOfShape := by
    have : FunctorToTypes.Small.{u} (simplexCategoryNerve.{u + 1}).op :=
      small_simplexCategoryNerve_op
    exact spaces_hasSmallUniversalColimits_original _
  isEffectiveEpimorphism_of_injective {a b} f h := by
    rw [isEffectiveEpimorphism_spaces_iff_surjective_mapπ₀]
    intro c
    let A := ULift.{u} Prop
    let T := spaces.ofKan (discreteKan A)
    have key := bijective_spacesπ₀_map (x := b) (y := T) (A := A) rfl
    obtain ⟨φ, hφ⟩ := key.2 fun d ↦
      (π₀DiscreteKanEquiv A).symm ⟨d ∈ Set.range (mapπ₀ (spacesHom f).hom)⟩
    obtain ⟨ψ, hψ⟩ := key.2 fun _ ↦ (π₀DiscreteKanEquiv A).symm ⟨True⟩
    have hT : IsTruncatedObject 0 T := isTruncatedObject_ofKan_discreteKan A
    have hφψ : φ = ψ := by
      refine h T hT ((bijective_spacesπ₀_map (x := a) (y := T) (A := A) rfl).1 (funext fun d ↦ ?_))
      refine (componentMap_comp (homMk f) φ d).trans
        (Eq.trans ?_ (componentMap_comp (homMk f) ψ d).symm)
      rw [componentMap_homMk]
      refine (congrFun hφ _).trans (Eq.trans ?_ (congrFun hψ _).symm)
      exact congrArg _ (congrArg ULift.up (eq_true ⟨d, rfl⟩))
    have := (congrFun hφ c).symm.trans ((congrArg (fun θ ↦ componentMap θ c) hφψ).trans
      (congrFun hψ c))
    exact of_eq_true (congrArg ULift.down ((π₀DiscreteKanEquiv A).symm.injective this))

/-! ### Homotopy groups and homotopy fibres -/

/-- Every sphere of dimension `j` in `Y` bounds a disk. -/
private def SpheresBound (j : ℕ) (Y : SSet.{u}) : Prop :=
  ∀ g : (∂Δ[j + 1] : SSet.{u}) ⟶ Y, ∃ φ : (Δ[j + 1] : SSet.{u}) ⟶ Y,
    (SSet.boundary (j + 1)).ι ≫ φ = g

/-- The space underlying an object of a slice of `spaces`. -/
private abbrev total {c : spaces.{u} _⦋0⦌}
    (v : (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌) :
    spaces.{u} _⦋0⦌ :=
  (simplicialOvercategoryProjection (SSet.const c)).app (op ⦋0⦌) v

private theorem mapπ₀_comp_of_homMk {x y y' z : spaces.{u} _⦋0⦌} {e : Edge x y} {f : Edge y z}
    {e' : Edge x y'} {f' : Edge y' z} (h : homMk e ≫ homMk f = homMk e' ≫ homMk f')
    (c : π₀ (spaces.vertexEquiv x).obj) :
    mapπ₀ (spacesHom f).hom (mapπ₀ (spacesHom e).hom c) =
      mapπ₀ (spacesHom f').hom (mapπ₀ (spacesHom e').hom c) := by
  rw [← componentMap_homMk, ← componentMap_homMk, ← componentMap_homMk, ← componentMap_homMk,
    ← componentMap_comp, ← componentMap_comp, h]

/-- The constant spheres of a space, on components. -/
private theorem conePointClass_eq_const_of_edge_eq {K : SSet.{u}} {S : SSet.{u + 1}}
    (i : (SSet.uliftFunctor.{u + 1, u}).obj K ≅ S) {y₀ y a : spaces.{u} _⦋0⦌}
    {q : simplicialJoin (Δ[0] : SSet.{u + 1}) S ⟶ spaces.{u}}
    {κ : simplicialJoin (Δ[1] : SSet.{u + 1}) S ⟶ spaces.{u}} (h : IsConstantConeMorphism y₀ q κ)
    (ha : simplicialLeftConePoint.app S ≫ q = SSet.const a)
    (hy : simplicialLeftConeDiagram.app S ≫ q = SSet.const y) (e : Edge y a)
    (he : e.edge = h.apexEdge.edge) (p : (spaces.vertexEquiv y).obj _⦋0⦌) :
    conePointClass i q ha hy (mapπ₀ (spacesHom e).hom (π₀.mk p)) =
      simplicialMapClass (SSet.const p) := by
  obtain rfl : y = y₀ := e.src_eq.symm.trans ((congrArg _ he).trans h.apexEdge.src_eq)
  obtain rfl : a = _ := e.tgt_eq.symm.trans ((congrArg _ he).trans h.apexEdge.tgt_eq)
  obtain rfl : e = h.apexEdge := Edge.ext he
  rw [mapπ₀_mk]
  exact h.conePointClass_apexEdge i ha hy p

/-- **Homotopy groups are detected on the homotopy fibres.** -/
private theorem hasTrivialHomotopyGroup_spaces_iff {c : spaces.{u} _⦋0⦌}
    (v : (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌)
    (j : ℕ) : HasTrivialHomotopyGroup v j ↔
      ∀ (h : Edge (spaces.ofKan onePointSpace.{u}) c)
        (P : SlicePullback (SSet.const (spaces.ofKan onePointSpace.{u})) (SSet.const c)
          (SSet.yonedaEquiv.symm h.edge)),
        SpheresBound j (spaces.vertexEquiv
          (total (c := spaces.ofKan onePointSpace.{u}) (P.functor.app (op ⦋0⦌) v))).obj := by
  have hC := ambient_spaces.{u}
  let := quasicategory_simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})
  have ht := isFinal_onePointSpace.{u}
  obtain ⟨q, hq, hlim⟩ := hC.exists_isLimitDiagram_overcategory c (∂Δ[j + 1] : SSet.{u + 1})
    (SSet.const v)
  obtain ⟨κ, hκ⟩ := hlim.exists_isConstantConeMorphism hq
  let σ := hκ.apexEdge
  rw [hC.hasTrivialHomotopyGroup_iff hκ hlim, isEffectiveEpimorphism_spaces_iff_surjective_mapπ₀]
  -- The sphere classes in the fibre over a point.
  have fibre (h : Edge (spaces.ofKan onePointSpace.{u}) c)
      (P : SlicePullback (SSet.const (spaces.ofKan onePointSpace.{u})) (SSet.const c)
        (SSet.yonedaEquiv.symm h.edge)) :
      ∃ cl : π₀ (spaces.vertexEquiv (total (c := spaces.ofKan onePointSpace.{u})
          (P.functor.app (op ⦋0⦌) (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q))))).obj →
          (simplicialMapClasses (∂Δ[j + 1] : SSet.{u})).obj
            (spaces.vertexEquiv
              (total (c := spaces.ofKan onePointSpace.{u}) (P.functor.app (op ⦋0⦌) v))).obj,
        Function.Bijective cl ∧ ∀ p, cl (mapπ₀ (spacesHom ((σ.map P.functor).map
          (simplicialOvercategoryProjection _))).hom (π₀.mk p)) =
            simplicialMapClass (SSet.const p) := by
    let π := simplicialOvercategoryProjection
      (SSet.const (spaces.ofKan onePointSpace) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})
    let qE := (q ≫ P.functor) ≫ π
    have hE := (hκ.comp P.functor).comp π
    have ha : simplicialLeftConePoint.app _ ≫ qE =
        SSet.const (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qE)) := by
      apply SSet.yonedaEquiv.injective
      exact (SSet.yonedaEquiv_const _).symm
    have hdiag : simplicialLeftConeDiagram.app _ ≫ qE =
        SSet.const (π.app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) v)) := by
      change simplicialJoinInr _ _ ≫ (q ≫ P.functor) ≫ π = _
      rw [← Category.assoc, ← Category.assoc, hq, SSet.const_comp, SSet.const_comp]
    have hlimE : IsLimitDiagram qE := by
      have h := P.isLimitDiagram_comp_functor_projection ht hlim
      rwa [← Category.assoc] at h
    exact ⟨conePointClass (boundaryULiftIso.{u} (j + 1)) qE ha hdiag,
      conePointClass_bijective _ _ ha hdiag hlimE,
      fun p ↦ conePointClass_eq_const_of_edge_eq _ hE ha hdiag
        ((σ.map P.functor).map (simplicialOvercategoryProjection _))
        (((hκ.comp P.functor).apexEdge_comp_edge π).trans
          (congrArg (π.app (op ⦋1⦌)) (hκ.apexEdge_comp_edge P.functor))).symm p⟩
  constructor
  · intro hs h P g
    obtain ⟨cl, hcl, hconst⟩ := fibre h P
    obtain ⟨d, hd⟩ := hcl.2 (simplicialMapClass g)
    obtain ⟨y, hy⟩ := hs (mapπ₀ (spacesHom (P.edge _)).hom d)
    obtain ⟨y', -, hy'⟩ := (P.isPullbackSquare_morphismSquare
      (SSet.yonedaEquiv.symm σ.edge)).exists_π₀_spaces
        (P.yonedaEquiv_symm_edge_source σ) (P.yonedaEquiv_symm_map_functor σ)
        (P.yonedaEquiv_symm_map_projection σ) (P.yonedaEquiv_symm_edge_target σ) y d hy
    obtain ⟨y', rfl⟩ := π₀.mk_surjective y'
    let : (spaces.vertexEquiv (total (P.functor.app (op ⦋0⦌) v))).obj.KanComplex :=
      (spaces.vertexEquiv _).property
    refine (exists_simplex_extension_iff_simplicialMapClass_eq_const _).2 ⟨y', ?_⟩
    exact hd.symm.trans ((congrArg cl hy'.symm).trans (hconst y'))
  · intro H d
    -- Choose the point of the base under `d`.
    let E := SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q)
    obtain ⟨b, hb⟩ := π₀.mk_surjective (mapπ₀ (spacesHom (overVertexEdgeStruct c E)).hom d)
    obtain ⟨h, hh⟩ := exists_edge_onePointSpace c b
    obtain ⟨P⟩ := nonempty_slicePullback spaces_arrowTarget_isCartesianFibration h
    obtain ⟨cl, hcl, hconst⟩ := fibre h P
    obtain ⟨m, -, hm⟩ := (P.isPullbackSquare_objectSquare E).exists_π₀_spaces
      (P.yonedaEquiv_symm_overVertexEdgeStruct_functor E) (P.objectSquare_zero E).symm
      (P.objectSquare_one E).symm (P.yonedaEquiv_symm_overVertexEdgeStruct E)
      (π₀.mk (X := onePointSpace.obj) PUnit.unit) d
      ((congrArg π₀.mk hh).trans hb)
    let : (spaces.vertexEquiv (total (P.functor.app (op ⦋0⦌) v))).obj.KanComplex :=
      (spaces.vertexEquiv _).property
    obtain ⟨g, hg⟩ := simplicialMapClass_surjective _ _ (cl m)
    obtain ⟨p, hp⟩ := (exists_simplex_extension_iff_simplicialMapClass_eq_const g).1 (H h P g)
    have hm' : m = _ := hcl.1 (hg.symm.trans (hp.trans (hconst p).symm))
    refine ⟨mapπ₀ (spacesHom (P.edge v)).hom (π₀.mk p), ?_⟩
    refine Eq.trans ?_ ((congrArg (mapπ₀ (spacesHom (P.edge E)).hom) hm').symm.trans hm)
    exact mapπ₀_comp_of_homMk (P.homMk_edge_naturality σ) _

/-! ### Strict fibres -/

open MonomorphismCriteria in
/-- Two pullback squares over the same cospan have equivalent corners. -/
private theorem exists_isIso_homMk_of_isPullbackSquare {C : SSet.{u}} [C.Quasicategory]
    {s s' : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hs : IsPullbackSquare s) (hs' : IsPullbackSquare s')
    {x a b c x' : C _⦋0⦌} {xa : Edge x a} {xb : Edge x b} {ac : Edge a c} {bc : Edge b c}
    {b' : C _⦋0⦌} {bc' : Edge b' c} {xa' : Edge x' a} {xb' : Edge x' b'}
    (h : IsSquareWithSides s xa xb ac bc) (h' : IsSquareWithSides s' xa' xb' ac bc')
    (hbc : bc.edge = bc'.edge) : ∃ e : Edge x x', IsIso (homMk e) := by
  have : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  obtain ⟨v₀, v₁, F₁, hF₁, h₁₀, -, h₁₂, h₁₃⟩ := exists_edge_of_square h.left h.top h.bottom h.right
  obtain ⟨w₀, w₁, F₂, hF₂, h₂₀, -, h₂₂, h₂₃⟩ :=
    exists_edge_of_square h'.left h'.top h'.bottom h'.right
  obtain rfl : v₁ = w₁ := arrowVertex_ext (h₁₃.symm.trans (hbc.trans h₂₃))
  have hE : IsCartesianEdge (arrowEndpoint C 1) (SSet.yonedaEquiv.symm F₁.edge) := by
    rw [hF₁, isCartesianEdge_arrowTarget_iff_isPullbackSquare, uncurry_curry]
    exact hs
  have hE' : IsCartesianEdge (arrowEndpoint C 1) (SSet.yonedaEquiv.symm F₂.edge) := by
    rw [hF₂, isCartesianEdge_arrowTarget_iff_isPullbackSquare, uncurry_curry]
    exact hs'
  have hedge {v w : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌} (F : Edge v w) (i : Fin 2) :
      SSet.yonedaEquiv.symm F.edge ≫ arrowEndpoint C i =
        SSet.yonedaEquiv.symm (F.map (arrowEndpoint C i)).edge :=
    SSet.yonedaEquiv_symm_comp _ _
  obtain ⟨τ, hτ₀, hτ₁, hτt⟩ := exists_triangle_of_isCartesianEdge (arrowEndpoint C 1) hE'
    (e := SSet.yonedaEquiv.symm F₁.edge)
    (by rw [F₁.δ_zero_yonedaEquiv_symm, F₂.δ_zero_yonedaEquiv_symm])
    (by rw [hedge, hedge, ← h₁₂, ← h₂₂])
  have key := isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last (arrowEndpoint C 1) τ
    (by rw [hτ₀]; exact hE')
  let D := stdSimplex.δ (2 : Fin 3) ≫ τ
  have hDc : IsCartesianEdge (arrowEndpoint C 1) D := key.2 (by rw [hτ₁]; exact hE)
  have hDt : IsEquivalenceEdge (D ≫ arrowEndpoint C 1) := by
    dsimp only [D]
    rw [Category.assoc, hτt, ← Category.assoc, stdSimplex_δ_two_comp_σ_zero, Category.assoc]
    exact isEquivalenceEdge_comp_const (stdSimplex.σ 0) _
  have hsrc : stdSimplex.δ 1 ≫ D = SSet.yonedaEquiv.symm v₀ := by
    dsimp only [D]
    rw [← Category.assoc, stdSimplex_δ_one_δ_two, Category.assoc, hτ₁,
      F₁.δ_one_yonedaEquiv_symm]
  have htgt : stdSimplex.δ 0 ≫ D = SSet.yonedaEquiv.symm w₀ := by
    dsimp only [D]
    rw [← Category.assoc, stdSimplex_δ_zero_δ_two, Category.assoc, hτ₀,
      F₂.δ_one_yonedaEquiv_symm]
  let DE : Edge v₀ w₀ := Edge.mk (SSet.yonedaEquiv D)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, hsrc, Equiv.apply_symm_apply])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, htgt, Equiv.apply_symm_apply])
  have hD : IsIso (homMk DE) := by
    refine (isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map (arrowEndpoint C 1) DE).2 ⟨?_, ?_⟩
    · change IsCartesianEdge _ (SSet.yonedaEquiv.symm (SSet.yonedaEquiv D))
      rwa [Equiv.symm_apply_apply]
    · exact isIso_homMk_of_edge_eq _ _ (SSet.yonedaEquiv_comp _ _) hDt
  have hs₀ : IsIso (homMk (DE.map (arrowEndpoint C 0))) :=
    Functor.map_isIso (SSet.hoFunctor.map (arrowEndpoint C 0)).toFunctor (homMk DE)
  have hx : x = (arrowEndpoint C 0).app (op ⦋0⦌) v₀ := xa.src_eq.symm.trans
    ((congrArg (C.δ 1) h₁₀).trans (arrowVertexEdge v₀).src_eq)
  have hx' : x' = (arrowEndpoint C 0).app (op ⦋0⦌) w₀ := xa'.src_eq.symm.trans
    ((congrArg (C.δ 1) h₂₀).trans (arrowVertexEdge w₀).src_eq)
  subst hx hx'
  exact ⟨_, hs₀⟩

/-- A map of Kan complexes which is an equivalence in `spaces` is a homotopy equivalence. The
converse
is `isIso_homMk_spacesEdgeOfHom`. -/
theorem hasSimplicialHomotopyInverse_of_isIso_homMk {X Y : KanCat.{u}} (f : X ⟶ Y)
    (h : IsIso (homMk (spacesEdgeOfHom f))) : HasSimplicialHomotopyInverse f.hom := by
  let := X.property
  let := Y.property
  rw [← isTruncatedKanMap_neg_two_iff, ← isTruncatedMorphism_spacesEdge_iff,
    spacesEdge_eq_spacesEdgeOfHom, isTruncatedMorphism_neg_two_iff_isIso]
  exact h

/-- Bounding of spheres is invariant under homotopy equivalences. -/
private theorem SpheresBound.of_isIso {j : ℕ} {x y : spaces.{u} _⦋0⦌} (e : Edge x y)
    (he : IsIso (homMk e)) (h : SpheresBound j (spaces.vertexEquiv y).obj) :
    SpheresBound j (spaces.vertexEquiv x).obj := by
  let : (spaces.vertexEquiv x).obj.KanComplex := (spaces.vertexEquiv x).property
  let : (spaces.vertexEquiv y).obj.KanComplex := (spaces.vertexEquiv y).property
  obtain ⟨t, ⟨H⟩, -⟩ : HasSimplicialHomotopyInverse (spacesHom e).hom := by
    obtain ⟨X, rfl⟩ := spaces.vertexEquiv.symm.surjective x
    obtain ⟨Y, rfl⟩ := spaces.vertexEquiv.symm.surjective y
    refine hasSimplicialHomotopyInverse_of_isIso_homMk (X := X) (Y := Y) (spacesHom e) ?_
    exact isIso_homMk_of_edge_eq e _ (congrArg Edge.edge (spacesEdgeOfHom_spacesHom e)).symm he
  intro g
  obtain ⟨φ, hφ⟩ := h (g ≫ (spacesHom e).hom)
  obtain ⟨z, hz⟩ := (exists_simplex_extension_iff_simplicialMapClass_eq_const
    ((g ≫ (spacesHom e).hom) ≫ t)).1 ⟨φ ≫ t, by rw [← Category.assoc, hφ]⟩
  refine (exists_simplex_extension_iff_simplicialMapClass_eq_const g).2 ⟨z, ?_⟩
  rw [← hz, Category.assoc]
  refine ((simplicialMapClass_eq_iff_homotopy _ _).2 ?_).symm
  simpa only [Category.comp_id] using
    LeanFormalizations.Quasicategories.KanHomotopyCategory.homotopy_precomp g H

/-- The spheres in the fibres of a map of simplicial sets bound disks in the fibres. -/
private def FibreSpheresBound (n : ℕ) {Y X : SSet.{u}} (p : Y ⟶ X) : Prop :=
  ∀ (x : X _⦋0⦌) (g : (∂Δ[n] : SSet.{u}) ⟶ Y), g ≫ p = SSet.const x →
    ∃ φ : (Δ[n] : SSet.{u}) ⟶ Y, (SSet.boundary n).ι ≫ φ = g ∧ φ ≫ p = SSet.const x

private theorem comp_pointHom {A : SSet.{u}} (a : A ⟶ onePointSpace.{u}.obj) {X : KanCat.{u}}
    (x : X.obj _⦋0⦌) : a ≫ (pointHom x).hom = SSet.const x :=
  SSet.comp_const _ _

private theorem exists_strictFibre {Y X : KanCat.{u}} (p : Y ⟶ X)
    [HomotopicalAlgebra.Fibration p.hom]
    (x : X.obj _⦋0⦌) (P : SlicePullback (SSet.const (spaces.ofKan onePointSpace.{u}))
      (SSet.const (spaces.ofKan X)) (SSet.yonedaEquiv.symm (spacesEdgeOfHom (pointHom x)).edge)) :
    ∃ (Q : KanCat.{u}) (q : Q.obj ⟶ onePointSpace.obj) (r : Q.obj ⟶ Y.obj)
      (_ : IsPullback q r (pointHom x).hom p.hom),
      (∃ e : Edge (total (c := spaces.ofKan onePointSpace.{u}) (P.functor.app (op ⦋0⦌)
        (overcategoryVertex (spacesEdgeOfHom p)))) (spaces.ofKan Q), IsIso (homMk e)) ∧
      ∃ e : Edge (spaces.ofKan Q) (total (c := spaces.ofKan onePointSpace.{u})
        (P.functor.app (op ⦋0⦌) (overcategoryVertex (spacesEdgeOfHom p)))), IsIso (homMk e) := by
  let := X.property
  let := Y.property
  let := onePointSpace.{u}.property
  have hQ := IsPullback.of_hasPullback (pointHom x).hom p.hom
  have : (pullback (pointHom x).hom p.hom).KanComplex := kanComplex_of_isPullback hQ.flip
  let Q : KanCat.{u} := KanCat.of (pullback (pointHom x).hom p.hom)
  let q₁ : Q ⟶ onePointSpace := ObjectProperty.homMk (pullback.fst (pointHom x).hom p.hom)
  let q₂ : Q ⟶ Y := ObjectProperty.homMk (pullback.snd (pointHom x).hom p.hom)
  have h₂ := isSquareWithSides_strictKanSquareNerve q₁ q₂ (pointHom x) p hQ.w
  have hs₂ := isPullbackSquare_strictKanSquareNerve_of_fibration_bottom _ _ _ _ hQ
  let v := overcategoryVertex (spacesEdgeOfHom p)
  have h₁ : IsSquareWithSides (P.objectSquare v) (overVertexEdgeStruct _ (P.functor.app _ v))
      (P.edge v) (spacesEdgeOfHom (pointHom x)) (overVertexEdgeStruct _ v) :=
    ⟨P.yonedaEquiv_symm_overVertexEdgeStruct_functor v, (P.objectSquare_zero v).symm,
      (P.objectSquare_one v).symm, P.yonedaEquiv_symm_overVertexEdgeStruct v⟩
  have hv : (overVertexEdgeStruct _ v).edge = (spacesEdgeOfHom p).edge :=
    overVertexEdgeStruct_overcategoryVertex _
  have hs₁ := P.isPullbackSquare_objectSquare v
  exact ⟨Q, _, _, hQ, exists_isIso_homMk_of_isPullbackSquare hs₁ hs₂ h₁ h₂ hv,
    exists_isIso_homMk_of_isPullbackSquare hs₂ hs₁ h₂ h₁ hv.symm⟩

/-- **Homotopy groups of a Kan fibration.** -/
private theorem hasTrivialHomotopyGroup_spacesEdgeOfHom_iff {Y X : KanCat.{u}} (p : Y ⟶ X)
    [HomotopicalAlgebra.Fibration p.hom] (j : ℕ) :
    HasTrivialHomotopyGroup (overcategoryVertex (spacesEdgeOfHom p)) j ↔
      FibreSpheresBound (j + 1) p.hom := by
  rw [hasTrivialHomotopyGroup_spaces_iff]
  constructor
  · intro H x g hg
    obtain ⟨P⟩ := nonempty_slicePullback spaces_arrowTarget_isCartesianFibration
      (spacesEdgeOfHom (pointHom x))
    obtain ⟨Q, q, r, hQ, -, e, he⟩ := exists_strictFibre p x P
    let k : (∂Δ[j + 1] : SSet.{u}) ⟶ onePointSpace.obj := SSet.const (Y := onePointSpace.obj)
      PUnit.unit
    obtain ⟨(φ : (Δ[j + 1] : SSet.{u}) ⟶ Q.obj), hφ⟩ :=
      (H _ P).of_isIso e he (hQ.lift k g ((comp_pointHom k x).trans hg.symm))
    change (SSet.boundary (j + 1)).ι ≫ φ = (hQ.lift k g _ : _ ⟶ Q.obj) at hφ
    refine ⟨φ ≫ r, ?_, ?_⟩
    · rw [← Category.assoc, hφ, hQ.lift_snd]
    · rw [Category.assoc, ← hQ.w, ← Category.assoc, comp_pointHom]
  · intro H h P
    obtain ⟨x, rfl⟩ : ∃ x, h = spacesEdgeOfHom (pointHom x) :=
      ⟨_, (spacesEdgeOfHom_spacesHom h).symm.trans (congrArg spacesEdgeOfHom (eq_pointHom _))⟩
    obtain ⟨Q, q, r, hQ, ⟨e, he⟩, -⟩ := exists_strictFibre p x P
    refine SpheresBound.of_isIso e he fun (g : _ ⟶ Q.obj) ↦ ?_
    change ∃ φ : (Δ[j + 1] : SSet.{u}) ⟶ Q.obj, (SSet.boundary (j + 1)).ι ≫ φ = g
    obtain ⟨φ, hφ, hφ'⟩ := H x (g ≫ r)
      (by rw [Category.assoc, ← hQ.w, ← Category.assoc, comp_pointHom])
    let k : (Δ[j + 1] : SSet.{u}) ⟶ onePointSpace.obj := SSet.const (Y := onePointSpace.obj)
      PUnit.unit
    refine ⟨hQ.lift k φ ((comp_pointHom k x).trans hφ'.symm), hQ.hom_ext ?_ ?_⟩
    · ext
      exact Subsingleton.elim (α := PUnit) _ _
    · rw [Category.assoc, hQ.lift_snd, hφ]

private theorem anodyneExtensions_δ_zero :
    anodyneExtensions (stdSimplex.δ.{u} (0 : Fin 2)) := by
  have hhorn : horn.{u} 1 (1 : Fin 2) = stdSimplex.face {(0 : Fin 2)}ᶜ := by
    apply le_antisymm _ (face_le_horn (0 : Fin 2) (1 : Fin 2) (by decide))
    rw [horn_eq_iSup]
    apply iSup_le
    intro k
    obtain ⟨k, hk⟩ := k
    fin_cases k
    · exact le_rfl
    · exact (hk rfl).elim
  let e : (stdSimplex.face.{u} {(0 : Fin 2)}ᶜ : SSet.{u}) ≅ (horn 1 (1 : Fin 2) : SSet.{u}) :=
    ⟨Subcomplex.homOfLE hhorn.ge, Subcomplex.homOfLE hhorn.le, rfl, rfl⟩
  apply (anodyneExtensions.arrow_mk_iso_iff
    (Arrow.isoMk ((stdSimplex.faceSingletonComplIso 0) ≪≫ e) (Iso.refl _) ?_)).2
  · exact anodyneExtensions.horn_ι 1
  · change ((stdSimplex.faceSingletonComplIso 0).hom ≫
      Subcomplex.homOfLE hhorn.ge) ≫ (horn 1 (1 : Fin 2)).ι =
        stdSimplex.δ (0 : Fin 2) ≫ 𝟙 _
    rw [Category.assoc, Subcomplex.homOfLE_ι, stdSimplex.faceSingletonComplIso_hom_ι,
      Category.comp_id]

private theorem anodyneExtensions_δ (i : Fin 2) :
    anodyneExtensions (stdSimplex.δ.{u} i) := by
  fin_cases i
  · exact anodyneExtensions_δ_zero
  · exact LeanFormalizations.CompleteSegalSpaces.anodyneExtensions_initialVertexStdSimplexOne

private theorem whiskerLeft_δ_zero_eq (A : SSet.{u}) :
    A ◁ stdSimplex.δ.{u} (0 : Fin 2) = fst A (Δ[0] : SSet.{u}) ≫ SSet.ι₁ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [SSet.ι₁]
  · simp [SSet.ι₁, stdSimplex.δ_zero_eq_const, SSet.comp_const]

private theorem whiskerLeft_δ_one_eq (A : SSet.{u}) :
    A ◁ stdSimplex.δ.{u} (1 : Fin 2) = fst A (Δ[0] : SSet.{u}) ≫ SSet.ι₀ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [SSet.ι₀]
  · simp [SSet.ι₀, stdSimplex.δ_one_eq_const, SSet.comp_const]

/-- **Relative homotopy lifting.** Let `i : A ⟶ B` be a monomorphism and `p` a Kan fibration. A
homotopy `G` of maps to the base lifts, if a lift over `A` and a lift of one of its two ends are
given and agree. The end is `ι`, induced by the vertex `j` of `Δ¹`. -/
private theorem exists_homotopy_lift {A B X Y : SSet.{u}} (i : A ⟶ B) [Mono i] (p : X ⟶ Y)
    [HomotopicalAlgebra.Fibration p] {ι : ∀ Z : SSet.{u}, Z ⟶ Z ⊗ Δ[1]}
    {j : (Δ[0] : SSet.{u}) ⟶ Δ[1]} (hj : anodyneExtensions j)
    (hι : ∀ Z, Z ◁ j = fst Z (Δ[0] : SSet.{u}) ≫ ι Z)
    {F : A ⊗ Δ[1] ⟶ X} {G : B ⊗ Δ[1] ⟶ Y} (hFG : F ≫ p = i ▷ Δ[1] ≫ G)
    {E : B ⟶ X} (hEF : i ≫ E = ι A ≫ F) (hEG : E ≫ p = ι B ≫ G) :
    ∃ F' : B ⊗ Δ[1] ⟶ X, i ▷ Δ[1] ≫ F' = F ∧ ι B ≫ F' = E ∧ F' ≫ p = G := by
  have hp := (HomotopicalAlgebra.fibration_iff p).1 inferInstance
  let pp := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i j
  let lower := fst B (Δ[0] : SSet.{u}) ≫ E
  have compat : i ▷ (Δ[0] : SSet.{u}) ≫ lower = A ◁ j ≫ F := by
    change i ▷ (Δ[0] : SSet.{u}) ≫ fst B (Δ[0] : SSet.{u}) ≫ E = A ◁ j ≫ F
    rw [hι, ← Category.assoc (i ▷ _), CartesianMonoidalCategory.whiskerRight_fst,
      Category.assoc, hEF, Category.assoc]
  let a := pp.isPushout.desc lower F compat
  let sq : CommSq a pp.ι p G := ⟨by
    apply pp.isPushout.hom_ext
    · rw [← Category.assoc, pp.isPushout.inl_desc, ← Category.assoc pp.inl, pp.inl_ι]
      change (fst B (Δ[0] : SSet.{u}) ≫ E) ≫ p = B ◁ j ≫ G
      rw [hι, Category.assoc, hEG, Category.assoc]
    · rw [← Category.assoc, pp.isPushout.inr_desc, ← Category.assoc pp.inr, pp.inr_ι, hFG]
      rfl⟩
  obtain ⟨l⟩ := ((SSet.anodyneExtensions_pushoutObjObjι pp hj p hp).sq_hasLift sq).exists_lift
  have hr : pp.inr ≫ pp.ι = i ▷ (Δ[1] : SSet.{u}) := pp.inr_ι
  have hl : pp.inl ≫ pp.ι = B ◁ j := pp.inl_ι
  refine ⟨l.l, ?_, ?_, l.fac_right⟩
  · rw [← hr, Category.assoc, l.fac_left]
    exact pp.isPushout.inr_desc _ _ _
  · have h : fst B (Δ[0] : SSet.{u}) ≫ ι B ≫ l.l = fst B (Δ[0] : SSet.{u}) ≫ E := by
      rw [← Category.assoc, ← hι, ← hl, Category.assoc, l.fac_left]
      exact pp.isPushout.inl_desc _ _ _
    let e : B ⟶ B ⊗ (Δ[0] : SSet.{u}) := lift (𝟙 B) (stdSimplex.isTerminalObj₀.from B)
    have he : e ≫ fst B (Δ[0] : SSet.{u}) = 𝟙 B := CartesianMonoidalCategory.lift_fst _ _
    simpa only [← Category.assoc, he, Category.id_comp] using congrArg (e ≫ ·) h

/-- A map which is homotopic to a Kan fibration through a homotopy equivalence over the base has
the lifting properties of the fibration. Precisely, let `f = i ≫ p` with `p` a Kan fibration
onto a Kan complex, and let `i` have a right homotopy inverse. If `f` lifts a monomorphism, then
so does `p`. -/
private theorem hasLiftingProperty_of_comp {A B K E Y : SSet.{u}} (m : A ⟶ B) [Mono m]
    (i : K ⟶ E) (p : E ⟶ Y) [HomotopicalAlgebra.Fibration p] [Y.KanComplex] (t : E ⟶ K)
    (H : SSet.Homotopy (t ≫ i) (𝟙 E)) (h : HasLiftingProperty m (i ≫ p)) :
    HasLiftingProperty m p := by
  refine ⟨fun {a g} sq ↦ ?_⟩
  let F : A ⊗ (Δ[1] : SSet.{u}) ⟶ E := a ▷ Δ[1] ≫ H.h
  have hF₀ : SSet.ι₀ ≫ F = a ≫ t ≫ i := by rw [SSet.ι₀_comp_assoc, H.h₀]
  have hF₁ : SSet.ι₁ ≫ F = a := by rw [SSet.ι₁_comp_assoc, H.h₁, Category.comp_id]
  -- Move `g` along the homotopy.
  obtain ⟨G, hG, hG₁, -⟩ := exists_homotopy_lift m (terminal.from Y) (ι := fun _ ↦ SSet.ι₁)
    (anodyneExtensions_δ 0) whiskerLeft_δ_zero_eq (F := F ≫ p) (G := terminal.from _) (E := g)
    (terminal.hom_ext _ _) (by rw [← Category.assoc, hF₁, sq.w]) (terminal.hom_ext _ _)
  have sq' : CommSq (a ≫ t) m (i ≫ p) (SSet.ι₀ ≫ G) := ⟨by
    rw [← SSet.ι₀_comp_assoc, hG, ← Category.assoc ι₀, hF₀, Category.assoc, Category.assoc,
      Category.assoc]⟩
  -- Lift it there, and move the lift back.
  obtain ⟨F', hF', -, hF'p⟩ := exists_homotopy_lift m p (ι := fun _ ↦ SSet.ι₀)
    (anodyneExtensions_δ 1) whiskerLeft_δ_one_eq (F := F) (G := G) (E := sq'.lift ≫ i) hG.symm
    (by rw [← Category.assoc, sq'.fac_left, hF₀, Category.assoc])
    (by rw [Category.assoc, sq'.fac_right])
  refine CommSq.HasLift.mk' ⟨SSet.ι₁ ≫ F', ?_, ?_⟩
  · rw [← SSet.ι₁_comp_assoc, hF', hF₁]
  · rw [Category.assoc, hF'p, hG₁]

open HomotopicalAlgebra LeanFormalizations.Quasicategories in
/-- A Kan fibration whose fibres have fillers for `(n - 1)`-spheres lifts `∂Δⁿ ⟶ Δⁿ`. The simplex is
contracted to its first vertex, and the lifting problem is transported to the fibre there. -/
private theorem hasLiftingProperty_of_fibreSpheresBound {X Y : SSet.{u}} (p : X ⟶ Y) [Fibration p]
    (n : ℕ) (hv : FibreSpheresBound n p) :
    HasLiftingProperty (SSet.boundary.{u} n).ι p := by
  have hp := (HomotopicalAlgebra.fibration_iff p).1 inferInstance
  refine ⟨fun {a g} sq ↦ ?_⟩
  let A : SSet.{u} := SSet.boundary.{u} n
  let i : A ⟶ Δ[n] := (SSet.boundary.{u} n).ι
  have : Mono i := inferInstanceAs (Mono (SSet.boundary.{u} n).ι)
  have hsq : a ≫ p = i ≫ g := sq.w
  let c : (Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[n] := standardSimplexCylinderCollapse.{u} n
  have hc₀ : SSet.ι₀ ≫ c = SSet.const (stdSimplex.obj₀Equiv.symm 0) :=
    (standardSimplexCylinderCollapse_endpoints.{u} n).1
  have hc₁ : SSet.ι₁ ≫ c = 𝟙 _ := (standardSimplexCylinderCollapse_endpoints.{u} n).2
  let sq₁ : CommSq (fst A (Δ[0] : SSet.{u}) ≫ a) (A ◁ stdSimplex.δ (0 : Fin 2)) p
      (i ▷ (Δ[1] : SSet.{u}) ≫ c ≫ g) := ⟨by
    simp only [whiskerLeft_δ_zero_eq, Category.assoc, SSet.ι₁_comp_assoc, reassoc_of% hc₁, hsq]⟩
  obtain ⟨fill₁⟩ := (((anodyneExtensions_δ 0).whiskerLeft A p hp).sq_hasLift sq₁).exists_lift
  let F : A ⊗ (Δ[1] : SSet.{u}) ⟶ X := fill₁.l
  have hF : F ≫ p = i ▷ (Δ[1] : SSet.{u}) ≫ c ≫ g := fill₁.fac_right
  have hF₁ : SSet.ι₁ ≫ F = a := by
    have h : fst A (Δ[0] : SSet.{u}) ≫ SSet.ι₁ ≫ F = fst A (Δ[0] : SSet.{u}) ≫ a := by
      rw [← Category.assoc, ← whiskerLeft_δ_zero_eq]
      exact fill₁.fac_left
    let e : A ⟶ A ⊗ (Δ[0] : SSet.{u}) := lift (𝟙 A) (stdSimplex.isTerminalObj₀.from A)
    have he : e ≫ fst A (Δ[0] : SSet.{u}) = 𝟙 A := CartesianMonoidalCategory.lift_fst _ _
    simpa only [← Category.assoc, he, Category.id_comp] using congrArg (e ≫ ·) h
  have hF₀ : (SSet.ι₀ ≫ F) ≫ p =
      SSet.const (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) := by
    rw [Category.assoc, hF, SSet.ι₀_comp_assoc, reassoc_of% hc₀, SSet.const_comp, SSet.comp_const]
  obtain ⟨E, hE₁, hE₂⟩ := hv _ (SSet.ι₀ ≫ F) hF₀
  obtain ⟨F', hF', -, hF'p⟩ := exists_homotopy_lift i p (ι := fun _ ↦ SSet.ι₀)
    (anodyneExtensions_δ 1) whiskerLeft_δ_one_eq (F := F) (G := c ≫ g) hF hE₁
    (by rw [hE₂, reassoc_of% hc₀, SSet.const_comp])
  refine CommSq.HasLift.mk' ⟨SSet.ι₁ ≫ F', ?_, ?_⟩
  · change i ≫ SSet.ι₁ ≫ F' = a
    rw [← SSet.ι₁_comp_assoc, hF', hF₁]
  · rw [Category.assoc, hF'p, reassoc_of% hc₁]

private theorem fibreSpheresBound_iff {X Y : SSet.{u}} (p : X ⟶ Y)
    [HomotopicalAlgebra.Fibration p] (n : ℕ) :
    FibreSpheresBound n p ↔ HasLiftingProperty (SSet.boundary.{u} n).ι p := by
  refine ⟨hasLiftingProperty_of_fibreSpheresBound p n, fun h x g hg ↦ ?_⟩
  have sq : CommSq g (SSet.boundary.{u} n).ι p (SSet.const x) :=
    ⟨hg.trans (SSet.comp_const _ _).symm⟩
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

/-- The image of a Kan fibration on vertices is a union of path components. -/
private theorem exists_app_eq_iff_of_edge {X Y : SSet.{u}} (p : X ⟶ Y)
    [HomotopicalAlgebra.Fibration p] {a b : Y _⦋0⦌} (e : Edge a b) :
    (∃ x, p.app (op ⦋0⦌) x = a) ↔ ∃ x, p.app (op ⦋0⦌) x = b := by
  have hp := (HomotopicalAlgebra.fibration_iff p).1 inferInstance
  have key (i i' : Fin 2) (c d : Y _⦋0⦌)
      (hc : stdSimplex.δ i ≫ SSet.yonedaEquiv.symm e.edge = SSet.yonedaEquiv.symm c)
      (hd : stdSimplex.δ i' ≫ SSet.yonedaEquiv.symm e.edge = SSet.yonedaEquiv.symm d)
      (h : ∃ x, p.app (op ⦋0⦌) x = c) : ∃ x, p.app (op ⦋0⦌) x = d := by
    obtain ⟨x, rfl⟩ := h
    have sq : CommSq (SSet.yonedaEquiv.symm x) (stdSimplex.δ i) p
        (SSet.yonedaEquiv.symm e.edge) := ⟨by rw [hc, SSet.yonedaEquiv_symm_comp]⟩
    have := (anodyneExtensions_δ i p hp).sq_hasLift sq
    refine ⟨SSet.yonedaEquiv (stdSimplex.δ i' ≫ sq.lift), ?_⟩
    rw [← SSet.yonedaEquiv_comp, Category.assoc, sq.fac_right, hd, Equiv.apply_symm_apply]
  exact ⟨key 1 0 a b e.δ_one_yonedaEquiv_symm e.δ_zero_yonedaEquiv_symm,
    key 0 1 b a e.δ_zero_yonedaEquiv_symm e.δ_one_yonedaEquiv_symm⟩

private theorem subsingleton_boundary_zero_hom (Z : SSet.{u}) :
    Subsingleton ((SSet.boundary.{u} 0 : SSet.{u}) ⟶ Z) := by
  rw [boundary_zero]
  exact ⟨fun _ _ ↦ Subcomplex.isInitialBot.hom_ext _ _⟩

/-- A Kan fibration is surjective on path components exactly when it is surjective on vertices,
that is, when it lifts `∂Δ⁰ ⟶ Δ⁰`. -/
private theorem surjective_mapπ₀_iff {X Y : SSet.{u}} (p : X ⟶ Y)
    [HomotopicalAlgebra.Fibration p] :
    Function.Surjective (mapπ₀ p) ↔ HasLiftingProperty (SSet.boundary.{u} 0).ι p := by
  constructor
  · intro h
    refine ⟨fun {a g} sq ↦ ?_⟩
    obtain ⟨c, hc⟩ := h (π₀.mk (SSet.yonedaEquiv g))
    obtain ⟨x, rfl⟩ := π₀.mk_surjective c
    have hrel : ∀ {a b : Y _⦋0⦌}, Relation.EqvGen π₀Rel a b →
        ((∃ x, p.app (op ⦋0⦌) x = a) ↔ ∃ x, p.app (op ⦋0⦌) x = b) := by
      intro a b h
      induction h with
      | rel a b h => exact exists_app_eq_iff_of_edge p h.some
      | refl a => exact Iff.rfl
      | symm a b _ h => exact h.symm
      | trans a b c _ _ h h' => exact h.trans h'
    obtain ⟨y, hy⟩ := (hrel ((π₀.mk_eq_mk_iff _ _).1 hc)).1 ⟨x, rfl⟩
    refine CommSq.HasLift.mk' ⟨SSet.yonedaEquiv.symm y, ?_, ?_⟩
    · have := subsingleton_boundary_zero_hom X
      exact Subsingleton.elim _ _
    · rw [SSet.yonedaEquiv_symm_comp, hy, Equiv.symm_apply_apply]
  · intro h c
    obtain ⟨y, rfl⟩ := π₀.mk_surjective c
    have hsub (Z : SSet.{u}) : Subsingleton ((SSet.boundary.{u} 0 : SSet.{u}) ⟶ Z) :=
      subsingleton_boundary_zero_hom Z
    have sq : CommSq ((Subcomplex.eqToIso boundary_zero).hom ≫ Subcomplex.isInitialBot.to X)
      (SSet.boundary.{u} 0).ι p (SSet.yonedaEquiv.symm y) := ⟨Subsingleton.elim _ _⟩
    refine ⟨π₀.mk (SSet.yonedaEquiv sq.lift), ?_⟩
    rw [mapπ₀_mk, ← SSet.yonedaEquiv_comp, sq.fac_right, Equiv.apply_symm_apply]

/-- **Connective maps of spaces.** Let `p : Y ⟶ X` be a Kan fibration between Kan complexes and
`n ≥ -1`. Then `p` is an `n`-connective morphism of `spaces` exactly when it has the right lifting
property against the inclusions `∂Δᵏ ⟶ Δᵏ` for `k ≤ n`. -/
theorem isNConnective_spacesEdgeOfHom_iff {Y X : KanCat.{u}} (p : Y ⟶ X)
    [HomotopicalAlgebra.Fibration p.hom] (n : WithBot (WithTop ℕ)) :
    IsNConnective n (spacesEdgeOfHom p) ↔ ∀ k : ℕ, ((k : WithTop ℕ) : WithBot (WithTop ℕ)) ≤ n →
      HasLiftingProperty (SSet.boundary.{u} k).ι p.hom := by
  induction n with
  | bot => exact ⟨fun _ k hk ↦ absurd hk (by simp), fun _ ↦ trivial⟩
  | coe n =>
    have h₀ : IsEffectiveEpimorphism (spacesEdgeOfHom p) ↔
        HasLiftingProperty (SSet.boundary.{u} 0).ι p.hom :=
      (isEffectiveEpimorphism_spaces_iff_surjective_mapπ₀ _).trans
        (by rw [spacesHom_spacesEdgeOfHom]; exact surjective_mapπ₀_iff p.hom)
    rw [isNConnective_coe_iff, h₀]
    simp only [hasTrivialHomotopyGroup_spacesEdgeOfHom_iff, fibreSpheresBound_iff,
      WithBot.coe_le_coe]
    have hlt (k : ℕ) : (k : WithTop ℕ) < n ↔ ((k + 1 : ℕ) : WithTop ℕ) ≤ n := by
      induction n with
      | top => simp
      | coe n =>
        exact WithTop.coe_lt_coe.trans (Nat.lt_iff_add_one_le.trans WithTop.coe_le_coe.symm)
    constructor
    · rintro ⟨h₀, h⟩ (_ | k) hk
      · exact h₀
      · exact h k ((hlt k).2 hk)
    · exact fun h ↦ ⟨h 0 (by simp), fun k hk ↦ h (k + 1) ((hlt k).1 hk)⟩

/-- A weak homotopy equivalence of Kan complexes is an equivalence in `spaces`. -/
theorem isIso_homMk_spacesEdgeOfHom_of_weakEquivalence {A B : KanCat.{u}} (e : A ⟶ B)
    (he : simplicialGeometricWeakEquivalences e.hom) : IsIso (homMk (spacesEdgeOfHom e)) := by
  let := A.property
  let := B.property
  exact isIso_homMk_spacesEdgeOfHom e ((isIso_toKanHomotopyCategory_map_iff_of_kan e.hom).1
    ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map e.hom).1 he))

/-- **Connectivity is invariant under weak homotopy equivalences.** In a commutative square of Kan
complexes whose vertical maps are weak homotopy equivalences, one horizontal map is `n`-connective
exactly when the other one is. -/
theorem isNConnective_spacesEdgeOfHom_iff_of_weakEquivalences {Y X Y' X' : KanCat.{u}}
    {f : Y ⟶ X} {g : Y' ⟶ X'} (a : Y ⟶ Y') (b : X ⟶ X') (w : f ≫ b = a ≫ g)
    (ha : simplicialGeometricWeakEquivalences a.hom)
    (hb : simplicialGeometricWeakEquivalences b.hom) (n : WithBot (WithTop ℕ)) :
    IsNConnective n (spacesEdgeOfHom f) ↔ IsNConnective n (spacesEdgeOfHom g) := by
  have := isIso_homMk_spacesEdgeOfHom_of_weakEquivalence a ha
  have := isIso_homMk_spacesEdgeOfHom_of_weakEquivalence b hb
  refine isNConnective_iff_of_commSq (asIso (homMk (spacesEdgeOfHom a)))
    (asIso (homMk (spacesEdgeOfHom b))) ?_ n
  rw [asIso_hom, asIso_hom, ← homMk_spacesEdgeOfHom_comp, ← homMk_spacesEdgeOfHom_comp, w]

/-- A map of Kan complexes which has the right lifting property against `∂Δᵏ ⟶ Δᵏ` for all `k ≤ n`
is an `n`-connective morphism of `spaces`. It need not be a Kan fibration. -/
theorem isNConnective_spacesEdgeOfHom_of_hasLiftingProperty {Y X : KanCat.{u}} (f : Y ⟶ X)
    (n : WithBot (WithTop ℕ)) (h : ∀ k : ℕ, ((k : WithTop ℕ) : WithBot (WithTop ℕ)) ≤ n →
      HasLiftingProperty (SSet.boundary.{u} k).ι f.hom) :
    IsNConnective n (spacesEdgeOfHom f) := by
  let := Y.property
  let := X.property
  obtain ⟨R⟩ := KanFibrationReplacement.nonempty f.hom
  have := R.kanComplex_obj
  let R' : KanCat.{u} := KanCat.of R.obj
  let i : Y ⟶ R' := ObjectProperty.homMk R.i
  let p : R' ⟶ X := ObjectProperty.homMk R.p
  have : HomotopicalAlgebra.Fibration p.hom := R.fibration
  have hi := R.hasSimplicialHomotopyInverse
  refine (isNConnective_spacesEdgeOfHom_iff_of_weakEquivalences i (𝟙 X)
    (ObjectProperty.hom_ext _ ((Category.comp_id _).trans R.fac.symm))
    (simplicialGeometricWeakEquivalences_of_homotopyInverse hi) ?_ n).2
      ((isNConnective_spacesEdgeOfHom_iff p n).2 fun k hk ↦ ?_)
  · rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map]
    rw [ObjectProperty.FullSubcategory.id_hom]
    infer_instance
  · obtain ⟨t, -, ⟨H⟩⟩ := hi
    refine hasLiftingProperty_of_comp _ R.i R.p t H ?_
    rw [R.fac]
    exact h k hk

end

end HigherToposTheory
