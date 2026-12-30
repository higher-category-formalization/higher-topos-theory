module

public import HigherToposTheory.Chapter5.SpacesFunctionCotensor
public import HigherToposTheory.Chapter6.SphereHomotopyGroupsInfinityTopos
public import HigherToposTheory.Chapter7.InfinityToposPoints
public import HigherToposTheory.Chapter7.LocalSurjectivityOnSections
public import HigherToposTheory.Chapter7.PullbackSquareFibres
public import HigherToposTheory.Foundations.SimplicialHomotopyGroupsPointedSpheres
import all HigherToposTheory.Chapter6.ArrowSquares
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import LeanFormalizations.Quasicategories.BasedKanMappingLoops
import LeanFormalizations.Quasicategories.CylinderMappingFiber
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism
import HigherToposTheory.Chapter6.LocalizationPrecomposition
import HigherToposTheory.Chapter6.SelfProductSquares
import HigherToposTheory.Chapter6.SliceProducts
import HigherToposTheory.Chapter6.SphereHomotopyGroupsDiagonal

/-!
# The fibres of the homotopy groups of a space

HTT Remark 6.5.1.6, printed p. 660. Let `X` be a Kan complex, regarded as an object of the
∞-topos `spaces`, let `x` be a vertex of `X`, and let `(t, b)` be the homotopy group `πₙ(X)` of HTT
Definition 6.5.1.1: `t` is the `0`-truncation of the evaluation `X ^ Sⁿ ⟶ X` in the slice over `X`,
and `b : id_X ⟶ t` is its base point. We pull back along the point `x : * ⟶ X`.

- `IsSphereHomotopyGroup.exists_equiv_simplicialHomotopyGroup`: the pullback `x^* t` is a discrete
  object, and there is a bijection `E` from the simplicial homotopy group
  `SimplicialHomotopyGroup X n x` to its set of path components. It sends the class of `1` to the
  base point given by `b`. Moreover, there are a map `ρ` over `X` from the space of all spheres to
  `t` and a lift `κ` of `ρ` from the space of pointed spheres to `x^* t`, both in the homotopy
  category, such that `E` is `equivPointedSphereMapSpace` followed by the map induced by `κ`.
- `nonempty_unique_spacesπ₀_functor_id`: the pullback of `id_X` is a point, so that `b` does
  determine one base point of `x^* t`.
- `IsSphereHomotopyGroup.exists_truncationEdge`: the `0`-truncation `Fun(∂Δ[n + 1], X) ⟶ t` in the
  slice over `X`, compatible with `b`.

Only the existence of `ρ` and `κ` is stated, so these clauses do not determine `E`. The group
structure on `t` for `n ≥ 1` is in `HigherToposTheory.Chapter7.SphereHomotopyGroupObjects`. A
comparison of the group structures needs a stronger statement. The module
`HigherToposTheory.Chapter7.SpacesSphereHomotopyGroupsDetermined` gives a bijection which is
determined by the truncation edge, and
`HigherToposTheory.Chapter7.SpacesSphereHomotopyGroupIsomorphism` proves that it is an isomorphism
of groups.

## Method

The function complex `Fun(∂Δ[n + 1], X)` is a cotensor of `X` by the sphere
(`exists_functionComplex_homotopyEquivalence`), and evaluation at the last vertex is a Kan
fibration. So the strict fibre of the evaluation is the pullback in the ∞-category of spaces
(`IsPullbackSquare.exists_isIso_comp_top`). The truncation map is `1`-connective, connective maps
are stable under pullback, and a `1`-connective map is bijective on path components.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint curry_arrowEndpoint
  boundaryLastVertex
  HasSimplicialHomotopyInverse exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.SliceClassification
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Uniqueness of pullbacks -/

/-- **Uniqueness of pullbacks, with the projection.** Let `s` and `s'` be pullback squares of an
∞-category over the same cospan `a ⟶ c ⟵ b`, with corners `x` and `x'`. There is an equivalence
`x ⟶ x'` which is compatible with the projections to `b`. -/
theorem IsPullbackSquare.exists_isIso_comp_top {C : SSet.{u}} [C.Quasicategory]
    {s s' : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hs : IsPullbackSquare s) (hs' : IsPullbackSquare s')
    {x x' a b c : C _⦋0⦌} {xa : Edge x a} {xb : Edge x b} {xa' : Edge x' a} {xb' : Edge x' b}
    {ac : Edge a c} {bc : Edge b c} (h : IsSquareWithSides s xa xb ac bc)
    (h' : IsSquareWithSides s' xa' xb' ac bc) :
    ∃ e : HomotopyCategory.mk x ⟶ HomotopyCategory.mk x', IsIso e ∧ e ≫ homMk xb' = homMk xb := by
  have : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  obtain ⟨v, w, F, hF, ⟨rfl, -, -⟩, ⟨-, -, h₂⟩, h₃, h₄⟩ := exists_edge_of_sides h
  obtain ⟨v', w', F', hF', ⟨rfl, -, -⟩, ⟨rfl, -, h₂'⟩, h₃', h₄'⟩ := exists_edge_of_sides h'
  obtain rfl := eq_of_evaluatedEdge (h₂.symm.trans h₂')
  obtain rfl := Edge.ext h₃
  obtain rfl := Edge.ext h₃'
  have hbase : SSet.yonedaEquiv.symm F'.edge ≫ arrowEndpoint C 1 =
      SSet.yonedaEquiv.symm F.edge ≫ arrowEndpoint C 1 := by
    rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
    exact congrArg _ (h₄'.symm.trans h₄)
  obtain ⟨τ, hτ₀, hτ₁, hτ⟩ := exists_triangle_of_isCartesianEdge (arrowEndpoint C 1) (hF'.1 hs')
    (e := SSet.yonedaEquiv.symm F.edge)
    (by rw [F.δ_zero_yonedaEquiv_symm, F'.δ_zero_yonedaEquiv_symm]) hbase
  obtain ⟨D, hD⟩ : ∃ D : Edge v v', SSet.yonedaEquiv.symm D.edge = stdSimplex.δ 2 ≫ τ := by
    refine ⟨Edge.mk (SSet.yonedaEquiv (stdSimplex.δ 2 ≫ τ)) ?_ ?_, Equiv.symm_apply_apply _ _⟩
    · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, stdSimplex_δ_one_δ_two,
        Category.assoc, hτ₁, F.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply]
    · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, stdSimplex_δ_zero_δ_two,
        Category.assoc, hτ₀, F'.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply]
  have hcomp : homMk D ≫ homMk F' = homMk F := by
    refine HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk (SSet.yonedaEquiv τ) ?_ ?_ ?_)
    · rw [← stdSimplex.yonedaEquiv_δ_comp, ← hD, Equiv.apply_symm_apply]
    · rw [← stdSimplex.yonedaEquiv_δ_comp, hτ₀, Equiv.apply_symm_apply]
    · rw [← stdSimplex.yonedaEquiv_δ_comp, hτ₁, Equiv.apply_symm_apply]
  have hDc : IsCartesianHom (arrowEndpoint C 1) (homMk D) := by
    rw [← ((isCartesianHom_homMk_iff F').2 (hF'.1 hs')).comp_iff, hcomp,
      isCartesianHom_homMk_iff]
    exact hF.1 hs
  have hDt : IsEquivalenceEdge (stdSimplex.δ 2 ≫ τ ≫ arrowEndpoint C 1) := by
    rw [hτ, ← Category.assoc, stdSimplex_δ_two_comp_σ_zero, Category.assoc]
    exact isEquivalenceEdge_comp_const (stdSimplex.σ 0) _
  have hDi : IsIso (homMk D) := hDc.isIso (isIso_homMk_of_edge_eq _ (D.map (arrowEndpoint C 1))
    (by rw [← Category.assoc, ← hD]
        exact (SSet.yonedaEquiv_comp _ _).trans (congrArg _ (Equiv.apply_symm_apply _ _))) hDt)
  exact ⟨(mapHomotopyCategory (arrowEndpoint C 0)).map (homMk D), Functor.map_isIso _ _,
    ((mapHomotopyCategory (arrowEndpoint C 0)).map_comp _ _).symm.trans
      (congrArg (mapHomotopyCategory (arrowEndpoint C 0)).map hcomp)⟩

/-! ### Components and discrete spaces -/

/-- A morphism of spaces along which maps to discrete spaces extend uniquely is bijective on path
components. -/
private theorem bijective_spacesπ₀_of_comp {x y : spaces.{u} _⦋0⦌}
    (f : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y)
    (hf : ∀ z : spaces.{u} _⦋0⦌, IsTruncatedObject 0 z → Function.Bijective
      fun s : HomotopyCategory.mk y ⟶ HomotopyCategory.mk z ↦ f ≫ s) :
    Function.Bijective (spacesπ₀.map f) := by
  let A := ULift.{u} Prop
  let T := spaces.ofKan (discreteKan A)
  have hT := hf T (isTruncatedObject_ofKan_discreteKan A)
  have hx := bijective_spacesπ₀_map (x := x) (y := T) (A := A) rfl
  have hy := bijective_spacesπ₀_map (x := y) (y := T) (A := A) rfl
  let e := π₀DiscreteKanEquiv A
  constructor
  · intro c c' h
    obtain ⟨φ, hφ⟩ := hx.2 fun d ↦ e.symm ⟨d = c⟩
    obtain ⟨ψ, rfl⟩ := hT.2 φ
    have key (d) : spacesπ₀.map ψ (spacesπ₀.map f d) = e.symm ⟨d = c⟩ :=
      (Functor.map_comp_apply spacesπ₀ f ψ d).symm.trans (congrFun hφ d)
    have h₁ := (key c).symm.trans ((congrArg (spacesπ₀.map ψ) h).trans (key c'))
    exact (of_eq_true ((congrArg ULift.down (e.symm.injective h₁)).symm.trans
      (eq_self c))).symm
  · intro c
    obtain ⟨φ, hφ⟩ := hy.2 fun d ↦ e.symm ⟨d ∈ Set.range (spacesπ₀.map f)⟩
    obtain ⟨ψ, hψ⟩ := hy.2 fun _ ↦ e.symm ⟨True⟩
    have h : φ = ψ := hT.1 (hx.1 (funext fun d ↦
      (Functor.map_comp_apply spacesπ₀ f φ d).trans (Eq.trans ((congrFun hφ _).trans
        ((congrArg (fun p : Prop ↦ e.symm ⟨p⟩) (eq_true ⟨d, rfl⟩)).trans (congrFun hψ _).symm))
          (Functor.map_comp_apply spacesπ₀ f ψ d).symm)))
    have h₁ := (congrFun hφ c).symm.trans ((congrArg (fun θ ↦ spacesπ₀.map θ c) h).trans
      (congrFun hψ c))
    exact of_eq_true (congrArg ULift.down (e.symm.injective h₁))

/-! ### Fibres and 0-truncations -/

/-- The space underlying an object of a slice of `spaces`. -/
abbrev sliceTotalSpace {c : spaces.{u} _⦋0⦌}
    (v : (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌) :
    spaces.{u} _⦋0⦌ :=
  (simplicialOvercategoryProjection (SSet.const c)).app (op ⦋0⦌) v

variable {X : KanCat.{u}} {x : X.obj _⦋0⦌}

/-- The strict fibre of a Kan fibration is the pullback in the ∞-category of spaces, compatibly
with the maps to the total space. -/
private theorem exists_strictFibre_comparison {M Q : KanCat.{u}} (p : M ⟶ X)
    [HomotopicalAlgebra.Fibration p.hom]
    (P : SlicePullback (SSet.const (spaces.ofKan onePointSpace.{u})) (SSet.const (spaces.ofKan X))
      (SSet.yonedaEquiv.symm (spacesEdgeOfHom (pointHom x)).edge))
    (q : Q ⟶ onePointSpace.{u}) (r : Q ⟶ M)
    (hQ : IsPullback q.hom r.hom (pointHom x).hom p.hom) :
    ∃ e : HomotopyCategory.mk (spaces.ofKan Q) ⟶ HomotopyCategory.mk
        (sliceTotalSpace (P.functor.app (op ⦋0⦌) (overcategoryVertex (spacesEdgeOfHom p)))),
      IsIso e ∧ e ≫ homMk ((P.edge (overcategoryVertex (spacesEdgeOfHom p))).ofEq rfl
        (simplicialOvercategoryProjection_overcategoryVertex _)) = homMk (spacesEdgeOfHom r) := by
  let := X.property
  let := M.property
  let := Q.property
  let := onePointSpace.{u}.property
  let v := overcategoryVertex (spacesEdgeOfHom p)
  have h : IsSquareWithSides (P.objectSquare v) (overVertexEdgeStruct _ (P.functor.app _ v))
      ((P.edge v).ofEq rfl (simplicialOvercategoryProjection_overcategoryVertex _))
      (spacesEdgeOfHom (pointHom x)) (spacesEdgeOfHom p) :=
    ⟨P.yonedaEquiv_symm_overVertexEdgeStruct_functor v, (P.objectSquare_zero v).symm,
      (P.objectSquare_one v).symm, by
        rw [← P.yonedaEquiv_symm_overVertexEdgeStruct v, overVertexEdgeStruct_overcategoryVertex]⟩
  exact (isPullbackSquare_strictKanSquareNerve_of_fibration_bottom _ _ _ _ hQ).exists_isIso_comp_top
    (P.isPullbackSquare_objectSquare v)
    (isSquareWithSides_strictKanSquareNerve q r (pointHom x) p hQ.w) h

/-- Truncated objects of the slices of `spaces` are stable under pullback. -/
private theorem isTruncatedObject_functor {o c : spaces.{u} _⦋0⦌} {η : Edge o c}
    (P : SlicePullback (SSet.const o) (SSet.const c) (SSet.yonedaEquiv.symm η.edge))
    {t : (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌}
    (ht : IsTruncatedObject 0 t) : IsTruncatedObject 0 (P.functor.app (op ⦋0⦌) t) := by
  rw [← overcategoryVertex_overVertexEdgeStruct c t,
    ← isTruncatedMorphism_iff_isTruncatedObject_overcategory] at ht
  rw [← overcategoryVertex_overVertexEdgeStruct o (P.functor.app (op ⦋0⦌) t),
    ← isTruncatedMorphism_iff_isTruncatedObject_overcategory]
  exact isTruncatedMorphism_left_of_isPullbackSquare (P.isPullbackSquare_objectSquare t)
    ⟨P.yonedaEquiv_symm_overVertexEdgeStruct_functor t, (P.objectSquare_zero t).symm,
      (P.objectSquare_one t).symm, P.yonedaEquiv_symm_overVertexEdgeStruct t⟩ ht

/-- **Fibres of a 0-truncation.** Let `τ : v ⟶ t` be a `0`-truncation in the slice over a space.
Its pullback along any map is a `0`-truncation; in particular it is bijective on components, if the
target of the pullback is the point. -/
private theorem bijective_spacesπ₀_functor_map {c : spaces.{u} _⦋0⦌}
    {η : Edge (spaces.ofKan onePointSpace.{u}) c}
    (P : SlicePullback (SSet.const (spaces.ofKan onePointSpace.{u})) (SSet.const c)
      (SSet.yonedaEquiv.symm η.edge))
    {v t : (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌}
    (τ : Edge v t) (hτ : IsLocalizationMorphism (truncatedObjectProperty 0 _)
      (SSet.yonedaEquiv.symm τ.edge)) :
    IsTruncatedObject 0 (P.functor.app (op ⦋0⦌) t) ∧
      IsTruncatedObject 0 (sliceTotalSpace (P.functor.app (op ⦋0⦌) t)) ∧
      Function.Bijective
        (spacesπ₀.map (homMk ((τ.map P.functor).map (simplicialOvercategoryProjection _)))) := by
  have hS := isInfinityTopos_spaces.{u}
  let : (simplicialOvercategory
      (SSet.const c : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let o := spaces.ofKan onePointSpace.{u}
  let : (simplicialOvercategory
      (SSet.const o : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have ht : IsTruncatedObject 0 (P.functor.app (op ⦋0⦌) t) :=
    isTruncatedObject_functor P ((isLocalizationMorphism_zero_iff_bijective τ).1 hτ).1
  have ho := (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection o).1
    isFinal_onePointSpace
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at ho
  have ht' : IsTruncatedObject 0 (sliceTotalSpace (P.functor.app (op ⦋0⦌) t)) :=
    (isTruncatedObject_iff_of_categoricalEquivalence
      (categoricalEquivalence_of_rlp_monomorphisms ho) _).2 ht
  refine ⟨ht, ht', bijective_spacesπ₀_of_comp _ fun z hz ↦ ?_⟩
  have hs : IsSquareWithSides (P.morphismSquare (SSet.yonedaEquiv.symm τ.edge)) (P.edge v)
      ((τ.map P.functor).map (simplicialOvercategoryProjection _))
      (τ.map (simplicialOvercategoryProjection _)) (P.edge t) :=
    ⟨P.yonedaEquiv_symm_edge_source τ, P.yonedaEquiv_symm_map_functor τ,
      P.yonedaEquiv_symm_map_projection τ, P.yonedaEquiv_symm_edge_target τ⟩
  have hc := hS.connectivityAmbient.isNConnective_of_isPullbackSquare
    ((isPullbackSquare_swap _).2 (P.isPullbackSquare_morphismSquare _)) hs.swapSelfProduct
    (hS.isNConnective_map_of_isLocalizationMorphism_zero τ hτ)
  exact ((isLocalizationMorphism_zero_iff_bijective _).1
    ((isLocalizationMorphism_iff_forall_isIso_nativePrecomposition _ _).2
      ⟨ht', fun w hw ↦ hS.connectivityAmbient.isIso_nativePrecomposition _ hc hw⟩)).2 z hz

/-- Homotopic maps of Kan complexes have the same class in the homotopy category of spaces. -/
private theorem homMk_spacesEdgeOfHom_eq_of_homotopy {X Y : KanCat.{u}} {f g : X ⟶ Y}
    (H : SSet.Homotopy f.hom g.hom) :
    homMk (spacesEdgeOfHom f) = homMk (spacesEdgeOfHom g) := by
  let : Y.obj.KanComplex := Y.property
  let P : KanCat.{u} := KanCat.of ((ihom (Δ[1] : SSet.{u})).obj Y.obj)
  let ev (i : Fin 2) : P ⟶ Y := ObjectProperty.homMk (arrowEndpoint Y.obj i)
  let c : Y ⟶ P := ObjectProperty.homMk (curry (CartesianMonoidalCategory.snd _ _))
  have hc (i : Fin 2) : c ≫ ev i = 𝟙 Y := by
    refine ObjectProperty.hom_ext _ ?_
    change curry _ ≫ arrowEndpoint Y.obj i = 𝟙 _
    rw [curry_arrowEndpoint, LeanFormalizations.Quasicategories.leftCylinderEndpoint,
      CartesianMonoidalCategory.lift_snd]
  have hc' (i : Fin 2) : homMk (spacesEdgeOfHom c) ≫ homMk (spacesEdgeOfHom (ev i)) = 𝟙 _ := by
    rw [← homMk_spacesEdgeOfHom_comp, hc, homMk_spacesEdgeOfHom_id]
  have := isIso_homMk_spacesEdgeOfHom (ev 0)
    (LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
      (LeanFormalizations.Quasicategories.rlp_monomorphisms_sourceEndpoint Y.obj))
  have hev : homMk (spacesEdgeOfHom (ev 0)) = homMk (spacesEdgeOfHom (ev 1)) := by
    have h : homMk (spacesEdgeOfHom c) = inv (homMk (spacesEdgeOfHom (ev 0))) :=
      (cancel_mono (homMk (spacesEdgeOfHom (ev 0)))).1 ((hc' 0).trans (IsIso.inv_hom_id _).symm)
    have h₁ := hc' 1
    rw [h, IsIso.inv_comp_eq, Category.comp_id] at h₁
    exact h₁.symm
  let γ : X ⟶ P := ObjectProperty.homMk (curry ((β_ _ _).hom ≫ H.h))
  have hγ₀ : γ ≫ ev 0 = f := by
    refine ObjectProperty.hom_ext _ ?_
    change curry _ ≫ arrowEndpoint Y.obj 0 = _
    rw [curry_arrowEndpoint]
    exact H.h₀
  have hγ₁ : γ ≫ ev 1 = g := by
    refine ObjectProperty.hom_ext _ ?_
    change curry _ ≫ arrowEndpoint Y.obj 1 = _
    rw [curry_arrowEndpoint]
    exact H.h₁
  rw [← hγ₀, ← hγ₁, homMk_spacesEdgeOfHom_comp, homMk_spacesEdgeOfHom_comp, hev]

/-! ### The function complex of a sphere -/

/-- The space of maps from the `n`-sphere `∂Δ[n + 1]` to a space `X`. -/
abbrev sphereMapSpace (X : KanCat.{u}) (n : ℕ) : KanCat.{u} :=
  let := X.property
  KanCat.of ((ihom (∂Δ[n + 1] : SSet.{u})).obj X.obj)

/-- Evaluation of maps `∂Δ[n + 1] ⟶ X` at the last vertex. -/
abbrev sphereMapEvaluation (X : KanCat.{u}) (n : ℕ) : sphereMapSpace X n ⟶ X :=
  ObjectProperty.homMk (evalAtVertex (boundaryLastVertex n) X.obj)

/-- The space of maps `∂Δ[n + 1] ⟶ X` sending the last vertex to `x`. -/
abbrev pointedSphereMapSpace (X : KanCat.{u}) (n : ℕ) (x : X.obj _⦋0⦌) : KanCat.{u} :=
  let := X.property
  KanCat.of (SimplicialHomotopyGroup.pointedSpheres X.obj n x : SSet.{u})

/-- Pointed maps `∂Δ[n + 1] ⟶ X` as maps. -/
abbrev pointedSphereMapInclusion (X : KanCat.{u}) (n : ℕ) (x : X.obj _⦋0⦌) :
    pointedSphereMapSpace X n x ⟶ sphereMapSpace X n :=
  ObjectProperty.homMk (SimplicialHomotopyGroup.pointedSpheres X.obj n x).ι

private theorem ofEq_comp {D : SSet.{u + 1}} {o s s' t : D _⦋0⦌} (h : s = s') (σ : Edge o s)
    (τ : Edge s t) : homMk (σ.ofEq rfl h) ≫ homMk (τ.ofEq h rfl) = homMk σ ≫ homMk τ := by
  subst h
  rfl

private theorem ofEq_isLocalizationMorphism {D : SSet.{u + 1}} [D.Quasicategory] {s s' t : D _⦋0⦌}
    (h : s = s') {τ : Edge s t} (hτ : IsLocalizationMorphism (truncatedObjectProperty 0 D)
      (SSet.yonedaEquiv.symm τ.edge)) : IsLocalizationMorphism (truncatedObjectProperty 0 D)
      (SSet.yonedaEquiv.symm (τ.ofEq h rfl).edge) := by
  subst h
  exact hτ

private theorem spacesπ₀_map_map {x y z : spaces.{u} _⦋0⦌}
    {f : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y}
    {g : HomotopyCategory.mk y ⟶ HomotopyCategory.mk z}
    {k : HomotopyCategory.mk x ⟶ HomotopyCategory.mk z} (h : f ≫ g = k)
    (c : spacesπ₀.obj (HomotopyCategory.mk x)) :
    spacesπ₀.map g (spacesπ₀.map f c) = spacesπ₀.map k c := by
  rw [← h]
  exact (Functor.map_comp_apply spacesπ₀ f g c).symm

private theorem ofEq_comp_eq {D : SSet.{u + 1}} {o o' r r' s s' : D _⦋0⦌} (ho : o = o')
    (hr : r = r') (hs : s = s') {f : Edge o r} {g : Edge r s} {k : Edge o s} {g' : Edge r' s'}
    (h : homMk f ≫ homMk g = homMk k) (hg : g.edge = g'.edge) :
    homMk (f.ofEq ho hr) ≫ homMk g' = homMk (k.ofEq ho hs) := by
  subst ho hr hs
  obtain rfl := Edge.ext hg
  exact h

private theorem ofEq_naturality {D : SSet.{u + 1}} {a b c c' d d' : D _⦋0⦌} (hc : c = c')
    (hd : d = d') {f : Edge a c} {g : Edge c d} {f' : Edge a b} {g' : Edge b d}
    (h : homMk f ≫ homMk g = homMk f' ≫ homMk g') :
    homMk (f.ofEq rfl hc) ≫ homMk (g.ofEq hc hd) = homMk f' ≫ homMk (g'.ofEq rfl hd) := by
  subst hc hd
  exact h

private theorem isPullback_pointedSphereMapSpace (X : KanCat.{u}) (n : ℕ) (x : X.obj _⦋0⦌) :
    IsPullback (ObjectProperty.homMk (SSet.const PUnit.unit) :
        pointedSphereMapSpace X n x ⟶ onePointSpace.{u}).hom
      (pointedSphereMapInclusion X n x).hom (pointHom x).hom (sphereMapEvaluation X n).hom := by
  have hpt {Z : SSet.{u}} (f : Z ⟶ onePointSpace.{u}.obj) :
      f ≫ (pointHom x).hom = SSet.const x := by
    obtain rfl : f = SSet.const PUnit.unit := by
      ext m z
      exact Subsingleton.elim (α := PUnit) _ _
    refine (SSet.const_comp _ _).trans (congrArg SSet.const ?_)
    simp [pointHom]
  refine ⟨⟨(hpt _).trans SimplicialHomotopyGroup.fiber_ι_comp.symm⟩,
    ⟨PullbackCone.IsLimit.mk _ (fun s ↦ Subcomplex.lift s.snd
      (SimplicialHomotopyGroup.range_le_fiber _ (s.condition.symm.trans (hpt _))))
      (fun s ↦ ?_) (fun s ↦ Subcomplex.lift_ι _ _) fun s m _ hm ↦ ?_⟩⟩
  · ext m z
    exact Subsingleton.elim (α := PUnit) _ _
  · rw [← cancel_mono (SimplicialHomotopyGroup.fiber _ x).ι]
    exact hm.trans (Subcomplex.lift_ι _ _).symm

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

/-- **The function complex as a cotensor over `X`.** Let `q` be a limit cone over the constant
diagram `∂Δ[n + 1]` at a space `X`. Its apex is a space `A`, and the comparison `Fun(∂Δ[n + 1], X) ⟶
A` is an equivalence in the slice over `X`, for the evaluations at the last vertex. It is a section
of the class map of `q` on path components. -/
private theorem exists_sphereVertex_comparison {n : ℕ}
    {q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶ spaces.{u}}
    (hX : simplicialJoinInr _ _ ≫ q = SSet.const (spaces.ofKan X)) (hq : IsLimitDiagram q) :
    ∃ (A : KanCat.{u}) (hA : simplicialLeftConePoint.app _ ≫ q = SSet.const (spaces.ofKan A))
      (hY : simplicialLeftConeDiagram.app _ ≫ q = SSet.const (spaces.ofKan X))
      (φ : sphereMapSpace X n ⟶ A) (ev : Edge (spaces.ofKan A) (spaces.ofKan X))
      (e₀ : Edge (overcategoryVertex (spacesEdgeOfHom (sphereMapEvaluation X n)))
        (overcategoryVertex ev)),
      cotensorEvaluation q hX (boundaryLastVertex n) = overcategoryVertex ev ∧
      IsIso (homMk e₀) ∧
      (e₀.map (simplicialOvercategoryProjection _)).edge = (spacesEdgeOfHom φ).edge ∧
      ∀ g : (∂Δ[n + 1] : SSet.{u}) ⟶ X.obj, conePointClass (a := spaces.ofKan A)
        (y := spaces.ofKan X) (boundaryULiftIso.{u} (n + 1)) q hA hY
          (mapπ₀ φ.hom (simplicialMapClass g)) = simplicialMapClass g := by
  let := X.property
  let j := boundaryULiftIso.{u} (n + 1)
  let a := SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) _ ≫ q)
  let A := spaces.vertexEquiv a
  have ha : spaces.ofKan A = a := spaces.ofKan_vertexEquiv a
  have hA : simplicialLeftConePoint.app _ ≫ q = SSet.const (spaces.ofKan A) := by
    rw [ha]
    exact (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm.trans
      (SSet.yonedaEquiv_symm_zero _)
  have hY : simplicialLeftConeDiagram.app _ ≫ q = SSet.const (spaces.ofKan X) :=
    hX
  obtain ⟨φ, hφ, hleg, hcls⟩ := exists_functionComplex_homotopyEquivalence j q hA hY hq
  obtain ⟨ev₀, hev₀⟩ := exists_edge_cotensorEvaluation q hX (boundaryLastVertex n)
  let ev : Edge (spaces.ofKan A) (spaces.ofKan X) := ev₀.ofEq ha.symm rfl
  have hce := cotensorEvaluation_eq_overcategoryVertex (ev := ev) hX hev₀
  let φ' : sphereMapSpace X n ⟶ A := ObjectProperty.homMk φ
  have hφi : IsIso (homMk (spacesEdgeOfHom φ')) := isIso_homMk_spacesEdgeOfHom φ' hφ
  have hφev : homMk (spacesEdgeOfHom φ') ≫ homMk ev =
      homMk (spacesEdgeOfHom (sphereMapEvaluation X n)) := by
    obtain ⟨H⟩ := hleg (boundaryLastVertex n) ev (hev₀.trans (by
      rw [boundaryULiftIso_hom_boundaryLastVertex]; rfl))
    let ψ : A ⟶ X := spacesHom (x := spaces.ofKan A) (y := spaces.ofKan X) ev
    have h₁ := homMk_spacesEdgeOfHom_comp φ' ψ
    have h₂ : homMk (spacesEdgeOfHom (φ' ≫ ψ)) =
      homMk (spacesEdgeOfHom (sphereMapEvaluation X n)) := homMk_spacesEdgeOfHom_eq_of_homotopy H
    exact (congrArg (homMk (spacesEdgeOfHom φ') ≫ ·)
      (congrArg homMk (spacesEdgeOfHom_spacesHom ev).symm)).trans (h₁.symm.trans h₂)
  obtain ⟨hc⟩ :=
    LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hφev
  obtain ⟨e₀, he₀⟩ := exists_edge_overcategoryVertex_of_compStruct hc
  have he₀i : IsIso (homMk e₀) := isIso_homMk_of_isRightFibration _
    (isRightFibration_simplicialOvercategoryProjection _) e₀
      (isIso_homMk_of_edge_eq _ _ he₀.symm hφi)
  exact ⟨A, hA, hY, φ', ev, e₀, hce, he₀i, he₀, hcls⟩

/-- **The truncation edge.** Let `(t, b)` be the homotopy group `πₙ(X)` of a space `X`. There is a
`0`-truncation `σ : X ^ Sⁿ ⟶ t` in the slice over `X`, where `X ^ Sⁿ` is the function complex
`Fun(∂Δ[n + 1], X)` with its evaluation at the last vertex. The base point `b` is the composite of
`σ` with a section `B` of the evaluation, in the homotopy category of the slice, and `B` sends every
point of `X` to a sphere which is homotopic to a constant map. -/
theorem IsSphereHomotopyGroup.exists_truncationEdge {n : ℕ}
    {k : (∂Δ[n + 1] : SSet.{u + 1}) _⦋0⦌}
    {t : (simplicialOvercategory
      (SSet.const (spaces.ofKan X) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌}
    {b : Edge (overcategoryVertex (Edge.id (spaces.ofKan X))) t}
    (hb : IsSphereHomotopyGroup n k b) :
    ∃ (σ : Edge (overcategoryVertex (spacesEdgeOfHom (sphereMapEvaluation X n))) t)
      (B : Edge (overcategoryVertex (Edge.id (spaces.ofKan X)))
        (overcategoryVertex (spacesEdgeOfHom (sphereMapEvaluation X n)))),
      IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ.edge) ∧
      homMk B ≫ homMk σ = homMk b ∧
      ∀ y : X.obj _⦋0⦌, mapπ₀ (spacesHom ((B.map (simplicialOvercategoryProjection _)).ofEq
        (simplicialOvercategoryProjection_overcategoryVertex (Edge.id (spaces.ofKan X)))
        (simplicialOvercategoryProjection_overcategoryVertex
          (spacesEdgeOfHom (sphereMapEvaluation X n))))).hom (π₀.mk y) =
            simplicialMapClass (SSet.const y) := by
  let := X.property
  let : (simplicialOvercategory
      (SSet.const (spaces.ofKan X) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨q, κ', h, hq, τ, hτ, hτb⟩ :=
    (isSphereHomotopyGroup_iff_of_basePoint k (boundaryLastVertex n) b).1 hb
  obtain ⟨A, hA, hY, φ', ev, e₀, hce, he₀i, he₀, hcls⟩ :=
    exists_sphereVertex_comparison h.inr_comp_target hq
  let j := boundaryULiftIso.{u} (n + 1)
  let φ := φ'.hom
  let τ₁ := τ.ofEq hce rfl
  let B₁ := (h.constantPoint (boundaryLastVertex n)).ofEq rfl hce
  have hB₁ : homMk B₁ ≫ homMk τ₁ = homMk b := (ofEq_comp hce _ _).trans hτb
  obtain ⟨σ, hσ⟩ : ∃ σ : Edge (overcategoryVertex (spacesEdgeOfHom (sphereMapEvaluation X n))) t,
      homMk σ = homMk e₀ ≫ homMk τ₁ :=
    exists_edge_of_homotopyCategory_hom (homMk e₀ ≫ homMk τ₁)
  obtain ⟨B, hB⟩ : ∃ B : Edge (overcategoryVertex (Edge.id (spaces.ofKan X)))
      (overcategoryVertex (spacesEdgeOfHom (sphereMapEvaluation X n))),
      homMk B = homMk B₁ ≫ inv (homMk e₀) :=
    exists_edge_of_homotopyCategory_hom (homMk B₁ ≫ inv (homMk e₀))
  have hBσ : homMk B ≫ homMk σ = homMk b := by
    rw [hB, hσ, Category.assoc, IsIso.inv_hom_id_assoc, hB₁]
  have hBe : homMk B ≫ homMk e₀ = homMk B₁ := by
    rw [hB, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hσl : IsLocalizationMorphism (truncatedObjectProperty 0 _)
      (SSet.yonedaEquiv.symm σ.edge) := by
    have hτ' := (isLocalizationMorphism_zero_iff_bijective τ₁).1
      (ofEq_isLocalizationMorphism hce hτ)
    refine (isLocalizationMorphism_zero_iff_bijective σ).2 ⟨hτ'.1, fun z hz ↦ ?_⟩
    have h₂ := ((asIso (homMk e₀)).homFromEquiv (Z := HomotopyCategory.mk z)).symm.bijective.comp
      (hτ'.2 z hz)
    refine (Function.Bijective.of_comp_iff' (Equiv.refl _).bijective _).1 ?_
    convert h₂ using 1
    funext s
    simp [hσ]
  have hv := simplicialOvercategoryProjection_overcategoryVertex
    (spacesEdgeOfHom (sphereMapEvaluation X n))
  have hid := simplicialOvercategoryProjection_overcategoryVertex (Edge.id (spaces.ofKan X))
  let β : Edge (spaces.ofKan X) (spaces.ofKan (sphereMapSpace X n)) :=
    (B.map (simplicialOvercategoryProjection _)).ofEq hid hv
  refine ⟨σ, B, hσl, hBσ, fun y ↦ ?_⟩
  change mapπ₀ (spacesHom β).hom (π₀.mk y) = _
  have hinj : Function.Injective fun w ↦ conePointClass (a := spaces.ofKan A)
      (y := spaces.ofKan X) j q hA hY (mapπ₀ φ w) := by
    have hid' (w) : conePointClass (a := spaces.ofKan A)
        (y := spaces.ofKan X) j q hA hY (mapπ₀ φ w) = w := by
      obtain ⟨g, rfl⟩ := simplicialMapClass_surjective _ _ w
      exact hcls g
    exact fun w w' hw ↦ (hid' w).symm.trans (hw.trans (hid' w'))
  apply hinj
  refine Eq.trans ?_ (hcls (SSet.const y)).symm
  have h₃ : homMk β ≫ homMk (spacesEdgeOfHom φ') =
      homMk ((B₁.map (simplicialOvercategoryProjection _)).ofEq hid
        (simplicialOvercategoryProjection_overcategoryVertex ev)) :=
    ofEq_comp_eq hid hv (simplicialOvercategoryProjection_overcategoryVertex ev)
      (((mapHomotopyCategory (simplicialOvercategoryProjection _)).map_comp _ _).symm.trans
        (congrArg (mapHomotopyCategory (simplicialOvercategoryProjection _)).map hBe)) he₀
  have h₄ : mapπ₀ φ (mapπ₀ (spacesHom β).hom (π₀.mk y)) = mapπ₀ (spacesHom
      ((B₁.map (simplicialOvercategoryProjection _)).ofEq hid
        (simplicialOvercategoryProjection_overcategoryVertex ev))).hom (π₀.mk y) := by
    refine Eq.trans ?_ ((spacesπ₀_map_map h₃ (π₀.mk y)).trans (spacesπ₀_map_homMk _ _))
    exact ((spacesπ₀_map_homMk (spacesEdgeOfHom φ') _).trans
      (congrArg (mapπ₀ φ) (spacesπ₀_map_homMk β _))).symm
  refine (congrArg (conePointClass (a := spaces.ofKan A) (y := spaces.ofKan X) j q hA hY)
    h₄).trans (conePointClass_eq_const_of_edge_eq j h hA hY _ ?_ y)
  exact h.map_projection_constantPoint_edge _

/-- **The fibre of `πₙ(X)` and pointed spheres.** Let `(t, b)` be the homotopy group `πₙ(X)` of a
space `X`, and let `P` be a pullback functor along the point `x` of `X`. The object `x^* t` is
discrete. In the homotopy category, there are some map `ρ` over `X` from the space of maps
`∂Δ[n + 1] ⟶ X` to `t`, and some map `κ` from the space of pointed spheres to `x^* t` which lifts
`ρ` and is bijective on path components. The base point of `x^* t` is the image of a pointed sphere
which is homotopic to a constant map. These clauses do not determine `ρ` and `κ`. -/
theorem IsSphereHomotopyGroup.exists_pointedSphereMapSpace_comparison {n : ℕ}
    {k : (∂Δ[n + 1] : SSet.{u + 1}) _⦋0⦌}
    {t : (simplicialOvercategory
      (SSet.const (spaces.ofKan X) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌}
    {b : Edge (overcategoryVertex (Edge.id (spaces.ofKan X))) t} (hb : IsSphereHomotopyGroup n k b)
    (P : SlicePullback (SSet.const (spaces.ofKan onePointSpace.{u})) (SSet.const (spaces.ofKan X))
      (SSet.yonedaEquiv.symm (spacesEdgeOfHom (pointHom x)).edge)) :
    IsTruncatedObject 0 (P.functor.app (op ⦋0⦌) t) ∧
    ∃ (ρ : HomotopyCategory.mk (spaces.ofKan (sphereMapSpace X n)) ⟶
          HomotopyCategory.mk (sliceTotalSpace t))
      (κ : HomotopyCategory.mk (spaces.ofKan (pointedSphereMapSpace X n x)) ⟶
          HomotopyCategory.mk (sliceTotalSpace (P.functor.app (op ⦋0⦌) t))),
      ρ ≫ homMk (overVertexEdgeStruct _ t) = homMk (spacesEdgeOfHom (sphereMapEvaluation X n)) ∧
      κ ≫ homMk (P.edge t) = homMk (spacesEdgeOfHom (pointedSphereMapInclusion X n x)) ≫ ρ ∧
      Function.Bijective (spacesπ₀.map κ) ∧
      ∀ c : spacesπ₀.obj (HomotopyCategory.mk
          (sliceTotalSpace (P.functor.app (op ⦋0⦌)
            (overcategoryVertex (Edge.id (spaces.ofKan X)))))),
        ∃ (d : SSet.π₀ (pointedSphereMapSpace X n x).obj) (y : X.obj _⦋0⦌),
          spacesπ₀.map κ d = spacesπ₀.map
            (homMk ((b.map P.functor).map (simplicialOvercategoryProjection _))) c ∧
          mapπ₀ (pointedSphereMapInclusion X n x).hom d = simplicialMapClass (SSet.const y) := by
  let := X.property
  let : (simplicialOvercategory
      (SSet.const (spaces.ofKan X) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨σ, B, hσl, hBσ, hB⟩ := hb.exists_truncationEdge
  obtain ⟨ht, -, hbij⟩ := bijective_spacesπ₀_functor_map P σ hσl
  have hfib : HomotopicalAlgebra.Fibration (sphereMapEvaluation X n).hom :=
    fibration_evalAtVertex (boundaryLastVertex n)
  obtain ⟨e, he, hcomp⟩ := exists_strictFibre_comparison (sphereMapEvaluation X n) P _ _
    (isPullback_pointedSphereMapSpace X n x)
  have hv := simplicialOvercategoryProjection_overcategoryVertex
    (spacesEdgeOfHom (sphereMapEvaluation X n))
  let ρ : Edge (spaces.ofKan (sphereMapSpace X n)) (sliceTotalSpace t) :=
    (σ.map (simplicialOvercategoryProjection _)).ofEq hv rfl
  let Φ := mapHomotopyCategory P.functor ⋙ mapHomotopyCategory (simplicialOvercategoryProjection _)
  have hid := simplicialOvercategoryProjection_overcategoryVertex (Edge.id (spaces.ofKan X))
  let β : Edge (spaces.ofKan X) (spaces.ofKan (sphereMapSpace X n)) :=
    (B.map (simplicialOvercategoryProjection _)).ofEq hid hv
  refine ⟨ht, homMk ρ, e ≫ homMk ((σ.map P.functor).map (simplicialOvercategoryProjection _)),
    ?_, ?_, ?_, fun c ↦ ?_⟩
  · have h₁ : homMk ρ ≫ homMk (overVertexEdgeStruct _ t) =
        homMk ((overVertexEdgeStruct _ (overcategoryVertex _)).ofEq hv rfl) :=
      ofEq_comp_eq hv rfl rfl (overEdge_comp_homMk _ σ) rfl
    exact h₁.trans (congrArg homMk (Edge.ext (overVertexEdgeStruct_overcategoryVertex _)))
  · rw [← hcomp, Category.assoc, Category.assoc, ← P.homMk_edge_naturality σ]
    exact congrArg (e ≫ ·) (ofEq_comp hv _ _).symm
  · rw [Functor.map_comp]
    exact hbij.comp ((isIso_iff_bijective _).1 (Functor.map_isIso spacesπ₀ e))
  · let B' := homMk ((B.map P.functor).map (simplicialOvercategoryProjection _))
    let ε : Edge _ (spaces.ofKan X) :=
      (P.edge (overcategoryVertex (Edge.id (spaces.ofKan X)))).ofEq rfl hid
    obtain ⟨d, hd⟩ := ((isIso_iff_bijective _).1 (Functor.map_isIso spacesπ₀ e)).2
      (spacesπ₀.map B' c)
    obtain ⟨y, hy⟩ : ∃ y : X.obj _⦋0⦌, π₀.mk y = spacesπ₀.map (homMk ε) c :=
      π₀.mk_surjective _
    refine ⟨d, y, ?_, ?_⟩
    · refine (spacesπ₀_map_map rfl d).symm.trans ((congrArg _ hd).trans (spacesπ₀_map_map ?_ c))
      exact (Φ.map_comp _ _).symm.trans (congrArg Φ.map hBσ)
    · have h₁ : mapπ₀ (pointedSphereMapInclusion X n x).hom d =
          mapπ₀ (spacesHom β).hom (π₀.mk y) := by
        refine (spacesπ₀_map_homMk (spacesEdgeOfHom (pointedSphereMapInclusion X n x)) d).symm.trans
          (Eq.trans ?_ (spacesπ₀_map_homMk β (π₀.mk y)))
        refine (spacesπ₀_map_map hcomp d).symm.trans ((congrArg _ hd).trans ?_)
        refine (spacesπ₀_map_map
          (ofEq_naturality hid hv (P.homMk_edge_naturality B)).symm c).trans ?_
        exact (spacesπ₀_map_map rfl c).symm.trans (congrArg _ hy.symm)
      exact h₁.trans (hB y)

/-- The pullback of the identity of `X` to a point is a point: it has one path component. -/
theorem nonempty_unique_spacesπ₀_functor_id
    (P : SlicePullback (SSet.const (spaces.ofKan onePointSpace.{u})) (SSet.const (spaces.ofKan X))
      (SSet.yonedaEquiv.symm (spacesEdgeOfHom (pointHom x)).edge)) :
    Nonempty (Unique (spacesπ₀.obj (HomotopyCategory.mk (sliceTotalSpace
      (P.functor.app (op ⦋0⦌) (overcategoryVertex (Edge.id (spaces.ofKan X)))))))) := by
  let := X.property
  have : HomotopicalAlgebra.Fibration (𝟙 X : X ⟶ X).hom :=
    inferInstanceAs (HomotopicalAlgebra.Fibration (𝟙 X.obj))
  obtain ⟨e, he, -⟩ := exists_strictFibre_comparison (𝟙 X) P (𝟙 _) (pointHom x)
    (IsPullback.of_horiz_isIso ⟨rfl⟩)
  have hu : Unique (spacesπ₀.obj (HomotopyCategory.mk (spaces.ofKan onePointSpace.{u}))) :=
    { default := π₀.mk (X := onePointSpace.{u}.obj) PUnit.unit
      uniq c := by
        obtain ⟨p, rfl⟩ := π₀.mk_surjective (X := onePointSpace.{u}.obj) c
        rfl }
  have hid : spacesEdgeOfHom (𝟙 X) = Edge.id (spaces.ofKan X) := by
    apply Edge.ext
    change (ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋1⦌) _ = spaces.{u}.σ 0 (spaces.ofKan X)
    have h₀ : (ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋0⦌) (ComposableArrows.mk₀ X) =
        spaces.ofKan X := spaces.vertexEquiv.injective rfl
    rw [← nerve.σ₀_mk₀_eq, ← h₀]
    exact SSet.σ_naturality_apply (ordinaryToSimplicialNerve KanCat.{u}) 0 _
  rw [← hid]
  have h := (asIso (spacesπ₀.map e)).toEquiv
  exact ⟨h.symm.unique⟩

variable (X x) in
/-- The simplicial homotopy group of a space at `x`, as the set of components of the space of
pointed spheres. -/
abbrev equivPointedSphereMapSpace (n : ℕ) :
    SimplicialHomotopyGroup X.obj n x ≃ SSet.π₀ (pointedSphereMapSpace X n x).obj :=
  let := X.property
  SimplicialHomotopyGroup.equivPointedSpheres X.obj n x

/-- **HTT Remark 6.5.1.6** (printed p. 660), as a bijection of pointed sets. Let `(t, b)` be the
homotopy group `πₙ(X)` of a space `X` in the sense of HTT Definition 6.5.1.1, and let `P` be a
pullback functor along the point `x` of `X`. The object `x^* t` is discrete, and there is a
bijection `E` from the simplicial homotopy group `πₙ(X, x)` to its set of path components. It sends
the class of `1` to the point of `x^* t` given by `b`.

In the homotopy category, there are some map `ρ` over `X` from the space of all maps
`∂Δ[n + 1] ⟶ X` to `t` and some lift `κ` of `ρ` to a map from the space of pointed spheres to
`x^* t`, such that `E` sends the class of a pointed simplex to the image of the corresponding
pointed sphere under `κ`. These clauses do not determine `E`, so a comparison of the group
structures needs a stronger statement: the truncation edge in the slice over `X`, compatible with
`b`, and the comparison of the fibres relative to `x`. -/
theorem IsSphereHomotopyGroup.exists_equiv_simplicialHomotopyGroup {n : ℕ}
    {k : (∂Δ[n + 1] : SSet.{u + 1}) _⦋0⦌}
    {t : (simplicialOvercategory
      (SSet.const (spaces.ofKan X) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌}
    {b : Edge (overcategoryVertex (Edge.id (spaces.ofKan X))) t} (hb : IsSphereHomotopyGroup n k b)
    (P : SlicePullback (SSet.const (spaces.ofKan onePointSpace.{u})) (SSet.const (spaces.ofKan X))
      (SSet.yonedaEquiv.symm (spacesEdgeOfHom (pointHom x)).edge)) :
    IsTruncatedObject 0 (P.functor.app (op ⦋0⦌) t) ∧
    ∃ (ρ : HomotopyCategory.mk (spaces.ofKan (sphereMapSpace X n)) ⟶
          HomotopyCategory.mk (sliceTotalSpace t))
      (κ : HomotopyCategory.mk (spaces.ofKan (pointedSphereMapSpace X n x)) ⟶
          HomotopyCategory.mk (sliceTotalSpace (P.functor.app (op ⦋0⦌) t)))
      (E : SimplicialHomotopyGroup X.obj n x ≃ spacesπ₀.obj (HomotopyCategory.mk
          (sliceTotalSpace (P.functor.app (op ⦋0⦌) t)))),
      ρ ≫ homMk (overVertexEdgeStruct _ t) = homMk (spacesEdgeOfHom (sphereMapEvaluation X n)) ∧
      κ ≫ homMk (P.edge t) = homMk (spacesEdgeOfHom (pointedSphereMapInclusion X n x)) ≫ ρ ∧
      (∀ g, E g = spacesπ₀.map κ (equivPointedSphereMapSpace X x n g)) ∧
      ∀ c, spacesπ₀.map
        (homMk ((b.map P.functor).map (simplicialOvercategoryProjection _))) c = E 1 := by
  let := X.property
  obtain ⟨ht, ρ, κ, h₁, h₂, h₃, h₄⟩ := hb.exists_pointedSphereMapSpace_comparison P
  refine ⟨ht, ρ, κ, (equivPointedSphereMapSpace X x n).trans
    (Equiv.ofBijective _ h₃), h₁, h₂, fun g ↦ rfl, fun c ↦ ?_⟩
  obtain ⟨d, y, hd, hy⟩ := h₄ c
  rw [← hd]
  exact congrArg (spacesπ₀.map κ) (SimplicialHomotopyGroup.eq_equivPointedSpheres_one hy)

end

end HigherToposTheory
