module

public import HigherToposTheory.Chapter7.SpacesFibrePoints
public import HigherToposTheory.Chapter7.SpacesSphereHomotopyGroupIsomorphism
import all HigherToposTheory.Chapter7.SpacesFibrePoints
import all HigherToposTheory.Chapter7.SpacesSphereEvaluation
import all HigherToposTheory.Chapter7.SpacesSphereHomotopyGroups
import all HigherToposTheory.Foundations.SimplicialHomotopyGroupsSphereClasses

/-!
# Naturality of the comparison of homotopy groups of a space

Let `h : X ⟶ Y` be a map of Kan complexes, `x` a vertex of `X` and `y = h x`. Let `σ : X ^ Sⁿ ⟶ t`
and `σ' : Y ^ Sⁿ ⟶ t'` be `0`-truncations in the slices over `X` and `Y`, where `n ≥ 0`. We prove
that the bijection from `πₙ(X, x)` to the path components of `x^* t` given by `σ` (HTT Remark
6.5.1.6, printed p. 660) is natural in `(X, x)`.

- `existsUnique_homotopyGroupMap`: there is exactly one morphism `ψ : t ⟶ t'` over `h` which is
  compatible with `σ`, `σ'` and the composition with `h` on the spaces of spheres. Here a morphism
  over `h` is a morphism in the homotopy category of the arrows over the edge `h` (`ArrowsOver`).
- `existsUnique_fibreMap`, `fibreMap`: the map on path components `x^* t ⟶ y^* t'` induced by `ψ`.
  The components of `x^* t` are the morphisms `φ` from `x : * ⟶ X` to `t` over `X` (`fibrePoint`),
  and the induced map sends `φ` to the unique morphism `φ'` from `y` to `t'` over `Y` for which the
  square of `φ`, `φ'`, `ψ` and the identity of the point commutes.
- `simplicialHomotopyGroupEquiv_map`: the square of the two bijections, the map
  `πₙ(X, x) ⟶ πₙ(Y, y)` and the induced map on path components commutes.
- `fibreMap_mul`: for `n > 0` the induced map on path components is a homomorphism, for the group
  structures of `HigherToposTheory.Chapter7.SpacesSphereHomotopyGroupIsomorphism`.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (boundaryLastVertex)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial MonObj

universe u

namespace HigherToposTheory

noncomputable section

open SimplicialHomotopyGroup in
/-- A map `h` acts on classes of pointed spheres by composition. -/
private theorem exists_equivPointedSphereMapSpace_map {X Y : KanCat.{u}} (h : X ⟶ Y) {n : ℕ}
    {x : X.obj _⦋0⦌} {y : Y.obj _⦋0⦌} (hy : h.hom.app (op ⦋0⦌) x = y)
    (g : SimplicialHomotopyGroup X.obj n x) :
    ∃ (s : (pointedSphereMapSpace X n x).obj _⦋0⦌) (s' : (pointedSphereMapSpace Y n y).obj _⦋0⦌),
      equivPointedSphereMapSpace X x n g = π₀.mk s ∧
      equivPointedSphereMapSpace Y y n (SimplicialHomotopyGroup.map h.hom y hy g) = π₀.mk s' ∧
      s'.1 = ((ihom (∂Δ[n + 1] : SSet.{u})).map h.hom).app (op ⦋0⦌) s.1 := by
  let := X.property
  let := Y.property
  obtain ⟨g, hg, rfl⟩ := exists_sphereClass_eq g
  refine ⟨SimplicialHomotopyGroup.sphereVertex g hg,
    SimplicialHomotopyGroup.sphereVertex (g ≫ h.hom) ?_, Equiv.apply_symm_apply _ _, ?_, ?_⟩
  · change h.hom.app (op ⦋0⦌) (g.app (op ⦋0⦌) _) = y
    rw [hg, hy]
  · rw [map_sphereClass]
    exact Equiv.apply_symm_apply _ _
  · exact (functionSpaceVertexEquiv_post g h.hom).symm

variable {X Y : KanCat.{u}} (h : X ⟶ Y) (n : ℕ)

/-- Composition with `h` on the spaces of spheres. -/
abbrev sphereMapSpaceMap : sphereMapSpace X n ⟶ sphereMapSpace Y n :=
  ObjectProperty.homMk ((ihom (∂Δ[n + 1] : SSet.{u})).map h.hom)

/-- The evaluation of spheres at the last vertex is natural. -/
theorem sphereMapEvaluation_naturality :
    sphereMapEvaluation X n ≫ h = sphereMapSpaceMap h n ≫ sphereMapEvaluation Y n :=
  ObjectProperty.hom_ext _ (ihom_map_comp_evalAtVertex _ _).symm

/-- The morphism `X ^ Sⁿ ⟶ Y ^ Sⁿ` over `h`. -/
def sphereSquare : Edge
    ((ArrowsOver.ofSource (spacesEdgeOfHom h)).app (op ⦋0⦌) (sphereVertex X n))
    ((ArrowsOver.ofTarget (spacesEdgeOfHom h)).app (op ⦋0⦌) (sphereVertex Y n)) :=
  spacesOverMapEdge (sphereMapSpaceMap h n) (sphereMapEvaluation_naturality h n)

/-- The morphism over `h` from the point `x` of `X` to its image in `Y`. -/
def pointMapSquare {x : X.obj _⦋0⦌} {y : Y.obj _⦋0⦌} (hy : h.hom.app (op ⦋0⦌) x = y) : Edge
    ((ArrowsOver.ofSource (spacesEdgeOfHom h)).app (op ⦋0⦌) (spaceOver (pointHom x)))
    ((ArrowsOver.ofTarget (spacesEdgeOfHom h)).app (op ⦋0⦌) (spaceOver (pointHom y))) :=
  spacesOverMapEdge (𝟙 _) (by
    rw [Category.id_comp]
    exact ObjectProperty.hom_ext _ ((SSet.const_comp _ _).trans (congrArg SSet.const hy)))

variable {h n}
  {t : (simplicialOvercategory
    (SSet.const (spaces.ofKan X) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌}
  {t' : (simplicialOvercategory
    (SSet.const (spaces.ofKan Y) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌}
  {σ : Edge (sphereVertex X n) t} {σ' : Edge (sphereVertex Y n) t'}

/-- **Functoriality of the homotopy groups.** Let `σ : X ^ Sⁿ ⟶ t` be a `0`-truncation over `X`, and
let `σ' : Y ^ Sⁿ ⟶ t'` be a morphism over `Y` to a discrete object `t'`. There is exactly one
morphism `ψ : t ⟶ t'` over `h` whose composite with `σ` is composition with `h` on spheres followed
by `σ'`. -/
theorem existsUnique_homotopyGroupMap
    (hσ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ.edge))
    (ht' : IsTruncatedObject 0 t') :
    ∃! ψ : HomotopyCategory.mk ((ArrowsOver.ofSource (spacesEdgeOfHom h)).app (op ⦋0⦌) t) ⟶
        HomotopyCategory.mk ((ArrowsOver.ofTarget (spacesEdgeOfHom h)).app (op ⦋0⦌) t'),
      homotopyCategoryMap (ArrowsOver.ofSource _) (homMk σ) ≫ ψ =
        homMk (sphereSquare h n) ≫ homotopyCategoryMap (ArrowsOver.ofTarget _) (homMk σ') := by
  let : (simplicialOvercategory
      (SSet.const (spaces.ofKan X) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨P⟩ := nonempty_slicePullback
    isInfinityTopos_spaces.{u}.connectivityAmbient.isCartesianFibration (spacesEdgeOfHom h)
  have hB (v : (simplicialOvercategory
      (SSet.const (spaces.ofKan X) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌) :
      Function.Bijective fun χ : HomotopyCategory.mk v ⟶
        HomotopyCategory.mk (P.functor.app (op ⦋0⦌) t') ↦
          homotopyCategoryMap (ArrowsOver.ofSource (spacesEdgeOfHom h)) χ ≫ homMk (P.overEdge t') :=
    (ArrowsOver.bijective_comp (P.overEdge t') (P.isCartesianEdge_overEdge t')
      (ArrowsOver.ofSource_app_toInterval _ _ _)).comp (ArrowsOver.bijective_map_ofSource v _)
  obtain ⟨χ, hχ⟩ := (hB _).2
    (homMk (sphereSquare h n) ≫ homotopyCategoryMap (ArrowsOver.ofTarget _) (homMk σ'))
  have hbij := ((isLocalizationMorphism_zero_iff_bijective _).1 hσ).2 _
    (isTruncatedObject_functor P ht')
  obtain ⟨χ', rfl⟩ := hbij.2 χ
  refine ⟨homotopyCategoryMap (ArrowsOver.ofSource (spacesEdgeOfHom h)) χ' ≫ homMk (P.overEdge t'),
    ?_, fun ψ hψ ↦ ?_⟩
  · refine Eq.trans ?_ hχ
    dsimp only
    rw [homotopyCategoryMap_comp, Category.assoc]
  · obtain ⟨χ'', rfl⟩ := (hB _).2 ψ
    refine congrArg (fun χ ↦ homotopyCategoryMap _ χ ≫ _) (hbij.1 ((hB _).1 (Eq.trans ?_ hχ.symm)))
    refine Eq.trans ?_ hψ
    dsimp only
    rw [homotopyCategoryMap_comp, Category.assoc]

section Fibre

variable {x : X.obj _⦋0⦌} {y : Y.obj _⦋0⦌} (hy : h.hom.app (op ⦋0⦌) x = y)
  (P : SlicePullback (SSet.const (spaces.ofKan onePointSpace.{u})) (SSet.const (spaces.ofKan X))
    (SSet.yonedaEquiv.symm (spacesEdgeOfHom (pointHom x)).edge))
  (P' : SlicePullback (SSet.const (spaces.ofKan onePointSpace.{u})) (SSet.const (spaces.ofKan Y))
    (SSet.yonedaEquiv.symm (spacesEdgeOfHom (pointHom y)).edge))
  (ψ : HomotopyCategory.mk ((ArrowsOver.ofSource (spacesEdgeOfHom h)).app (op ⦋0⦌) t) ⟶
    HomotopyCategory.mk ((ArrowsOver.ofTarget (spacesEdgeOfHom h)).app (op ⦋0⦌) t'))

/-- **The induced map on fibres.** Let `ψ : t ⟶ t'` be a morphism over `h`, and let `y = h x`. There
is exactly one map `f` from the path components of `x^* t` to those of `y^* t'` with the following
property: if `φ` and `φ'` are morphisms from `x : * ⟶ X` to `t` and from `y : * ⟶ Y` to `t'`, and if
`φ` followed by `ψ` is the morphism from `x` to `y` over `h` followed by `φ'`, then `f` sends the
point given by `φ` to the point given by `φ'`. -/
theorem existsUnique_fibreMap : ∃! f : fibreComponents P t → fibreComponents P' t',
    ∀ (φ : HomotopyCategory.mk (spaceOver (pointHom x)) ⟶ HomotopyCategory.mk t)
      (φ' : HomotopyCategory.mk (spaceOver (pointHom y)) ⟶ HomotopyCategory.mk t'),
      homotopyCategoryMap (ArrowsOver.ofSource _) φ ≫ ψ =
        homMk (pointMapSquare h hy) ≫ homotopyCategoryMap (ArrowsOver.ofTarget _) φ' →
      f (fibrePoint P φ) = fibrePoint P' φ' := by
  have hK := ArrowsOver.bijective_homMk_comp_ofTarget (pointMapSquare h hy)
    (isCocartesianEdge_spacesOverMapEdge_id _) t'
  choose r hr using hK.2
  let R := Equiv.ofBijective _ (bijective_fibrePoint P (v := t))
  refine ⟨fun c ↦ fibrePoint P' (r (homotopyCategoryMap (ArrowsOver.ofSource _) (R.symm c) ≫ ψ)),
    fun φ φ' hφ ↦ ?_, fun f hf ↦ funext fun c ↦ ?_⟩
  · refine congrArg (fibrePoint P') (hK.1 ((hr _).trans (Eq.trans ?_ hφ)))
    exact congrArg (fun φ ↦ homotopyCategoryMap (ArrowsOver.ofSource _) φ ≫ ψ)
      (R.symm_apply_apply φ)
  · obtain ⟨φ, rfl⟩ := R.surjective c
    refine hf φ _ ((hr _).trans ?_).symm
    exact congrArg (fun φ ↦ homotopyCategoryMap (ArrowsOver.ofSource _) φ ≫ ψ)
      (R.symm_apply_apply φ)

/-- The map from the path components of `x^* t` to those of `y^* t'` given by a morphism `ψ : t ⟶
t'` over `h`, see `existsUnique_fibreMap`. -/
def fibreMap : fibreComponents P t → fibreComponents P' t' :=
  (existsUnique_fibreMap hy P P' ψ).choose

/-- The defining property of `fibreMap`. -/
theorem fibreMap_fibrePoint
    {φ : HomotopyCategory.mk (spaceOver (pointHom x)) ⟶ HomotopyCategory.mk t}
    {φ' : HomotopyCategory.mk (spaceOver (pointHom y)) ⟶ HomotopyCategory.mk t'}
    (hφ : homotopyCategoryMap (ArrowsOver.ofSource _) φ ≫ ψ =
      homMk (pointMapSquare h hy) ≫ homotopyCategoryMap (ArrowsOver.ofTarget _) φ') :
    fibreMap hy P P' ψ (fibrePoint P φ) = fibrePoint P' φ' :=
  (existsUnique_fibreMap hy P P' ψ).choose_spec.1 φ φ' hφ

/-- **HTT Remark 6.5.1.6** (printed p. 660), naturality in the pointed space. Let `σ` and `σ'` be
`0`-truncations from the spaces of spheres in `X` and `Y`, and let `ψ : t ⟶ t'` be the morphism over
`h : X ⟶ Y` which is compatible with them, see `existsUnique_homotopyGroupMap`. The bijections from
`πₙ(X, x)` to the path components of `x^* t` and from `πₙ(Y, y)` to those of `y^* t'` are compatible
with the map on homotopy groups given by `h` and the map on fibres given by `ψ`. -/
theorem simplicialHomotopyGroupEquiv_map
    (hσ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ.edge))
    (hσ' : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ'.edge))
    (hψ : homotopyCategoryMap (ArrowsOver.ofSource _) (homMk σ) ≫ ψ =
      homMk (sphereSquare h n) ≫ homotopyCategoryMap (ArrowsOver.ofTarget _) (homMk σ'))
    (g : SimplicialHomotopyGroup X.obj n x) :
    simplicialHomotopyGroupEquiv P' hσ' (SimplicialHomotopyGroup.map h.hom y hy g) =
      fibreMap hy P P' ψ (simplicialHomotopyGroupEquiv P hσ g) := by
  obtain ⟨s, s', hs, hs', hss'⟩ := exists_equivPointedSphereMapSpace_map h hy g
  rw [simplicialHomotopyGroupEquiv_eq_fibrePoint P hσ g s hs,
    simplicialHomotopyGroupEquiv_eq_fibrePoint P' hσ' _ s' hs']
  refine (fibreMap_fibrePoint hy P P' ψ ?_).symm
  have hz : pointedSphereHom x s ≫ sphereMapSpaceMap h n = pointedSphereHom y s' := by
    apply ObjectProperty.hom_ext
    change (SSet.const s ≫ _) ≫ _ = SSet.const s' ≫ _
    rw [SSet.const_comp, SSet.const_comp, SSet.const_comp]
    exact congrArg SSet.const hss'.symm
  rw [homotopyCategoryMap_comp, Category.assoc, hψ, homotopyCategoryMap_comp,
    ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ _) ?_
  exact (homMk_spaceOverEdge_comp_spacesOverMapEdge _ _ _ _ _ hz).trans
    (homMk_spacesOverMapEdge_comp_spaceOverEdge _ _ _ _ _ (Category.id_comp _)).symm

/-- **The induced map on fibres is a homomorphism**, for spheres of positive dimension. Suppose that
`t` and `t'` are group objects for which the `0`-truncations `τ` and `τ'` from the cotensors with
the sphere are homomorphisms, and let the path components of the fibres `x^* t` and `y^* t'` have
the group structures whose multiplications are induced by those of `t` and `t'`. If `ψ : t ⟶ t'` is
the morphism over `h : X ⟶ Y` which is compatible with `σ` and `σ'`, then the map on path components
induced by `ψ` is a homomorphism. -/
theorem fibreMap_mul {n : ℕ}
    {q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1 + 1] : SSet.{u + 1}) ⟶ spaces.{u}}
    {q' : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1 + 1] : SSet.{u + 1}) ⟶ spaces.{u}}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const (spaces.ofKan X)) (hlim : IsLimitDiagram q)
    (hq' : simplicialJoinInr _ _ ≫ q' = SSet.const (spaces.ofKan Y)) (hlim' : IsLimitDiagram q')
    [CartesianMonoidalCategory (simplicialOvercategory (SSet.const (spaces.ofKan X) :
      (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).HomotopyCategory]
    [CartesianMonoidalCategory (simplicialOvercategory (SSet.const (spaces.ofKan Y) :
      (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).HomotopyCategory]
    {τ : Edge (cotensorEvaluation q hq (boundaryLastVertex (n + 1))) t}
    {τ' : Edge (cotensorEvaluation q' hq' (boundaryLastVertex (n + 1))) t'}
    {σ : Edge (sphereVertex X (n + 1)) t} {σ' : Edge (sphereVertex Y (n + 1)) t'}
    [GrpObj (HomotopyCategory.mk t)] [GrpObj (HomotopyCategory.mk t')]
    (hG : letI := sphereEvaluationGrpObj hq hlim; IsMonHom (homMk τ))
    (hG' : letI := sphereEvaluationGrpObj hq' hlim'; IsMonHom (homMk τ'))
    (hστ : homMk σ = sphereCotensorComparison hq hlim ≫ homMk τ)
    (hστ' : homMk σ' = sphereCotensorComparison hq' hlim' ≫ homMk τ')
    (hσ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ.edge))
    (hσ' : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ'.edge))
    [Group ((fibreComponentsFunctor P).obj (HomotopyCategory.mk t))]
    [Group ((fibreComponentsFunctor P').obj (HomotopyCategory.mk t'))]
    (hM : ∀ c, (fibreComponentsFunctor P).map μ[HomotopyCategory.mk t] c =
      (fibreComponentsFunctor P).map (fst _ _) c * (fibreComponentsFunctor P).map (snd _ _) c)
    (hM' : ∀ c, (fibreComponentsFunctor P').map μ[HomotopyCategory.mk t'] c =
      (fibreComponentsFunctor P').map (fst _ _) c * (fibreComponentsFunctor P').map (snd _ _) c)
    (hψ : homotopyCategoryMap (ArrowsOver.ofSource _) (homMk σ) ≫ ψ =
      homMk (sphereSquare h (n + 1)) ≫ homotopyCategoryMap (ArrowsOver.ofTarget _) (homMk σ'))
    (a b : (fibreComponentsFunctor P).obj (HomotopyCategory.mk t)) :
    letI f : (fibreComponentsFunctor P).obj (HomotopyCategory.mk t) →
      (fibreComponentsFunctor P').obj (HomotopyCategory.mk t') := fibreMap hy P P' ψ
    f (a * b) = f a * f b := by
  let := X.property
  let := Y.property
  obtain ⟨g, rfl⟩ := (fibreHomotopyGroupEquiv P hσ).surjective a
  obtain ⟨g', rfl⟩ := (fibreHomotopyGroupEquiv P hσ).surjective b
  rw [← simplicialHomotopyGroupEquiv_mul P hq hlim hG hστ hσ hM]
  refine (simplicialHomotopyGroupEquiv_map hy P P' ψ hσ hσ' hψ (g * g')).symm.trans ?_
  rw [SimplicialHomotopyGroup.map_mul]
  refine (simplicialHomotopyGroupEquiv_mul P' hq' hlim' hG' hστ' hσ' hM' _ _).trans ?_
  exact congrArg₂ (· * ·) (simplicialHomotopyGroupEquiv_map hy P P' ψ hσ hσ' hψ g)
    (simplicialHomotopyGroupEquiv_map hy P P' ψ hσ hσ' hψ g')

end Fibre

end

end HigherToposTheory
