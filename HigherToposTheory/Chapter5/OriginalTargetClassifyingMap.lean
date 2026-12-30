module

public import HigherToposTheory.Chapter1.SingularKanComplex
public import HigherToposTheory.Chapter5.KanClassifyingMap
public import HigherToposTheory.Chapter5.SimplicialUniversalCoverReplacement
public import HigherToposTheory.Chapter5.SingularUnitFundamentalGroupoid

import HigherToposTheory.Chapter1.SingularWeakEquivalences
import HigherToposTheory.Chapter5.WallCoverRelativeTriple

/-!
# Concrete fixed classifying maps on the original target via singular-unit pullback

For an arbitrary connected simplicial set `X : SSet.{u}` with basepoint `x₀ : X _⦋0⦌` (not
necessarily already replaced by its singular complex `TopCat.toSSet.obj |X|`), this module
constructs a fixed classifying map `β : TopCat.toSSet.obj |X| ⟶ BG G` on the singular Kan
complex `TopCat.toSSet.obj |X|` (via `KanClassifyingMap`) and pulls it back along the
realization–singular adjunction unit `η_X = sSetTopAdj.unit.app X : X ⟶ TopCat.toSSet.obj |X|`
to obtain the concrete fixed classifying map

`α := pullbackSingularClassifier β = sSetTopAdj.unit.app X ≫ β : X ⟶ BG G`

on the original target `X`, for use in Wall's finiteness obstruction in
[HTT Remark 5.4.1.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=440) (April 2017,
printed pp. 422–423).

## Main constructions and theorems

* `singularTarget_isPreconnected`, `singularTarget_isConnected`,
  `isConnected_of_pathConnectedSpace_realization`: connectedness transfer between `X`, `|X|`,
  and `TopCat.toSSet.obj |X|`.
* `singularUnitEndEquiv`, `singularPi1EquivOriginalEnd`, `singularUnitPi1Equiv`:
  canonical group isomorphisms induced by `sSetTopAdj.unit.app X` on based fundamental-groupoid
  endomorphisms and (when `X` is Kan) on `SimplicialHomotopyGroup X 1 x₀`.
* `pullbackSingularClassifier`: pullback `η_X ≫ β : X ⟶ BG G` of a singular classifier `β`,
  with:
  - map and cover factorization (`comp_pullbackSingularClassifier`,
    `comp_pullbackSingularClassifier_eq_singularUnit_comp`,
    `simplicialCover_map_pullbackSingularClassifier_comp`,
    `simplicialCover_projection_pullbackSingularClassifier_isPullback`,
    `coverNormalizedChainComplexMap_pullbackSingularClassifier_comp`,
    `quasiIso_coverChainComplexMap_singularUnit`),
  - equivalence on fundamental groupoids and bijectivity on based endomorphisms / `π₁`
    (`isEquivalence_mapFundamentalGroupoid_pullbackSingularClassifier`,
    `bijective_mapFundamentalGroupoid_map_pullbackSingularClassifier`,
    `bijective_mapEnd_pullbackSingularClassifier`,
    `pullbackSingularClassifierEndEquivBGEnd`,
    `bijective_mapHomotopyCategory_pullbackSingularClassifier`,
    `fullyFaithful_mapHomotopyCategory_pullbackSingularClassifier`,
    `bijective_mapMonoidHom_pullbackSingularClassifier`,
    `pullbackSingularClassifierPi1Equiv`),
  - connected, simply-connected universal cover recognition
    (`simplyConnectedSpace_toTop_simplicialCover_pullbackSingularClassifier`,
    `isConnected_simplicialCover_pullbackSingularClassifier`,
    `connectedThinHomotopyCategory_simplicialCover_pullbackSingularClassifier`).
* Concrete canonical singular and pulled-back classifiers:
  - `singularClassifyingMapOfGroupIso` / `originalClassifyingMapOfSingularIso` (for any group
    isomorphic to `π₁(Sing |X|, η₀ x₀)`),
  - `singularClassifyingMap` / `originalClassifyingMap` (canonical singular `π₁` target),
  - `singularClassifyingMapOfEndIso` / `originalClassifyingMapOfEndIso` and
    `singularClassifyingMapEnd` / `originalClassifyingMapEnd` (for arbitrary connected `X` via
    `End (SSet.FundamentalGroupoid.mk x₀)` with exact endomorphism recovery),
  - `singularClassifyingMapOfKanGroupIso` / `originalClassifyingMapOfKanGroupIso` and
    `singularClassifyingMapKan` / `originalClassifyingMapKan` (for connected Kan complexes `X`
    with exact `π₁` recovery `bgPi1Equiv_mapMonoidHom_originalClassifyingMapOfKanGroupIso`).
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite SSet Simplicial
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- Typeclass instance witnessing that the singular simplicial set of any topological space is
a Kan complex. -/
instance instKanComplex_toSSet (Y : TopCat.{u}) : (TopCat.toSSet.obj Y).KanComplex :=
  singularSet_kanComplex Y

/-! ### Part 1: Connectedness and singular-unit `π₁` / fundamental-groupoid transfer -/

section SingularUnitTransfer

/-- A preconnected simplicial set with a chosen vertex is connected. -/
theorem isConnected_of_isPreconnected_of_vertex (X : SSet.{u}) [X.IsPreconnected]
    (x₀ : X _⦋0⦌) : X.IsConnected :=
  (SSet.isConnected_iff X).2 ⟨inferInstance, ⟨x₀⟩⟩

/-- Every simplicial set whose geometric realization is path-connected is connected. -/
theorem isConnected_of_pathConnectedSpace_realization (X : SSet.{u}) [PathConnectedSpace |X|] :
    X.IsConnected := by
  have : X.IsPreconnected := isPreconnected_of_pathConnectedSpace_realization X
  obtain ⟨p⟩ := (inferInstance : Nonempty |X|)
  obtain ⟨x₀, _⟩ := SSet.π₀.mk_surjective ((realizationComponentEquiv X).symm (ZerothHomotopy.mk p))
  exact isConnected_of_isPreconnected_of_vertex X x₀

/-- The singular complex `TopCat.toSSet.obj |X|` of a preconnected simplicial set is
preconnected. -/
theorem singularTarget_isPreconnected (X : SSet.{u}) [X.IsPreconnected] :
    (TopCat.toSSet.obj |X|).IsPreconnected := by
  let η : X ⟶ TopCat.toSSet.obj |X| := sSetTopAdj.unit.app X
  have hbij : Function.Bijective (SSet.mapπ₀ η) :=
    (CategoryTheory.isIso_iff_bijective (SSet.π₀Functor.map η)).1
      (simplicialGeometricWeakEquivalences_invertedBy_components _
        (simplicialGeometricWeakEquivalences_unit X))
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨a', rfl⟩ := hbij.surjective a
  obtain ⟨b', rfl⟩ := hbij.surjective b
  rw [Subsingleton.elim a' b']

/-- The singular complex `TopCat.toSSet.obj |X|` of a connected simplicial set is connected. -/
theorem singularTarget_isConnected (X : SSet.{u}) [X.IsConnected] :
    (TopCat.toSSet.obj |X|).IsConnected := by
  have : (TopCat.toSSet.obj |X|).IsPreconnected := singularTarget_isPreconnected X
  obtain ⟨x₀⟩ := ((SSet.isConnected_iff X).1 inferInstance).2
  exact isConnected_of_isPreconnected_of_vertex (TopCat.toSSet.obj |X|)
    ((sSetTopAdj.unit.app X).app (op ⦋0⦌) x₀)

/-- The singular complex `TopCat.toSSet.obj |X|` of a simplicial set with path-connected
geometric realization is connected. -/
theorem singularTarget_isConnected_of_pathConnectedSpace_realization (X : SSet.{u})
    [PathConnectedSpace |X|] : (TopCat.toSSet.obj |X|).IsConnected := by
  have : X.IsConnected := isConnected_of_pathConnectedSpace_realization X
  exact singularTarget_isConnected X

/-- Functoriality of `SSet.mapFundamentalGroupoid` on composites. -/
theorem mapFundamentalGroupoid_comp_eq {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    SSet.mapFundamentalGroupoid (f ≫ g) =
      SSet.mapFundamentalGroupoid f ⋙ SSet.mapFundamentalGroupoid g := by
  simpa only [SSet.mapFundamentalGroupoid, Functor.map_comp] using
    SSet.Truncated.mapFundamentalGroupoid_comp
      ((SSet.truncation 2).map f) ((SSet.truncation 2).map g)

private theorem toFundamentalGroupoid_natural_eq {X Y : SSet.{u}} (f : X ⟶ Y) :
    SSet.mapHomotopyCategory f ⋙ toFundamentalGroupoid Y =
      toFundamentalGroupoid X ⋙ SSet.mapFundamentalGroupoid f := by
  refine SSet.Truncated.HomotopyCategory.functor_ext (fun _ ↦ rfl) ?_
  intro x y e
  let e' : X.Edge x y := SSet.Edge.ofTruncated e
  change (toFundamentalGroupoid Y).map
      ((SSet.mapHomotopyCategory f).map (SSet.HomotopyCategory.homMk e')) =
    𝟙 _ ≫ (SSet.mapFundamentalGroupoid f).map
      ((toFundamentalGroupoid X).map (SSet.HomotopyCategory.homMk e')) ≫ 𝟙 _
  simp

/-- For any simplicial set `X` and vertex `x₀`, the realization–singular unit induces a canonical
group isomorphism on based fundamental-groupoid endomorphisms. -/
def singularUnitEndEquiv (X : SSet.{u}) (x₀ : X _⦋0⦌) :
    End (SSet.FundamentalGroupoid.mk x₀) ≃*
      End (SSet.FundamentalGroupoid.mk
        ((sSetTopAdj.unit.app X : X ⟶ TopCat.toSSet.obj |X|).app (op ⦋0⦌) x₀)) := by
  let η : X ⟶ TopCat.toSSet.obj |X| := sSetTopAdj.unit.app X
  haveI : (SSet.mapFundamentalGroupoid η).IsEquivalence :=
    isEquivalence_mapFundamentalGroupoid_singularRealizationUnit X
  let F := SSet.mapFundamentalGroupoid η
  let b := SSet.FundamentalGroupoid.mk x₀
  refine MulEquiv.ofBijective (F.mapEnd b) ⟨?_, ?_⟩
  · intro u v huv
    apply End.ext
    exact F.map_injective (congrArg End.asHom huv)
  · intro w
    obtain ⟨f, hf⟩ := F.map_surjective (X := b) (Y := b) w.asHom
    exact ⟨End.of f, End.ext hf⟩

@[simp]
lemma singularUnitEndEquiv_apply (X : SSet.{u}) (x₀ : X _⦋0⦌)
    (γ : End (SSet.FundamentalGroupoid.mk x₀)) :
    singularUnitEndEquiv X x₀ γ =
      (SSet.mapFundamentalGroupoid (sSetTopAdj.unit.app X : X ⟶ TopCat.toSSet.obj |X|)).mapEnd
        (SSet.FundamentalGroupoid.mk x₀) γ := by
  unfold singularUnitEndEquiv
  rfl

/-- Canonical group isomorphism identifying `π₁(TopCat.toSSet.obj |X|, η₀ x₀)` with
`End (SSet.FundamentalGroupoid.mk x₀)` for an arbitrary simplicial set `X`. -/
def singularPi1EquivOriginalEnd (X : SSet.{u}) (x₀ : X _⦋0⦌) :
    SimplicialHomotopyGroup (TopCat.toSSet.obj |X|) 1
        ((sSetTopAdj.unit.app X : X ⟶ TopCat.toSSet.obj |X|).app (op ⦋0⦌) x₀) ≃*
      End (SSet.FundamentalGroupoid.mk x₀) :=
  (simplicialPi1EquivFundamentalGroupoidEnd (TopCat.toSSet.obj |X|)
    ((sSetTopAdj.unit.app X : X ⟶ TopCat.toSSet.obj |X|).app (op ⦋0⦌) x₀)).trans
    (singularUnitEndEquiv X x₀).symm

/-- For any Kan complex `X` and vertex `x₀`, the realization–singular unit induces a bijection
on `π₁`. -/
theorem bijective_mapMonoidHom_singularRealizationUnit (X : SSet.{u}) [X.KanComplex]
    (x₀ : X _⦋0⦌) :
    Function.Bijective
      (SimplicialHomotopyGroup.mapMonoidHom (X := X) (Y := TopCat.toSSet.obj |X|) (n := 0)
        (sSetTopAdj.unit.app X) ((sSetTopAdj.unit.app X).app (op ⦋0⦌) x₀) rfl) := by
  let η : X ⟶ TopCat.toSSet.obj |X| := sSetTopAdj.unit.app X
  let eX := simplicialPi1EquivFundamentalGroupoidEnd X x₀
  let eS := simplicialPi1EquivFundamentalGroupoidEnd (TopCat.toSSet.obj |X|) (η.app (op ⦋0⦌) x₀)
  have hcomp : (eS : _ → _) ∘
      SimplicialHomotopyGroup.mapMonoidHom (n := 0) η (η.app (op ⦋0⦌) x₀) rfl =
      (singularUnitEndEquiv X x₀ : _ → _) ∘ eX := by
    funext γ
    exact simplicialPi1EquivFundamentalGroupoidEnd_map η x₀ γ
  exact (eS.bijective.of_comp_iff' _).1
    (hcomp.symm ▸ (singularUnitEndEquiv X x₀).bijective.comp eX.bijective)

/-- Canonical group isomorphism `π₁(X, x₀) ≃* π₁(TopCat.toSSet.obj |X|, η₀ x₀)` induced by the
realization–singular unit `sSetTopAdj.unit.app X` for any Kan complex `X`. -/
def singularUnitPi1Equiv (X : SSet.{u}) [X.KanComplex] (x₀ : X _⦋0⦌) :
    SimplicialHomotopyGroup X 1 x₀ ≃*
      SimplicialHomotopyGroup (TopCat.toSSet.obj |X|) 1
        ((sSetTopAdj.unit.app X : X ⟶ TopCat.toSSet.obj |X|).app (op ⦋0⦌) x₀) :=
  MulEquiv.ofBijective
    (SimplicialHomotopyGroup.mapMonoidHom (X := X) (Y := TopCat.toSSet.obj |X|) (n := 0)
      (sSetTopAdj.unit.app X) ((sSetTopAdj.unit.app X).app (op ⦋0⦌) x₀) rfl)
    (bijective_mapMonoidHom_singularRealizationUnit X x₀)

@[simp]
lemma singularUnitPi1Equiv_apply (X : SSet.{u}) [X.KanComplex] (x₀ : X _⦋0⦌)
    (γ : SimplicialHomotopyGroup X 1 x₀) :
    singularUnitPi1Equiv X x₀ γ =
      SimplicialHomotopyGroup.mapMonoidHom (X := X) (Y := TopCat.toSSet.obj |X|) (n := 0)
        (sSetTopAdj.unit.app X) ((sSetTopAdj.unit.app X).app (op ⦋0⦌) x₀) rfl γ := by
  unfold singularUnitPi1Equiv
  rfl

end SingularUnitTransfer

/-! ### Part 2: General pullback of a singular classifier along `η_X` -/

section PullbackSingularClassifier

variable {G : Type u} [Group G]

/-- Pull back a classifying map `β : TopCat.toSSet.obj |X| ⟶ BG G` on the singular complex of
`|X|` along the realization–singular unit `η_X = sSetTopAdj.unit.app X` to obtain a fixed
classifying map on the original target `X`. -/
@[expose] def pullbackSingularClassifier {X : SSet.{u}}
    (β : TopCat.toSSet.obj |X| ⟶ BG G) : X ⟶ BG G :=
  sSetTopAdj.unit.app X ≫ β

@[simp]
lemma pullbackSingularClassifier_eq {X : SSet.{u}} (β : TopCat.toSSet.obj |X| ⟶ BG G) :
    pullbackSingularClassifier β = sSetTopAdj.unit.app X ≫ β :=
  rfl

theorem pullbackSingularClassifier_basepoint {X : SSet.{u}} (β : TopCat.toSSet.obj |X| ⟶ BG G)
    (x₀ : X _⦋0⦌) :
    (pullbackSingularClassifier β).app (op ⦋0⦌) x₀ = bgBasepoint G :=
  Subsingleton.elim _ _

/-- Any map `f : K ⟶ X` pulled back against `pullbackSingularClassifier β` factors directly
through the fixed singular classifier `β` via `f ≫ sSetTopAdj.unit.app X`. -/
theorem comp_pullbackSingularClassifier {K X : SSet.{u}} (f : K ⟶ X)
    (β : TopCat.toSSet.obj |X| ⟶ BG G) :
    f ≫ pullbackSingularClassifier β = (f ≫ sSetTopAdj.unit.app X) ≫ β := by
  simp [pullbackSingularClassifier, Category.assoc]

/-- Naturality of the realization–singular unit factors `f ≫ pullbackSingularClassifier β`
through `TopCat.toSSet.map (SSet.toTop.map f) ≫ β` on the singular complex of `|K|`. -/
theorem comp_pullbackSingularClassifier_eq_singularUnit_comp {K X : SSet.{u}} (f : K ⟶ X)
    (β : TopCat.toSSet.obj |X| ⟶ BG G) :
    f ≫ pullbackSingularClassifier β =
      sSetTopAdj.unit.app K ≫ TopCat.toSSet.map (SSet.toTop.map f) ≫ β := by
  have hnat : f ≫ sSetTopAdj.unit.app X =
      sSetTopAdj.unit.app K ≫ TopCat.toSSet.map (SSet.toTop.map f) :=
    sSetTopAdj.unit.naturality f
  rw [comp_pullbackSingularClassifier, hnat, Category.assoc]

/-- The simplicial cover map induced by `f : K ⟶ X` over `pullbackSingularClassifier β`
composes with the singular-unit cover map to the cover map induced by `f ≫ η_X` over `β`. -/
theorem simplicialCover_map_pullbackSingularClassifier_comp {K X : SSet.{u}} (f : K ⟶ X)
    (β : TopCat.toSSet.obj |X| ⟶ BG G) :
    simplicialCover.map f (pullbackSingularClassifier β) ≫
        simplicialCover.map (sSetTopAdj.unit.app X) β =
      simplicialCover.map (f ≫ sSetTopAdj.unit.app X) β :=
  (simplicialCover.map_comp f (sSetTopAdj.unit.app X) β).symm

/-- The simplicial cover of `pullbackSingularClassifier β` is the pullback of the singular
universal cover `simplicialCover β` along `sSetTopAdj.unit.app X`. -/
theorem simplicialCover_projection_pullbackSingularClassifier_isPullback {X : SSet.{u}}
    (β : TopCat.toSSet.obj |X| ⟶ BG G) :
    IsPullback (simplicialCover.projection (pullbackSingularClassifier β))
      (simplicialCover.mapOver (sSetTopAdj.unit.app X) rfl)
      (sSetTopAdj.unit.app X)
      (simplicialCover.projection β) :=
  simplicialCover.projection_isPullback (sSetTopAdj.unit.app X) rfl

/-- On normalized cover chain complexes, `coverNormalizedChainComplexMap f (pullbackSingularClassifier β)`
composes with the singular-unit cover map to `coverNormalizedChainComplexMap (f ≫ η_X) β`. -/
theorem coverNormalizedChainComplexMap_pullbackSingularClassifier_comp {K X : SSet.{u}}
    (f : K ⟶ X) (β : TopCat.toSSet.obj |X| ⟶ BG G) :
    coverNormalizedChainComplexMap (f ≫ sSetTopAdj.unit.app X) β =
      coverNormalizedChainComplexMap f (pullbackSingularClassifier β) ≫
        coverNormalizedChainComplexMap (sSetTopAdj.unit.app X) β :=
  coverNormalizedChainComplexMap_comp f (sSetTopAdj.unit.app X) β

/-- The realization–singular unit induces a `ℤ[G]`-linear quasi-isomorphism on cover chain
complexes from `pullbackSingularClassifier β` to `β`. -/
theorem quasiIso_coverChainComplexMap_singularUnit {X : SSet.{u}}
    (β : TopCat.toSSet.obj |X| ⟶ BG G) :
    QuasiIso (coverChainComplexMap (S := X) (T := TopCat.toSSet.obj |X|)
      (sSetTopAdj.unit.app X) β) :=
  quasiIso_coverChainComplexMap_of_geometric (K := X) (X := TopCat.toSSet.obj |X|)
    (simplicialGeometricWeakEquivalences_unit X) β

/-- If `β : TopCat.toSSet.obj |X| ⟶ BG G` induces an equivalence of fundamental groupoids, so
does its pullback `pullbackSingularClassifier β = η_X ≫ β` on the original target `X`. -/
instance isEquivalence_mapFundamentalGroupoid_pullbackSingularClassifier {X : SSet.{u}}
    (β : TopCat.toSSet.obj |X| ⟶ BG G) [(SSet.mapFundamentalGroupoid β).IsEquivalence] :
    (SSet.mapFundamentalGroupoid (pullbackSingularClassifier β)).IsEquivalence := by
  have : (SSet.mapFundamentalGroupoid (sSetTopAdj.unit.app X)).IsEquivalence :=
    isEquivalence_mapFundamentalGroupoid_singularRealizationUnit X
  rw [pullbackSingularClassifier_eq, mapFundamentalGroupoid_comp_eq]
  infer_instance

/-- If `β` induces a bijection on fundamental-groupoid endomorphisms at `η₀ x₀`, then
`pullbackSingularClassifier β` induces a bijection on fundamental-groupoid endomorphisms at `x₀`. -/
theorem bijective_mapFundamentalGroupoid_map_pullbackSingularClassifier {X : SSet.{u}}
    (β : TopCat.toSSet.obj |X| ⟶ BG G) (x₀ : X _⦋0⦌)
    (hβ : Function.Bijective ((SSet.mapFundamentalGroupoid β).map
      (X := SSet.FundamentalGroupoid.mk ((sSetTopAdj.unit.app X).app (op ⦋0⦌) x₀))
      (Y := SSet.FundamentalGroupoid.mk ((sSetTopAdj.unit.app X).app (op ⦋0⦌) x₀)))) :
    Function.Bijective ((SSet.mapFundamentalGroupoid (pullbackSingularClassifier β)).map
      (X := SSet.FundamentalGroupoid.mk x₀) (Y := SSet.FundamentalGroupoid.mk x₀)) := by
  let η : X ⟶ TopCat.toSSet.obj |X| := sSetTopAdj.unit.app X
  have : (SSet.mapFundamentalGroupoid η).IsEquivalence :=
    isEquivalence_mapFundamentalGroupoid_singularRealizationUnit X
  have hη : Function.Bijective ((SSet.mapFundamentalGroupoid η).map
      (X := SSet.FundamentalGroupoid.mk x₀) (Y := SSet.FundamentalGroupoid.mk x₀)) :=
    (Functor.FullyFaithful.ofFullyFaithful _).map_bijective _ _
  have hcomp : Function.Bijective ((SSet.mapFundamentalGroupoid η ⋙
      SSet.mapFundamentalGroupoid β).map
      (X := SSet.FundamentalGroupoid.mk x₀) (Y := SSet.FundamentalGroupoid.mk x₀)) :=
    hβ.comp hη
  rwa [← mapFundamentalGroupoid_comp_eq η β] at hcomp

/-- When `mapFundamentalGroupoid β` is an equivalence, `pullbackSingularClassifier β` induces a
bijection on based fundamental-groupoid endomorphisms at `x₀`. -/
theorem bijective_mapEnd_pullbackSingularClassifier {X : SSet.{u}}
    (β : TopCat.toSSet.obj |X| ⟶ BG G) (x₀ : X _⦋0⦌)
    [(SSet.mapFundamentalGroupoid β).IsEquivalence] :
    Function.Bijective ((SSet.mapFundamentalGroupoid (pullbackSingularClassifier β)).mapEnd
      (SSet.FundamentalGroupoid.mk x₀)) := by
  let F := SSet.mapFundamentalGroupoid (pullbackSingularClassifier β)
  let b := SSet.FundamentalGroupoid.mk x₀
  refine ⟨?_, ?_⟩
  · intro u v huv
    apply End.ext
    exact F.map_injective (congrArg End.asHom huv)
  · intro w
    obtain ⟨f, hf⟩ := F.map_surjective (X := b) (Y := b) w.asHom
    exact ⟨End.of f, End.ext hf⟩

private def endEquivOfIso {C : Type*} [Category C] {x y : C} (e : x ≅ y) : End x ≃* End y where
  toFun f := End.of (e.inv ≫ f.asHom ≫ e.hom)
  invFun g := End.of (e.hom ≫ g.asHom ≫ e.inv)
  left_inv f := by
    apply End.ext
    change e.hom ≫ (e.inv ≫ f.asHom ≫ e.hom) ≫ e.inv = f.asHom
    simp [Category.assoc]
  right_inv g := by
    apply End.ext
    change e.inv ≫ (e.hom ≫ g.asHom ≫ e.inv) ≫ e.hom = g.asHom
    simp [Category.assoc]
  map_mul' f₁ f₂ := by
    apply End.ext
    change e.inv ≫ (f₂.asHom ≫ f₁.asHom) ≫ e.hom =
      (e.inv ≫ f₂.asHom ≫ e.hom) ≫ (e.inv ≫ f₁.asHom ≫ e.hom)
    simp [Category.assoc]

/-- The group isomorphism `End (mk x₀) ≃* End (mk (bgBasepoint G))` induced by
`pullbackSingularClassifier β` when `mapFundamentalGroupoid β` is an equivalence. -/
def pullbackSingularClassifierEndEquivBGEnd {X : SSet.{u}}
    (β : TopCat.toSSet.obj |X| ⟶ BG G) (x₀ : X _⦋0⦌)
    [(SSet.mapFundamentalGroupoid β).IsEquivalence] :
    End (SSet.FundamentalGroupoid.mk x₀) ≃*
      End (SSet.FundamentalGroupoid.mk (bgBasepoint G)) :=
  (MulEquiv.ofBijective
    ((SSet.mapFundamentalGroupoid (pullbackSingularClassifier β)).mapEnd
      (SSet.FundamentalGroupoid.mk x₀))
    (bijective_mapEnd_pullbackSingularClassifier β x₀)).trans
    (endEquivOfIso (eqToIso (congrArg SSet.FundamentalGroupoid.mk
      (pullbackSingularClassifier_basepoint β x₀))))

/-- On a Kan complex `X`, `pullbackSingularClassifier β` induces a bijection on based
homotopy-category endomorphisms at `x₀`, matching the hypothesis of
`simplicialCover.fullyFaithful_classifying_of_bijective_based_end`. -/
theorem bijective_mapHomotopyCategory_pullbackSingularClassifier {X : SSet.{u}} [X.KanComplex]
    (β : TopCat.toSSet.obj |X| ⟶ BG G) (x₀ : X _⦋0⦌)
    [(SSet.mapFundamentalGroupoid β).IsEquivalence] :
    Function.Bijective ((SSet.mapHomotopyCategory (pullbackSingularClassifier β)).map
      (X := SSet.HomotopyCategory.mk x₀) (Y := SSet.HomotopyCategory.mk x₀)) := by
  let α := pullbackSingularClassifier β
  let xh := SSet.HomotopyCategory.mk x₀
  let yh := (SSet.mapHomotopyCategory α).obj xh
  let FF := Cat.equivOfIso (homotopyCategoryIsoFundamentalGroupoid X)
  let GG := Cat.equivOfIso (homotopyCategoryIsoFundamentalGroupoid (BG G))
  have hX : Function.Bijective ((toFundamentalGroupoid X).map (X := xh) (Y := xh)) :=
    FF.fullyFaithfulFunctor.map_bijective xh xh
  have hY : Function.Bijective ((toFundamentalGroupoid (BG G)).map (X := yh) (Y := yh)) :=
    GG.fullyFaithfulFunctor.map_bijective yh yh
  have hα : Function.Bijective ((SSet.mapFundamentalGroupoid α).map
      (X := SSet.FundamentalGroupoid.mk x₀) (Y := SSet.FundamentalGroupoid.mk x₀)) :=
    (Functor.FullyFaithful.ofFullyFaithful _).map_bijective _ _
  apply (hY.of_comp_iff' _).1
  change Function.Bijective ((SSet.mapHomotopyCategory α ⋙ toFundamentalGroupoid (BG G)).map
    (X := xh) (Y := xh))
  rw [toFundamentalGroupoid_natural_eq α]
  exact hα.comp hX

/-- On a connected Kan complex `X`, `mapHomotopyCategory (pullbackSingularClassifier β)` is
fully faithful via `simplicialCover.fullyFaithful_classifying_of_bijective_based_end`. -/
def fullyFaithful_mapHomotopyCategory_pullbackSingularClassifier {X : SSet.{u}}
    [X.KanComplex] [X.IsPreconnected] (β : TopCat.toSSet.obj |X| ⟶ BG G) (x₀ : X _⦋0⦌)
    [(SSet.mapFundamentalGroupoid β).IsEquivalence] :
    (SSet.mapHomotopyCategory (pullbackSingularClassifier β)).FullyFaithful := by
  haveI : X.IsConnected := isConnected_of_isPreconnected_of_vertex X x₀
  exact simplicialCover.fullyFaithful_classifying_of_bijective_based_end
    (pullbackSingularClassifier β) x₀
    (bijective_mapHomotopyCategory_pullbackSingularClassifier β x₀)

private theorem bijective_mapMonoidHom_of_bijective_mapEnd {X Y : SSet.{u}}
    [X.KanComplex] [Y.KanComplex] (f : X ⟶ Y) (x₀ : X _⦋0⦌) (y₀ : Y _⦋0⦌)
    (hy : f.app (op ⦋0⦌) x₀ = y₀)
    (hf : Function.Bijective ((SSet.mapFundamentalGroupoid f).mapEnd
      (SSet.FundamentalGroupoid.mk x₀))) :
    Function.Bijective (SimplicialHomotopyGroup.mapMonoidHom (n := 0) f y₀ hy) := by
  subst hy
  let eX := simplicialPi1EquivFundamentalGroupoidEnd X x₀
  let eY := simplicialPi1EquivFundamentalGroupoidEnd Y (f.app (op ⦋0⦌) x₀)
  have hcomp : (eY : _ → _) ∘
      SimplicialHomotopyGroup.mapMonoidHom (n := 0) f (f.app (op ⦋0⦌) x₀) rfl =
      ((SSet.mapFundamentalGroupoid f).mapEnd (SSet.FundamentalGroupoid.mk x₀) : _ → _) ∘ eX := by
    funext γ
    exact simplicialPi1EquivFundamentalGroupoidEnd_map f x₀ γ
  exact (eY.bijective.of_comp_iff' _).1 (hcomp.symm ▸ hf.comp eX.bijective)

/-- On a Kan complex `X`, `pullbackSingularClassifier β` induces a bijection on `π₁` at `x₀`. -/
theorem bijective_mapMonoidHom_pullbackSingularClassifier {X : SSet.{u}} [X.KanComplex]
    (β : TopCat.toSSet.obj |X| ⟶ BG G) (x₀ : X _⦋0⦌)
    [(SSet.mapFundamentalGroupoid β).IsEquivalence] :
    Function.Bijective
      (SimplicialHomotopyGroup.mapMonoidHom (n := 0) (pullbackSingularClassifier β)
        (bgBasepoint G) (pullbackSingularClassifier_basepoint β x₀)) :=
  bijective_mapMonoidHom_of_bijective_mapEnd (pullbackSingularClassifier β) x₀ (bgBasepoint G)
    (pullbackSingularClassifier_basepoint β x₀)
    (bijective_mapEnd_pullbackSingularClassifier β x₀)

/-- On a Kan complex `X`, `pullbackSingularClassifier β` induces a group isomorphism
`SimplicialHomotopyGroup X 1 x₀ ≃* G` via `bgPi1Equiv G`. -/
def pullbackSingularClassifierPi1Equiv {X : SSet.{u}} [X.KanComplex]
    (β : TopCat.toSSet.obj |X| ⟶ BG G) (x₀ : X _⦋0⦌)
    [(SSet.mapFundamentalGroupoid β).IsEquivalence] :
    SimplicialHomotopyGroup X 1 x₀ ≃* G :=
  (MulEquiv.ofBijective
    (SimplicialHomotopyGroup.mapMonoidHom (n := 0) (pullbackSingularClassifier β)
      (bgBasepoint G) (pullbackSingularClassifier_basepoint β x₀))
    (bijective_mapMonoidHom_pullbackSingularClassifier β x₀)).trans (bgPi1Equiv G)

/-- For any connected simplicial set `X` (not necessarily Kan), the realization of the
simplicial cover classified by `pullbackSingularClassifier β` is simply connected. -/
theorem simplyConnectedSpace_toTop_simplicialCover_pullbackSingularClassifier {X : SSet.{u}}
    [X.IsPreconnected] (β : TopCat.toSSet.obj |X| ⟶ BG G) (x₀ : X _⦋0⦌)
    [(SSet.mapFundamentalGroupoid β).IsEquivalence] :
    SimplyConnectedSpace (SSet.toTop.obj (simplicialCover (pullbackSingularClassifier β))) := by
  have : X.IsConnected := isConnected_of_isPreconnected_of_vertex X x₀
  exact simplicialCover.simplyConnectedSpace_toTop_of_bijective_based_fundamentalGroup
    (pullbackSingularClassifier β) x₀
    ((Functor.FullyFaithful.ofFullyFaithful _).map_bijective _ _)

/-- For any connected simplicial set `X`, the simplicial cover `simplicialCover (pullbackSingularClassifier β)`
is connected. -/
theorem isConnected_simplicialCover_pullbackSingularClassifier {X : SSet.{u}}
    [X.IsPreconnected] (β : TopCat.toSSet.obj |X| ⟶ BG G) (x₀ : X _⦋0⦌)
    [(SSet.mapFundamentalGroupoid β).IsEquivalence] :
    (simplicialCover (pullbackSingularClassifier β)).IsConnected := by
  have : SimplyConnectedSpace (SSet.toTop.obj (simplicialCover (pullbackSingularClassifier β))) :=
    simplyConnectedSpace_toTop_simplicialCover_pullbackSingularClassifier β x₀
  have : (simplicialCover (pullbackSingularClassifier β)).IsPreconnected :=
    isPreconnected_of_pathConnectedSpace_realization _
  exact isConnected_of_isPreconnected_of_vertex _ (x₀, (1 : G))

/-- On a connected Kan complex `X`, `simplicialCover (pullbackSingularClassifier β)` is a Kan
complex with a unique homotopy class of paths between any two vertices. -/
theorem connectedThinHomotopyCategory_simplicialCover_pullbackSingularClassifier {X : SSet.{u}}
    [X.KanComplex] [X.IsPreconnected] (β : TopCat.toSSet.obj |X| ⟶ BG G) (x₀ : X _⦋0⦌)
    [(SSet.mapFundamentalGroupoid β).IsEquivalence] :
    (simplicialCover (pullbackSingularClassifier β)).KanComplex ∧
      ∀ x y : (simplicialCover (pullbackSingularClassifier β)).HomotopyCategory,
        Nonempty (Unique (x ⟶ y)) := by
  have : X.IsConnected := isConnected_of_isPreconnected_of_vertex X x₀
  exact simplicialCover.connectedThinHomotopyCategory_of_bijective_based_end
    (pullbackSingularClassifier β) x₀
    (bijective_mapHomotopyCategory_pullbackSingularClassifier β x₀)

/-- The singular universal cover `simplicialCover β` over `TopCat.toSSet.obj |X|` also has
simply connected geometric realization. -/
theorem simplyConnectedSpace_toTop_simplicialCover_singular {X : SSet.{u}}
    [X.IsPreconnected] (β : TopCat.toSSet.obj |X| ⟶ BG G) (x₀ : X _⦋0⦌)
    [(SSet.mapFundamentalGroupoid β).IsEquivalence] :
    SimplyConnectedSpace (SSet.toTop.obj (simplicialCover β)) := by
  have : X.IsConnected := isConnected_of_isPreconnected_of_vertex X x₀
  have : (TopCat.toSSet.obj |X|).IsConnected := singularTarget_isConnected X
  exact simplicialCover.simplyConnectedSpace_toTop_of_bijective_based_fundamentalGroup β
    ((sSetTopAdj.unit.app X).app (op ⦋0⦌) x₀)
    ((Functor.FullyFaithful.ofFullyFaithful _).map_bijective _ _)

end PullbackSingularClassifier

/-! ### Part 3: Concrete canonical singular and original-target classifying maps -/

section CanonicalClassifiers

variable (X : SSet.{u}) [X.IsPreconnected] (x₀ : X _⦋0⦌)

/-! #### 3A. General group `G` via singular `π₁` isomorphism -/

/-- Canonical classifying map `β : TopCat.toSSet.obj |X| ⟶ BG G` on the singular Kan complex
of `|X|` from a group isomorphism `e : π₁(TopCat.toSSet.obj |X|, η₀ x₀) ≃* G`. -/
def singularClassifyingMapOfGroupIso {G : Type u} [Group G]
    (e : SimplicialHomotopyGroup (TopCat.toSSet.obj |X|) 1
        ((sSetTopAdj.unit.app X : X ⟶ TopCat.toSSet.obj |X|).app (op ⦋0⦌) x₀) ≃* G) :
    TopCat.toSSet.obj |X| ⟶ BG G :=
  letI : (TopCat.toSSet.obj |X|).IsPreconnected := singularTarget_isPreconnected X
  classifyingMapOfGroupIso (TopCat.toSSet.obj |X|)
    ((sSetTopAdj.unit.app X : X ⟶ TopCat.toSSet.obj |X|).app (op ⦋0⦌) x₀) e

/-- Pulled-back fixed classifying map `α = η_X ≫ β : X ⟶ BG G` on the original target `X`. -/
@[expose] def originalClassifyingMapOfSingularIso {G : Type u} [Group G]
    (e : SimplicialHomotopyGroup (TopCat.toSSet.obj |X|) 1
        ((sSetTopAdj.unit.app X : X ⟶ TopCat.toSSet.obj |X|).app (op ⦋0⦌) x₀) ≃* G) :
    X ⟶ BG G :=
  pullbackSingularClassifier (singularClassifyingMapOfGroupIso X x₀ e)

instance isEquivalence_mapFundamentalGroupoid_singularClassifyingMapOfGroupIso
    {G : Type u} [Group G]
    (e : SimplicialHomotopyGroup (TopCat.toSSet.obj |X|) 1
        ((sSetTopAdj.unit.app X : X ⟶ TopCat.toSSet.obj |X|).app (op ⦋0⦌) x₀) ≃* G) :
    (SSet.mapFundamentalGroupoid (singularClassifyingMapOfGroupIso X x₀ e)).IsEquivalence := by
  have : (TopCat.toSSet.obj |X|).IsPreconnected := singularTarget_isPreconnected X
  exact isEquivalence_mapFundamentalGroupoid_classifyingMapOfGroupIso
    (TopCat.toSSet.obj |X|)
    ((sSetTopAdj.unit.app X : X ⟶ TopCat.toSSet.obj |X|).app (op ⦋0⦌) x₀) e

instance isEquivalence_mapFundamentalGroupoid_originalClassifyingMapOfSingularIso
    {G : Type u} [Group G]
    (e : SimplicialHomotopyGroup (TopCat.toSSet.obj |X|) 1
        ((sSetTopAdj.unit.app X : X ⟶ TopCat.toSSet.obj |X|).app (op ⦋0⦌) x₀) ≃* G) :
    (SSet.mapFundamentalGroupoid (originalClassifyingMapOfSingularIso X x₀ e)).IsEquivalence :=
  isEquivalence_mapFundamentalGroupoid_pullbackSingularClassifier
    (singularClassifyingMapOfGroupIso X x₀ e)

theorem simplyConnectedSpace_toTop_simplicialCover_originalClassifyingMapOfSingularIso
    {G : Type u} [Group G]
    (e : SimplicialHomotopyGroup (TopCat.toSSet.obj |X|) 1
        ((sSetTopAdj.unit.app X : X ⟶ TopCat.toSSet.obj |X|).app (op ⦋0⦌) x₀) ≃* G) :
    SimplyConnectedSpace
      (SSet.toTop.obj (simplicialCover (originalClassifyingMapOfSingularIso X x₀ e))) :=
  simplyConnectedSpace_toTop_simplicialCover_pullbackSingularClassifier
    (singularClassifyingMapOfGroupIso X x₀ e) x₀

theorem isConnected_simplicialCover_originalClassifyingMapOfSingularIso
    {G : Type u} [Group G]
    (e : SimplicialHomotopyGroup (TopCat.toSSet.obj |X|) 1
        ((sSetTopAdj.unit.app X : X ⟶ TopCat.toSSet.obj |X|).app (op ⦋0⦌) x₀) ≃* G) :
    (simplicialCover (originalClassifyingMapOfSingularIso X x₀ e)).IsConnected :=
  isConnected_simplicialCover_pullbackSingularClassifier
    (singularClassifyingMapOfGroupIso X x₀ e) x₀

/-! #### 3B. Canonical singular `π₁` target group -/

/-- Canonical classifying map `TopCat.toSSet.obj |X| ⟶ BG (π₁(Sing |X|, η₀ x₀))`. -/
def singularClassifyingMap :
    TopCat.toSSet.obj |X| ⟶
      BG (SimplicialHomotopyGroup (TopCat.toSSet.obj |X|) 1
        ((sSetTopAdj.unit.app X : X ⟶ TopCat.toSSet.obj |X|).app (op ⦋0⦌) x₀)) :=
  singularClassifyingMapOfGroupIso X x₀ (MulEquiv.refl _)

/-- Pulled-back fixed classifying map `X ⟶ BG (π₁(Sing |X|, η₀ x₀))` on the original target `X`. -/
@[expose] def originalClassifyingMap :
    X ⟶
      BG (SimplicialHomotopyGroup (TopCat.toSSet.obj |X|) 1
        ((sSetTopAdj.unit.app X : X ⟶ TopCat.toSSet.obj |X|).app (op ⦋0⦌) x₀)) :=
  pullbackSingularClassifier (singularClassifyingMap X x₀)

instance isEquivalence_mapFundamentalGroupoid_singularClassifyingMap :
    (SSet.mapFundamentalGroupoid (singularClassifyingMap X x₀)).IsEquivalence :=
  isEquivalence_mapFundamentalGroupoid_singularClassifyingMapOfGroupIso X x₀ (MulEquiv.refl _)

instance isEquivalence_mapFundamentalGroupoid_originalClassifyingMap :
    (SSet.mapFundamentalGroupoid (originalClassifyingMap X x₀)).IsEquivalence :=
  isEquivalence_mapFundamentalGroupoid_pullbackSingularClassifier (singularClassifyingMap X x₀)

theorem simplyConnectedSpace_toTop_simplicialCover_originalClassifyingMap :
    SimplyConnectedSpace (SSet.toTop.obj (simplicialCover (originalClassifyingMap X x₀))) :=
  simplyConnectedSpace_toTop_simplicialCover_pullbackSingularClassifier
    (singularClassifyingMap X x₀) x₀

theorem isConnected_simplicialCover_originalClassifyingMap :
    (simplicialCover (originalClassifyingMap X x₀)).IsConnected :=
  isConnected_simplicialCover_pullbackSingularClassifier (singularClassifyingMap X x₀) x₀

/-! #### 3C. Arbitrary connected target `X` via `End (SSet.FundamentalGroupoid.mk x₀)` -/

/-- Canonical singular classifying map `TopCat.toSSet.obj |X| ⟶ BG G` from an identification
`e : End (SSet.FundamentalGroupoid.mk x₀) ≃* G` of the based fundamental group of an arbitrary
connected simplicial set `X`. -/
def singularClassifyingMapOfEndIso {G : Type u} [Group G]
    (e : End (SSet.FundamentalGroupoid.mk x₀) ≃* G) :
    TopCat.toSSet.obj |X| ⟶ BG G :=
  singularClassifyingMapOfGroupIso X x₀ ((singularPi1EquivOriginalEnd X x₀).trans e)

/-- Pulled-back fixed classifying map `X ⟶ BG G` on an arbitrary connected simplicial set `X`
from an identification `e : End (SSet.FundamentalGroupoid.mk x₀) ≃* G`. -/
@[expose] def originalClassifyingMapOfEndIso {G : Type u} [Group G]
    (e : End (SSet.FundamentalGroupoid.mk x₀) ≃* G) :
    X ⟶ BG G :=
  pullbackSingularClassifier (singularClassifyingMapOfEndIso X x₀ e)

instance isEquivalence_mapFundamentalGroupoid_singularClassifyingMapOfEndIso
    {G : Type u} [Group G] (e : End (SSet.FundamentalGroupoid.mk x₀) ≃* G) :
    (SSet.mapFundamentalGroupoid (singularClassifyingMapOfEndIso X x₀ e)).IsEquivalence :=
  isEquivalence_mapFundamentalGroupoid_singularClassifyingMapOfGroupIso X x₀ _

instance isEquivalence_mapFundamentalGroupoid_originalClassifyingMapOfEndIso
    {G : Type u} [Group G] (e : End (SSet.FundamentalGroupoid.mk x₀) ≃* G) :
    (SSet.mapFundamentalGroupoid (originalClassifyingMapOfEndIso X x₀ e)).IsEquivalence :=
  isEquivalence_mapFundamentalGroupoid_pullbackSingularClassifier
    (singularClassifyingMapOfEndIso X x₀ e)

private lemma bgPi1Equiv_eq_singleObj_mapEnd_of_eq {Y : SSet.{u}} [Y.KanComplex]
    {G : Type u} [Group G] (β : Y ⟶ BG G) (y₀ : Y _⦋0⦌) (z₀ : (BG G) _⦋0⦌)
    (hz : β.app (op ⦋0⦌) y₀ = z₀) (δ : SimplicialHomotopyGroup Y 1 y₀) :
    (SingleObj.toEnd G).symm
        ((SSet.mapFundamentalGroupoid β ⋙ (bgFundamentalGroupoidEquivSingleObj G).functor).mapEnd
          (SSet.FundamentalGroupoid.mk y₀)
          (simplicialPi1EquivFundamentalGroupoidEnd Y y₀ δ)) =
      (SingleObj.toEnd G).symm
        ((bgFundamentalGroupoidEquivSingleObj G).functor.mapEnd (SSet.FundamentalGroupoid.mk z₀)
          (simplicialPi1EquivFundamentalGroupoidEnd (BG G) z₀
            (SimplicialHomotopyGroup.mapMonoidHom (n := 0) β z₀ hz δ))) := by
  subst hz
  rw [simplicialPi1EquivFundamentalGroupoidEnd_map]
  rfl

private lemma nerve_homEquiv_of_edge_eq_mk₁ {G : Type u} [Group G] {b : (BG G) _⦋0⦌}
    (e : (BG G).Edge b b) (g : G)
    (he : e.edge = (ComposableArrows.mk₁ (X₀ := SingleObj.star G) (X₁ := SingleObj.star G) g :
      (BG G) _⦋1⦌)) :
    nerve.homEquiv e = g := by
  have hb : b = nerveEquiv.symm (SingleObj.star G) := Subsingleton.elim _ _
  subst hb
  have hedge : e = nerve.edgeMk (x := SingleObj.star G) (y := SingleObj.star G) g := by
    apply SSet.Edge.ext
    exact he
  exact (congrArg nerve.homEquiv hedge).trans
    (nerve.homEquiv_edgeMk (x := SingleObj.star G) (y := SingleObj.star G) g)

private lemma singleObj_mapEnd_simplicialPi1_eq_bgPi1Equiv {G : Type u} [Group G]
    (γ : SimplicialHomotopyGroup (BG G) 1 (bgBasepoint G)) :
    (SingleObj.toEnd G).symm
        ((bgFundamentalGroupoidEquivSingleObj G).functor.mapEnd
          (SSet.FundamentalGroupoid.mk (bgBasepoint G))
          (simplicialPi1EquivFundamentalGroupoidEnd (BG G) (bgBasepoint G) γ)) =
      bgPi1Equiv G γ := by
  obtain ⟨g, rfl⟩ := (bgPi1Equiv G).symm.surjective γ
  rw [bgPi1Equiv_symm_apply, bgPi1Equiv_mk_bgLoop, inv_inv,
    simplicialPi1EquivFundamentalGroupoidEnd_mk, map_inv, map_inv]
  have h : (SingleObj.toEnd G).symm
      ((bgFundamentalGroupoidEquivSingleObj G).functor.mapEnd
        (SSet.FundamentalGroupoid.mk (bgBasepoint G))
        (End.of (SSet.FundamentalGroupoid.homMk (ptSimplexOneToEdge (bgLoop G g⁻¹))))) = g⁻¹ := by
    change (bgFundamentalGroupoidEquivSingleObj G).functor.map
        (SSet.FundamentalGroupoid.homMk (ptSimplexOneToEdge (bgLoop G g⁻¹))) = g⁻¹
    rw [bgFundamentalGroupoidEquivSingleObj_functor_map_homMk]
    exact nerve_homEquiv_of_edge_eq_mk₁ (ptSimplexOneToEdge (bgLoop G g⁻¹)) g⁻¹
      (ptSimplexOneToEdge_bgLoop_edge G g⁻¹)
  rw [h, inv_inv]

/-- **Exact based-endomorphism identification** for `originalClassifyingMapOfEndIso`: on any
connected simplicial set `X` (not necessarily Kan), composing the induced map on
`End (SSet.FundamentalGroupoid.mk x₀)` with `bgFundamentalGroupoidEquivSingleObj G` recovers `e`
on the nose. -/
theorem bgFundamentalGroupoidEquivSingleObj_mapEnd_originalClassifyingMapOfEndIso
    {G : Type u} [Group G] (e : End (SSet.FundamentalGroupoid.mk x₀) ≃* G)
    (γ : End (SSet.FundamentalGroupoid.mk x₀)) :
    (SingleObj.toEnd G).symm
        ((SSet.mapFundamentalGroupoid (originalClassifyingMapOfEndIso X x₀ e) ⋙
            (bgFundamentalGroupoidEquivSingleObj G).functor).mapEnd
          (SSet.FundamentalGroupoid.mk x₀) γ) =
      e γ := by
  have : (TopCat.toSSet.obj |X|).IsPreconnected := singularTarget_isPreconnected X
  let η : X ⟶ TopCat.toSSet.obj |X| := sSetTopAdj.unit.app X
  let η₀ := η.app (op ⦋0⦌) x₀
  let β := singularClassifyingMapOfEndIso X x₀ e
  let δ := (singularPi1EquivOriginalEnd X x₀).symm γ
  have hδ : simplicialPi1EquivFundamentalGroupoidEnd (TopCat.toSSet.obj |X|) η₀ δ =
      singularUnitEndEquiv X x₀ γ := by
    change (simplicialPi1EquivFundamentalGroupoidEnd (TopCat.toSSet.obj |X|) η₀)
        ((simplicialPi1EquivFundamentalGroupoidEnd (TopCat.toSSet.obj |X|) η₀).symm
          (singularUnitEndEquiv X x₀ γ)) = _
    exact (simplicialPi1EquivFundamentalGroupoidEnd (TopCat.toSSet.obj |X|) η₀).apply_symm_apply _
  have hcomp :
      SSet.mapFundamentalGroupoid (originalClassifyingMapOfEndIso X x₀ e) ⋙
          (bgFundamentalGroupoidEquivSingleObj G).functor =
        SSet.mapFundamentalGroupoid η ⋙
          (SSet.mapFundamentalGroupoid β ⋙ (bgFundamentalGroupoidEquivSingleObj G).functor) := by
    change SSet.mapFundamentalGroupoid (η ≫ β) ⋙
        (bgFundamentalGroupoidEquivSingleObj G).functor = _
    rw [mapFundamentalGroupoid_comp_eq, Functor.assoc]
  have hcongr := Functor.congr_hom hcomp γ.asHom
  change (SSet.mapFundamentalGroupoid (originalClassifyingMapOfEndIso X x₀ e) ⋙
      (bgFundamentalGroupoidEquivSingleObj G).functor).map γ.asHom =
    eqToHom rfl ≫
      (SSet.mapFundamentalGroupoid β ⋙ (bgFundamentalGroupoidEquivSingleObj G).functor).map
        ((SSet.mapFundamentalGroupoid η).map γ.asHom) ≫
      eqToHom rfl at hcongr
  rw [eqToHom_refl, Category.id_comp, Category.comp_id] at hcongr
  change (SingleObj.toEnd G).symm
      (End.of ((SSet.mapFundamentalGroupoid (originalClassifyingMapOfEndIso X x₀ e) ⋙
        (bgFundamentalGroupoidEquivSingleObj G).functor).map γ.asHom)) = e γ
  rw [hcongr]
  change (SingleObj.toEnd G).symm
      ((SSet.mapFundamentalGroupoid β ⋙ (bgFundamentalGroupoidEquivSingleObj G).functor).mapEnd
        (SSet.FundamentalGroupoid.mk η₀) (singularUnitEndEquiv X x₀ γ)) = e γ
  rw [← hδ, bgPi1Equiv_eq_singleObj_mapEnd_of_eq β η₀ (bgBasepoint G) (Subsingleton.elim _ _) δ,
    singleObj_mapEnd_simplicialPi1_eq_bgPi1Equiv]
  have hβ := bgPi1Equiv_mapMonoidHom_classifyingMapOfGroupIso (TopCat.toSSet.obj |X|) η₀
    ((singularPi1EquivOriginalEnd X x₀).trans e) δ
  exact hβ.trans (congrArg e ((singularPi1EquivOriginalEnd X x₀).apply_symm_apply γ))

theorem simplyConnectedSpace_toTop_simplicialCover_originalClassifyingMapOfEndIso
    {G : Type u} [Group G] (e : End (SSet.FundamentalGroupoid.mk x₀) ≃* G) :
    SimplyConnectedSpace
      (SSet.toTop.obj (simplicialCover (originalClassifyingMapOfEndIso X x₀ e))) :=
  simplyConnectedSpace_toTop_simplicialCover_pullbackSingularClassifier
    (singularClassifyingMapOfEndIso X x₀ e) x₀

theorem isConnected_simplicialCover_originalClassifyingMapOfEndIso
    {G : Type u} [Group G] (e : End (SSet.FundamentalGroupoid.mk x₀) ≃* G) :
    (simplicialCover (originalClassifyingMapOfEndIso X x₀ e)).IsConnected :=
  isConnected_simplicialCover_pullbackSingularClassifier
    (singularClassifyingMapOfEndIso X x₀ e) x₀

/-- Canonical singular classifying map `TopCat.toSSet.obj |X| ⟶ BG (End (mk x₀))`. -/
def singularClassifyingMapEnd :
    TopCat.toSSet.obj |X| ⟶ BG (End (SSet.FundamentalGroupoid.mk x₀)) :=
  singularClassifyingMapOfEndIso X x₀ (MulEquiv.refl _)

/-- Pulled-back fixed classifying map `X ⟶ BG (End (mk x₀))` on an arbitrary connected
simplicial set `X`. -/
@[expose] def originalClassifyingMapEnd :
    X ⟶ BG (End (SSet.FundamentalGroupoid.mk x₀)) :=
  pullbackSingularClassifier (singularClassifyingMapEnd X x₀)

instance isEquivalence_mapFundamentalGroupoid_singularClassifyingMapEnd :
    (SSet.mapFundamentalGroupoid (singularClassifyingMapEnd X x₀)).IsEquivalence :=
  isEquivalence_mapFundamentalGroupoid_singularClassifyingMapOfEndIso X x₀ (MulEquiv.refl _)

instance isEquivalence_mapFundamentalGroupoid_originalClassifyingMapEnd :
    (SSet.mapFundamentalGroupoid (originalClassifyingMapEnd X x₀)).IsEquivalence :=
  isEquivalence_mapFundamentalGroupoid_pullbackSingularClassifier (singularClassifyingMapEnd X x₀)

theorem simplyConnectedSpace_toTop_simplicialCover_originalClassifyingMapEnd :
    SimplyConnectedSpace (SSet.toTop.obj (simplicialCover (originalClassifyingMapEnd X x₀))) :=
  simplyConnectedSpace_toTop_simplicialCover_pullbackSingularClassifier
    (singularClassifyingMapEnd X x₀) x₀

theorem isConnected_simplicialCover_originalClassifyingMapEnd :
    (simplicialCover (originalClassifyingMapEnd X x₀)).IsConnected :=
  isConnected_simplicialCover_pullbackSingularClassifier (singularClassifyingMapEnd X x₀) x₀

/-! #### 3D. Connected Kan complex `X` with exact `π₁(X, x₀) ≃* G` identification -/

section KanTarget

variable [X.KanComplex]

/-- Canonical singular classifying map `TopCat.toSSet.obj |X| ⟶ BG G` from an identification
`e : SimplicialHomotopyGroup X 1 x₀ ≃* G` on a connected Kan complex `X`. -/
def singularClassifyingMapOfKanGroupIso {G : Type u} [Group G]
    (e : SimplicialHomotopyGroup X 1 x₀ ≃* G) :
    TopCat.toSSet.obj |X| ⟶ BG G :=
  singularClassifyingMapOfGroupIso X x₀ ((singularUnitPi1Equiv X x₀).symm.trans e)

/-- Pulled-back fixed classifying map `α = η_X ≫ β : X ⟶ BG G` on a connected Kan complex `X`
from `e : SimplicialHomotopyGroup X 1 x₀ ≃* G`. -/
@[expose] def originalClassifyingMapOfKanGroupIso {G : Type u} [Group G]
    (e : SimplicialHomotopyGroup X 1 x₀ ≃* G) :
    X ⟶ BG G :=
  pullbackSingularClassifier (singularClassifyingMapOfKanGroupIso X x₀ e)

instance isEquivalence_mapFundamentalGroupoid_singularClassifyingMapOfKanGroupIso
    {G : Type u} [Group G] (e : SimplicialHomotopyGroup X 1 x₀ ≃* G) :
    (SSet.mapFundamentalGroupoid (singularClassifyingMapOfKanGroupIso X x₀ e)).IsEquivalence :=
  isEquivalence_mapFundamentalGroupoid_singularClassifyingMapOfGroupIso X x₀ _

instance isEquivalence_mapFundamentalGroupoid_originalClassifyingMapOfKanGroupIso
    {G : Type u} [Group G] (e : SimplicialHomotopyGroup X 1 x₀ ≃* G) :
    (SSet.mapFundamentalGroupoid (originalClassifyingMapOfKanGroupIso X x₀ e)).IsEquivalence :=
  isEquivalence_mapFundamentalGroupoid_pullbackSingularClassifier
    (singularClassifyingMapOfKanGroupIso X x₀ e)

theorem originalClassifyingMapOfKanGroupIso_basepoint {G : Type u} [Group G]
    (e : SimplicialHomotopyGroup X 1 x₀ ≃* G) :
    (originalClassifyingMapOfKanGroupIso X x₀ e).app (op ⦋0⦌) x₀ = bgBasepoint G :=
  pullbackSingularClassifier_basepoint _ x₀

/-- **Exact `π₁` recovery for the pulled-back classifier on a Kan complex**: composing the
induced map on `π₁(X, x₀)` with `bgPi1Equiv G` recovers `e` on the nose. -/
theorem bgPi1Equiv_mapMonoidHom_originalClassifyingMapOfKanGroupIso {G : Type u} [Group G]
    (e : SimplicialHomotopyGroup X 1 x₀ ≃* G) (γ : SimplicialHomotopyGroup X 1 x₀) :
    bgPi1Equiv G
        (SimplicialHomotopyGroup.mapMonoidHom (n := 0)
          (originalClassifyingMapOfKanGroupIso X x₀ e)
          (bgBasepoint G) (originalClassifyingMapOfKanGroupIso_basepoint X x₀ e) γ) =
      e γ := by
  have : (TopCat.toSSet.obj |X|).IsPreconnected := singularTarget_isPreconnected X
  let η : X ⟶ TopCat.toSSet.obj |X| := sSetTopAdj.unit.app X
  let β := singularClassifyingMapOfKanGroupIso X x₀ e
  have hcomp :
      SimplicialHomotopyGroup.mapMonoidHom (n := 0) (η ≫ β) (bgBasepoint G)
        (Subsingleton.elim _ _) γ =
      SimplicialHomotopyGroup.mapMonoidHom (n := 0) β (bgBasepoint G)
        (Subsingleton.elim _ _) (singularUnitPi1Equiv X x₀ γ) := by
    change SimplicialHomotopyGroup.map (η ≫ β) (bgBasepoint G) (Subsingleton.elim _ _) γ =
      SimplicialHomotopyGroup.map β (bgBasepoint G) (Subsingleton.elim _ _)
        (SimplicialHomotopyGroup.map η (η.app (op ⦋0⦌) x₀) rfl γ)
    exact SimplicialHomotopyGroup.map_comp η (η.app (op ⦋0⦌) x₀) rfl β (bgBasepoint G)
      (Subsingleton.elim _ _) γ
  change bgPi1Equiv G (SimplicialHomotopyGroup.mapMonoidHom (n := 0) (η ≫ β) (bgBasepoint G)
      (Subsingleton.elim _ _) γ) = e γ
  rw [hcomp]
  have hβ := bgPi1Equiv_mapMonoidHom_classifyingMapOfGroupIso (TopCat.toSSet.obj |X|)
    (η.app (op ⦋0⦌) x₀) ((singularUnitPi1Equiv X x₀).symm.trans e) (singularUnitPi1Equiv X x₀ γ)
  exact hβ.trans (congrArg e ((singularUnitPi1Equiv X x₀).symm_apply_apply γ))

/-- `originalClassifyingMapOfKanGroupIso` induces a bijection on `π₁` at `x₀`. -/
theorem bijective_mapMonoidHom_originalClassifyingMapOfKanGroupIso {G : Type u} [Group G]
    (e : SimplicialHomotopyGroup X 1 x₀ ≃* G) :
    Function.Bijective
      (SimplicialHomotopyGroup.mapMonoidHom (n := 0)
        (originalClassifyingMapOfKanGroupIso X x₀ e)
        (bgBasepoint G) (originalClassifyingMapOfKanGroupIso_basepoint X x₀ e)) :=
  bijective_mapMonoidHom_pullbackSingularClassifier
    (singularClassifyingMapOfKanGroupIso X x₀ e) x₀

/-- Group isomorphism `π₁(X, x₀) ≃* π₁(BG G, bgBasepoint G)` realized by
`originalClassifyingMapOfKanGroupIso X x₀ e`. -/
def originalClassifyingMapOfKanGroupIsoPi1Equiv {G : Type u} [Group G]
    (e : SimplicialHomotopyGroup X 1 x₀ ≃* G) :
    SimplicialHomotopyGroup X 1 x₀ ≃* SimplicialHomotopyGroup (BG G) 1 (bgBasepoint G) :=
  MulEquiv.ofBijective
    (SimplicialHomotopyGroup.mapMonoidHom (n := 0)
      (originalClassifyingMapOfKanGroupIso X x₀ e)
      (bgBasepoint G) (originalClassifyingMapOfKanGroupIso_basepoint X x₀ e))
    (bijective_mapMonoidHom_originalClassifyingMapOfKanGroupIso X x₀ e)

theorem bijective_mapHomotopyCategory_originalClassifyingMapOfKanGroupIso {G : Type u} [Group G]
    (e : SimplicialHomotopyGroup X 1 x₀ ≃* G) :
    Function.Bijective ((SSet.mapHomotopyCategory (originalClassifyingMapOfKanGroupIso X x₀ e)).map
      (X := SSet.HomotopyCategory.mk x₀) (Y := SSet.HomotopyCategory.mk x₀)) :=
  bijective_mapHomotopyCategory_pullbackSingularClassifier
    (singularClassifyingMapOfKanGroupIso X x₀ e) x₀

def fullyFaithful_mapHomotopyCategory_originalClassifyingMapOfKanGroupIso {G : Type u} [Group G]
    (e : SimplicialHomotopyGroup X 1 x₀ ≃* G) :
    (SSet.mapHomotopyCategory (originalClassifyingMapOfKanGroupIso X x₀ e)).FullyFaithful :=
  fullyFaithful_mapHomotopyCategory_pullbackSingularClassifier
    (singularClassifyingMapOfKanGroupIso X x₀ e) x₀

theorem simplyConnectedSpace_toTop_simplicialCover_originalClassifyingMapOfKanGroupIso
    {G : Type u} [Group G] (e : SimplicialHomotopyGroup X 1 x₀ ≃* G) :
    SimplyConnectedSpace
      (SSet.toTop.obj (simplicialCover (originalClassifyingMapOfKanGroupIso X x₀ e))) :=
  simplyConnectedSpace_toTop_simplicialCover_pullbackSingularClassifier
    (singularClassifyingMapOfKanGroupIso X x₀ e) x₀

theorem isConnected_simplicialCover_originalClassifyingMapOfKanGroupIso
    {G : Type u} [Group G] (e : SimplicialHomotopyGroup X 1 x₀ ≃* G) :
    (simplicialCover (originalClassifyingMapOfKanGroupIso X x₀ e)).IsConnected :=
  isConnected_simplicialCover_pullbackSingularClassifier
    (singularClassifyingMapOfKanGroupIso X x₀ e) x₀

/-- Canonical singular classifying map `TopCat.toSSet.obj |X| ⟶ BG (π₁(X, x₀))` for a connected
Kan complex `X`. -/
def singularClassifyingMapKan :
    TopCat.toSSet.obj |X| ⟶ BG (SimplicialHomotopyGroup X 1 x₀) :=
  singularClassifyingMapOfKanGroupIso X x₀ (MulEquiv.refl _)

/-- Pulled-back fixed classifying map `X ⟶ BG (π₁(X, x₀))` on a connected Kan complex `X`. -/
@[expose] def originalClassifyingMapKan :
    X ⟶ BG (SimplicialHomotopyGroup X 1 x₀) :=
  pullbackSingularClassifier (singularClassifyingMapKan X x₀)

theorem originalClassifyingMapKan_basepoint :
    (originalClassifyingMapKan X x₀).app (op ⦋0⦌) x₀ =
      bgBasepoint (SimplicialHomotopyGroup X 1 x₀) :=
  pullbackSingularClassifier_basepoint _ x₀

theorem bgPi1Equiv_mapMonoidHom_originalClassifyingMapKan (γ : SimplicialHomotopyGroup X 1 x₀) :
    bgPi1Equiv (SimplicialHomotopyGroup X 1 x₀)
        (SimplicialHomotopyGroup.mapMonoidHom (n := 0) (originalClassifyingMapKan X x₀)
          (bgBasepoint _) (originalClassifyingMapKan_basepoint X x₀) γ) = γ :=
  bgPi1Equiv_mapMonoidHom_originalClassifyingMapOfKanGroupIso X x₀ (MulEquiv.refl _) γ

theorem bijective_mapMonoidHom_originalClassifyingMapKan :
    Function.Bijective
      (SimplicialHomotopyGroup.mapMonoidHom (n := 0) (originalClassifyingMapKan X x₀)
        (bgBasepoint _) (originalClassifyingMapKan_basepoint X x₀)) :=
  bijective_mapMonoidHom_originalClassifyingMapOfKanGroupIso X x₀ (MulEquiv.refl _)

instance isEquivalence_mapFundamentalGroupoid_singularClassifyingMapKan :
    (SSet.mapFundamentalGroupoid (singularClassifyingMapKan X x₀)).IsEquivalence :=
  isEquivalence_mapFundamentalGroupoid_singularClassifyingMapOfKanGroupIso X x₀ (MulEquiv.refl _)

instance isEquivalence_mapFundamentalGroupoid_originalClassifyingMapKan :
    (SSet.mapFundamentalGroupoid (originalClassifyingMapKan X x₀)).IsEquivalence :=
  isEquivalence_mapFundamentalGroupoid_pullbackSingularClassifier (singularClassifyingMapKan X x₀)

theorem simplyConnectedSpace_toTop_simplicialCover_originalClassifyingMapKan :
    SimplyConnectedSpace (SSet.toTop.obj (simplicialCover (originalClassifyingMapKan X x₀))) :=
  simplyConnectedSpace_toTop_simplicialCover_pullbackSingularClassifier
    (singularClassifyingMapKan X x₀) x₀

theorem isConnected_simplicialCover_originalClassifyingMapKan :
    (simplicialCover (originalClassifyingMapKan X x₀)).IsConnected :=
  isConnected_simplicialCover_pullbackSingularClassifier (singularClassifyingMapKan X x₀) x₀

end KanTarget

end CanonicalClassifiers

/-! ### Part 4: Path-connected target assembly for Wall finiteness -/

section PathConnectedAssembly

/-- For any simplicial set `X` with path-connected geometric realization and chosen vertex `x₀`,
there is a fixed singular classifying map
`β : TopCat.toSSet.obj |X| ⟶ BG (End (SSet.FundamentalGroupoid.mk x₀))` whose pullback
`α = sSetTopAdj.unit.app X ≫ β` induces an equivalence of fundamental groupoids, a bijection on
based endomorphisms, and a connected, simply-connected universal cover `simplicialCover α`. -/
theorem exists_fixedSingularClassifier_of_pathConnected (X : SSet.{u}) [PathConnectedSpace |X|]
    (x₀ : X _⦋0⦌) :
    ∃ β : TopCat.toSSet.obj |X| ⟶ BG (End (SSet.FundamentalGroupoid.mk x₀)),
      let α : X ⟶ BG (End (SSet.FundamentalGroupoid.mk x₀)) := sSetTopAdj.unit.app X ≫ β
      (SSet.mapFundamentalGroupoid β).IsEquivalence ∧
        (SSet.mapFundamentalGroupoid α).IsEquivalence ∧
        Function.Bijective ((SSet.mapFundamentalGroupoid α).mapEnd
          (SSet.FundamentalGroupoid.mk x₀)) ∧
        (simplicialCover α).IsConnected ∧
        SimplyConnectedSpace (SSet.toTop.obj (simplicialCover α)) ∧
        SimplyConnectedSpace (SSet.toTop.obj (simplicialCover β)) := by
  have : X.IsPreconnected := isPreconnected_of_pathConnectedSpace_realization X
  refine ⟨singularClassifyingMapEnd X x₀, inferInstance, ?_, ?_, ?_, ?_, ?_⟩
  · exact isEquivalence_mapFundamentalGroupoid_originalClassifyingMapEnd X x₀
  · exact bijective_mapEnd_pullbackSingularClassifier (singularClassifyingMapEnd X x₀) x₀
  · exact isConnected_simplicialCover_originalClassifyingMapEnd X x₀
  · exact simplyConnectedSpace_toTop_simplicialCover_originalClassifyingMapEnd X x₀
  · exact simplyConnectedSpace_toTop_simplicialCover_singular (singularClassifyingMapEnd X x₀) x₀

/-- For any Kan complex `X` with path-connected geometric realization and chosen vertex `x₀`,
there is a fixed singular classifying map
`β : TopCat.toSSet.obj |X| ⟶ BG (SimplicialHomotopyGroup X 1 x₀)` whose pullback
`α = sSetTopAdj.unit.app X ≫ β` induces the exact `π₁` isomorphism at `x₀`, an equivalence of
fundamental groupoids, and a connected, simply-connected universal cover `simplicialCover α`. -/
theorem exists_fixedSingularClassifier_of_kan_pathConnected (X : SSet.{u}) [X.KanComplex]
    [PathConnectedSpace |X|] (x₀ : X _⦋0⦌) :
    ∃ β : TopCat.toSSet.obj |X| ⟶ BG (SimplicialHomotopyGroup X 1 x₀),
      let α : X ⟶ BG (SimplicialHomotopyGroup X 1 x₀) := sSetTopAdj.unit.app X ≫ β
      (SSet.mapFundamentalGroupoid β).IsEquivalence ∧
        (SSet.mapFundamentalGroupoid α).IsEquivalence ∧
        Function.Bijective
          (SimplicialHomotopyGroup.mapMonoidHom (n := 0) (x := x₀) α
            (bgBasepoint (SimplicialHomotopyGroup X 1 x₀)) (Subsingleton.elim _ _)) ∧
        (∀ γ : SimplicialHomotopyGroup X 1 x₀,
          bgPi1Equiv (SimplicialHomotopyGroup X 1 x₀)
            (SimplicialHomotopyGroup.mapMonoidHom (n := 0) (x := x₀) α
              (bgBasepoint (SimplicialHomotopyGroup X 1 x₀)) (Subsingleton.elim _ _) γ) = γ) ∧
        (simplicialCover α).IsConnected ∧
        SimplyConnectedSpace (SSet.toTop.obj (simplicialCover α)) ∧
        SimplyConnectedSpace (SSet.toTop.obj (simplicialCover β)) := by
  have : X.IsPreconnected := isPreconnected_of_pathConnectedSpace_realization X
  refine ⟨singularClassifyingMapKan X x₀, inferInstance, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isEquivalence_mapFundamentalGroupoid_originalClassifyingMapKan X x₀
  · exact bijective_mapMonoidHom_originalClassifyingMapKan X x₀
  · exact bgPi1Equiv_mapMonoidHom_originalClassifyingMapKan X x₀
  · exact isConnected_simplicialCover_originalClassifyingMapKan X x₀
  · exact simplyConnectedSpace_toTop_simplicialCover_originalClassifyingMapKan X x₀
  · exact simplyConnectedSpace_toTop_simplicialCover_singular (singularClassifyingMapKan X x₀) x₀

end PathConnectedAssembly

end

end HigherToposTheory
