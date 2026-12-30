module

import HigherToposTheory.Chapter1.SpacesComponents
import HigherToposTheory.Chapter7.CohomologyProductFunctoriality
import HigherToposTheory.Chapter7.EilenbergMacLaneObjects
import HigherToposTheory.Chapter7.SpacesPointClasses
import Mathlib.Algebra.Group.ULift
import Mathlib.Data.ZMod.Defs
import Mathlib.GroupTheory.Perm.Fin
import all Examples.ConnectiveMorphisms
import all Examples.EilenbergMacLaneObjects
import all Examples.GeometricMorphismHomotopyDimension
import all Examples.SpacesEffectiveEpimorphisms

/-!
# Examples for HTT Remarks 7.2.2.13, 7.2.2.15, and 7.2.2.16 (`CohomologyProductFunctoriality`)

In the `∞`-topos `spaces.{0}` of spaces with final object `ptObj := spaces.ofKan onePointSpace.{0}`:

1. **Discrete spaces as a right adjoint `discOfType : Type 0 ⥤ Disc(𝒮)`**:
   - `evalπ₀ ⊣ discOfType` exhibits `discOfType` as a right adjoint, so `discOfType` preserves all
     finite products and transports ordinary sets, pointed sets, groups, and abelian groups into
     `Disc(𝒮)`, `Under (⊤_ (Disc 𝒮))`, `Grp (Disc 𝒮)`, and `CommGrp (Disc 𝒮)`.
   - `cohomologyZeroFunctor ptObj` evaluated on `discOfType.obj A` is naturally isomorphic to
     `ULift.{1} A`.

2. **Positive witnesses**:
   - **Abelian degree-0 cohomology (Remarks 7.2.2.15 & 7.2.2.16)**: for every abelian group
     `A : Type 0`, `(cohomologyZeroCommGrpFunctor spacesTopos ptObj).obj (discCommGrp A) ≃* ULift A`.
     Instantiated on `Multiplicative ℤ` (infinite cyclic) and `Multiplicative (ZMod 2)` (order 2).
   - **Nonabelian degree-0 group cohomology (Remark 7.2.2.15)**: for `S₃ = Equiv.Perm (Fin 3)`,
     `(cohomologyZeroGrpFunctor spacesTopos ptObj).obj (discGrp S₃) ≃* ULift S₃`, witnessing a
     genuinely noncommutative cohomology group `H⁰(𝒮; S₃)`.
   - **Pointed-set degree-0 cohomology (Remark 7.2.2.15)**: for `(Fin 2, 0)`,
     `(cohomologyZeroPointedFunctor spacesTopos ptObj).obj (discPointed (Fin 2) 0)` has two distinct
     elements and basepoint corresponding to `0`.
   - **Degree-1 Eilenberg-MacLane product preservation and singleton `H¹(𝒮; B(ℤ/2))`
     (Remarks 7.2.2.13 & 7.2.2.15)**: for `pointedB2 : EM_1(𝒮)`, applying
     `isProductDiagram_eilenbergMacLaneObjectsTarget` shows that the binary product in `EM_1(𝒮)`
     evaluates to a non-final binary product in `𝒮`, while `π₀ (rightMappingSpace ptObj xB2)` is a
     singleton pointed set (since `B(ℤ/2)` is connected).

3. **Negative / boundary witnesses**:
   - **Necessity of commutativity in Remark 7.2.2.16**: for `G = discGrp (Equiv.Perm (Fin 3))` in
     `Grp (Disc 𝒮)`, the group multiplication `μ[G.X] : G.X ⊗ G.X ⟶ G.X` is **not** a group
     homomorphism (`¬ IsMonHom μ[G.X]`), because `(0 1)` and `(1 2)` do not commute in `S₃`.
   - **Necessity of pointing in Remark 7.2.2.15**: for `discOfType.obj PEmpty`,
     `IsEmpty ((cohomologyZeroFunctor ptObj).obj (discOfType.obj PEmpty))`, so `H⁰(𝒮; ∅)` admits
     no distinguished basepoint and no group structure.
   - **Obstruction to a functorial group structure on pointed sets (Remark 7.2.2.15)**: for the
     pointed endomorphism `f : (Fin 3, 0) ⟶ (Fin 3, 0)` sending `0 ↦ 0, 1 ↦ 1, 2 ↦ 0`, no `Group`
     structure on `H⁰(𝒮; (Fin 3, 0))` with identity equal to the basepoint makes `H⁰(𝒮; f)` a
     group homomorphism (since `f` has a fiber of size `2` over `0` and a fixed point `1 ≠ 0`).
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Opposite SSet
open HigherToposTheory HigherToposTheory.CohomologyProductFunctoriality
open HigherToposTheory.Examples.EilenbergMacLaneObjects
open HigherToposTheoryExamples.GeometricMorphismHomotopyDimension (spacesTopos)
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.Examples.CohomologyProductFunctoriality

noncomputable section

/-! ### 1. Spaces ambient setup and the adjunction `evalπ₀ ⊣ discOfType` -/

/-- Final vertex of `spaces.{0}` given by `onePointSpace.{0} = discreteKan PUnit`. -/
abbrev ptObj : spaces.{0} _⦋0⦌ := spaces.ofKan onePointSpace.{0}

theorem isFinal_ptObj : IsFinal spaces.{0} ptObj :=
  isFinal_ofKan_discreteKan PUnit

/-- Local finite-product, cartesian monoidal, and braided structures on `Disc(𝒮)`. -/
private theorem discHasFiniteProducts :
    HasFiniteProducts (discreteObjectsCategory spaces.{0}) :=
  hasFiniteProducts_discreteObjectsCategory spacesTopos

@[instance_reducible]
private def discCartesianMonoidal :
    CartesianMonoidalCategory (discreteObjectsCategory spaces.{0}) :=
  letI := discHasFiniteProducts
  CartesianMonoidalCategory.ofHasFiniteProducts

@[instance_reducible]
private def discBraided :
    letI := discCartesianMonoidal
    BraidedCategory (discreteObjectsCategory spaces.{0}) :=
  letI := discCartesianMonoidal
  BraidedCategory.ofCartesianMonoidalCategory

/-- Full faithfulness of `discreteObjectsInclusion spaces.{0}`. -/
private def ffDiscIncl :
    (discreteObjectsInclusion spaces.{0}).FullyFaithful :=
  letI : spaces.{0}.Quasicategory := spacesTopos.connectivityAmbient.quasicategory
  (isFullyFaithful_fullSubcategory_ι (truncatedObjectProperty 0 spaces.{0})).ordinary.some

/-- Path-components functor `Disc(𝒮) ⥤ Type 0`. -/
def evalπ₀ : discreteObjectsCategory spaces.{0} ⥤ Type 0 :=
  letI : spaces.{0}.Quasicategory := spacesTopos.connectivityAmbient.quasicategory
  discreteObjectsInclusion spaces.{0} ⋙ spacesπ₀

/-- Factor `discreteSpaces : nerve (Type 0) ⟶ spaces.{0}` through the `0`-truncated full
subcategory `truncatedObjects 0 spaces.{0}`. -/
def discreteSpacesToTrunc : nerve (Type 0) ⟶ (truncatedObjects 0 spaces.{0} : SSet.{1}) where
  app n := TypeCat.ofHom fun c ↦
    ⟨discreteSpaces.app n c, fun i ↦ by
      let k : Fin (n.unop.len + 1) := i.toOrderHom 0
      have hi : i = SimplexCategory.const ⦋0⦌ n.unop k := by
        ext j
        exact congrArg (fun t : Fin 1 ↦ (i.toOrderHom t).val) (Subsingleton.elim (α := Fin 1) j 0)
      have hv : discreteSpaces.app (op ⦋0⦌) (nerveEquiv.symm (c.obj k)) =
          spaces.ofKan (discreteKan (c.obj k)) :=
        discreteSpaces_vertex (c.obj k)
      have hnat : spaces.{0}.map i.op (discreteSpaces.app n c) =
          discreteSpaces.app (op ⦋0⦌) (nerveEquiv.symm (c.obj k)) := by
        refine (discreteSpaces.naturality_apply i.op c).symm.trans ?_
        rw [hi]
        exact congrArg (discreteSpaces.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
      change IsTruncatedObject 0 (spaces.{0}.map i.op (discreteSpaces.app n c))
      rw [hnat, hv]
      exact isTruncatedObject_ofKan_discreteKan (c.obj k)⟩
  naturality _ _ _ := by
    ext c
    apply Subtype.ext
    exact discreteSpaces.naturality_apply _ c

/-- Embedding of ordinary sets into `Disc(𝒮)` induced by `discreteSpaces`. -/
def discOfType : Type 0 ⥤ discreteObjectsCategory spaces.{0} :=
  letI : spaces.{0}.Quasicategory := spacesTopos.connectivityAmbient.quasicategory
  letI : (truncatedObjects 0 spaces.{0} : SSet.{1}).Quasicategory := fullSubcategory_quasicategory _
  { obj := fun A ↦ (mapHomotopyCategory discreteSpacesToTrunc).obj
      (HomotopyCategory.mk (ComposableArrows.mk₀ A))
    map := fun {A B} f ↦ (mapHomotopyCategory discreteSpacesToTrunc).map
      (homMk (nerve.edgeMk f))
    map_id := fun A ↦ by
      have h : homMk (X := nerve (Type 0)) (nerve.edgeMk (𝟙 A)) =
          𝟙 (HomotopyCategory.mk (X := nerve (Type 0)) (ComposableArrows.mk₀ A)) :=
        (congrArg homMk (Edge.ext (e := nerve.edgeMk (𝟙 A))
          (e' := Edge.id (X := nerve (Type 0)) (ComposableArrows.mk₀ A))
          (nerve.σ₀_mk₀_eq A).symm)).trans (HomotopyCategory.homMk_id _)
      exact (congrArg (mapHomotopyCategory discreteSpacesToTrunc).map h).trans
        ((mapHomotopyCategory discreteSpacesToTrunc).map_id _)
    map_comp := fun {A B C} f g ↦ by
      have h : homMk (X := nerve (Type 0)) (nerve.edgeMk (f ≫ g)) =
          homMk (X := nerve (Type 0)) (nerve.edgeMk f) ≫
            homMk (X := nerve (Type 0)) (nerve.edgeMk g) :=
        (HomotopyCategory.homMk_comp_homMk
          (Edge.CompStruct.mk (ComposableArrows.mk₂ f g)
            (nerve.δ₂_mk₂_eq f g) (nerve.δ₀_mk₂_eq f g) (nerve.δ₁_mk₂_eq f g))).symm
      exact (congrArg (mapHomotopyCategory discreteSpacesToTrunc).map h).trans
        ((mapHomotopyCategory discreteSpacesToTrunc).map_comp _ _) }

/-- On objects, `discOfType A` maps into `spaces.{0}` as `spaces.ofKan (discreteKan A)`. -/
private theorem discOfType_incl_obj (A : Type 0) :
    letI : spaces.{0}.Quasicategory := spacesTopos.connectivityAmbient.quasicategory
    (discreteObjectsInclusion spaces.{0}).obj (discOfType.obj A) =
      HomotopyCategory.mk (spaces.ofKan (discreteKan A)) := by
  let : spaces.{0}.Quasicategory := spacesTopos.connectivityAmbient.quasicategory
  let : (truncatedObjects 0 spaces.{0} : SSet.{1}).Quasicategory := fullSubcategory_quasicategory _
  have h1 : (discreteObjectsInclusion spaces.{0}).obj (discOfType.obj A) =
      HomotopyCategory.mk (discreteSpaces.app (op ⦋0⦌) (ComposableArrows.mk₀ A)) := rfl
  rw [h1]
  have h2 : discreteSpaces.app (op ⦋0⦌) (ComposableArrows.mk₀ A) =
      discreteSpaces.app (op ⦋0⦌) (nerveEquiv.symm A) :=
    congrArg (discreteSpaces.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  exact congrArg HomotopyCategory.mk (h2.trans (discreteSpaces_vertex A))

/-- Canonical bijection `evalπ₀.obj (discOfType.obj A) ≃ A`. -/
def evalπ₀DiscEquiv (A : Type 0) : evalπ₀.obj (discOfType.obj A) ≃ A :=
  letI : spaces.{0}.Quasicategory := spacesTopos.connectivityAmbient.quasicategory
  (spacesπ₀.mapIso (eqToIso (discOfType_incl_obj A))).toEquiv.trans (π₀DiscreteKanEquiv A)

set_option backward.isDefEq.respectTransparency false in
theorem evalπ₀_map_discOfType {A B : Type 0} (f : A ⟶ B) (c : evalπ₀.obj (discOfType.obj A)) :
    evalπ₀DiscEquiv B (evalπ₀.map (discOfType.map f) c) = f (evalπ₀DiscEquiv A c) := by
  let : spaces.{0}.Quasicategory := spacesTopos.connectivityAmbient.quasicategory
  let : (truncatedObjects 0 spaces.{0} : SSet.{1}).Quasicategory := fullSubcategory_quasicategory _
  have hmap : (discreteObjectsInclusion spaces.{0}).map (discOfType.map f) =
      eqToHom (discOfType_incl_obj A) ≫
        homMk (spacesEdgeOfHom (discreteKanFunctor.map f)) ≫
        eqToHom (discOfType_incl_obj B).symm := by
    have hEqEdge : ((nerve.edgeMk f).map
        (discreteSpacesToTrunc ≫ (truncatedObjects 0 spaces.{0}).ι)).edge =
        (spacesEdgeOfHom (discreteKanFunctor.map f)).edge :=
      congrArg ((ordinaryToSimplicialNerve KanCat.{0}).app (op ⦋1⦌))
        (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
    have h1 : (discreteObjectsInclusion spaces.{0}).map (discOfType.map f) =
        homMk ((nerve.edgeMk f).map
          (discreteSpacesToTrunc ≫ (truncatedObjects 0 spaces.{0}).ι)) := by
      change (mapHomotopyCategory (truncatedObjects 0 spaces.{0}).ι).map
        ((mapHomotopyCategory discreteSpacesToTrunc).map
          (homMk (nerve.edgeMk f))) = _
      rw [mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk]
      rfl
    have hEdgeEq : ∀ {x₁ x₂ y₁ y₂ : spaces.{0} _⦋0⦌} (hx : x₁ = x₂) (hy : y₁ = y₂)
        (e₁ : Edge x₁ y₁) (e₂ : Edge x₂ y₂), e₁.edge = e₂.edge →
        homMk e₁ = eqToHom (congrArg HomotopyCategory.mk hx) ≫ homMk e₂ ≫
          eqToHom (congrArg HomotopyCategory.mk hy.symm) := by
      rintro x _ y _ rfl rfl e₁ e₂ he
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      exact congrArg homMk (Edge.ext he)
    have hxA : (discreteSpacesToTrunc ≫ (truncatedObjects 0 spaces.{0}).ι).app (op ⦋0⦌)
        (ComposableArrows.mk₀ A) = spaces.ofKan (discreteKan A) :=
      (congrArg (discreteSpaces.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)).trans
        (discreteSpaces_vertex A)
    have hxB : (discreteSpacesToTrunc ≫ (truncatedObjects 0 spaces.{0}).ι).app (op ⦋0⦌)
        (ComposableArrows.mk₀ B) = spaces.ofKan (discreteKan B) :=
      (congrArg (discreteSpaces.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)).trans
        (discreteSpaces_vertex B)
    rw [h1]
    exact hEdgeEq hxA hxB _ _ hEqEdge
  change π₀DiscreteKanEquiv B (spacesπ₀.map (eqToHom (discOfType_incl_obj B))
    (spacesπ₀.map ((discreteObjectsInclusion spaces.{0}).map (discOfType.map f)) c)) =
    f (π₀DiscreteKanEquiv A (spacesπ₀.map (eqToHom (discOfType_incl_obj A)) c))
  rw [hmap]
  change π₀DiscreteKanEquiv B
    ((spacesπ₀.map (eqToHom (discOfType_incl_obj A) ≫
      homMk (spacesEdgeOfHom (discreteKanFunctor.map f)) ≫
      eqToHom (discOfType_incl_obj B).symm) ≫
      spacesπ₀.map (eqToHom (discOfType_incl_obj B))) c) = _
  rw [← CategoryTheory.Functor.map_comp, Category.assoc, Category.assoc, eqToHom_trans,
    eqToHom_refl, Category.comp_id, CategoryTheory.Functor.map_comp]
  let d : π₀ (discreteKan A).obj := spacesπ₀.map (eqToHom (discOfType_incl_obj A)) c
  change π₀DiscreteKanEquiv B
    (spacesπ₀.map (homMk (spacesEdgeOfHom (discreteKanFunctor.map f))) d) =
    f (π₀DiscreteKanEquiv A d)
  induction d with | _ a
  rw [spacesπ₀_map_homMk, spacesHom_spacesEdgeOfHom]
  rfl

/-- Natural isomorphism `discOfType ⋙ evalπ₀ ≅ 𝟭 (Type 0)`. -/
def discOfTypeCompEvalπ₀Iso : discOfType ⋙ evalπ₀ ≅ 𝟭 (Type 0) :=
  NatIso.ofComponents (fun A ↦ (evalπ₀DiscEquiv A).toIso) fun {A B} f ↦ by
    ext c
    exact evalπ₀_map_discOfType f c

private theorem hom_discOfType_ext {E : discreteObjectsCategory spaces.{0}} {A : Type 0}
    {φ₁ φ₂ : E ⟶ discOfType.obj A}
    (h : ∀ c, evalπ₀DiscEquiv A (evalπ₀.map φ₁ c) = evalπ₀DiscEquiv A (evalπ₀.map φ₂ c)) :
    φ₁ = φ₂ := by
  let : spaces.{0}.Quasicategory := spacesTopos.connectivityAmbient.quasicategory
  apply ffDiscIncl.map_injective
  let x : spaces.{0} _⦋0⦌ :=
    (truncatedObjects 0 spaces.{0}).ι.app (op ⦋0⦌) (HomotopyCategory.objEquiv E)
  have hObj : (discreteObjectsInclusion spaces.{0}).obj E = HomotopyCategory.mk x := by
    change (mapHomotopyCategory (truncatedObjects 0 spaces.{0}).ι).obj E = _
    rw [← HomotopyCategory.objEquiv.symm_apply_apply E]
    rfl
  let eE : (discreteObjectsInclusion spaces.{0}).obj E ≅ HomotopyCategory.mk x := eqToIso hObj
  let eA : (discreteObjectsInclusion spaces.{0}).obj (discOfType.obj A) ≅
      HomotopyCategory.mk (spaces.ofKan (discreteKan A)) :=
    eqToIso (discOfType_incl_obj A)
  apply (cancel_epi eE.inv).1
  apply (cancel_mono eA.hom).1
  apply (bijective_spacesπ₀_map (x := x) (A := A) rfl).injective
  funext c
  change spacesπ₀.map ((eE.inv ≫ (discreteObjectsInclusion spaces.{0}).map φ₁) ≫ eA.hom) c =
    spacesπ₀.map ((eE.inv ≫ (discreteObjectsInclusion spaces.{0}).map φ₂) ≫ eA.hom) c
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
    CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  exact (π₀DiscreteKanEquiv A).injective (h (spacesπ₀.map eE.inv c))

set_option backward.isDefEq.respectTransparency false in
private def evalπ₀HomEquiv (E : discreteObjectsCategory spaces.{0}) (A : Type 0) :
    (evalπ₀.obj E ⟶ A) ≃ (E ⟶ discOfType.obj A) :=
  letI : spaces.{0}.Quasicategory := spacesTopos.connectivityAmbient.quasicategory
  let x : spaces.{0} _⦋0⦌ :=
    (truncatedObjects 0 spaces.{0}).ι.app (op ⦋0⦌) (HomotopyCategory.objEquiv E)
  have hObj : (discreteObjectsInclusion spaces.{0}).obj E = HomotopyCategory.mk x := by
    change (mapHomotopyCategory (truncatedObjects 0 spaces.{0}).ι).obj E = _
    rw [← HomotopyCategory.objEquiv.symm_apply_apply E]
    rfl
  let eE : (discreteObjectsInclusion spaces.{0}).obj E ≅ HomotopyCategory.mk x := eqToIso hObj
  let eA : (discreteObjectsInclusion spaces.{0}).obj (discOfType.obj A) ≅
      HomotopyCategory.mk (spaces.ofKan (discreteKan A)) :=
    eqToIso (discOfType_incl_obj A)
  { toFun := fun g ↦
      let ψ : π₀ (spaces.vertexEquiv x).obj → π₀ (discreteKan A).obj :=
        fun c ↦ (π₀DiscreteKanEquiv A).symm (g (spacesπ₀.map eE.inv c))
      let u : HomotopyCategory.mk x ⟶ HomotopyCategory.mk (spaces.ofKan (discreteKan A)) :=
        (Equiv.ofBijective _ (bijective_spacesπ₀_map (x := x) (A := A) rfl)).symm ψ
      ffDiscIncl.preimage (X := E) (Y := discOfType.obj A) (eE.hom ≫ u ≫ eA.inv)
    invFun := fun φ ↦ TypeCat.ofHom fun c ↦ evalπ₀DiscEquiv A (evalπ₀.map φ c)
    left_inv := fun g ↦ by
      ext c
      let ψ : π₀ (spaces.vertexEquiv x).obj → π₀ (discreteKan A).obj :=
        fun d ↦ (π₀DiscreteKanEquiv A).symm (g (spacesπ₀.map eE.inv d))
      let u : HomotopyCategory.mk x ⟶ HomotopyCategory.mk (spaces.ofKan (discreteKan A)) :=
        (Equiv.ofBijective _ (bijective_spacesπ₀_map (x := x) (A := A) rfl)).symm ψ
      have hu : ∀ d, spacesπ₀.map u d = ψ d :=
        congrFun ((Equiv.ofBijective _ (bijective_spacesπ₀_map (x := x) (A := A) rfl)).apply_symm_apply ψ)
      change π₀DiscreteKanEquiv A (spacesπ₀.map eA.hom
        (spacesπ₀.map ((discreteObjectsInclusion spaces.{0}).map
          (ffDiscIncl.preimage (X := E) (Y := discOfType.obj A) (eE.hom ≫ u ≫ eA.inv))) c)) = g c
      rw [ffDiscIncl.map_preimage]
      change π₀DiscreteKanEquiv A
        ((spacesπ₀.map (eE.hom ≫ u ≫ eA.inv) ≫ spacesπ₀.map eA.hom) c) = g c
      rw [← CategoryTheory.Functor.map_comp, Category.assoc, Category.assoc, Iso.inv_hom_id,
        Category.comp_id, CategoryTheory.Functor.map_comp]
      change π₀DiscreteKanEquiv A (spacesπ₀.map u (spacesπ₀.map eE.hom c)) = g c
      rw [hu]
      dsimp only [ψ]
      rw [Equiv.apply_symm_apply]
      have hinv : spacesπ₀.map eE.inv (spacesπ₀.map eE.hom c) = c := by
        change (spacesπ₀.map eE.hom ≫ spacesπ₀.map eE.inv) c = c
        rw [← CategoryTheory.Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
        rfl
      rw [hinv]
    right_inv := fun φ ↦ by
      apply hom_discOfType_ext
      intro c
      let ψ : π₀ (spaces.vertexEquiv x).obj → π₀ (discreteKan A).obj :=
        fun d ↦ (π₀DiscreteKanEquiv A).symm
          (evalπ₀DiscEquiv A (evalπ₀.map φ (spacesπ₀.map eE.inv d)))
      let u : HomotopyCategory.mk x ⟶ HomotopyCategory.mk (spaces.ofKan (discreteKan A)) :=
        (Equiv.ofBijective _ (bijective_spacesπ₀_map (x := x) (A := A) rfl)).symm ψ
      have hu : ∀ d, spacesπ₀.map u d = ψ d :=
        congrFun ((Equiv.ofBijective _ (bijective_spacesπ₀_map (x := x) (A := A) rfl)).apply_symm_apply ψ)
      change π₀DiscreteKanEquiv A (spacesπ₀.map eA.hom
        (spacesπ₀.map ((discreteObjectsInclusion spaces.{0}).map
          (ffDiscIncl.preimage (X := E) (Y := discOfType.obj A) (eE.hom ≫ u ≫ eA.inv))) c)) =
        evalπ₀DiscEquiv A (evalπ₀.map φ c)
      rw [ffDiscIncl.map_preimage]
      change π₀DiscreteKanEquiv A
        ((spacesπ₀.map (eE.hom ≫ u ≫ eA.inv) ≫ spacesπ₀.map eA.hom) c) = _
      rw [← CategoryTheory.Functor.map_comp, Category.assoc, Category.assoc, Iso.inv_hom_id,
        Category.comp_id, CategoryTheory.Functor.map_comp]
      change π₀DiscreteKanEquiv A (spacesπ₀.map u (spacesπ₀.map eE.hom c)) = _
      rw [hu]
      dsimp only [ψ]
      rw [Equiv.apply_symm_apply]
      have hinv : spacesπ₀.map eE.inv (spacesπ₀.map eE.hom c) = c := by
        change (spacesπ₀.map eE.hom ≫ spacesπ₀.map eE.inv) c = c
        rw [← CategoryTheory.Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
        rfl
      rw [hinv] }

/-- The adjunction `evalπ₀ ⊣ discOfType` exhibiting `discOfType` as a right adjoint. -/
def evalπ₀AdjDiscOfType : evalπ₀ ⊣ discOfType :=
  Adjunction.mkOfHomEquiv
    { homEquiv := evalπ₀HomEquiv
      homEquiv_naturality_left_symm := fun {E' E A} u φ ↦ by
        ext c
        change evalπ₀DiscEquiv A (evalπ₀.map (u ≫ φ) c) =
          evalπ₀DiscEquiv A (evalπ₀.map φ (evalπ₀.map u c))
        rw [CategoryTheory.Functor.map_comp]
        rfl
      homEquiv_naturality_right := fun {E A B} g f ↦ by
        apply hom_discOfType_ext
        intro c
        have h1 : evalπ₀DiscEquiv B
            (evalπ₀.map (evalπ₀HomEquiv E B (g ≫ f)) c) = (g ≫ f) c :=
          congrFun (congrArg (fun k : evalπ₀.obj E ⟶ B ↦ (k : _ → _))
            ((evalπ₀HomEquiv E B).left_inv (g ≫ f))) c
        have h2 : evalπ₀DiscEquiv A
            (evalπ₀.map (evalπ₀HomEquiv E A g) c) = g c :=
          congrFun (congrArg (fun k : evalπ₀.obj E ⟶ A ↦ (k : _ → _))
            ((evalπ₀HomEquiv E A).left_inv g)) c
        rw [h1, CategoryTheory.Functor.map_comp]
        change f (g c) =
          evalπ₀DiscEquiv B (evalπ₀.map (discOfType.map f) (evalπ₀.map (evalπ₀HomEquiv E A g) c))
        rw [evalπ₀_map_discOfType, h2] }

/-- `discOfType` preserves all finite products (as a right adjoint). -/
theorem preservesFiniteProducts_discOfType : PreservesFiniteProducts discOfType := by
  have : discOfType.IsRightAdjoint := evalπ₀AdjDiscOfType.isRightAdjoint
  infer_instance

/-! ### 2. Natural identification `cohomologyZeroFunctor ptObj ≅ evalπ₀ ⋙ CategoryTheory.uliftFunctor` -/

private theorem exists_vertex_of_π₀ {S : SSet.{0}} (c : π₀ S) :
    ∃ b : S _⦋0⦌, π₀.mk b = c := by
  induction c with | _ b
  exact ⟨b, rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- For any space `y`, homotopy classes of maps `ptObj ⟶ y` biject with `π₀ y`. -/
def homFromPtEquivπ₀ (y : spaces.{0} _⦋0⦌) :
    (HomotopyCategory.mk ptObj ⟶ HomotopyCategory.mk y) ≃ π₀ (spaces.vertexEquiv y).obj where
  toFun φ := spacesπ₀.map φ (π₀.mk PUnit.unit)
  invFun c := homMk (exists_edge_onePointSpace y (exists_vertex_of_π₀ c).choose).choose
  left_inv φ := by
    obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom φ
    apply homMk_eq_of_π₀_mk_eq
    let c := spacesπ₀.map (homMk e) (π₀.mk PUnit.unit)
    have h1 := (exists_edge_onePointSpace y (exists_vertex_of_π₀ c).choose).choose_spec
    rw [h1, (exists_vertex_of_π₀ c).choose_spec]
    change spacesπ₀.map (homMk e) (π₀.mk PUnit.unit) = _
    rw [spacesπ₀_map_homMk, mapπ₀_mk]
    rfl
  right_inv c := by
    let b := (exists_vertex_of_π₀ c).choose
    have h1 := (exists_edge_onePointSpace y b).choose_spec
    change spacesπ₀.map (homMk (exists_edge_onePointSpace y b).choose) (π₀.mk PUnit.unit) = c
    rw [spacesπ₀_map_homMk, mapπ₀_mk, h1]
    exact (exists_vertex_of_π₀ c).choose_spec

private theorem discInclObjEq (E : discreteObjectsCategory spaces.{0}) :
    letI : spaces.{0}.Quasicategory := spacesTopos.connectivityAmbient.quasicategory
    (discreteObjectsInclusion spaces.{0}).obj E =
      HomotopyCategory.mk ((truncatedObjects 0 spaces.{0}).ι.app (op ⦋0⦌)
        (HomotopyCategory.objEquiv E)) := by
  let : spaces.{0}.Quasicategory := spacesTopos.connectivityAmbient.quasicategory
  change (mapHomotopyCategory (truncatedObjects 0 spaces.{0}).ι).obj E = _
  rw [← HomotopyCategory.objEquiv.symm_apply_apply E]
  rfl

private def cohomologyZeroIsoEvalπ₀Obj (E : discreteObjectsCategory spaces.{0}) :
    letI : spaces.{0}.Quasicategory := spacesTopos.connectivityAmbient.quasicategory
    (cohomologyZeroFunctor ptObj).obj E ≅ (evalπ₀ ⋙ CategoryTheory.uliftFunctor.{1, 0}).obj E :=
  letI : spaces.{0}.Quasicategory := spacesTopos.connectivityAmbient.quasicategory
  let x := (truncatedObjects 0 spaces.{0}).ι.app (op ⦋0⦌) (HomotopyCategory.objEquiv E)
  ((rightMappingComponentsEquiv ptObj x).trans
    ((homFromPtEquivπ₀ x).trans
      ((spacesπ₀.mapIso (eqToIso (discInclObjEq E).symm)).toEquiv.trans
        Equiv.ulift.symm))).toIso

set_option backward.isDefEq.respectTransparency false in
/-- Natural isomorphism `cohomologyZeroFunctor ptObj ≅ evalπ₀ ⋙ CategoryTheory.uliftFunctor.{1, 0}`. -/
def cohomologyZeroIsoEvalπ₀ :
    letI : spaces.{0}.Quasicategory := spacesTopos.connectivityAmbient.quasicategory
    cohomologyZeroFunctor ptObj ≅ evalπ₀ ⋙ CategoryTheory.uliftFunctor.{1, 0} :=
  letI : spaces.{0}.Quasicategory := spacesTopos.connectivityAmbient.quasicategory
  NatIso.ofComponents cohomologyZeroIsoEvalπ₀Obj fun {E E'} f ↦ by
    ext c
    apply ULift.ext
    change spacesπ₀.map (eqToHom (discInclObjEq E').symm)
        (spacesπ₀.map (rightMappingComponentsEquiv ptObj _
          ((cohomologyZeroFunctor ptObj).map f c)) (π₀.mk PUnit.unit)) =
      evalπ₀.map f (spacesπ₀.map (eqToHom (discInclObjEq E).symm)
        (spacesπ₀.map (rightMappingComponentsEquiv ptObj _ c) (π₀.mk PUnit.unit)))
    have hmap : rightMappingComponentsEquiv ptObj _ ((cohomologyZeroFunctor ptObj).map f c) =
        rightMappingComponentsEquiv ptObj _ c ≫
          eqToHom (discInclObjEq E).symm ≫
            (discreteObjectsInclusion spaces.{0}).map f ≫
              eqToHom (discInclObjEq E') := by
      change rightMappingComponentsEquiv ptObj _ ((rightMappingComponentsEquiv ptObj _).symm _) = _
      rw [Equiv.apply_symm_apply]
    rw [hmap]
    change (spacesπ₀.map (rightMappingComponentsEquiv ptObj _ c ≫
        eqToHom (discInclObjEq E).symm ≫
        (discreteObjectsInclusion spaces.{0}).map f ≫
        eqToHom (discInclObjEq E')) ≫ spacesπ₀.map (eqToHom (discInclObjEq E').symm)) (π₀.mk PUnit.unit) = _
    rw [← CategoryTheory.Functor.map_comp]
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id,
      CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id]
    rfl

/-- Natural isomorphism `discOfType ⋙ cohomologyZeroFunctor ptObj ≅ CategoryTheory.uliftFunctor.{1, 0}`. -/
def discOfTypeCompCohomologyZeroIso :
    letI : spaces.{0}.Quasicategory := spacesTopos.connectivityAmbient.quasicategory
    discOfType ⋙ cohomologyZeroFunctor ptObj ≅ CategoryTheory.uliftFunctor.{1, 0} :=
  letI : spaces.{0}.Quasicategory := spacesTopos.connectivityAmbient.quasicategory
  Functor.isoWhiskerLeft discOfType cohomologyZeroIsoEvalπ₀ ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight discOfTypeCompEvalπ₀Iso CategoryTheory.uliftFunctor.{1, 0} ≪≫
    Functor.leftUnitor CategoryTheory.uliftFunctor.{1, 0}

/-! ### 3. Positive witnesses for Remarks 7.2.2.15 and 7.2.2.16 -/

/-- Transport an ordinary group `G : Type 0` into `Grp (Disc 𝒮)`. -/
def discGrp (G : Type 0) [Group G] :
    letI := discCartesianMonoidal
    letI := discBraided
    Grp (discreteObjectsCategory spaces.{0}) :=
  letI := discCartesianMonoidal
  letI := discBraided
  haveI : PreservesFiniteProducts discOfType := preservesFiniteProducts_discOfType
  letI : discOfType.Monoidal := Functor.Monoidal.ofChosenFiniteProducts discOfType
  discOfType.mapGrp.obj (GrpTypeEquivalenceGrp.inverse.obj (GrpCat.of G))

/-- Transport an ordinary abelian group `A : Type 0` into `CommGrp (Disc 𝒮)`. -/
def discCommGrp (A : Type 0) [CommGroup A] :
    letI := discCartesianMonoidal
    letI := discBraided
    CommGrp (discreteObjectsCategory spaces.{0}) :=
  letI := discCartesianMonoidal
  letI := discBraided
  haveI : PreservesFiniteProducts discOfType := preservesFiniteProducts_discOfType
  letI : discOfType.Monoidal := Functor.Monoidal.ofChosenFiniteProducts discOfType
  letI : discOfType.Braided := Functor.Braided.ofChosenFiniteProducts discOfType
  discOfType.mapCommGrp.obj (CommGrpTypeEquivalenceCommGrp.inverse.obj (CommGrpCat.of A))

/-- Compatibility of `discOfTypeCompCohomologyZeroIso` with binary cartesian products:
it sends the lax-monoidal product of `x` and `y` to `ULift.up (x, y)`. -/
private theorem discOfTypeCompCohomologyZeroIso_lax_pair (A B : Type 0)
    (x : letI : spaces.{0}.Quasicategory := spacesTopos.connectivityAmbient.quasicategory
         (cohomologyZeroFunctor ptObj).obj (discOfType.obj A))
    (y : letI : spaces.{0}.Quasicategory := spacesTopos.connectivityAmbient.quasicategory
         (cohomologyZeroFunctor ptObj).obj (discOfType.obj B)) :
    letI := discCartesianMonoidal
    letI : spaces.{0}.Quasicategory := spacesTopos.connectivityAmbient.quasicategory
    haveI : PreservesFiniteProducts discOfType := preservesFiniteProducts_discOfType
    haveI : PreservesFiniteProducts (cohomologyZeroFunctor ptObj) :=
      preservesFiniteProducts_cohomologyZeroFunctor spacesTopos ptObj
    letI : discOfType.Monoidal := Functor.Monoidal.ofChosenFiniteProducts discOfType
    letI : (cohomologyZeroFunctor ptObj).Monoidal :=
      Functor.Monoidal.ofChosenFiniteProducts (cohomologyZeroFunctor ptObj)
    let w := (cohomologyZeroFunctor ptObj).map (Functor.LaxMonoidal.μ discOfType A B)
      (Functor.LaxMonoidal.μ (cohomologyZeroFunctor ptObj) (discOfType.obj A) (discOfType.obj B)
        (x, y))
    (discOfTypeCompCohomologyZeroIso.app (A ⊗ B)).hom w =
      ULift.up (((discOfTypeCompCohomologyZeroIso.app A).hom x).down,
        ((discOfTypeCompCohomologyZeroIso.app B).hom y).down) := by
  let := discCartesianMonoidal
  let : spaces.{0}.Quasicategory := spacesTopos.connectivityAmbient.quasicategory
  have : PreservesFiniteProducts discOfType := preservesFiniteProducts_discOfType
  have : PreservesFiniteProducts (cohomologyZeroFunctor ptObj) :=
    preservesFiniteProducts_cohomologyZeroFunctor spacesTopos ptObj
  let : discOfType.Monoidal := Functor.Monoidal.ofChosenFiniteProducts discOfType
  let : (cohomologyZeroFunctor ptObj).Monoidal :=
    Functor.Monoidal.ofChosenFiniteProducts (cohomologyZeroFunctor ptObj)
  let w := (cohomologyZeroFunctor ptObj).map (Functor.LaxMonoidal.μ discOfType A B)
    (Functor.LaxMonoidal.μ (cohomologyZeroFunctor ptObj) (discOfType.obj A) (discOfType.obj B)
      (x, y))
  have hfst : ((discOfTypeCompCohomologyZeroIso.app (A ⊗ B)).hom w).down.1 =
      ((discOfTypeCompCohomologyZeroIso.app A).hom x).down := by
    have hnat : (discOfTypeCompCohomologyZeroIso.app A).hom
        ((cohomologyZeroFunctor ptObj).map (discOfType.map (fst A B)) w) =
        CategoryTheory.uliftFunctor.{1, 0}.map (fst A B)
          ((discOfTypeCompCohomologyZeroIso.app (A ⊗ B)).hom w) :=
      congrFun (congrArg (fun k : _ ⟶ _ ↦ (k : _ → _))
        (discOfTypeCompCohomologyZeroIso.hom.naturality (fst A B))) w
    have h1 : (CategoryTheory.uliftFunctor.{1, 0}.map (fst A B)
        ((discOfTypeCompCohomologyZeroIso.app (A ⊗ B)).hom w)).down =
        ((discOfTypeCompCohomologyZeroIso.app (A ⊗ B)).hom w).down.1 := rfl
    rw [← h1]
    have h2 : (cohomologyZeroFunctor ptObj).map (discOfType.map (fst A B)) w = x := by
      dsimp only [w]
      rw [← Functor.map_comp_apply, Functor.Monoidal.μ_fst]
      exact congrFun (congrArg (fun k : _ ⟶ _ ↦ (k : _ → _))
        (Functor.Monoidal.μ_fst (F := cohomologyZeroFunctor ptObj)
          (discOfType.obj A) (discOfType.obj B))) (x, y)
    exact congrArg ULift.down (hnat.symm.trans (congrArg (discOfTypeCompCohomologyZeroIso.app A).hom h2))
  have hsnd : ((discOfTypeCompCohomologyZeroIso.app (A ⊗ B)).hom w).down.2 =
      ((discOfTypeCompCohomologyZeroIso.app B).hom y).down := by
    have hnat : (discOfTypeCompCohomologyZeroIso.app B).hom
        ((cohomologyZeroFunctor ptObj).map (discOfType.map (snd A B)) w) =
        CategoryTheory.uliftFunctor.{1, 0}.map (snd A B)
          ((discOfTypeCompCohomologyZeroIso.app (A ⊗ B)).hom w) :=
      congrFun (congrArg (fun k : _ ⟶ _ ↦ (k : _ → _))
        (discOfTypeCompCohomologyZeroIso.hom.naturality (snd A B))) w
    have h1 : (CategoryTheory.uliftFunctor.{1, 0}.map (snd A B)
        ((discOfTypeCompCohomologyZeroIso.app (A ⊗ B)).hom w)).down =
        ((discOfTypeCompCohomologyZeroIso.app (A ⊗ B)).hom w).down.2 := rfl
    rw [← h1]
    have h2 : (cohomologyZeroFunctor ptObj).map (discOfType.map (snd A B)) w = y := by
      dsimp only [w]
      rw [← Functor.map_comp_apply, Functor.Monoidal.μ_snd]
      exact congrFun (congrArg (fun k : _ ⟶ _ ↦ (k : _ → _))
        (Functor.Monoidal.μ_snd (F := cohomologyZeroFunctor ptObj)
          (discOfType.obj A) (discOfType.obj B))) (x, y)
    exact congrArg ULift.down (hnat.symm.trans (congrArg (discOfTypeCompCohomologyZeroIso.app B).hom h2))
  apply ULift.ext
  exact Prod.ext hfst hsnd

/-- **Positive witness (HTT Remark 7.2.2.15, nonabelian degree-0 group cohomology).**
For every group `G : Type 0`, `H⁰(𝒮; discGrp G) ≃* ULift.{1} G`. -/
def cohomologyZeroGrpEquiv (G : Type 0) [Group G] :
    letI := discCartesianMonoidal
    letI := discBraided
    ((cohomologyZeroGrpFunctor spacesTopos ptObj).obj (discGrp G)) ≃* ULift.{1} G := by
  letI := discCartesianMonoidal
  letI := discBraided
  letI : spaces.{0}.Quasicategory := spacesTopos.connectivityAmbient.quasicategory
  haveI : PreservesFiniteProducts discOfType := preservesFiniteProducts_discOfType
  haveI : PreservesFiniteProducts (cohomologyZeroFunctor ptObj) :=
    preservesFiniteProducts_cohomologyZeroFunctor spacesTopos ptObj
  letI : discOfType.Monoidal := Functor.Monoidal.ofChosenFiniteProducts discOfType
  letI : (cohomologyZeroFunctor ptObj).Monoidal :=
    Functor.Monoidal.ofChosenFiniteProducts (cohomologyZeroFunctor ptObj)
  refine MulEquiv.mk (discOfTypeCompCohomologyZeroIso.app G).toEquiv fun x y ↦ ?_
  let w := (cohomologyZeroFunctor ptObj).map (Functor.LaxMonoidal.μ discOfType G G)
    (Functor.LaxMonoidal.μ (cohomologyZeroFunctor ptObj) (discOfType.obj G) (discOfType.obj G)
      (x, y))
  have hmul : x * y = (cohomologyZeroFunctor ptObj).map
      (discOfType.map (μ[(GrpTypeEquivalenceGrp.inverse.obj (GrpCat.of G)).X])) w := by
    change (cohomologyZeroFunctor ptObj).map
      (Functor.LaxMonoidal.μ discOfType G G ≫
        discOfType.map (μ[(GrpTypeEquivalenceGrp.inverse.obj (GrpCat.of G)).X]))
      (Functor.LaxMonoidal.μ (cohomologyZeroFunctor ptObj) (discOfType.obj G) (discOfType.obj G)
        (x, y)) = _
    rw [Functor.map_comp_apply]
    rfl
  have hnat : (discOfTypeCompCohomologyZeroIso.app G).hom
      ((cohomologyZeroFunctor ptObj).map
        (discOfType.map (μ[(GrpTypeEquivalenceGrp.inverse.obj (GrpCat.of G)).X])) w) =
      CategoryTheory.uliftFunctor.{1, 0}.map
        (μ[(GrpTypeEquivalenceGrp.inverse.obj (GrpCat.of G)).X])
        ((discOfTypeCompCohomologyZeroIso.app (G ⊗ G)).hom w) :=
    congrFun (congrArg (fun k : _ ⟶ _ ↦ (k : _ → _))
      (discOfTypeCompCohomologyZeroIso.hom.naturality
        (μ[(GrpTypeEquivalenceGrp.inverse.obj (GrpCat.of G)).X]))) w
  change (discOfTypeCompCohomologyZeroIso.app G).hom (x * y) = _
  rw [hmul, hnat, discOfTypeCompCohomologyZeroIso_lax_pair G G x y]
  rfl

/-- **Positive witness (HTT Remark 7.2.2.16, degree 0).** For every abelian group `A : Type 0`,
`H⁰(𝒮; discCommGrp A)` equipped with the canonical `CommGroup` structure from
`cohomologyZeroCommGrpFunctor` is isomorphic as a group to `ULift.{1} A`. -/
def cohomologyZeroCommGrpEquiv (A : Type 0) [CommGroup A] :
    letI := discCartesianMonoidal
    letI := discBraided
    ((cohomologyZeroCommGrpFunctor spacesTopos ptObj).obj (discCommGrp A)) ≃* ULift.{1} A :=
  cohomologyZeroGrpEquiv A

/-- Concrete witness: `H⁰(𝒮; ℤ) ≃* ULift (Multiplicative ℤ)`. -/
def cohomologyZeroIntEquiv :
    letI := discCartesianMonoidal
    letI := discBraided
    ((cohomologyZeroCommGrpFunctor spacesTopos ptObj).obj
      (discCommGrp (Multiplicative ℤ))) ≃* ULift.{1} (Multiplicative ℤ) :=
  cohomologyZeroCommGrpEquiv (Multiplicative ℤ)

/-- Concrete witness: `H⁰(𝒮; ℤ/2) ≃* ULift (Multiplicative (ZMod 2))`. -/
def cohomologyZeroZMod2Equiv :
    letI := discCartesianMonoidal
    letI := discBraided
    ((cohomologyZeroCommGrpFunctor spacesTopos ptObj).obj
      (discCommGrp (Multiplicative (ZMod 2)))) ≃* ULift.{1} (Multiplicative (ZMod 2)) :=
  cohomologyZeroCommGrpEquiv (Multiplicative (ZMod 2))

/-- `H⁰(𝒮; S₃)` is genuinely noncommutative. -/
theorem cohomologyZeroS3_nonabelian :
    letI := discCartesianMonoidal
    letI := discBraided
    ∃ x y : ((cohomologyZeroGrpFunctor spacesTopos ptObj).obj
        (discGrp (Equiv.Perm (Fin 3)))), x * y ≠ y * x := by
  let := discCartesianMonoidal
  let := discBraided
  let e := cohomologyZeroGrpEquiv (Equiv.Perm (Fin 3))
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  refine ⟨e.symm (ULift.up σ), e.symm (ULift.up τ), fun h ↦ ?_⟩
  have h' : σ * τ = τ * σ := by
    have h1 := congrArg (fun z ↦ (e z).down) h
    simp only [map_mul, MulEquiv.apply_symm_apply] at h1
    exact h1
  have h0 := Equiv.congr_fun h' 0
  revert h0
  decide

/-- Transport a pointed set `(S, s₀)` into `Under (⊤_ (Disc 𝒮))`. -/
def discPointed (S : Type 0) (s₀ : S) :
    letI := discHasFiniteProducts
    Under (⊤_ (discreteObjectsCategory spaces.{0})) :=
  letI := discHasFiniteProducts
  haveI : PreservesFiniteProducts discOfType := preservesFiniteProducts_discOfType
  Under.mk ((PreservesTerminal.iso discOfType).inv ≫
    discOfType.map (Limits.Types.terminalIso.hom ≫ TypeCat.ofHom fun _ ↦ s₀))

/-- Transport a pointed map `f : S → T` with `f s₀ = t₀` into `Under (⊤_ (Disc 𝒮))`. -/
def discPointedHom {S T : Type 0} {s₀ : S} {t₀ : T} (f : S → T) (hf : f s₀ = t₀) :
    letI := discHasFiniteProducts
    discPointed S s₀ ⟶ discPointed T t₀ :=
  letI := discHasFiniteProducts
  haveI : PreservesFiniteProducts discOfType := preservesFiniteProducts_discOfType
  Under.homMk (discOfType.map (TypeCat.ofHom f)) (by
    dsimp only [discPointed, Under.mk_hom]
    rw [Category.assoc, ← discOfType.map_comp]
    congr 2
    ext x
    exact hf)

/-- The canonical isomorphism `discOfTypeCompCohomologyZeroIso` preserves the basepoint of
`cohomologyZeroPointedFunctor`. -/
private theorem discOfTypeCompCohomologyZeroIso_point (S : Type 0) (s₀ : S) :
    letI := discHasFiniteProducts
    letI : spaces.{0}.Quasicategory := spacesTopos.connectivityAmbient.quasicategory
    (discOfTypeCompCohomologyZeroIso.app S).hom
      ((cohomologyZeroPointedFunctor spacesTopos ptObj).obj (discPointed S s₀)).point =
      ULift.up s₀ := by
  let := discHasFiniteProducts
  let : spaces.{0}.Quasicategory := spacesTopos.connectivityAmbient.quasicategory
  have : PreservesFiniteProducts discOfType := preservesFiniteProducts_discOfType
  have : PreservesFiniteProducts (cohomologyZeroFunctor ptObj) :=
    preservesFiniteProducts_cohomologyZeroFunctor spacesTopos ptObj
  let p : ⊤_ (Type 0) ⟶ S := Limits.Types.terminalIso.hom ≫ TypeCat.ofHom fun _ ↦ s₀
  let base : (cohomologyZeroFunctor ptObj).obj (⊤_ (discreteObjectsCategory spaces.{0})) :=
    (PreservesTerminal.iso (cohomologyZeroFunctor ptObj)).inv
      ((Limits.Types.terminalIso.{1}).inv PUnit.unit)
  let t0 : (cohomologyZeroFunctor ptObj).obj (discOfType.obj (⊤_ (Type 0))) :=
    (cohomologyZeroFunctor ptObj).map (PreservesTerminal.iso discOfType).inv base
  have hpt : ((cohomologyZeroPointedFunctor spacesTopos ptObj).obj (discPointed S s₀)).point =
      (cohomologyZeroFunctor ptObj).map (discOfType.map p) t0 := by
    change (cohomologyZeroFunctor ptObj).map
      ((PreservesTerminal.iso discOfType).inv ≫ discOfType.map p) base = _
    rw [Functor.map_comp_apply]
  rw [hpt]
  have hnat := congrFun (congrArg (fun k : _ ⟶ _ ↦ (k : _ → _))
    (discOfTypeCompCohomologyZeroIso.hom.naturality p)) t0
  exact hnat.trans rfl

/-- **Positive witness (HTT Remark 7.2.2.15, pointed sets in degree 0).**
`H⁰(𝒮; (Fin 2, 0))` has two distinct elements, and its distinguished basepoint corresponds to `0`. -/
theorem cohomologyZeroPointed_fin2 :
    letI := discHasFiniteProducts
    ∃ e : ((cohomologyZeroPointedFunctor spacesTopos ptObj).obj (discPointed (Fin 2) 0) : Type 1) ≃
        ULift.{1} (Fin 2),
      e ((cohomologyZeroPointedFunctor spacesTopos ptObj).obj (discPointed (Fin 2) 0)).point =
        ULift.up 0 ∧
      ∃ x, x ≠ ((cohomologyZeroPointedFunctor spacesTopos ptObj).obj (discPointed (Fin 2) 0)).point := by
  let := discHasFiniteProducts
  let : spaces.{0}.Quasicategory := spacesTopos.connectivityAmbient.quasicategory
  let e := (discOfTypeCompCohomologyZeroIso.app (Fin 2)).toEquiv
  refine ⟨e, discOfTypeCompCohomologyZeroIso_point (Fin 2) 0, e.symm (ULift.up 1), fun h ↦ ?_⟩
  have h1 := congrArg (fun z ↦ (e z).down) h
  rw [Equiv.apply_symm_apply, show e _ = ULift.up (0 : Fin 2) from
    discOfTypeCompCohomologyZeroIso_point (Fin 2) 0] at h1
  exact absurd h1 (by decide)

/-! ### 4. Positive witness for Remark 7.2.2.13 and degree-1 `B(ℤ/2)` -/

/-- **Positive witness (HTT Remark 7.2.2.13 + Remark 7.2.2.15 in degree 1).**
For `pointedB2 : EM_1(𝒮)`:
1. The binary product diagram `q` of two copies of `pointedB2` in `EM_1(𝒮)` evaluates via
   `eilenbergMacLaneObjectsTarget` to a binary product diagram of `B(ℤ/2)` in `𝒮`
   (by `isProductDiagram_eilenbergMacLaneObjectsTarget`), whose cone point is NOT final.
2. The degree-1 cohomology set `π₀ (rightMappingSpace ptObj xB2)` is a nonempty singleton
   (even though `xB2 = B(ℤ/2)` is not final). -/
theorem degreeOne_B2_product_and_singleton_cohomology :
    (∃ q : simplicialJoin (Δ[0] : SSet.{1}) (nerve (Discrete (ULift.{1} Bool))) ⟶
        (eilenbergMacLaneObjects spaces.{0} 1 : SSet.{1}),
      IsProductDiagram q ∧
      IsProductDiagram (q ≫ eilenbergMacLaneObjectsTarget spaces.{0} 1) ∧
      ¬ IsFinal spaces.{0} (limitConeApex (q ≫ eilenbergMacLaneObjectsTarget spaces.{0} 1))) ∧
    Nonempty (π₀ (HigherToposTheory.rightMappingSpace ptObj xB2)) ∧
    Subsingleton (π₀ (HigherToposTheory.rightMappingSpace ptObj xB2)) := by
  let : spaces.{0}.Quasicategory := spacesTopos.connectivityAmbient.quasicategory
  refine ⟨?_, ?_, ?_⟩
  · let v : (eilenbergMacLaneObjects spaces.{0} 1 : SSet.{1}) _⦋0⦌ :=
      ⟨pointedB2, mem_eilenbergMacLaneObjects_iff.2 isEilenbergMacLaneObject_pointedB2⟩
    obtain ⟨q, hq, hlim, _⟩ :=
      spacesTopos.exists_isProductDiagram_eilenbergMacLaneObjects 1 fun _ : ULift.{1} Bool ↦ v
    have hTgt : IsProductDiagram (q ≫ eilenbergMacLaneObjectsTarget spaces.{0} 1) :=
      isProductDiagram_eilenbergMacLaneObjectsTarget spacesTopos 1 hlim
    refine ⟨q, hlim, hTgt, ?_⟩
    refine not_isFinal_of_isProductDiagram hTgt (fun a ↦ ?_) ⟨true⟩
    change (arrowEndpoint spaces.{0} 1).app (op ⦋0⦌)
      ((simplicialJoinInr _ _ ≫ q).app (op ⦋0⦌) (discreteVertex a)).val = _
    rw [hq, discreteDiagram_app_zero]
    exact LeanFormalizations.Quasicategories.arrowVertexOfEdge_endpoint_one _
  · let e := (rightMappingComponentsEquiv ptObj xB2).trans (homFromPtEquivπ₀ xB2)
    have hne : Nonempty (π₀ (spaces.vertexEquiv xB2).obj) :=
      ⟨π₀.mk (ComposableArrows.mk₀ (SingleObj.star (Equiv.Perm Bool)))⟩
    exact ⟨e.symm hne.some⟩
  · let e := (rightMappingComponentsEquiv ptObj xB2).trans (homFromPtEquivπ₀ xB2)
    refine ⟨fun a b ↦ e.injective ?_⟩
    have hsurj := HigherToposTheory.Examples.SpacesEffectiveEpimorphisms.surjective_mapπ₀_basepoint
    obtain ⟨u, hu⟩ := hsurj (e a)
    obtain ⟨v, hv⟩ := hsurj (e b)
    have huv : u = v := by
      induction u with | _ x
      induction v with | _ y
      exact congrArg π₀.mk (show x = y from rfl)
    rw [← hu, ← hv, huv]

/-! ### 5. Negative / boundary witnesses -/

/-- **Negative witness 1 (Necessity of commutativity in HTT Remark 7.2.2.16).**
For the nonabelian group object `G = discGrp (Equiv.Perm (Fin 3))` in `Grp (Disc 𝒮)`,
its multiplication morphism `μ[G.X] : G.X ⊗ G.X ⟶ G.X` is NOT a monoid/group homomorphism. -/
theorem not_isMonHom_mul_S3 :
    letI := discCartesianMonoidal
    letI := discBraided
    ¬ IsMonHom (μ[(discGrp (Equiv.Perm (Fin 3))).X]) := by
  let := discCartesianMonoidal
  let := discBraided
  let : spaces.{0}.Quasicategory := spacesTopos.connectivityAmbient.quasicategory
  have : PreservesFiniteProducts (cohomologyZeroFunctor ptObj) :=
    preservesFiniteProducts_cohomologyZeroFunctor spacesTopos ptObj
  intro hMon
  have hcomm : IsCommMonObj (discGrp (Equiv.Perm (Fin 3))).X :=
    eckmannHilton_isCommMonObj (MonObj.one_mul _) (MonObj.mul_one _)
  let G := discGrp (Equiv.Perm (Fin 3))
  let A : CommGrp (discreteObjectsCategory spaces.{0}) :=
    { X := G.X, grp := G.grp, comm := hcomm }
  obtain ⟨x, y, hxy⟩ := cohomologyZeroS3_nonabelian
  let : CommGroup ((cohomologyZeroGrpFunctor spacesTopos ptObj).obj G) :=
    commGroupOfPreservesFiniteProducts (cohomologyZeroFunctor ptObj) A
  exact hxy (mul_comm x y)

/-- **Negative witness 2 (Necessity of pointing in HTT Remark 7.2.2.15).**
For the empty discrete object `discOfType.obj PEmpty`, `H⁰(𝒮; ∅)` is empty and therefore admits
neither a basepoint nor any group structure. -/
theorem isEmpty_cohomologyZero_empty :
    letI : spaces.{0}.Quasicategory := spacesTopos.connectivityAmbient.quasicategory
    IsEmpty ((cohomologyZeroFunctor ptObj).obj (discOfType.obj PEmpty)) := by
  let : spaces.{0}.Quasicategory := spacesTopos.connectivityAmbient.quasicategory
  exact ⟨fun x ↦ PEmpty.elim ((discOfTypeCompCohomologyZeroIso.app PEmpty).hom x).down⟩

/-- **Negative witness 3 (Obstruction to a functorial group structure on pointed sets).**
For the pointed endomorphism `f : (Fin 3, 0) ⟶ (Fin 3, 0)` sending `0 ↦ 0, 1 ↦ 1, 2 ↦ 0`,
there is NO `Group` structure on `H⁰(𝒮; (Fin 3, 0))` whose identity is the basepoint and for
which `H⁰(𝒮; f)` is a group homomorphism. -/
theorem no_functorial_group_on_pointed_fin3 :
    letI := discHasFiniteProducts
    let X₃ := (cohomologyZeroPointedFunctor spacesTopos ptObj).obj (discPointed (Fin 3) 0)
    let fFun : Fin 3 → Fin 3 := fun i ↦ if i = 1 then 1 else 0
    let φ : X₃ ⟶ X₃ := (cohomologyZeroPointedFunctor spacesTopos ptObj).map
      (discPointedHom (s₀ := (0 : Fin 3)) (t₀ := (0 : Fin 3)) fFun rfl)
    ¬ ∃ (hGrp : Group X₃.X),
        letI := hGrp
        (1 : X₃.X) = X₃.point ∧
        ∀ x y : X₃.X, φ.toFun (x * y) = φ.toFun x * φ.toFun y := by
  let := discHasFiniteProducts
  let : spaces.{0}.Quasicategory := spacesTopos.connectivityAmbient.quasicategory
  dsimp only
  rintro ⟨hGrp, hone, hmul⟩
  let : Group ((cohomologyZeroPointedFunctor spacesTopos ptObj).obj (discPointed (Fin 3) 0)).X :=
    hGrp
  let fFun : Fin 3 → Fin 3 := fun i ↦ if i = 1 then 1 else 0
  let φ := (cohomologyZeroPointedFunctor spacesTopos ptObj).map
    (discPointedHom (s₀ := (0 : Fin 3)) (t₀ := (0 : Fin 3)) fFun rfl)
  let e : ((cohomologyZeroPointedFunctor spacesTopos ptObj).obj (discPointed (Fin 3) 0)).X ≃
      ULift.{1} (Fin 3) :=
    (discOfTypeCompCohomologyZeroIso.app (Fin 3)).toEquiv
  have he1 : e 1 = ULift.up (0 : Fin 3) :=
    hone ▸ discOfTypeCompCohomologyZeroIso_point (Fin 3) 0
  have heφ (x) : e (φ.toFun x) = ULift.up (fFun (e x).down) :=
    congrFun (congrArg (fun k : _ ⟶ _ ↦ (k : _ → _))
      (discOfTypeCompCohomologyZeroIso.hom.naturality (TypeCat.ofHom fFun))) x
  let a := e.symm (ULift.up (2 : Fin 3))
  let b := e.symm (ULift.up (1 : Fin 3))
  have hφa : φ.toFun a = 1 := e.injective (by
    rw [heφ, Equiv.apply_symm_apply, he1]; rfl)
  have hφb : φ.toFun b = b := e.injective (by
    rw [heφ, Equiv.apply_symm_apply]; rfl)
  have hφab : φ.toFun (a * b) = b := by
    rw [hmul, hφa, hφb, _root_.one_mul]
  have hab_down : (e (a * b)).down = 0 ∨ (e (a * b)).down = 1 ∨ (e (a * b)).down = 2 := by
    have hlt := (e (a * b)).down.isLt
    have hval : (e (a * b)).down.val = 0 ∨ (e (a * b)).down.val = 1 ∨ (e (a * b)).down.val = 2 := by
      omega
    rcases hval with h0 | h1 | h2
    · left; exact Fin.ext h0
    · right; left; exact Fin.ext h1
    · right; right; exact Fin.ext h2
  rcases hab_down with h0 | h1 | h2
  · have hab : a * b = 1 := e.injective (ULift.ext (h0.trans (congrArg ULift.down he1).symm))
    have hb1 : b = 1 := by
      rw [← hφab, hab, hone, φ.map_point, ← hone]
    have hcontra := congrArg (fun z ↦ (e z).down) hb1
    rw [Equiv.apply_symm_apply, he1] at hcontra
    exact absurd hcontra (by decide)
  · have hab : a * b = b :=
      e.injective (ULift.ext (h1.trans (congrArg ULift.down (e.apply_symm_apply _)).symm))
    have ha1 : a = 1 := mul_eq_right.mp hab
    have hcontra := congrArg (fun z ↦ (e z).down) ha1
    rw [Equiv.apply_symm_apply, he1] at hcontra
    exact absurd hcontra (by decide)
  · have hab : a * b = a :=
      e.injective (ULift.ext (h2.trans (congrArg ULift.down (e.apply_symm_apply _)).symm))
    have hb1 : b = 1 := by
      rw [← hφab, hab, hφa]
    have hcontra := congrArg (fun z ↦ (e z).down) hb1
    rw [Equiv.apply_symm_apply, he1] at hcontra
    exact absurd hcontra (by decide)

end

end HigherToposTheory.Examples.CohomologyProductFunctoriality
