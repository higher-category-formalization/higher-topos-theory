module

public import HigherToposTheory.Chapter7.CellLikeShapeEquivalence
public import HigherToposTheory.Chapter7.CoherentProperGlobalSections
public import HigherToposTheory.Chapter7.ProperGeometricMorphisms
public import HigherToposTheory.Chapter7.SheafToposProducts

import HigherToposTheory.Chapter2.CartesianFibrations
import HigherToposTheory.Chapter4.OrdinaryStrictEnrichedCocone
import HigherToposTheory.Chapter4.OrdinaryStrictEnrichedCone
import HigherToposTheory.Chapter6.ArrowSquares
import HigherToposTheory.Chapter6.FinalInfinityTopos
import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism
import HigherToposTheory.Chapter7.CompactGlobalSectionsMate
import HigherToposTheory.Chapter7.ProductFiniteLimits
import HigherToposTheory.Chapter7.SheafToposRTopProduct
import HigherToposTheory.Chapter7.ToposSquareCoherence
import all HigherToposTheory.Chapter4.OrdinaryStrictEnrichedCone
import all HigherToposTheory.Chapter6.FinalInfinityTopos
import all HigherToposTheory.Chapter6.LTopLimits
import all HigherToposTheory.Chapter7.CoherentProperGlobalSections
import all HigherToposTheory.Chapter7.ProductFiniteLimits
import all HigherToposTheory.Chapter7.ProperGeometricMorphisms

/-!
# Properness of Global Sections for Compact Hausdorff Spaces (HTT Corollary 7.3.4.11)

Formalization of **HTT Corollary 7.3.4.11** (Lurie, *Higher Topos Theory*, April 9, 2017,
[PDF pp. 792–793](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=792), printed pp. 774–775):

> Let `X` be a small compact Hausdorff topological space. Then the global sections geometric
> morphism `Γ : Shv(X) ⟶ 𝒮` is proper (`ProperGeometricMorphisms.IsProperGeometricMorphism`).

## Proof Outline

Given any Cartesian rectangle `R : Δ[2] ⊗ Δ[1] ⟶ rTop.{u}` whose rightmost vertical edge is
`Γ : Shv(X) ⟶ 𝒮`, let `f : 𝒴'' ⟶ 𝒴'` be the geometric morphism along the bottom edge of the left
square of `R`, and choose any geometric morphism `π' : 𝒴' ⟶ 𝒮` (existing by HTT Proposition
6.3.4.1).

1. **Canonical Cartesian rectangle (`canonicalSheafRectangle`):** Form the strictly commuting
   `3 × 2` diagram in `ForgetEnrichment SSet.{u + 2} rTopSimplicial.{u}`:
   ```
   Shv(X; 𝒴'') --f_*--> Shv(X; 𝒴') --π'_*--> Shv(X; 𝒮)
       |Γ                  |Γ                    |Γ
      𝒴''     ---f_*--->   𝒴'      ---π'_*--->   𝒮
   ```
   and pass to `R_can : Δ[2] ⊗ Δ[1] ⟶ rTop.{u}` via `ordinaryToSimplicialNerve` and `rTopNerveIso`.
   - Using HTT Theorem 7.3.3.9 (`isProductDiagram_sheafToposRTopProductCone`) and finality of
     `spacesRTopVertex` in `rTop.{u}` (`isFinal_spaces_rTop`), both the right and outer squares of
     `R_can` are pullback squares in `rTop.{u}`, so `R_can` is a Cartesian rectangle.
   - Because the left square of `R_can` factors through `ordinaryToSimplicialNerve`,
     `ToposSquareCoherence.toposSquareIso_of_ordinary` identifies `toposSquareIso` with
     `strictSquareIso`, and `CompactGlobalSectionsMate` (which respects the corrected indexing of
     Hub #3668) yields `IsLeftAdjointableToposSquare (leftSquareInclusion ≫ R_can)`.
2. **Comparison of `R` with `R_can`:** Both `R` and `R_can` share the bottom edge `f` of the left
   square, the rightmost vertical edge `Γ`, and the final bottom-right vertex `𝒮`. Four fillings
   in `rTop.{u}` (three via finality of `𝒮`, one inner horn `Λ[3, 1]`) connect the bottom triangles
   of `R` and `R_can`, and five horn fillings in `Fun(Δ[1], rTop.{u})` over the target evaluation
   inner fibration `arrowEndpoint rTop.{u} 1` (using `t`-Cartesianness of the edges of `R` and
   `R_can`) produce two horizontal prisms `P₀, P₁ : Δ[2] ⊗ Δ[1] ⟶ rTop.{u}` linking
   `leftSquareInclusion ≫ R_can` to `leftSquareInclusion ≫ R` through horizontal equivalences `e₀`
   and `e₁`.
3. **Transfer of left adjointability:** `ToposSquareCoherence.isLeftAdjointableToposSquare_outer_of_left_right`
   and `isLeftAdjointableToposSquare_left_of_outer_right_equiv` transfer left adjointability from
   `leftSquareInclusion ≫ R_can` to `leftSquareInclusion ≫ R`.

Only the left adjointability of the canonical left square uses that `X` is compact Hausdorff, so
steps 1–3 are stated for any small `X` whose global sections squares are left adjointable
(`isProperGeometricMorphism_sheafGlobalSections_of_isLeftAdjointableSquare`). HTT Corollary 7.3.5.3
for coherent spaces uses the same statement.

## Main Results

* `isProperGeometricMorphism_sheafGlobalSections_of_isLeftAdjointableSquare`: `Γ : Shv(X) ⟶ 𝒮` is
  proper whenever the squares of global sections along all geometric morphisms are left
  adjointable.
* `isProperGeometricMorphism_sheafGlobalSections`: HTT Corollary 7.3.4.11 for
  `SheafToposProducts.sheafGlobalSectionsGeometricMorphism X isInfinityTopos_spaces.{u}`.
* `isProperGeometricMorphism_of_sheavesOfSpace_to_spaces`: HTT Corollary 7.3.4.11 for any geometric
  morphism `Shv(X) ⟶ 𝒮` (by essential uniqueness, HTT Proposition 6.3.4.1).
* `isProperGeometricMorphism_cellLikeSheafGlobalSections`: HTT Corollary 7.3.4.11 for
  `CellLikeShapeEquivalence.sheafGlobalSectionsGeometricMorphism X`.
-/

public section

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory Limits MonoidalCategory
  CartesianMonoidalCategory MonoidalClosed MorphismProperty Opposite SSet TopologicalSpace
open LeanFormalizations.Quasicategories
  (IsFinal arrowEndpoint leftCylinderEndpoint boundaryLastVertex
    simplicialJoinBifunctor simplicialJoinInl simplicialJoinInr
    simplicialJoinInl_naturality simplicialJoinInr_naturality)
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.SheafToposProducts
open HigherToposTheory.CompactGlobalSectionsMate
open HigherToposTheory.ToposSquareCoherence
open HigherToposTheory.SliceClassification
  (IsCartesianHom isCartesianHom_homMk_iff isCartesianHom_of_isIso isIso_arrowHom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.CompactHausdorffProperGlobalSections

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Functoriality of `rTopSimplicialHom` and `sheavesPostcompGM` -/

section RTopFunctoriality

private def rTopInclusionEnriched :
    EnrichedFunctor SSet.{u + 2}
      (ForgetEnrichment SSet.{u + 2} rTopSimplicial.{u})
      (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1}) :=
  rTopSubcategory.{u}.inclusion

private theorem rTopSimplicialHom_ι {A B : SSet.{u + 1}} (φ : GeometricMorphism.{u, u + 1} A B) :
    eHomEquiv SSet.{u + 2} (rTopSimplicialHom φ) ≫
        (rTopSubcategory.{u}.hom (toSmallQuasicategory φ.sourceTopos)
          (toSmallQuasicategory φ.targetTopos)).ι =
      catInfinity.homPointEquiv (toSmallQuasicategory φ.sourceTopos)
        (toSmallQuasicategory φ.targetTopos) φ.pushforward := by
  dsimp only [rTopSimplicialHom]
  rw [Equiv.apply_symm_apply]
  exact Subcomplex.lift_ι _ _

private theorem rTopSimplicialHom_eq_of_pushforward_eq {A B : SSet.{u + 1}}
    {φ ψ : GeometricMorphism.{u, u + 1} A B} (h : φ.pushforward = ψ.pushforward) :
    rTopSimplicialHom φ = rTopSimplicialHom ψ := by
  apply (eHomEquiv SSet.{u + 2}).injective
  apply (cancel_mono (rTopSubcategory.{u}.hom (toSmallQuasicategory φ.sourceTopos)
    (toSmallQuasicategory φ.targetTopos)).ι).1
  rw [rTopSimplicialHom_ι, rTopSimplicialHom_ι, h]

private theorem rTopSimplicialHom_id {A : SSet.{u + 1}} (hA : IsInfinityTopos.{u, u + 1} A) :
    rTopSimplicialHom (identityGeometricMorphism hA) = 𝟙 (rTopSimplicialObj hA) := by
  apply (eHomEquiv SSet.{u + 2}).injective
  apply (cancel_mono (rTopSubcategory.{u}.hom (toSmallQuasicategory hA)
    (toSmallQuasicategory hA)).ι).1
  have hL := rTopSimplicialHom_ι (identityGeometricMorphism hA)
  have hR : eHomEquiv SSet.{u + 2} (𝟙 (rTopSimplicialObj hA)) ≫
      (rTopSubcategory.{u}.hom (toSmallQuasicategory hA) (toSmallQuasicategory hA)).ι =
      eId SSet.{u + 2} (toSmallQuasicategory hA) :=
    rTopSubcategory.{u}.inclusion.map_id (rTopSimplicialObj hA)
  exact hL.trans ((catInfinity.homPointEquiv_id (toSmallQuasicategory hA)).trans hR.symm)

private theorem rTopSimplicialHom_comp {A B C : SSet.{u + 1}}
    (φ : GeometricMorphism.{u, u + 1} A B) (ψ : GeometricMorphism.{u, u + 1} B C) :
    rTopSimplicialHom φ ≫ rTopSimplicialHom ψ = rTopSimplicialHom (φ.comp ψ) := by
  let X := rTopSimplicialObj φ.sourceTopos
  let Y := rTopSimplicialObj φ.targetTopos
  let Z := rTopSimplicialObj ψ.targetTopos
  apply (eHomEquiv SSet.{u + 2}).injective
  apply (cancel_mono (rTopSubcategory.{u}.hom X.val Z.val).ι).1
  have hL : eHomEquiv SSet.{u + 2} (rTopSimplicialHom φ ≫ rTopSimplicialHom ψ) ≫
      (rTopSubcategory.{u}.hom X.val Z.val).ι =
      (λ_ (𝟙_ SSet.{u + 2})).inv ≫
        ((eHomEquiv SSet.{u + 2} (rTopSimplicialHom φ) ≫ (rTopSubcategory.{u}.hom X.val Y.val).ι) ⊗ₘ
         (eHomEquiv SSet.{u + 2} (rTopSimplicialHom ψ) ≫ (rTopSubcategory.{u}.hom Y.val Z.val).ι)) ≫
        eComp SSet.{u + 2} X.val Y.val Z.val := by
    have hc := rTopSubcategory.{u}.comp_ι X.val Y.val Z.val
    calc eHomEquiv SSet.{u + 2} (rTopSimplicialHom φ ≫ rTopSimplicialHom ψ) ≫
            (rTopSubcategory.{u}.hom X.val Z.val).ι
        = (λ_ (𝟙_ SSet.{u + 2})).inv ≫
            (eHomEquiv SSet.{u + 2} (rTopSimplicialHom φ) ⊗ₘ
             eHomEquiv SSet.{u + 2} (rTopSimplicialHom ψ)) ≫
            rTopSubcategory.{u}.comp X.val Y.val Z.val ≫
            (rTopSubcategory.{u}.hom X.val Z.val).ι := by
          rw [eHomEquiv_comp, Category.assoc, Category.assoc]; rfl
      _ = (λ_ (𝟙_ SSet.{u + 2})).inv ≫
            (eHomEquiv SSet.{u + 2} (rTopSimplicialHom φ) ⊗ₘ
             eHomEquiv SSet.{u + 2} (rTopSimplicialHom ψ)) ≫
            ((rTopSubcategory.{u}.hom X.val Y.val).ι ⊗ₘ
             (rTopSubcategory.{u}.hom Y.val Z.val).ι) ≫
            eComp SSet.{u + 2} X.val Y.val Z.val := by
          rw [hc]
      _ = _ := by rw [← tensorHom_comp_tensorHom_assoc]
  have h1 : eHomEquiv SSet.{u + 2} (rTopSimplicialHom φ) ≫ (rTopSubcategory.{u}.hom X.val Y.val).ι =
      catInfinity.homPointEquiv X.val Y.val φ.pushforward := rTopSimplicialHom_ι φ
  have h2 : eHomEquiv SSet.{u + 2} (rTopSimplicialHom ψ) ≫ (rTopSubcategory.{u}.hom Y.val Z.val).ι =
      catInfinity.homPointEquiv Y.val Z.val ψ.pushforward := rTopSimplicialHom_ι ψ
  have h3 : eHomEquiv SSet.{u + 2} (rTopSimplicialHom (φ.comp ψ)) ≫
      (rTopSubcategory.{u}.hom X.val Z.val).ι =
      catInfinity.homPointEquiv X.val Z.val (φ.pushforward ≫ ψ.pushforward) :=
    rTopSimplicialHom_ι (φ.comp ψ)
  rw [hL, h1, h2, h3]
  exact (catInfinity.homPointEquiv_comp (C := X.val) (D := Y.val) (E := Z.val)
    φ.pushforward ψ.pushforward).symm

/-- Postcomposition on sheaves `Shv(X; A) ⟶ Shv(X; B)` packaged as a `GeometricMorphism` for any
geometric morphism `g : A ⟶ B` of ∞-topoi. -/
private def sheavesPostcompGM (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X]
    {A B : SSet.{u + 1}} (g : GeometricMorphism.{u, u + 1} A B) :
    GeometricMorphism.{u, u + 1} (sheavesOfSpace X A : SSet.{u + 1})
      (sheavesOfSpace X B : SSet.{u + 1}) :=
  have := g.sourceTopos.quasicategory_ambient
  have := g.targetTopos.quasicategory_ambient
  let hg : IsGeometricPushforward g.pushforward := ⟨g.inverseImage, g.adjunction, g.leftExact⟩
  let h := isGeometricPushforward_sheavesPostcomp X g.sourceTopos g.targetTopos hg
  ⟨isInfinityTopos_sheavesOfSpace_with_topos X g.sourceTopos,
    isInfinityTopos_sheavesOfSpace_with_topos X g.targetTopos,
    sheavesPostcomp X g.pushforward ⟨hg.choose, hg.choose_spec.1⟩,
    h.choose, h.choose_spec.1, h.choose_spec.2⟩

private theorem sheavesPostcompGM_pushforward_ι (X : Type (u + 1)) [TopologicalSpace X]
    [Small.{u} X] {A B : SSet.{u + 1}} (g : GeometricMorphism.{u, u + 1} A B) :
    (sheavesPostcompGM X g).pushforward ≫ (sheavesOfSpace X B).ι =
      (sheavesOfSpace X A).ι ≫ (ihom (nerve (Opens X)ᵒᵖ)).map g.pushforward := by
  have := g.sourceTopos.quasicategory_ambient
  have := g.targetTopos.quasicategory_ambient
  dsimp only [sheavesPostcompGM]
  exact sheavesPostcomp_ι X g.pushforward _

private theorem sheavesPostcompGM_pushforward_eq_sheavesPostcompose
    (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X]
    {A B : SSet.{u + 1}} (g : GeometricMorphism.{u, u + 1} A B) :
    (sheavesPostcompGM X g).pushforward = sheavesPostcompose X g.adjunction := by
  apply (cancel_mono (sheavesOfSpace X B).ι).1
  rw [sheavesPostcompGM_pushforward_ι]
  dsimp only [sheavesPostcompose]
  exact (fullSubcategoryPostcompose_ι _ _).symm

private theorem sheavesPostcompGM_pushforward_eq_spaces
    (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X]
    {A : SSet.{u + 1}} (π : GeometricMorphism.{u, u + 1} A spaces.{u}) :
    (sheavesPostcompGM X π).pushforward =
      (sheavesPostcompGeometricMorphism X π.sourceTopos
        ⟨π.inverseImage, π.adjunction, π.leftExact⟩).pushforward := by
  apply (cancel_mono (sheavesOfSpace X spaces.{u}).ι).1
  have := π.sourceTopos.quasicategory_ambient
  rw [sheavesPostcompGM_pushforward_ι]
  dsimp only [sheavesPostcompGeometricMorphism]
  exact (sheavesPostcomp_ι X π.pushforward _).symm

private theorem sheavesPostcompGM_comp_pushforward
    (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X]
    {A B C : SSet.{u + 1}} (f : GeometricMorphism.{u, u + 1} A B)
    (g : GeometricMorphism.{u, u + 1} B C) :
    (sheavesPostcompGM X f).pushforward ≫ (sheavesPostcompGM X g).pushforward =
      (sheavesPostcompGM X (f.comp g)).pushforward := by
  apply (cancel_mono (sheavesOfSpace X C).ι).1
  rw [Category.assoc, sheavesPostcompGM_pushforward_ι, ← Category.assoc,
    sheavesPostcompGM_pushforward_ι, Category.assoc, ← Functor.map_comp,
    sheavesPostcompGM_pushforward_ι]
  rfl

private theorem sheavesPostcompGM_globalSections_comm
    (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X]
    {A B : SSet.{u + 1}} (g : GeometricMorphism.{u, u + 1} A B) :
    (sheavesPostcompGM X g).pushforward ≫
        (sheafGlobalSectionsGeometricMorphism X g.targetTopos).pushforward =
      (sheafGlobalSectionsGeometricMorphism X g.sourceTopos).pushforward ≫ g.pushforward := by
  rw [sheavesPostcompGM_pushforward_eq_sheavesPostcompose]
  exact sheavesPostcompose_globalSections g.adjunction

end RTopFunctoriality

/-! ### Section 2: The Canonical `3 × 2` Cartesian Rectangle `R_can` -/

section CanonicalRectangle

/-- Thin poset indexing the `3 × 2` rectangle `Δ[2] ⊗ Δ[1]`. -/
private abbrev RectPoset : Type (u + 2) := ULift.{u + 2} (Fin 3 × Fin 2)

private instance : Preorder RectPoset.{u} where
  le x y := x.down.1 ≤ y.down.1 ∧ x.down.2 ≤ y.down.2
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h1 h2 := ⟨le_trans h1.1 h2.1, le_trans h1.2 h2.2⟩

private abbrev rectPt (a : Fin 3) (b : Fin 2) : RectPoset.{u} := ULift.up (a, b)

private abbrev rectHom {a₁ a₂ : Fin 3} {b₁ b₂ : Fin 2} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    rectPt.{u} a₁ b₁ ⟶ rectPt.{u} a₂ b₂ :=
  homOfLE (show rectPt.{u} a₁ b₁ ≤ rectPt.{u} a₂ b₂ from ⟨ha, hb⟩)

/-- Two simplicial maps into the nerve of a thin category are equal iff they agree on 0-simplices. -/
private theorem hom_nerve_ext_of_thin {C : Type (u + 2)} [SmallCategory C]
    [Quiver.IsThin C] {K : SSet.{u + 2}} {φ ψ : K ⟶ nerve C}
    (h0 : ∀ x : K _⦋0⦌, φ.app (op ⦋0⦌) x = ψ.app (op ⦋0⦌) x) : φ = ψ := by
  apply NatTrans.ext
  funext ⟨n⟩
  apply ConcreteCategory.hom_ext
  intro s
  refine CategoryTheory.Functor.ext ?_ ?_
  · intro k
    have hL := congrArg (fun c : ComposableArrows C 0 ↦ c.obj 0)
      (NatTrans.naturality_apply φ (SimplexCategory.const ⦋0⦌ n k).op s)
    have hR := congrArg (fun c : ComposableArrows C 0 ↦ c.obj 0)
      (NatTrans.naturality_apply ψ (SimplexCategory.const ⦋0⦌ n k).op s)
    exact hL.symm.trans ((congrArg (fun c : ComposableArrows C 0 ↦ c.obj 0) (h0 _)).trans hR)
  · intro _ _ _; exact Subsingleton.elim _ _

/-- The canonical shape map `Δ[2] ⊗ Δ[1] ⟶ nerve RectPoset.{u}`. -/
private def rectShapeMap : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ nerve RectPoset.{u} where
  app n := ↾fun p ↦
    { obj := fun t ↦ rectPt (stdSimplex.asOrderHom p.1 t) (stdSimplex.asOrderHom p.2 t)
      map := fun {t₁ t₂} h ↦ rectHom
        ((stdSimplex.asOrderHom p.1).monotone (leOfHom h))
        ((stdSimplex.asOrderHom p.2).monotone (leOfHom h))
      map_id := fun _ ↦ Subsingleton.elim _ _
      map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro p
    exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)

private def rectTopos (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X]
    {𝒴'' 𝒴' : SSet.{u + 1}} (a : Fin 3) (b : Fin 2) : SSet.{u + 1} :=
  match a, b with
  | 0, 0 => (sheavesOfSpace X 𝒴'' : SSet.{u + 1})
  | 1, 0 => (sheavesOfSpace X 𝒴' : SSet.{u + 1})
  | 2, 0 => (sheavesOfSpace X spaces.{u} : SSet.{u + 1})
  | 0, 1 => 𝒴''
  | 1, 1 => 𝒴'
  | 2, 1 => spaces.{u}

private theorem rectTopos_isInfinityTopos (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X]
    {𝒴'' 𝒴' : SSet.{u + 1}} (f : GeometricMorphism.{u, u + 1} 𝒴'' 𝒴')
    (a : Fin 3) (b : Fin 2) :
    IsInfinityTopos.{u, u + 1} (rectTopos X (𝒴'' := 𝒴'') (𝒴' := 𝒴') a b) :=
  match a, b with
  | 0, 0 => isInfinityTopos_sheavesOfSpace_with_topos X f.sourceTopos
  | 1, 0 => isInfinityTopos_sheavesOfSpace_with_topos X f.targetTopos
  | 2, 0 => isInfinityTopos_sheavesOfSpace_with_topos X isInfinityTopos_spaces.{u}
  | 0, 1 => f.sourceTopos
  | 1, 1 => f.targetTopos
  | 2, 1 => isInfinityTopos_spaces.{u}

private def rectDiagramGM (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X]
    {𝒴'' 𝒴' : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} 𝒴'' 𝒴')
    (π' : GeometricMorphism.{u, u + 1} 𝒴' spaces.{u})
    (a₁ a₂ : Fin 3) (b₁ b₂ : Fin 2) (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    GeometricMorphism.{u, u + 1} (rectTopos X (𝒴'' := 𝒴'') (𝒴' := 𝒴') a₁ b₁)
      (rectTopos X (𝒴'' := 𝒴'') (𝒴' := 𝒴') a₂ b₂) :=
  match a₁, a₂, b₁, b₂, ha, hb with
  | 0, 0, 0, 0, _, _ => identityGeometricMorphism (rectTopos_isInfinityTopos X f 0 0)
  | 1, 1, 0, 0, _, _ => identityGeometricMorphism (rectTopos_isInfinityTopos X f 1 0)
  | 2, 2, 0, 0, _, _ => identityGeometricMorphism (rectTopos_isInfinityTopos X f 2 0)
  | 0, 0, 1, 1, _, _ => identityGeometricMorphism (rectTopos_isInfinityTopos X f 0 1)
  | 1, 1, 1, 1, _, _ => identityGeometricMorphism (rectTopos_isInfinityTopos X f 1 1)
  | 2, 2, 1, 1, _, _ => identityGeometricMorphism (rectTopos_isInfinityTopos X f 2 1)
  | 0, 1, 0, 0, _, _ => sheavesPostcompGM X f
  | 1, 2, 0, 0, _, _ => sheavesPostcompGM X π'
  | 0, 2, 0, 0, _, _ => sheavesPostcompGM X (f.comp π')
  | 0, 1, 1, 1, _, _ => f
  | 1, 2, 1, 1, _, _ => π'
  | 0, 2, 1, 1, _, _ => f.comp π'
  | 0, 0, 0, 1, _, _ => sheafGlobalSectionsGeometricMorphism X f.sourceTopos
  | 1, 1, 0, 1, _, _ => sheafGlobalSectionsGeometricMorphism X f.targetTopos
  | 2, 2, 0, 1, _, _ => sheafGlobalSectionsGeometricMorphism X isInfinityTopos_spaces.{u}
  | 0, 1, 0, 1, _, _ => (sheavesPostcompGM X f).comp (sheafGlobalSectionsGeometricMorphism X f.targetTopos)
  | 1, 2, 0, 1, _, _ => (sheavesPostcompGM X π').comp
      (sheafGlobalSectionsGeometricMorphism X isInfinityTopos_spaces.{u})
  | 0, 2, 0, 1, _, _ => (sheavesPostcompGM X (f.comp π')).comp
      (sheafGlobalSectionsGeometricMorphism X isInfinityTopos_spaces.{u})

private theorem rectDiagramGM_comp_pushforward (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X]
    {𝒴'' 𝒴' : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} 𝒴'' 𝒴')
    (π' : GeometricMorphism.{u, u + 1} 𝒴' spaces.{u})
    (a₁ a₂ a₃ : Fin 3) (b₁ b₂ b₃ : Fin 2)
    (ha₁ : a₁ ≤ a₂) (ha₂ : a₂ ≤ a₃) (hb₁ : b₁ ≤ b₂) (hb₂ : b₂ ≤ b₃) :
    (rectDiagramGM X f π' a₁ a₂ b₁ b₂ ha₁ hb₁).pushforward ≫
        (rectDiagramGM X f π' a₂ a₃ b₂ b₃ ha₂ hb₂).pushforward =
      (rectDiagramGM X f π' a₁ a₃ b₁ b₃ (le_trans ha₁ ha₂) (le_trans hb₁ hb₂)).pushforward := by
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases a₃ <;>
    fin_cases b₁ <;> fin_cases b₂ <;> fin_cases b₃ <;>
    (try exact absurd ha₁ (by decide)) <;>
    (try exact absurd ha₂ (by decide)) <;>
    (try exact absurd hb₁ (by decide)) <;>
    (try exact absurd hb₂ (by decide)) <;>
    dsimp only [rectDiagramGM, identityGeometricMorphism_pushforward, GeometricMorphism.comp] <;>
    (try simp only [Category.id_comp, Category.comp_id])
  · exact (sheavesPostcompGM_globalSections_comm X f).symm
  · exact (sheavesPostcompGM_globalSections_comm X (f.comp π')).symm
  · exact sheavesPostcompGM_comp_pushforward X f π'
  · rw [← Category.assoc, sheavesPostcompGM_comp_pushforward X f π']; rfl
  · rw [Category.assoc, ← sheavesPostcompGM_globalSections_comm X π', ← Category.assoc,
      sheavesPostcompGM_comp_pushforward X f π']; rfl
  · exact (sheavesPostcompGM_globalSections_comm X π').symm

/-- The strict `3 × 2` diagram in `ForgetEnrichment SSet.{u + 2} rTopSimplicial.{u}` associated
to `X`, `f : 𝒴'' ⟶ 𝒴'`, and `π' : 𝒴' ⟶ 𝒮`. -/
private def rectDiagram (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X]
    {𝒴'' 𝒴' : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} 𝒴'' 𝒴')
    (π' : GeometricMorphism.{u, u + 1} 𝒴' spaces.{u}) :
    RectPoset.{u} ⥤ ForgetEnrichment SSet.{u + 2} rTopSimplicial.{u} where
  obj x := rTopSimplicialObj (rectTopos_isInfinityTopos X f x.down.1 x.down.2)
  map {x y} h :=
    rTopSimplicialHom (rectDiagramGM X f π' x.down.1 y.down.1 x.down.2 y.down.2 (leOfHom h).1 (leOfHom h).2)
  map_id := by
    rintro ⟨⟨a, b⟩⟩
    fin_cases a <;> fin_cases b <;> exact rTopSimplicialHom_id _
  map_comp := by
    rintro ⟨⟨a₁, b₁⟩⟩ ⟨⟨a₂, b₂⟩⟩ ⟨⟨a₃, b₃⟩⟩ h₁ h₂
    exact (rTopSimplicialHom_eq_of_pushforward_eq
      (rectDiagramGM_comp_pushforward X f π' a₁ a₂ a₃ b₁ b₂ b₃
        (leOfHom h₁).1 (leOfHom h₂).1 (leOfHom h₁).2 (leOfHom h₂).2).symm).trans
      (rTopSimplicialHom_comp _ _).symm

/-- The canonical Cartesian rectangle `R_can : Δ[2] ⊗ Δ[1] ⟶ rTop.{u}` associated to
`X`, `f : 𝒴'' ⟶ 𝒴'`, and `π' : 𝒴' ⟶ 𝒮`. -/
private def canonicalSheafRectangle (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X]
    {𝒴'' 𝒴' : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} 𝒴'' 𝒴')
    (π' : GeometricMorphism.{u, u + 1} 𝒴' spaces.{u}) :
    (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u} :=
  rectShapeMap ≫
    nerveMap (rectDiagram X f π') ≫
    ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} rTopSimplicial.{u}) ≫
    rTopNerveIso.{u}.hom

private theorem nerveMap_comp_eq {C₁ C₂ C₃ : Type (u + 2)}
    [SmallCategory C₁] [SmallCategory C₂] [SmallCategory C₃]
    (F : C₁ ⥤ C₂) (G : C₂ ⥤ C₃) :
    nerveMap F ≫ nerveMap G = nerveMap (F ⋙ G) := by
  ext n c; rfl

private theorem canonicalSheafRectangle_ι (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X]
    {𝒴'' 𝒴' : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} 𝒴'' 𝒴')
    (π' : GeometricMorphism.{u, u + 1} 𝒴' spaces.{u}) :
    canonicalSheafRectangle X f π' ≫ rTop.{u}.ι =
      rectShapeMap ≫
        nerveMap (rectDiagram X f π' ⋙ underlyingFunctor rTopInclusionEnriched.{u}) ≫
        ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1}) := by
  have hNat :
      ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} rTopSimplicial.{u}) ≫
          simplicialNerveFunctor.map rTopSubcategory.{u}.inclusion =
        nerveMap (underlyingFunctor rTopInclusionEnriched.{u}) ≫
          ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1}) :=
    ordinaryToSimplicialNerve_comp_map rTopInclusionEnriched.{u}
  calc canonicalSheafRectangle X f π' ≫ rTop.{u}.ι
      = rectShapeMap ≫ nerveMap (rectDiagram X f π') ≫
          ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} rTopSimplicial.{u}) ≫
          (rTopNerveIso.{u}.hom ≫ rTop.{u}.ι) := by
        simp only [canonicalSheafRectangle, Category.assoc]
    _ = rectShapeMap ≫ nerveMap (rectDiagram X f π') ≫
          (ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} rTopSimplicial.{u}) ≫
            simplicialNerveFunctor.map rTopSubcategory.{u}.inclusion) := by
        rw [rTopNerveIso_hom_ι]
    _ = rectShapeMap ≫
          (nerveMap (rectDiagram X f π') ≫
            nerveMap (underlyingFunctor rTopInclusionEnriched.{u})) ≫
          ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1}) := by
        rw [hNat, Category.assoc]
    _ = rectShapeMap ≫
          nerveMap (rectDiagram X f π' ⋙ underlyingFunctor rTopInclusionEnriched.{u}) ≫
          ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1}) := by
        rw [nerveMap_comp_eq]

/-- Helper evaluating a single arrow of `rectShapeMap` under `canonicalSheafRectangle`. -/
private theorem canonicalSheafRectangle_edge_eq_geometricMorphismEdge
    (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X]
    {𝒴'' 𝒴' A B : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} 𝒴'' 𝒴')
    (π' : GeometricMorphism.{u, u + 1} 𝒴' spaces.{u})
    (s : (Δ[1] : SSet.{u + 2}) ⟶ (Δ[2] : SSet.{u + 2}) ⊗ Δ[1])
    {a₁ a₂ : Fin 3} {b₁ b₂ : Fin 2} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂)
    (φ : GeometricMorphism.{u, u + 1} A B)
    (hs : SSet.yonedaEquiv (s ≫ rectShapeMap) = ComposableArrows.mk₁ (rectHom ha hb))
    (hsrc : (rectDiagram X f π').obj (rectPt a₁ b₁) = rTopSimplicialObj φ.sourceTopos)
    (htgt : (rectDiagram X f π').obj (rectPt a₂ b₂) = rTopSimplicialObj φ.targetTopos)
    (hmap : (rectDiagram X f π').map (rectHom ha hb) =
      eqToHom hsrc ≫ rTopSimplicialHom φ ≫ eqToHom htgt.symm) :
    s ≫ canonicalSheafRectangle X f π' = geometricMorphismEdge φ := by
  apply (cancel_mono rTop.{u}.ι).1
  rw [Category.assoc, canonicalSheafRectangle_ι, ← Category.assoc s,
    geometricMorphismEdge_ι]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, hs]
  let F := rectDiagram X f π' ⋙ underlyingFunctor rTopInclusionEnriched.{u}
  have hFobj₁ : F.obj (rectPt a₁ b₁) = toSmallQuasicategory φ.sourceTopos :=
    congrArg Subtype.val hsrc
  have hFobj₂ : F.obj (rectPt a₂ b₂) = toSmallQuasicategory φ.targetTopos :=
    congrArg Subtype.val htgt
  let k : (F.obj (rectPt a₁ b₁)).1 ⟶ (F.obj (rectPt a₂ b₂)).1 :=
    eqToHom (congrArg Subtype.val hFobj₁) ≫ φ.pushforward ≫
      eqToHom (congrArg Subtype.val hFobj₂).symm
  have hk : F.map (rectHom ha hb) =
      (eHomEquiv SSet.{u + 2}).symm (catInfinity.homPointEquiv _ _ k) := by
    have hgen : ∀ {X₁ X₂ : ForgetEnrichment SSet.{u + 2} rTopSimplicial.{u}}
        (hx₁ : X₁ = rTopSimplicialObj φ.sourceTopos)
        (hx₂ : X₂ = rTopSimplicialObj φ.targetTopos),
        (underlyingFunctor rTopInclusionEnriched.{u}).map
          (eqToHom hx₁ ≫ rTopSimplicialHom φ ≫ eqToHom hx₂.symm) =
        (eHomEquiv SSet.{u + 2}).symm
          (catInfinity.homPointEquiv X₁.val X₂.val
            (eqToHom (congrArg (fun Z ↦ Z.val.1) hx₁) ≫ φ.pushforward ≫
              eqToHom (congrArg (fun Z ↦ Z.val.1) hx₂).symm)) := by
      rintro X₁ X₂ rfl rfl
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      apply (eHomEquiv SSet.{u + 2}).injective
      rw [Equiv.apply_symm_apply]
      exact rTopSimplicialHom_ι φ
    change (underlyingFunctor rTopInclusionEnriched.{u}).map
      ((rectDiagram X f π').map (rectHom ha hb)) = _
    rw [hmap]
    exact hgen hsrc htgt
  have hedge := ordinaryToSimplicialNerve_catInfinity_edge F (rectHom ha hb) k hk
  dsimp only at hedge
  have hgen2 : ∀ {C₁ C₂ : SmallQuasicategory.{u + 1}}
      (hc₁ : C₁ = toSmallQuasicategory φ.sourceTopos)
      (hc₂ : C₂ = toSmallQuasicategory φ.targetTopos),
      SSet.yonedaEquiv ((catInfinity.edgeEquiv C₁ C₂).symm
        (eqToHom (congrArg Subtype.val hc₁) ≫ φ.pushforward ≫
          eqToHom (congrArg Subtype.val hc₂).symm)).val =
      SSet.yonedaEquiv ((catInfinity.edgeEquiv (toSmallQuasicategory φ.sourceTopos)
        (toSmallQuasicategory φ.targetTopos)).symm φ.pushforward).val := by
    rintro C₁ C₂ rfl rfl
    simp
  exact hedge.trans (hgen2 hFobj₁ hFobj₂)

private theorem canonicalSheafRectangle_left_bottom
    (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X]
    {𝒴'' 𝒴' : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} 𝒴'' 𝒴')
    (π' : GeometricMorphism.{u, u + 1} 𝒴' spaces.{u}) :
    squareBottomEdge (leftSquareInclusion ≫ canonicalSheafRectangle X f π') =
      geometricMorphismEdge f := by
  rw [squareBottomEdge, ← Category.assoc]
  refine canonicalSheafRectangle_edge_eq_geometricMorphismEdge X f π'
    (SSet.ι₁ ≫ leftSquareInclusion) (a₁ := 0) (a₂ := 1) (b₁ := 1) (b₂ := 1)
    (by decide) (by decide) f ?_ rfl rfl (by simp [rectDiagram, rectDiagramGM])
  refine CategoryTheory.Functor.ext ?_ (fun _ _ _ ↦ Subsingleton.elim _ _)
  intro k; fin_cases k <;> rfl

private theorem canonicalSheafRectangle_rightEdge
    (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X]
    {𝒴'' 𝒴' : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} 𝒴'' 𝒴')
    (π' : GeometricMorphism.{u, u + 1} 𝒴' spaces.{u}) :
    rectangleRightEdge (canonicalSheafRectangle X f π') =
      geometricMorphismEdge (sheafGlobalSectionsGeometricMorphism X isInfinityTopos_spaces.{u}) := by
  rw [rectangleRightEdge, squareRightEdge, ← Category.assoc]
  refine canonicalSheafRectangle_edge_eq_geometricMorphismEdge X f π'
    (leftCylinderEndpoint 1 Δ[1] ≫ rightSquareInclusion) (a₁ := 2) (a₂ := 2) (b₁ := 0) (b₂ := 1)
    (by decide) (by decide) (sheafGlobalSectionsGeometricMorphism X isInfinityTopos_spaces.{u})
    ?_ rfl rfl (by simp [rectDiagram, rectDiagramGM])
  refine CategoryTheory.Functor.ext ?_ (fun _ _ _ ↦ Subsingleton.elim _ _)
  intro k; fin_cases k <;> rfl

/-- The left square of `canonicalSheafRectangle` is left adjointable when the strictly commuting
square of global sections along `f_*` is left adjointable (for instance, when `X` is compact
Hausdorff). -/
private theorem isLeftAdjointableToposSquare_canonicalSheafRectangle_left
    (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X]
    {𝒴'' 𝒴' : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} 𝒴'' 𝒴')
    (π' : GeometricMorphism.{u, u + 1} 𝒴' spaces.{u})
    (hMain : IsLeftAdjointableSquare (strictSquareIso
      (sheavesPostcompose_globalSections (X := X) f.adjunction))) :
    IsLeftAdjointableToposSquare (leftSquareInclusion ≫ canonicalSheafRectangle X f π') := by
  let σ := leftSquareInclusion ≫ canonicalSheafRectangle X f π'
  have hOrd : ∃ g : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶
      nerve (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1}),
      g ≫ ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1}) =
        σ ≫ rTop.{u}.ι := by
    refine ⟨leftSquareInclusion ≫ rectShapeMap ≫
      nerveMap (rectDiagram X f π' ⋙ underlyingFunctor rTopInclusionEnriched.{u}), ?_⟩
    rw [Category.assoc, Category.assoc, Category.assoc, ← canonicalSheafRectangle_ι]
  obtain ⟨w, hw⟩ := toposSquareIso_of_ordinary σ hOrd
  unfold IsLeftAdjointableToposSquare
  rw [hw]
  have hTop : squareTopEdge σ = geometricMorphismEdge (sheavesPostcompGM X f) := by
    rw [squareTopEdge, ← Category.assoc]
    refine canonicalSheafRectangle_edge_eq_geometricMorphismEdge X f π'
      (SSet.ι₀ ≫ leftSquareInclusion) (a₁ := 0) (a₂ := 1) (b₁ := 0) (b₂ := 0)
      (by decide) (by decide) (sheavesPostcompGM X f) ?_ rfl rfl (by simp [rectDiagram, rectDiagramGM])
    refine CategoryTheory.Functor.ext ?_ (fun _ _ _ ↦ Subsingleton.elim _ _)
    intro k; fin_cases k <;> rfl
  have hBot : squareBottomEdge σ = geometricMorphismEdge f :=
    canonicalSheafRectangle_left_bottom X f π'
  have hLeft : squareLeftEdge σ =
      geometricMorphismEdge (sheafGlobalSectionsGeometricMorphism X f.sourceTopos) := by
    rw [squareLeftEdge, ← Category.assoc]
    refine canonicalSheafRectangle_edge_eq_geometricMorphismEdge X f π'
      (leftCylinderEndpoint 0 Δ[1] ≫ leftSquareInclusion) (a₁ := 0) (a₂ := 0) (b₁ := 0) (b₂ := 1)
      (by decide) (by decide) (sheafGlobalSectionsGeometricMorphism X f.sourceTopos)
      ?_ rfl rfl (by simp [rectDiagram, rectDiagramGM])
    refine CategoryTheory.Functor.ext ?_ (fun _ _ _ ↦ Subsingleton.elim _ _)
    intro k; fin_cases k <;> rfl
  have hRight : squareRightEdge σ =
      geometricMorphismEdge (sheafGlobalSectionsGeometricMorphism X f.targetTopos) := by
    rw [squareRightEdge, ← Category.assoc]
    refine canonicalSheafRectangle_edge_eq_geometricMorphismEdge X f π'
      (leftCylinderEndpoint 1 Δ[1] ≫ leftSquareInclusion) (a₁ := 1) (a₂ := 1) (b₁ := 0) (b₂ := 1)
      (by decide) (by decide) (sheafGlobalSectionsGeometricMorphism X f.targetTopos)
      ?_ rfl rfl (by simp [rectDiagram, rectDiagramGM])
    refine CategoryTheory.Functor.ext ?_ (fun _ _ _ ↦ Subsingleton.elim _ _)
    intro k; fin_cases k <;> rfl
  have hEqChain : ∀ {A₁ A₂ A₃ B₁ B₂ B₃ : SSet.{u + 1}}
      (e₁ : A₁ = A₂) (e₂ : A₂ = A₃) (f₁ : B₃ = B₂) (f₂ : B₂ = B₁) (g : A₃ ⟶ B₃),
      eqToHom e₁ ≫ (eqToHom e₂ ≫ g ≫ eqToHom f₁) ≫ eqToHom f₂ =
        eqToHom (e₁.trans e₂) ≫ g ≫ eqToHom (f₁.trans f₂) := by
    rintro _ _ _ _ _ _ rfl rfl rfl rfl _; simp
  have hSide : ∀ {A B : SSet.{u + 1}} (e : (Δ[1] : SSet.{u + 2}) ⟶ rTop.{u})
      (φ : GeometricMorphism.{u, u + 1} A B) (he : e = geometricMorphismEdge φ)
      {v₀ v₁ : (largeCatInfinity.{u}) _⦋0⦌}
      (h₀ : catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 1 (SSet.yonedaEquiv (e ≫ rTop.{u}.ι))) =
        catInfinity.vertexEquiv.{u + 1} v₀)
      (h₁ : catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 0 (SSet.yonedaEquiv (e ≫ rTop.{u}.ι))) =
        catInfinity.vertexEquiv.{u + 1} v₁),
      ∃ (e₀ : vertexCarrier v₀ = A) (e₁ : vertexCarrier v₁ = B),
        eqToHom (congrArg Subtype.val h₀).symm ≫
          edgeFunctor (SSet.yonedaEquiv (e ≫ rTop.{u}.ι)) ≫
          eqToHom (congrArg Subtype.val h₁) =
        eqToHom e₀ ≫ φ.pushforward ≫ eqToHom e₁.symm := by
    rintro A B e φ rfl v₀ v₁ h₀ h₁
    obtain ⟨hs, ht, hfun⟩ := edgeFunctor_geometricMorphismEdge φ
    refine ⟨congrArg Subtype.val (h₀.symm.trans hs), congrArg Subtype.val (h₁.symm.trans ht), ?_⟩
    rw [hfun]
    exact hEqChain (congrArg Subtype.val h₀).symm (congrArg Subtype.val hs)
      (congrArg Subtype.val ht).symm (congrArg Subtype.val h₁) φ.pushforward
  obtain ⟨h00, h10, hTopEq⟩ := hSide (squareTopEdge σ) (sheavesPostcompGM X f) hTop
    (squareTopEdge_src σ) (squareTopEdge_tgt σ)
  obtain ⟨h01, h11, hBotEq⟩ := hSide (squareBottomEdge σ) f hBot
    (squareBottomEdge_src σ) (squareBottomEdge_tgt σ)
  obtain ⟨h00', h01', hLeftEq⟩ := hSide (squareLeftEdge σ)
    (sheafGlobalSectionsGeometricMorphism X f.sourceTopos) hLeft
    (squareLeftEdge_src σ) (squareLeftEdge_tgt σ)
  obtain ⟨h10', h11', hRightEq⟩ := hSide (squareRightEdge σ)
    (sheafGlobalSectionsGeometricMorphism X f.targetTopos) hRight
    (squareRightEdge_src σ) (squareRightEdge_tgt σ)
  have hTransport : ∀ {A' B' A B A₀' B₀' A₀ B₀ : SSet.{u + 1}}
      (eA' : A' = A₀') (eB' : B' = B₀') (eA : A = A₀) (eB : B = B₀)
      {q' : A' ⟶ B'} {p' : A' ⟶ A} {p : B' ⟶ B} {q : A ⟶ B}
      {q'₀ : A₀' ⟶ B₀'} {p'₀ : A₀' ⟶ A₀} {p₀ : B₀' ⟶ B₀} {q₀ : A₀ ⟶ B₀}
      (hq' : q' = eqToHom eA' ≫ q'₀ ≫ eqToHom eB'.symm)
      (hp' : p' = eqToHom eA' ≫ p'₀ ≫ eqToHom eA.symm)
      (hp : p = eqToHom eB' ≫ p₀ ≫ eqToHom eB.symm)
      (hq : q = eqToHom eA ≫ q₀ ≫ eqToHom eB.symm)
      (w₁ : q' ≫ p = p' ≫ q) (w₀ : q'₀ ≫ p₀ = p'₀ ≫ q₀),
      IsLeftAdjointableSquare (strictSquareIso w₀) →
      IsLeftAdjointableSquare (strictSquareIso w₁) := by
    rintro A' B' A B A₀' B₀' A₀ B₀ rfl rfl rfl rfl q' p' p q q'₀ p'₀ p₀ q₀ hq' hp' hp hq w₁ w₀ h
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hq' hp' hp hq
    subst hq' hp' hp hq
    exact h
  exact hTransport h00 h10 h01 h11
    (by
      rw [← sheavesPostcompGM_pushforward_eq_sheavesPostcompose X f]
      exact hTopEq)
    hLeftEq hRightEq hBotEq w (sheavesPostcompose_globalSections f.adjunction) hMain

private theorem stdSimplex_zero_eq {q : SimplexCategory} (x y : (Δ[0] : SSet.{u + 2}).obj (op q)) :
    x = y :=
  stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun k ↦ Fin.ext (by
      have h0 : (⦋0⦌ : SimplexCategory).len = 0 := rfl
      have hx := ((stdSimplex.objEquiv x).toOrderHom k).isLt
      have hy := ((stdSimplex.objEquiv y).toOrderHom k).isLt
      omega))))

/-- The vertex of `nerve RTopBinaryIndex.{u}` corresponding to `b : Bool`, typed directly as a
`0`-simplex of `nerve RTopBinaryIndex.{u}`. -/
private abbrev rTopBoolV (b : Bool) : (nerve RTopBinaryIndex.{u} : SSet.{u + 2}) _⦋0⦌ :=
  nerveEquiv.symm (Discrete.mk (ULift.up b))

/-- Swapped equivalence `twoDiscrete.{u + 2} ≅ nerve RTopBinaryIndex.{u}` sending `inl ↦ true`
(`Shv(X)`) and `inr ↦ false` (`𝒳`), matching `productSpanOfSquare`. -/
private def twoDiscreteIsoNerveBoolSwapped :
    twoDiscrete.{u + 2} ≅ nerve RTopBinaryIndex.{u} where
  hom := coprod.desc (SSet.const (rTopBoolV true)) (SSet.const (rTopBoolV false))
  inv :=
    { app := fun q ↦ ↾fun c ↦
        match (c.obj 0).as.down with
        | true => (coprod.inl : (Δ[0] : SSet.{u + 2}) ⟶ twoDiscrete.{u + 2}).app q
            (stdSimplex.objEquiv.symm (SimplexCategory.const q.unop ⦋0⦌ 0))
        | false => (coprod.inr : (Δ[0] : SSet.{u + 2}) ⟶ twoDiscrete.{u + 2}).app q
            (stdSimplex.objEquiv.symm (SimplexCategory.const q.unop ⦋0⦌ 0))
      naturality := fun q₁ q₂ α ↦ by
        ext c
        have hobj : (((nerve RTopBinaryIndex.{u}).map α c).obj 0).as.down = (c.obj 0).as.down := by
          have h := Discrete.eq_of_hom (c.map (homOfLE (Fin.zero_le (α.unop.toOrderHom 0))))
          exact congrArg ULift.down h.symm
        change (match (((nerve RTopBinaryIndex.{u}).map α c).obj 0).as.down with
          | true => (coprod.inl : (Δ[0] : SSet.{u + 2}) ⟶ twoDiscrete.{u + 2}).app q₂
              (stdSimplex.objEquiv.symm (SimplexCategory.const q₂.unop ⦋0⦌ 0))
          | false => (coprod.inr : (Δ[0] : SSet.{u + 2}) ⟶ twoDiscrete.{u + 2}).app q₂
              (stdSimplex.objEquiv.symm (SimplexCategory.const q₂.unop ⦋0⦌ 0))) =
          twoDiscrete.{u + 2}.map α (match (c.obj 0).as.down with
          | true => (coprod.inl : (Δ[0] : SSet.{u + 2}) ⟶ twoDiscrete.{u + 2}).app q₁
              (stdSimplex.objEquiv.symm (SimplexCategory.const q₁.unop ⦋0⦌ 0))
          | false => (coprod.inr : (Δ[0] : SSet.{u + 2}) ⟶ twoDiscrete.{u + 2}).app q₁
              (stdSimplex.objEquiv.symm (SimplexCategory.const q₁.unop ⦋0⦌ 0)))
        rw [hobj]
        cases (c.obj 0).as.down with
        | true =>
          dsimp only
          rw [← NatTrans.naturality_apply (coprod.inl : (Δ[0] : SSet.{u + 2}) ⟶ twoDiscrete.{u + 2})]
          exact congrArg _ (stdSimplex_zero_eq _ _)
        | false =>
          dsimp only
          rw [← NatTrans.naturality_apply (coprod.inr : (Δ[0] : SSet.{u + 2}) ⟶ twoDiscrete.{u + 2})]
          exact congrArg _ (stdSimplex_zero_eq _ _) }
  hom_inv_id := by
    apply coprod.hom_ext
    · rw [Category.comp_id, coprod.inl_desc_assoc]
      ext q x
      change (coprod.inl : (Δ[0] : SSet.{u + 2}) ⟶ twoDiscrete.{u + 2}).app q _ =
        (coprod.inl : (Δ[0] : SSet.{u + 2}) ⟶ twoDiscrete.{u + 2}).app q x
      exact congrArg _ (stdSimplex_zero_eq _ _)
    · rw [Category.comp_id, coprod.inr_desc_assoc]
      ext q x
      change (coprod.inr : (Δ[0] : SSet.{u + 2}) ⟶ twoDiscrete.{u + 2}).app q _ =
        (coprod.inr : (Δ[0] : SSet.{u + 2}) ⟶ twoDiscrete.{u + 2}).app q x
      exact congrArg _ (stdSimplex_zero_eq _ _)
  inv_hom_id := by
    apply NatTrans.ext
    funext q
    apply ConcreteCategory.hom_ext
    intro (c : ComposableArrows RTopBinaryIndex.{u} q.unop.len)
    refine CategoryTheory.Functor.ext ?_ ?_
    · intro k
      have hk : c.obj k = c.obj 0 :=
        Discrete.ext (Discrete.eq_of_hom (c.map (homOfLE (Fin.zero_le k)))).symm
      change ((coprod.desc (SSet.const (rTopBoolV true)) (SSet.const (rTopBoolV false))).app q
        (match (c.obj 0).as.down with
          | true => (coprod.inl : (Δ[0] : SSet.{u + 2}) ⟶ twoDiscrete.{u + 2}).app q
              (stdSimplex.objEquiv.symm (SimplexCategory.const q.unop ⦋0⦌ 0))
          | false => (coprod.inr : (Δ[0] : SSet.{u + 2}) ⟶ twoDiscrete.{u + 2}).app q
              (stdSimplex.objEquiv.symm (SimplexCategory.const q.unop ⦋0⦌ 0)))).obj k = c.obj k
      rw [hk]
      rcases h0 : c.obj 0 with ⟨⟨b⟩⟩
      cases b
      · exact congrArg (fun (f : ComposableArrows RTopBinaryIndex.{u} q.unop.len) ↦ f.obj k)
          (congrFun (congrArg (fun (η : (Δ[0] : SSet.{u + 2}) ⟶ nerve RTopBinaryIndex.{u}) ↦
            (η.app q : _ → _)) (coprod.inr_desc (SSet.const (rTopBoolV true)) (SSet.const (rTopBoolV false)))) _)
      · exact congrArg (fun (f : ComposableArrows RTopBinaryIndex.{u} q.unop.len) ↦ f.obj k)
          (congrFun (congrArg (fun (η : (Δ[0] : SSet.{u + 2}) ⟶ nerve RTopBinaryIndex.{u}) ↦
            (η.app q : _ → _)) (coprod.inl_desc (SSet.const (rTopBoolV true)) (SSet.const (rTopBoolV false)))) _)
    · intro _ _ _; exact Subsingleton.elim _ _

/-- Inclusion of the binary product cone shape `Join (ULift (Fin 1)) RTopBinaryIndex` into
`RectPoset` for column `a ∈ {0, 1}`: apex `(a, 0)`, `false ↦ (a, 1)`, `true ↦ (2, 0)`. -/
private def columnConeToRect (a : Fin 3) (ha : a ≤ 2) :
    Join (ULift.{u + 2} (Fin 1)) RTopBinaryIndex.{u} ⥤ RectPoset.{u} where
  obj x := match x with
    | .left _ => rectPt a 0
    | .right ⟨⟨false⟩⟩ => rectPt a 1
    | .right ⟨⟨true⟩⟩ => rectPt 2 0
  map {x y} g := by
    induction g using Join.homInduction with
    | left _ _ _ => exact rectHom le_rfl le_rfl
    | right x y f =>
      obtain rfl := Discrete.ext (Discrete.eq_of_hom f)
      exact 𝟙 _
    | edge _ j =>
      rcases j with ⟨⟨false | true⟩⟩
      · exact rectHom le_rfl (by decide)
      · exact rectHom ha le_rfl
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- Vertex evaluation of `horn22LeftConeIsoSquare.hom` on the apex and the two outer vertices of
`Λ²₂`. -/
private lemma horn22LeftConeIsoSquare_vertices :
    ((simplicialJoinInl (Δ[0] : SSet.{u + 2}) (horn 2 (2 : Fin 3)) ≫
        horn22LeftConeIsoSquare.{u + 2}.hom).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0) = squareShapeVertex 0 0) ∧
    ((simplicialJoinInr (Δ[0] : SSet.{u + 2}) (horn 2 (2 : Fin 3)) ≫
        horn22LeftConeIsoSquare.{u + 2}.hom).app (op ⦋0⦌)
        ((stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₀₂).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0)) = squareShapeVertex 1 0) ∧
    ((simplicialJoinInr (Δ[0] : SSet.{u + 2}) (horn 2 (2 : Fin 3)) ≫
        horn22LeftConeIsoSquare.{u + 2}.hom).app (op ⦋0⦌)
        ((stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₁₂).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0)) = squareShapeVertex 0 1) := by
  have hInrComp : simplicialJoinInr (Δ[0] : SSet.{u + 2}) (horn 2 (2 : Fin 3)) ≫
      horn22LeftConeIsoSquare.{u + 2}.hom =
      productSquareCospan ≫ (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom := by
    rw [horn22LeftConeIsoSquare_hom_eq]
    change LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u + 2})
      (horn 2 (2 : Fin 3)) ≫ cospanConeProductIso.hom ≫ (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom = _
    rw [← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInr _ _)
      cospanConeProductIso.hom, productSquareCospan_eq]
  have hδ1 : (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u + 2}) ⟶ Δ[1]).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0) = stdSimplex.obj₀Equiv.symm 0 := by
    apply stdSimplex.obj₀Equiv.injective
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [horn22LeftConeIsoSquare_inl]
    rfl
  · change ((stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₀₂) ≫
      simplicialJoinInr (Δ[0] : SSet.{u + 2}) (horn 2 (2 : Fin 3)) ≫
      horn22LeftConeIsoSquare.{u + 2}.hom).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = _
    rw [hInrComp, Category.assoc (stdSimplex.δ _), ← Category.assoc SSet.horn₂₂.ι₀₂,
      productSquareCospan_first]
    refine Prod.ext ?_ ?_
    · change ((stdSimplex.δ (1 : Fin 2) ≫ SSet.ι₁ ≫ (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom) ≫
        CartesianMonoidalCategory.fst (Δ[1] : SSet.{u + 2}) Δ[1]).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0) = stdSimplex.obj₀Equiv.symm 1
      rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.braiding_hom_fst,
        SSet.ι₁_snd]
      rfl
    · change ((stdSimplex.δ (1 : Fin 2) ≫ SSet.ι₁ ≫ (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom) ≫
        CartesianMonoidalCategory.snd (Δ[1] : SSet.{u + 2}) Δ[1]).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0) = stdSimplex.obj₀Equiv.symm 0
      rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.braiding_hom_snd,
        SSet.ι₁_fst, Category.comp_id]
      exact hδ1
  · change ((stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₁₂) ≫
      simplicialJoinInr (Δ[0] : SSet.{u + 2}) (horn 2 (2 : Fin 3)) ≫
      horn22LeftConeIsoSquare.{u + 2}.hom).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = _
    rw [hInrComp, Category.assoc (stdSimplex.δ _), ← Category.assoc SSet.horn₂₂.ι₁₂,
      productSquareCospan_second]
    refine Prod.ext ?_ ?_
    · change ((stdSimplex.δ (1 : Fin 2) ≫
        CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) ≫
        (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom) ≫
        CartesianMonoidalCategory.fst (Δ[1] : SSet.{u + 2}) Δ[1]).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0) = stdSimplex.obj₀Equiv.symm 0
      rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.braiding_hom_fst,
        CartesianMonoidalCategory.lift_snd, Category.comp_id]
      exact hδ1
    · change ((stdSimplex.δ (1 : Fin 2) ≫
        CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) ≫
        (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom) ≫
        CartesianMonoidalCategory.snd (Δ[1] : SSet.{u + 2}) Δ[1]).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0) = stdSimplex.obj₀Equiv.symm 1
      rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.braiding_hom_snd,
        CartesianMonoidalCategory.lift_fst]
      rfl

/-- Evaluation of `twoDiscreteIsoNerveBoolSwapped.inv ≫ twoDiscreteToHorn22` on the two vertices
of `nerve RTopBinaryIndex.{u}`. -/
private lemma twoDiscreteIsoNerveBoolSwapped_inv_comp_toHorn22 :
    ((twoDiscreteIsoNerveBoolSwapped.{u}.inv ≫ twoDiscreteToHorn22).app (op ⦋0⦌)
        (rTopBoolV false) =
      (stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₁₂).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0)) ∧
    ((twoDiscreteIsoNerveBoolSwapped.{u}.inv ≫ twoDiscreteToHorn22).app (op ⦋0⦌)
        (rTopBoolV true) =
      (stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₀₂).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0)) := by
  have hinr : (coprod.inr : (Δ[0] : SSet.{u + 2}) ⟶ twoDiscrete.{u + 2}) ≫ twoDiscreteToHorn22 =
      stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₁₂ := coprod.inr_desc _ _
  have hinl : (coprod.inl : (Δ[0] : SSet.{u + 2}) ⟶ twoDiscrete.{u + 2}) ≫ twoDiscreteToHorn22 =
      stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₀₂ := coprod.inl_desc _ _
  refine ⟨?_, ?_⟩
  · exact (congrFun (congrArg (fun (η : (Δ[0] : SSet.{u + 2}) ⟶ horn 2 (2 : Fin 3)) ↦
        (η.app (op ⦋0⦌) : _ → _)) hinr)
      (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0))).trans
      (congrArg _ (stdSimplex_zero_eq _ _))
  · exact (congrFun (congrArg (fun (η : (Δ[0] : SSet.{u + 2}) ⟶ horn 2 (2 : Fin 3)) ↦
        (η.app (op ⦋0⦌) : _ → _)) hinl)
      (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0))).trans
      (congrArg _ (stdSimplex_zero_eq _ _))

/-- Purely shape-level identification of `productSpanOfSquare incl ≫ rectShapeMap` with
`columnConeToRect a ha`. -/
private theorem productSpanOfSquare_incl_comp_rectShapeMap
    (a : Fin 3) (ha : a ≤ 2)
    (incl : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ (Δ[2] : SSet.{u + 2}) ⊗ Δ[1])
    (h00 : incl.app (op ⦋0⦌) (squareShapeVertex 0 0) =
      (stdSimplex.obj₀Equiv.symm a, stdSimplex.obj₀Equiv.symm 0))
    (h10 : incl.app (op ⦋0⦌) (squareShapeVertex 1 0) =
      (stdSimplex.obj₀Equiv.symm 2, stdSimplex.obj₀Equiv.symm 0))
    (h01 : incl.app (op ⦋0⦌) (squareShapeVertex 0 1) =
      (stdSimplex.obj₀Equiv.symm a, stdSimplex.obj₀Equiv.symm 1)) :
    productSpanOfSquare incl ≫ rectShapeMap =
      simplicialLeftConeFunctor.map twoDiscreteIsoNerveBoolSwapped.hom ≫
        (ordinaryLeftConeNerveIso RTopBinaryIndex.{u}).inv ≫ nerveMap (columnConeToRect a ha) := by
  let e : nerve (Join (ULift.{u + 2} (Fin 1)) RTopBinaryIndex.{u}) ≅
      simplicialLeftCone twoDiscrete.{u + 2} :=
    ordinaryLeftConeNerveIso RTopBinaryIndex.{u} ≪≫
      simplicialLeftConeFunctor.mapIso twoDiscreteIsoNerveBoolSwapped.symm
  apply (cancel_epi e.hom).1
  have hRHS : e.hom ≫ simplicialLeftConeFunctor.map twoDiscreteIsoNerveBoolSwapped.hom ≫
      (ordinaryLeftConeNerveIso RTopBinaryIndex.{u}).inv ≫ nerveMap (columnConeToRect a ha) =
      nerveMap (columnConeToRect a ha) := by
    dsimp only [e, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
    rw [Category.assoc, ← Category.assoc (simplicialLeftConeFunctor.map _),
      ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
      Category.id_comp, Iso.hom_inv_id_assoc]
  rw [hRHS]
  apply hom_nerve_ext_of_thin
  intro x
  obtain ⟨v, rfl⟩ := (nerveEquiv (C := Join (ULift.{u + 2} (Fin 1)) RTopBinaryIndex.{u})).symm.surjective x
  obtain ⟨hHornApex, hHorn0, hHorn1⟩ := horn22LeftConeIsoSquare_vertices.{u}
  cases v with
  | left p =>
    obtain rfl : p = ULift.up 0 := Subsingleton.elim _ _
    have hPt : nerveEquiv.symm (Join.left (ULift.up 0 : ULift.{u + 2} (Fin 1)) :
        Join (ULift.{u + 2} (Fin 1)) RTopBinaryIndex.{u}) =
      (simplicialLeftConePoint.app (nerve RTopBinaryIndex.{u}) ≫
        (ordinaryLeftConeNerveIso RTopBinaryIndex.{u}).inv).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0) := by
      rw [ordinaryLeftConeNerveIso, ordinaryLeftConeIso_inv_apex]
      rfl
    have hpref : (simplicialLeftConePoint.app (nerve RTopBinaryIndex.{u}) ≫
        (ordinaryLeftConeNerveIso RTopBinaryIndex.{u}).inv) ≫ e.hom ≫
        simplicialLeftConeFunctor.map twoDiscreteToHorn22 =
        simplicialJoinInl (Δ[0] : SSet.{u + 2}) (horn 2 (2 : Fin 3)) := by
      dsimp only [e, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [← Category.assoc (simplicialLeftConePoint.app _),
        ← simplicialLeftConePoint.naturality twoDiscreteIsoNerveBoolSwapped.inv]
      simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp]
      rw [← simplicialLeftConePoint.naturality twoDiscreteToHorn22]
      simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp]
      rfl
    have hcomp : (simplicialLeftConePoint.app (nerve RTopBinaryIndex.{u}) ≫
        (ordinaryLeftConeNerveIso RTopBinaryIndex.{u}).inv) ≫ e.hom ≫
        productSpanOfSquare incl ≫ rectShapeMap =
        (simplicialJoinInl (Δ[0] : SSet.{u + 2}) (horn 2 (2 : Fin 3)) ≫
          horn22LeftConeIsoSquare.{u + 2}.hom) ≫ incl ≫ rectShapeMap := by
      dsimp only [productSpanOfSquare]
      calc _ = ((simplicialLeftConePoint.app (nerve RTopBinaryIndex.{u}) ≫
              (ordinaryLeftConeNerveIso RTopBinaryIndex.{u}).inv) ≫ e.hom ≫
              simplicialLeftConeFunctor.map twoDiscreteToHorn22) ≫
            horn22LeftConeIsoSquare.{u + 2}.hom ≫ incl ≫ rectShapeMap := by
              simp only [Category.assoc]; rfl
        _ = _ := by rw [hpref, Category.assoc]
    conv_lhs => rw [hPt, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, hcomp]
    trans rectShapeMap.app (op ⦋0⦌) (incl.app (op ⦋0⦌) (squareShapeVertex 0 0))
    · exact congrArg (fun z ↦ rectShapeMap.app (op ⦋0⦌) (incl.app (op ⦋0⦌) z)) hHornApex
    · rw [h00]
      exact CategoryTheory.Functor.ext (fun k ↦ by fin_cases k; rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
  | right b =>
    have hBase : nerveEquiv.symm (Join.right b : Join (ULift.{u + 2} (Fin 1)) RTopBinaryIndex.{u}) =
      (simplicialLeftConeDiagram.app (nerve RTopBinaryIndex.{u}) ≫
        (ordinaryLeftConeNerveIso RTopBinaryIndex.{u}).inv).app (op ⦋0⦌)
        (nerveEquiv.symm b) := by
      rw [ordinaryLeftConeNerveIso, ordinaryLeftConeIso_inv_base]
      rfl
    have hpref : (simplicialLeftConeDiagram.app (nerve RTopBinaryIndex.{u}) ≫
        (ordinaryLeftConeNerveIso RTopBinaryIndex.{u}).inv) ≫ e.hom ≫
        simplicialLeftConeFunctor.map twoDiscreteToHorn22 =
        (twoDiscreteIsoNerveBoolSwapped.inv ≫ twoDiscreteToHorn22) ≫
          simplicialJoinInr (Δ[0] : SSet.{u + 2}) (horn 2 (2 : Fin 3)) := by
      dsimp only [e, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [← Category.assoc (simplicialLeftConeDiagram.app _),
        ← simplicialLeftConeDiagram.naturality twoDiscreteIsoNerveBoolSwapped.inv,
        Functor.id_map, Category.assoc,
        ← simplicialLeftConeDiagram.naturality twoDiscreteToHorn22,
        Functor.id_map]
      exact (Category.assoc _ _ _).symm
    have hcomp : (simplicialLeftConeDiagram.app (nerve RTopBinaryIndex.{u}) ≫
        (ordinaryLeftConeNerveIso RTopBinaryIndex.{u}).inv) ≫ e.hom ≫
        productSpanOfSquare incl ≫ rectShapeMap =
        (twoDiscreteIsoNerveBoolSwapped.inv ≫ twoDiscreteToHorn22) ≫
          (simplicialJoinInr (Δ[0] : SSet.{u + 2}) (horn 2 (2 : Fin 3)) ≫
            horn22LeftConeIsoSquare.{u + 2}.hom) ≫ incl ≫ rectShapeMap := by
      dsimp only [productSpanOfSquare]
      calc _ = ((simplicialLeftConeDiagram.app (nerve RTopBinaryIndex.{u}) ≫
              (ordinaryLeftConeNerveIso RTopBinaryIndex.{u}).inv) ≫ e.hom ≫
              simplicialLeftConeFunctor.map twoDiscreteToHorn22) ≫
            horn22LeftConeIsoSquare.{u + 2}.hom ≫ incl ≫ rectShapeMap := by
              simp only [Category.assoc]; rfl
        _ = _ := by rw [hpref]; simp only [Category.assoc]
    have happ4 : ∀ (z : (nerve RTopBinaryIndex.{u} : SSet.{u + 2}) _⦋0⦌),
        ((twoDiscreteIsoNerveBoolSwapped.inv ≫ twoDiscreteToHorn22) ≫
          (simplicialJoinInr (Δ[0] : SSet.{u + 2}) (horn 2 (2 : Fin 3)) ≫
            horn22LeftConeIsoSquare.{u + 2}.hom) ≫ incl ≫ rectShapeMap).app (op ⦋0⦌) z =
        rectShapeMap.app (op ⦋0⦌) (incl.app (op ⦋0⦌)
          ((simplicialJoinInr (Δ[0] : SSet.{u + 2}) (horn 2 (2 : Fin 3)) ≫
            horn22LeftConeIsoSquare.{u + 2}.hom).app (op ⦋0⦌)
            ((twoDiscreteIsoNerveBoolSwapped.inv ≫ twoDiscreteToHorn22).app (op ⦋0⦌) z))) :=
      fun _ ↦ rfl
    conv_lhs => rw [hBase, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, hcomp]
    obtain ⟨hInvFalse, hInvTrue⟩ := twoDiscreteIsoNerveBoolSwapped_inv_comp_toHorn22.{u}
    rcases b with ⟨⟨false | true⟩⟩
    · refine (happ4 (rTopBoolV false)).trans ?_
      rw [hInvFalse, hHorn1, h01]
      exact CategoryTheory.Functor.ext (fun k ↦ by fin_cases k; rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
    · refine (happ4 (rTopBoolV true)).trans ?_
      rw [hInvTrue, hHorn0, h10]
      exact CategoryTheory.Functor.ext (fun k ↦ by fin_cases k; rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)

/-- Key thin-poset comparison: for column `a ∈ {0, 1}` (right square `a = 1`, outer square `a = 0`),
`productSpanOfSquare (incl ≫ R_can)` coincides (up to `twoDiscreteIsoNerveBoolSwapped`) with
`sheafToposRTopProductCone`. -/
private theorem productSpanOfSquare_canonical_eq_productCone
    (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X]
    {𝒴'' 𝒴' : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} 𝒴'' 𝒴')
    (π' : GeometricMorphism.{u, u + 1} 𝒴' spaces.{u})
    (a : Fin 3) (ha : a ≤ 2)
    (incl : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ (Δ[2] : SSet.{u + 2}) ⊗ Δ[1])
    (h00 : incl.app (op ⦋0⦌) (squareShapeVertex 0 0) =
      (stdSimplex.obj₀Equiv.symm a, stdSimplex.obj₀Equiv.symm 0))
    (h10 : incl.app (op ⦋0⦌) (squareShapeVertex 1 0) =
      (stdSimplex.obj₀Equiv.symm 2, stdSimplex.obj₀Equiv.symm 0))
    (h01 : incl.app (op ⦋0⦌) (squareShapeVertex 0 1) =
      (stdSimplex.obj₀Equiv.symm a, stdSimplex.obj₀Equiv.symm 1))
    {𝒳 : SSet.{u + 1}} (h𝒳 : IsInfinityTopos.{u, u + 1} 𝒳)
    {πR : 𝒳 ⟶ spaces.{u}} (hπR : IsGeometricPushforward πR)
    (hComp : columnConeToRect a ha ⋙ rectDiagram X f π' =
      ordinaryLeftConeExtension.{u + 2, u + 2} (sheafToposRTopOrdinaryCone X h𝒳 hπR)) :
    productSpanOfSquare (incl ≫ canonicalSheafRectangle X f π') =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ twoDiscreteIsoNerveBoolSwapped.hom) ≫
        sheafToposRTopProductCone X h𝒳 hπR := by
  have hCone : sheafToposRTopProductCone X h𝒳 hπR =
      (ordinaryLeftConeNerveIso RTopBinaryIndex.{u}).inv ≫
        nerveMap (ordinaryLeftConeExtension.{u + 2, u + 2} (sheafToposRTopOrdinaryCone X h𝒳 hπR)) ≫
        ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} rTopSimplicial.{u}) ≫
        rTopNerveIso.{u}.hom := by
    dsimp only [sheafToposRTopProductCone]
    rw [← Category.assoc]
    have h1 := ordinaryStrictCone_nerve (sheafToposRTopOrdinaryCone X h𝒳 hπR)
    change (simplicialLeftConeFunctor.map (discreteIndexNerveMap RTopBinaryIndex.{u}) ≫
      (ordinaryStrictCone (sheafToposRTopOrdinaryCone X h𝒳 hπR)).nerve) ≫ rTopNerveIso.{u}.hom = _
    rw [h1, Category.assoc, Category.assoc]
  rw [hCone, ← hComp, ← nerveMap_comp_eq]
  dsimp only [canonicalSheafRectangle]
  rw [productSpanOfSquare_comp]
  have hHead := productSpanOfSquare_incl_comp_rectShapeMap a ha incl h00 h10 h01
  calc productSpanOfSquare incl ≫ rectShapeMap ≫ nerveMap (rectDiagram X f π') ≫
          ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} rTopSimplicial.{u}) ≫
          rTopNerveIso.{u}.hom
      = (productSpanOfSquare incl ≫ rectShapeMap) ≫ nerveMap (rectDiagram X f π') ≫
          ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} rTopSimplicial.{u}) ≫
          rTopNerveIso.{u}.hom := by simp only [Category.assoc]
    _ = _ := by
      rw [hHead]
      simp only [Category.assoc]
      rfl

/-- The canonical rectangle `canonicalSheafRectangle X f π'` is a Cartesian rectangle in `rTop.{u}`
(by HTT Theorem 7.3.3.9 and finality of `spacesRTopVertex`). -/
private theorem isCartesianRectangle_canonicalSheafRectangle
    (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X]
    {𝒴'' 𝒴' : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} 𝒴'' 𝒴')
    (π' : GeometricMorphism.{u, u + 1} 𝒴' spaces.{u}) :
    IsCartesianRectangle (canonicalSheafRectangle X f π') := by
  rw [isCartesianRectangle_iff_right_and_outer]
  let π'' := f.comp π'
  have hπ' : IsGeometricPushforward π'.pushforward := ⟨π'.inverseImage, π'.adjunction, π'.leftExact⟩
  have hπ'' : IsGeometricPushforward π''.pushforward := ⟨π''.inverseImage, π''.adjunction, π''.leftExact⟩
  have hCorner21 : (canonicalSheafRectangle X f π').app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 2, stdSimplex.obj₀Equiv.symm 1) = spacesRTopVertex.{u} := by
    apply Subtype.ext
    apply catInfinity.vertexEquiv.{u + 1}.injective
    have h1 : ((canonicalSheafRectangle X f π').app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 2, stdSimplex.obj₀Equiv.symm 1)).val =
        (canonicalSheafRectangle X f π' ≫ rTop.{u}.ι).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 2, stdSimplex.obj₀Equiv.symm 1) := rfl
    rw [h1, canonicalSheafRectangle_ι]
    let spObj : ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1} :=
      toSmallQuasicategory isInfinityTopos_spaces.{u}
    have hEq0 : (rectShapeMap ≫ nerveMap (rectDiagram X f π' ⋙ underlyingFunctor rTopInclusionEnriched.{u})).app
        (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 2, stdSimplex.obj₀Equiv.symm 1) =
        nerveEquiv.symm spObj := by
      refine CategoryTheory.Functor.ext ?_ ?_
      · intro k; fin_cases k; rfl
      · intro a b g
        fin_cases a; fin_cases b
        obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
        simp [CategoryTheory.Functor.map_id]
    change catInfinity.vertexEquiv.{u + 1}
      ((ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1})).app
        (op ⦋0⦌)
        ((rectShapeMap ≫ nerveMap (rectDiagram X f π' ⋙ underlyingFunctor rTopInclusionEnriched.{u})).app
          (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 2, stdSimplex.obj₀Equiv.symm 1))) = _
    rw [hEq0]
    have hL : coherentNerveVertexEquiv catInfinitySimplicial.{u + 1}
        ((ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1})).app
          (op ⦋0⦌) (nerveEquiv.symm spObj)) =
        toSmallQuasicategory isInfinityTopos_spaces.{u} :=
      coherentNerveVertexEquiv_eval _
    exact hL.trans (Equiv.apply_symm_apply catInfinity.vertexEquiv.{u + 1} _).symm
  have hFinR : IsFinal (rTop.{u} : SSet.{u + 2})
      ((rightSquareInclusion ≫ canonicalSheafRectangle X f π').app (op ⦋0⦌) (squareShapeVertex 1 1)) := by
    have hv : rightSquareInclusion.app (op ⦋0⦌) (squareShapeVertex 1 1) =
        (stdSimplex.obj₀Equiv.symm 2, stdSimplex.obj₀Equiv.symm 1) := by
      apply Prod.ext <;> apply stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl
    change IsFinal (rTop.{u} : SSet.{u + 2})
      ((canonicalSheafRectangle X f π').app (op ⦋0⦌)
        (rightSquareInclusion.app (op ⦋0⦌) (squareShapeVertex 1 1)))
    rw [hv, hCorner21]
    exact isFinal_spaces_rTop.{u}
  have hFinO : IsFinal (rTop.{u} : SSet.{u + 2})
      ((outerSquareInclusion ≫ canonicalSheafRectangle X f π').app (op ⦋0⦌) (squareShapeVertex 1 1)) := by
    have hv : outerSquareInclusion.app (op ⦋0⦌) (squareShapeVertex 1 1) =
        (stdSimplex.obj₀Equiv.symm 2, stdSimplex.obj₀Equiv.symm 1) := by
      apply Prod.ext <;> apply stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl
    change IsFinal (rTop.{u} : SSet.{u + 2})
      ((canonicalSheafRectangle X f π').app (op ⦋0⦌)
        (outerSquareInclusion.app (op ⦋0⦌) (squareShapeVertex 1 1)))
    rw [hv, hCorner21]
    exact isFinal_spaces_rTop.{u}
  constructor
  · rw [isPullbackSquare_iff_isLimitDiagram_productSpan_of_isFinal _ hFinR]
    have hCompR : columnConeToRect 1 (by decide) ⋙ rectDiagram X f π' =
        ordinaryLeftConeExtension.{u + 2, u + 2} (sheafToposRTopOrdinaryCone X f.targetTopos hπ') := by
      refine CategoryTheory.Functor.ext ?_ ?_
      · rintro (p | ⟨⟨false | true⟩⟩) <;> rfl
      · rintro x y g
        induction g using Join.homInduction with
        | left _ _ _ =>
          simp only [Functor.comp_map, eqToHom_refl, Category.id_comp, Category.comp_id]
          exact rTopSimplicialHom_id _
        | right a b h =>
          obtain rfl := Discrete.ext (Discrete.eq_of_hom h)
          rcases a with ⟨⟨false | true⟩⟩ <;>
            simp only [Functor.comp_map, eqToHom_refl, Category.id_comp, Category.comp_id] <;>
            exact rTopSimplicialHom_id _
        | edge p j =>
          rcases j with ⟨⟨false | true⟩⟩
          · simp only [Functor.comp_map, eqToHom_refl, Category.id_comp, Category.comp_id]; rfl
          · simp only [Functor.comp_map, eqToHom_refl, Category.id_comp, Category.comp_id]
            exact rTopSimplicialHom_eq_of_pushforward_eq (sheavesPostcompGM_pushforward_eq_spaces X π')
    rw [productSpanOfSquare_canonical_eq_productCone X f π' 1 (by decide) rightSquareInclusion
      (by apply Prod.ext <;> apply stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl)
      (by apply Prod.ext <;> apply stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl)
      (by apply Prod.ext <;> apply stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl)
      f.targetTopos hπ' hCompR]
    exact (isLimitDiagram_iff_of_iso twoDiscreteIsoNerveBoolSwapped
      (sheafToposRTopProductCone X f.targetTopos hπ')).1
      (isProductDiagram_sheafToposRTopProductCone X f.targetTopos hπ')
  · rw [isPullbackSquare_iff_isLimitDiagram_productSpan_of_isFinal _ hFinO]
    have hCompO : columnConeToRect 0 (by decide) ⋙ rectDiagram X f π' =
        ordinaryLeftConeExtension.{u + 2, u + 2} (sheafToposRTopOrdinaryCone X f.sourceTopos hπ'') := by
      refine CategoryTheory.Functor.ext ?_ ?_
      · rintro (p | ⟨⟨false | true⟩⟩) <;> rfl
      · rintro x y g
        induction g using Join.homInduction with
        | left _ _ _ =>
          simp only [Functor.comp_map, eqToHom_refl, Category.id_comp, Category.comp_id]
          exact rTopSimplicialHom_id _
        | right a b h =>
          obtain rfl := Discrete.ext (Discrete.eq_of_hom h)
          rcases a with ⟨⟨false | true⟩⟩ <;>
            simp only [Functor.comp_map, eqToHom_refl, Category.id_comp, Category.comp_id] <;>
            exact rTopSimplicialHom_id _
        | edge p j =>
          rcases j with ⟨⟨false | true⟩⟩
          · simp only [Functor.comp_map, eqToHom_refl, Category.id_comp, Category.comp_id]; rfl
          · simp only [Functor.comp_map, eqToHom_refl, Category.id_comp, Category.comp_id]
            exact rTopSimplicialHom_eq_of_pushforward_eq (sheavesPostcompGM_pushforward_eq_spaces X π'')
    rw [productSpanOfSquare_canonical_eq_productCone X f π' 0 (by decide) outerSquareInclusion
      (by apply Prod.ext <;> apply stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl)
      (by apply Prod.ext <;> apply stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl)
      (by apply Prod.ext <;> apply stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl)
      f.sourceTopos hπ'' hCompO]
    exact (isLimitDiagram_iff_of_iso twoDiscreteIsoNerveBoolSwapped
      (sheafToposRTopProductCone X f.sourceTopos hπ'')).1
      (isProductDiagram_sheafToposRTopProductCone X f.sourceTopos hπ'')

end CanonicalRectangle

/-! ### Section 3: Boundary Assembly and Horn Fillings in `rTop` and `Fun(Δ[1], rTop)` -/

section ComparisonFillings

/-- Assemble compatible faces `t : Fin (n + 3) → (Δ[n + 1] ⟶ C)` into a boundary map
`∂Δ[n + 2] ⟶ C`. -/
private theorem exists_boundary_of_faces {C : SSet.{u + 2}} {n : ℕ}
    (t : Fin (n + 3) → ((Δ[n + 1] : SSet.{u + 2}) ⟶ C))
    (ht : ∀ i j : Fin (n + 2), i ≤ j →
      stdSimplex.δ i ≫ t j.succ = stdSimplex.δ j ≫ t i.castSucc) :
    ∃ b : (∂Δ[n + 2] : SSet.{u + 2}) ⟶ C, ∀ i, boundary.ι i ≫ b = t i := by
  have agree {q : SimplexCategory} (i j : Fin (n + 3)) (a b : q ⟶ ⦋n + 1⦌)
      (hab : a ≫ SimplexCategory.δ i = b ≫ SimplexCategory.δ j) :
      (t i).app (op q) (stdSimplex.objEquiv.symm a) =
        (t j).app (op q) (stdSimplex.objEquiv.symm b) := by
    have ordered (i j : Fin (n + 3)) (a b : q ⟶ ⦋n + 1⦌) (hij : i < j)
        (hab : a ≫ SimplexCategory.δ i = b ≫ SimplexCategory.δ j) :
        (t i).app (op q) (stdSimplex.objEquiv.symm a) =
          (t j).app (op q) (stdSimplex.objEquiv.symm b) := by
      obtain ⟨p, rfl⟩ : ∃ p : Fin (n + 2), p.castSucc = i :=
        ⟨i.castLT (by omega), Fin.castSucc_castLT i _⟩
      obtain ⟨r, rfl⟩ : ∃ r : Fin (n + 2), r.succ = j :=
        ⟨j.pred hij.ne_zero, Fin.succ_pred j _⟩
      have hpr : p ≤ r := Fin.castSucc_lt_succ_iff.mp hij
      have hmiss (k : Fin (q.len + 1)) : b.toOrderHom k ≠ p := by
        intro hk
        have hh := congrArg (fun f : q ⟶ ⦋n + 2⦌ ↦ f.toOrderHom k) hab
        change p.castSucc.succAbove (a.toOrderHom k) = r.succ.succAbove (b.toOrderHom k) at hh
        rw [hk, Fin.succAbove_of_castSucc_lt _ _ hij] at hh
        exact Fin.succAbove_ne _ _ hh
      obtain ⟨c, rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective' b p hmiss
      have ha : a = c ≫ SimplexCategory.δ r := by
        apply (cancel_mono (SimplexCategory.δ p.castSucc)).1
        rw [hab, Category.assoc, SimplexCategory.δ_comp_δ hpr, ← Category.assoc]
      rw [ha, stdSimplex.objEquiv_symm_comp, stdSimplex.objEquiv_symm_comp]
      exact congrArg (fun f : (Δ[n] : SSet.{u + 2}) ⟶ C ↦
        f.app (op q) (stdSimplex.objEquiv.symm c)) (ht p r hpr).symm
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact ordered i j a b hij hab
    · rw [(cancel_mono (SimplexCategory.δ i)).1 hab]
    · exact (ordered j i b a hij hab.symm).symm
  have factor (q : SimplexCategoryᵒᵖ) (s : (∂Δ[n + 2] : SSet.{u + 2}).obj q) :
      ∃ (i : Fin (n + 3)) (a : q.unop ⟶ ⦋n + 1⦌),
        stdSimplex.objEquiv s.val = a ≫ SimplexCategory.δ i :=
    SimplexCategory.eq_comp_δ_of_not_surjective _ s.property
  choose i a ha using factor
  let eval (q : SimplexCategoryᵒᵖ) (s : (∂Δ[n + 2] : SSet.{u + 2}).obj q) :=
    (t (i q s)).app q (stdSimplex.objEquiv.symm (a q s))
  have eval_face (q : SimplexCategoryᵒᵖ) (s : (∂Δ[n + 2] : SSet.{u + 2}).obj q)
      (j : Fin (n + 3)) (b : q.unop ⟶ ⦋n + 1⦌)
      (hb : stdSimplex.objEquiv s.val = b ≫ SimplexCategory.δ j) :
      eval q s = (t j).app q (stdSimplex.objEquiv.symm b) :=
    agree _ _ _ _ ((ha q s).symm.trans hb)
  let b : (∂Δ[n + 2] : SSet.{u + 2}) ⟶ C :=
    { app := fun q ↦ ↾(eval q)
      naturality := fun q r f ↦ by
        ext s
        change eval r ((∂Δ[n + 2] : SSet.{u + 2}).map f s) = C.map f (eval q s)
        rw [eval_face r _ (i q s) (f.unop ≫ a q s) (by
          change f.unop ≫ stdSimplex.objEquiv s.val = _
          rw [ha q s, Category.assoc])]
        exact (t (i q s)).naturality_apply f (stdSimplex.objEquiv.symm (a q s)) }
  refine ⟨b, fun j ↦ ?_⟩
  ext q s
  change eval q ((boundary.ι j).app q s) = _
  rw [eval_face q _ j (stdSimplex.objEquiv s) (by
    change stdSimplex.objEquiv ((stdSimplex.δ j).app q s) = _
    obtain ⟨k, rfl⟩ := stdSimplex.objEquiv.symm.surjective s
    rw [Equiv.apply_symm_apply]
    exact stdSimplex.objEquiv.{u + 2}.apply_symm_apply (k ≫ SimplexCategory.δ j)),
    Equiv.symm_apply_apply]
  rfl

/-- Fill a boundary `∂Δ[2] ⟶ C` whose last vertex `2` is final in `C`. -/
private theorem exists_twoSimplex_of_isFinal {C : SSet.{u + 2}} {z : C _⦋0⦌} (hz : IsFinal C z)
    (d₀ d₁ d₂ : (Δ[1] : SSet.{u + 2}) ⟶ C)
    (h01 : stdSimplex.δ (0 : Fin 2) ≫ d₀ = stdSimplex.δ (0 : Fin 2) ≫ d₁)
    (h02 : stdSimplex.δ (1 : Fin 2) ≫ d₀ = stdSimplex.δ (0 : Fin 2) ≫ d₂)
    (h12 : stdSimplex.δ (1 : Fin 2) ≫ d₁ = stdSimplex.δ (1 : Fin 2) ≫ d₂)
    (hlast : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ d₀) = z) :
    ∃ τ : (Δ[2] : SSet.{u + 2}) ⟶ C,
      stdSimplex.δ (0 : Fin 3) ≫ τ = d₀ ∧
      stdSimplex.δ (1 : Fin 3) ≫ τ = d₁ ∧
      stdSimplex.δ (2 : Fin 3) ≫ τ = d₂ := by
  let t : Fin 3 → ((Δ[1] : SSet.{u + 2}) ⟶ C) := ![d₀, d₁, d₂]
  obtain ⟨b, hb⟩ := exists_boundary_of_faces t fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · exact h01.symm
    · exact h02.symm
    · exact absurd hij (by decide)
    · exact h12.symm
  have hblast : b.app (op ⦋0⦌) (boundaryLastVertex 1) = z := by
    have hv : (stdSimplex.δ (0 : Fin 2) ≫ boundary.ι (0 : Fin 3)).app (op ⦋0⦌)
        (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) = boundaryLastVertex 1 :=
      Subtype.ext (stdSimplex.objEquiv.injective (by ext k; fin_cases k; rfl))
    rw [← hv, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, Category.assoc, hb 0]
    exact hlast
  obtain ⟨τ, hτ⟩ := hz 1 b hblast
  refine ⟨τ, ?_, ?_, ?_⟩
  · rw [← boundary.ι_ι 0, Category.assoc, hτ, hb 0]; rfl
  · rw [← boundary.ι_ι 1, Category.assoc, hτ, hb 1]; rfl
  · rw [← boundary.ι_ι 2, Category.assoc, hτ, hb 2]; rfl

/-- Fill a boundary `∂Δ[3] ⟶ C` whose last vertex `3` is final in `C`. -/
private theorem exists_threeSimplex_of_isFinal {C : SSet.{u + 2}} {z : C _⦋0⦌} (hz : IsFinal C z)
    (f₀ f₁ f₂ f₃ : (Δ[2] : SSet.{u + 2}) ⟶ C)
    (h01 : stdSimplex.δ (0 : Fin 3) ≫ f₁ = stdSimplex.δ (0 : Fin 3) ≫ f₀)
    (h02 : stdSimplex.δ (0 : Fin 3) ≫ f₂ = stdSimplex.δ (1 : Fin 3) ≫ f₀)
    (h03 : stdSimplex.δ (0 : Fin 3) ≫ f₃ = stdSimplex.δ (2 : Fin 3) ≫ f₀)
    (h12 : stdSimplex.δ (1 : Fin 3) ≫ f₂ = stdSimplex.δ (1 : Fin 3) ≫ f₁)
    (h13 : stdSimplex.δ (1 : Fin 3) ≫ f₃ = stdSimplex.δ (2 : Fin 3) ≫ f₁)
    (h23 : stdSimplex.δ (2 : Fin 3) ≫ f₃ = stdSimplex.δ (2 : Fin 3) ≫ f₂)
    (hlast : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫ f₀) = z) :
    ∃ σ : (Δ[3] : SSet.{u + 2}) ⟶ C,
      stdSimplex.δ (0 : Fin 4) ≫ σ = f₀ ∧
      stdSimplex.δ (1 : Fin 4) ≫ σ = f₁ ∧
      stdSimplex.δ (2 : Fin 4) ≫ σ = f₂ ∧
      stdSimplex.δ (3 : Fin 4) ≫ σ = f₃ := by
  let t : Fin 4 → ((Δ[2] : SSet.{u + 2}) ⟶ C) := ![f₀, f₁, f₂, f₃]
  obtain ⟨b, hb⟩ := exists_boundary_of_faces t fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;>
      dsimp only [t, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.castSucc_zero, Fin.castSucc_one]
    · exact h01
    · exact h02
    · exact h03
    · exact h12
    · exact h13
    · exact h23
  have hblast : b.app (op ⦋0⦌) (boundaryLastVertex 2) = z := by
    have hv : (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫
        boundary.ι (0 : Fin 4)).app (op ⦋0⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) =
        boundaryLastVertex 2 :=
      Subtype.ext (stdSimplex.objEquiv.injective (by ext k; fin_cases k; rfl))
    rw [← hv, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, Category.assoc, Category.assoc,
      hb 0]
    exact hlast
  obtain ⟨σ, hσ⟩ := hz 2 b hblast
  refine ⟨σ, ?_, ?_, ?_, ?_⟩
  · rw [← boundary.ι_ι 0, Category.assoc, hσ, hb 0]; rfl
  · rw [← boundary.ι_ι 1, Category.assoc, hσ, hb 1]; rfl
  · rw [← boundary.ι_ι 2, Category.assoc, hσ, hb 2]; rfl
  · rw [← boundary.ι_ι 3, Category.assoc, hσ, hb 3]; rfl

/-- Fill an inner horn `Λ[3, 1] ⟶ C` in a quasicategory `C`. -/
private theorem exists_threeSimplex_of_horn31 {C : SSet.{u + 2}} [C.Quasicategory]
    (f₀ f₂ f₃ : (Δ[2] : SSet.{u + 2}) ⟶ C)
    (h02 : stdSimplex.δ (0 : Fin 3) ≫ f₂ = stdSimplex.δ (1 : Fin 3) ≫ f₀)
    (h03 : stdSimplex.δ (0 : Fin 3) ≫ f₃ = stdSimplex.δ (2 : Fin 3) ≫ f₀)
    (h23 : stdSimplex.δ (2 : Fin 3) ≫ f₃ = stdSimplex.δ (2 : Fin 3) ≫ f₂) :
    ∃ σ : (Δ[3] : SSet.{u + 2}) ⟶ C,
      stdSimplex.δ (0 : Fin 4) ≫ σ = f₀ ∧
      stdSimplex.δ (2 : Fin 4) ≫ σ = f₂ ∧
      stdSimplex.δ (3 : Fin 4) ≫ σ = f₃ := by
  let faces : ∀ j : Fin 4, j ≠ (1 : Fin 4) → ((Δ[2] : SSet.{u + 2}) ⟶ C) :=
    fun j _ ↦ if j = 0 then f₀ else if j = 2 then f₂ else f₃
  have hcompat : horn.IsCompatible faces := by
    intro i j hi hj hij
    fin_cases i <;> fin_cases j <;> try contradiction
    · exact h02.symm
    · exact h03.symm
    · exact h23.symm
  obtain ⟨σ, hσ⟩ := SSet.Quasicategory.hornFilling (n := 3) (i := 1)
    (by decide) (by decide) hcompat.desc
  refine ⟨σ, ?_, ?_, ?_⟩
  · rw [← horn.ι_ι (1 : Fin 4) 0 (by decide), Category.assoc, ← hσ]
    exact hcompat.ι_desc 0 (by decide)
  · rw [← horn.ι_ι (1 : Fin 4) 2 (by decide), Category.assoc, ← hσ]
    exact hcompat.ι_desc 2 (by decide)
  · rw [← horn.ι_ι (1 : Fin 4) 3 (by decide), Category.assoc, ← hσ]
    exact hcompat.ι_desc 3 (by decide)

/-- Fill an inner horn `Λ[2, 1]` in `E` over a prescribed 2-simplex `b` of `S` along an inner
fibration `p : E ⟶ S`. -/
private theorem exists_lift_horn21 {E S : SSet.{u + 2}} (p : E ⟶ S) [InnerFibration p]
    (d₀ d₂ : (Δ[1] : SSet.{u + 2}) ⟶ E) (b : (Δ[2] : SSet.{u + 2}) ⟶ S)
    (h02 : stdSimplex.δ (1 : Fin 2) ≫ d₀ = stdSimplex.δ (0 : Fin 2) ≫ d₂)
    (hp0 : d₀ ≫ p = stdSimplex.δ (0 : Fin 3) ≫ b)
    (hp2 : d₂ ≫ p = stdSimplex.δ (2 : Fin 3) ≫ b) :
    ∃ τ : (Δ[2] : SSet.{u + 2}) ⟶ E,
      stdSimplex.δ (0 : Fin 3) ≫ τ = d₀ ∧
      stdSimplex.δ (2 : Fin 3) ≫ τ = d₂ ∧
      τ ≫ p = b := by
  let faces : ∀ j : Fin 3, j ≠ (1 : Fin 3) → ((Δ[1] : SSet.{u + 2}) ⟶ E) :=
    fun j _ ↦ if j = 0 then d₀ else d₂
  have hcompat : horn.IsCompatible faces := by
    intro i j hi hj hij
    fin_cases i <;> fin_cases j <;> try contradiction
    exact h02
  have hsq : CommSq hcompat.desc (horn 2 (1 : Fin 3)).ι p b := ⟨by
    apply horn.hom_ext'
    intro j hj
    rw [← Category.assoc, hcompat.ι_desc j hj, horn.ι_ι_assoc]
    fin_cases j <;> try contradiction
    · exact hp0
    · exact hp2⟩
  have hlift : HasLiftingProperty (horn 2 (1 : Fin 3)).ι p :=
    (innerFibration_iff p).1 inferInstance (horn 2 (1 : Fin 3)).ι ⟨1, by decide, by decide⟩
  obtain ⟨l⟩ := (hlift.sq_hasLift hsq).exists_lift
  refine ⟨l.l, ?_, ?_, l.fac_right⟩
  · rw [← horn.ι_ι (1 : Fin 3) 0 (by decide), Category.assoc, l.fac_left]
    exact hcompat.ι_desc 0 (by decide)
  · rw [← horn.ι_ι (1 : Fin 3) 2 (by decide), Category.assoc, l.fac_left]
    exact hcompat.ι_desc 2 (by decide)

/-- Fill an inner horn `Λ[3, 1]` in `E` over a prescribed 3-simplex `b` of `S` along an inner
fibration `p : E ⟶ S`. -/
private theorem exists_lift_horn31 {E S : SSet.{u + 2}} (p : E ⟶ S) [InnerFibration p]
    (f₀ f₂ f₃ : (Δ[2] : SSet.{u + 2}) ⟶ E) (b : (Δ[3] : SSet.{u + 2}) ⟶ S)
    (h02 : stdSimplex.δ (0 : Fin 3) ≫ f₂ = stdSimplex.δ (1 : Fin 3) ≫ f₀)
    (h03 : stdSimplex.δ (0 : Fin 3) ≫ f₃ = stdSimplex.δ (2 : Fin 3) ≫ f₀)
    (h23 : stdSimplex.δ (2 : Fin 3) ≫ f₃ = stdSimplex.δ (2 : Fin 3) ≫ f₂)
    (hp0 : f₀ ≫ p = stdSimplex.δ (0 : Fin 4) ≫ b)
    (hp2 : f₂ ≫ p = stdSimplex.δ (2 : Fin 4) ≫ b)
    (hp3 : f₃ ≫ p = stdSimplex.δ (3 : Fin 4) ≫ b) :
    ∃ σ : (Δ[3] : SSet.{u + 2}) ⟶ E,
      stdSimplex.δ (0 : Fin 4) ≫ σ = f₀ ∧
      stdSimplex.δ (2 : Fin 4) ≫ σ = f₂ ∧
      stdSimplex.δ (3 : Fin 4) ≫ σ = f₃ ∧
      σ ≫ p = b := by
  let faces : ∀ j : Fin 4, j ≠ (1 : Fin 4) → ((Δ[2] : SSet.{u + 2}) ⟶ E) :=
    fun j _ ↦ if j = 0 then f₀ else if j = 2 then f₂ else f₃
  have hcompat : horn.IsCompatible faces := by
    intro i j hi hj hij
    fin_cases i <;> fin_cases j <;> try contradiction
    · exact h02.symm
    · exact h03.symm
    · exact h23.symm
  have hsq : CommSq hcompat.desc (horn 3 (1 : Fin 4)).ι p b := ⟨by
    apply horn.hom_ext'
    intro j hj
    rw [← Category.assoc, hcompat.ι_desc j hj, horn.ι_ι_assoc]
    fin_cases j <;> try contradiction
    · exact hp0
    · exact hp2
    · exact hp3⟩
  have hlift : HasLiftingProperty (horn 3 (1 : Fin 4)).ι p :=
    (innerFibration_iff p).1 inferInstance (horn 3 (1 : Fin 4)).ι ⟨1, by decide, by decide⟩
  obtain ⟨l⟩ := (hlift.sq_hasLift hsq).exists_lift
  refine ⟨l.l, ?_, ?_, ?_, l.fac_right⟩
  · rw [← horn.ι_ι (1 : Fin 4) 0 (by decide), Category.assoc, l.fac_left]
    exact hcompat.ι_desc 0 (by decide)
  · rw [← horn.ι_ι (1 : Fin 4) 2 (by decide), Category.assoc, l.fac_left]
    exact hcompat.ι_desc 2 (by decide)
  · rw [← horn.ι_ι (1 : Fin 4) 3 (by decide), Category.assoc, l.fac_left]
    exact hcompat.ι_desc 3 (by decide)

/-- Fill a last outer horn `Λ[2, 2]` in `E` over `b : Δ[2] ⟶ S` when `d₀` is `p`-Cartesian. -/
private theorem exists_lift_horn22_of_isCartesian {E S : SSet.{u + 2}} (p : E ⟶ S)
    (d₀ d₁ : (Δ[1] : SSet.{u + 2}) ⟶ E) (b : (Δ[2] : SSet.{u + 2}) ⟶ S)
    (hc : IsCartesianEdge p d₀)
    (h01 : stdSimplex.δ (0 : Fin 2) ≫ d₀ = stdSimplex.δ (0 : Fin 2) ≫ d₁)
    (hp0 : d₀ ≫ p = stdSimplex.δ (0 : Fin 3) ≫ b)
    (hp1 : d₁ ≫ p = stdSimplex.δ (1 : Fin 3) ≫ b) :
    ∃ τ : (Δ[2] : SSet.{u + 2}) ⟶ E,
      stdSimplex.δ (0 : Fin 3) ≫ τ = d₀ ∧
      stdSimplex.δ (1 : Fin 3) ≫ τ = d₁ ∧
      τ ≫ p = b := by
  let faces : ∀ j : Fin 3, j ≠ (2 : Fin 3) → ((Δ[1] : SSet.{u + 2}) ⟶ E) :=
    fun j _ ↦ if j = 0 then d₀ else d₁
  have hcompat : horn.IsCompatible faces := by
    intro i j hi hj hij
    fin_cases i <;> fin_cases j <;> try contradiction
    exact h01
  have hsq : CommSq hcompat.desc (horn 2 (2 : Fin 3)).ι p b := ⟨by
    apply horn.hom_ext'
    intro j hj
    rw [← Category.assoc, hcompat.ι_desc j hj, horn.ι_ι_assoc]
    fin_cases j <;> try contradiction
    · exact hp0
    · exact hp1⟩
  have hlast : LeanFormalizations.Quasicategories.lastOuterHornFinalEdge.{u + 2} 0 ≫
      hcompat.desc = d₀ := by
    rw [LeanFormalizations.Quasicategories.lastOuterHornFinalEdge_zero_eq]
    exact hcompat.ι_desc 0 (by decide)
  obtain ⟨l⟩ := ((isCartesianEdge_iff_hasLift_lastOuterHorn p d₀).1 hc 0 hsq hlast).exists_lift
  refine ⟨l.l, ?_, ?_, l.fac_right⟩
  · rw [← horn.ι_ι (2 : Fin 3) 0 (by decide), Category.assoc]
    exact (congrArg (horn.ι (2 : Fin 3) 0 (by decide) ≫ ·) l.fac_left).trans
      (hcompat.ι_desc 0 (by decide))
  · rw [← horn.ι_ι (2 : Fin 3) 1 (by decide), Category.assoc]
    exact (congrArg (horn.ι (2 : Fin 3) 1 (by decide) ≫ ·) l.fac_left).trans
      (hcompat.ι_desc 1 (by decide))

/-- Fill a last outer horn `Λ[3, 3]` in `E` over `b : Δ[3] ⟶ S` when the `(2 → 3)` edge
`δ 0 ≫ f₀` is `p`-Cartesian. -/
private theorem exists_lift_horn33_of_isCartesian {E S : SSet.{u + 2}} (p : E ⟶ S)
    (f₀ f₁ f₂ : (Δ[2] : SSet.{u + 2}) ⟶ E) (b : (Δ[3] : SSet.{u + 2}) ⟶ S)
    (hc : IsCartesianEdge p (stdSimplex.δ (0 : Fin 3) ≫ f₀))
    (h01 : stdSimplex.δ (0 : Fin 3) ≫ f₁ = stdSimplex.δ (0 : Fin 3) ≫ f₀)
    (h02 : stdSimplex.δ (0 : Fin 3) ≫ f₂ = stdSimplex.δ (1 : Fin 3) ≫ f₀)
    (h12 : stdSimplex.δ (1 : Fin 3) ≫ f₂ = stdSimplex.δ (1 : Fin 3) ≫ f₁)
    (hp0 : f₀ ≫ p = stdSimplex.δ (0 : Fin 4) ≫ b)
    (hp1 : f₁ ≫ p = stdSimplex.δ (1 : Fin 4) ≫ b)
    (hp2 : f₂ ≫ p = stdSimplex.δ (2 : Fin 4) ≫ b) :
    ∃ σ : (Δ[3] : SSet.{u + 2}) ⟶ E,
      stdSimplex.δ (0 : Fin 4) ≫ σ = f₀ ∧
      stdSimplex.δ (1 : Fin 4) ≫ σ = f₁ ∧
      stdSimplex.δ (2 : Fin 4) ≫ σ = f₂ ∧
      σ ≫ p = b := by
  let faces : ∀ j : Fin 4, j ≠ (3 : Fin 4) → ((Δ[2] : SSet.{u + 2}) ⟶ E) :=
    fun j _ ↦ if j = 0 then f₀ else if j = 1 then f₁ else f₂
  have hcompat : horn.IsCompatible faces := by
    intro i j hi hj hij
    fin_cases i <;> fin_cases j <;> try contradiction
    · exact h01.symm
    · exact h02.symm
    · exact h12.symm
  have hsq : CommSq hcompat.desc (horn 3 (3 : Fin 4)).ι p b := ⟨by
    apply horn.hom_ext'
    intro j hj
    rw [← Category.assoc, hcompat.ι_desc j hj, horn.ι_ι_assoc]
    fin_cases j <;> try contradiction
    · exact hp0
    · exact hp1
    · exact hp2⟩
  have hlastEdge : LeanFormalizations.Quasicategories.lastOuterHornFinalEdge.{u + 2} 1 =
      stdSimplex.δ (0 : Fin 3) ≫ horn.ι (3 : Fin 4) 0 (by decide) := by
    apply (cancel_mono (horn 3 (3 : Fin 4)).ι).1
    refine (LeanFormalizations.Quasicategories.lastOuterHornFinalEdge_comp_inclusion 1).trans ?_
    rw [Category.assoc, horn.ι_ι]
    change stdSimplex.map _ = stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫
      stdSimplex.map (SimplexCategory.δ (0 : Fin 4))
    rw [← Functor.map_comp]
    apply congrArg stdSimplex.map
    ext i : 3
    fin_cases i <;> decide
  have hlast : LeanFormalizations.Quasicategories.lastOuterHornFinalEdge.{u + 2} 1 ≫
      hcompat.desc = stdSimplex.δ (0 : Fin 3) ≫ f₀ := by
    rw [hlastEdge, Category.assoc]
    exact congrArg (stdSimplex.δ (0 : Fin 3) ≫ ·) (hcompat.ι_desc 0 (by decide))
  obtain ⟨l⟩ := ((isCartesianEdge_iff_hasLift_lastOuterHorn p _).1 hc 1 hsq hlast).exists_lift
  refine ⟨l.l, ?_, ?_, ?_, l.fac_right⟩
  · rw [← horn.ι_ι (3 : Fin 4) 0 (by decide), Category.assoc]
    exact (congrArg (horn.ι (3 : Fin 4) 0 (by decide) ≫ ·) l.fac_left).trans
      (hcompat.ι_desc 0 (by decide))
  · rw [← horn.ι_ι (3 : Fin 4) 1 (by decide), Category.assoc]
    exact (congrArg (horn.ι (3 : Fin 4) 1 (by decide) ≫ ·) l.fac_left).trans
      (hcompat.ι_desc 1 (by decide))
  · rw [← horn.ι_ι (3 : Fin 4) 2 (by decide), Category.assoc]
    exact (congrArg (horn.ι (3 : Fin 4) 2 (by decide) ≫ ·) l.fac_left).trans
      (hcompat.ι_desc 2 (by decide))

/-- Every 1-simplex `e : Δ[1] ⟶ rTop.{u}` arises as `geometricMorphismEdge f` for some
geometric morphism `f`. -/
private theorem exists_geometricMorphismEdge_eq (e : (Δ[1] : SSet.{u + 2}) ⟶ rTop.{u}) :
    ∃ (A B : SSet.{u + 1}) (f : GeometricMorphism.{u, u + 1} A B),
      geometricMorphismEdge f = e := by
  obtain ⟨f, hf⟩ := isGeometricMorphismEdge_of_mem_rTop (SSet.yonedaEquiv e)
  refine ⟨_, _, f, ?_⟩
  apply (cancel_mono rTop.{u}.ι).1
  rw [geometricMorphismEdge_ι]
  have he_val : (SSet.yonedaEquiv e).val = SSet.yonedaEquiv (e ≫ rTop.{u}.ι) := by
    rw [SSet.yonedaEquiv_comp]; rfl
  have hsrc : catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 1
      (SSet.yonedaEquiv (e ≫ rTop.{u}.ι))) = toSmallQuasicategory f.sourceTopos := by
    apply Subtype.ext
    rw [← he_val]; rfl
  have htgt : catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 0
      (SSet.yonedaEquiv (e ≫ rTop.{u}.ι))) = toSmallQuasicategory f.targetTopos := by
    apply Subtype.ext
    rw [← he_val]; rfl
  have hce := coherentEdge_eq_symm (e ≫ rTop.{u}.ι) hsrc htgt
  have hfun : eqToHom (congrArg Subtype.val hsrc).symm ≫
      edgeFunctor (SSet.yonedaEquiv (e ≫ rTop.{u}.ι)) ≫
      eqToHom (congrArg Subtype.val htgt) = f.pushforward := by
    have hgen : ∀ {x y : (largeCatInfinity.{u}) _⦋1⦌} (h : x = y)
        (hs : vertexCarrier ((largeCatInfinity.{u}).δ 1 y) = vertexCarrier ((largeCatInfinity.{u}).δ 1 x))
        (ht : vertexCarrier ((largeCatInfinity.{u}).δ 0 y) = vertexCarrier ((largeCatInfinity.{u}).δ 0 x)),
        eqToHom hs.symm ≫ edgeFunctor y ≫ eqToHom ht = edgeFunctor x := by
      rintro x y rfl _ _; simp
    exact (hgen he_val (congrArg Subtype.val hsrc) (congrArg Subtype.val htgt)).trans hf.symm
  rw [hfun] at hce
  exact hce.symm

private theorem horizontalArrowDiagram_braiding_uncurry {A X : SSet.{u + 2}}
    (T : A ⟶ (ihom (Δ[1] : SSet.{u + 2})).obj X) :
    horizontalArrowDiagram ((β_ A (Δ[1] : SSet.{u + 2})).hom ≫ uncurry T) = T := by
  apply uncurry_injective
  apply (cancel_epi (β_ A (Δ[1] : SSet.{u + 2})).hom).1
  exact uncurry_horizontalArrowDiagram _

/-- If a 2-simplex `T : Δ[2] ⟶ Fun(Δ[1], rTop)` has `d₀ T` and `d₁ T` Cartesian over
`arrowEndpoint rTop 1` and `d₂ T ≫ arrowEndpoint rTop 1` is degenerate (constant), then the square
corresponding to `d₂ T` has categorical equivalences on both horizontal edges. -/
private theorem horizontal_categoricalEquivalences_of_cartesian_triangle
    (T : (Δ[2] : SSet.{u + 2}) ⟶ (ihom (Δ[1] : SSet.{u + 2})).obj (rTop.{u} : SSet.{u + 2}))
    (hd0 : IsCartesianEdge (arrowEndpoint (rTop.{u} : SSet.{u + 2}) 1) (stdSimplex.δ (0 : Fin 3) ≫ T))
    (hd1 : IsCartesianEdge (arrowEndpoint (rTop.{u} : SSet.{u + 2}) 1) (stdSimplex.δ (1 : Fin 3) ≫ T))
    (v : (rTop.{u} : SSet.{u + 2}) _⦋0⦌)
    (hdeg : (stdSimplex.δ (2 : Fin 3) ≫ T) ≫ arrowEndpoint (rTop.{u} : SSet.{u + 2}) 1 =
      SSet.const v) :
    SSet.categoricalEquivalences (ProperGeometricMorphisms.squareTop ((β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫
      uncurry (stdSimplex.δ (2 : Fin 3) ≫ T))) ∧
    SSet.categoricalEquivalences (ProperGeometricMorphisms.squareBottom ((β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫
      uncurry (stdSimplex.δ (2 : Fin 3) ≫ T))) := by
  let E := (ihom (Δ[1] : SSet.{u + 2})).obj (rTop.{u} : SSet.{u + 2})
  let t := arrowEndpoint (rTop.{u} : SSet.{u + 2}) 1
  have : E.Quasicategory := functorSimplicialSet_quasicategory _ _
  have : InnerFibration t := arrowTarget_innerFibration
  let v₀ := T.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  let v₁ := T.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)
  let v₂ := T.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 2)
  have hv_eq (i : Fin 3) (j : Fin 2) (k : Fin 3)
      (h : SimplexCategory.δ j ≫ SimplexCategory.δ i = SimplexCategory.const ⦋0⦌ ⦋2⦌ k) :
      E.δ j (SSet.yonedaEquiv (stdSimplex.δ i ≫ T)) = T.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm k) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
    change SSet.yonedaEquiv ((stdSimplex.map (SimplexCategory.δ j) ≫
      stdSimplex.map (SimplexCategory.δ i)) ≫ T) = _
    rw [← Functor.map_comp, h, SSet.yonedaEquiv_comp]
    apply congrArg (T.app (op ⦋0⦌))
    exact stdSimplex.objEquiv.injective (by ext x; fin_cases x; rfl)
  let f₂ : Edge v₀ v₁ := Edge.mk (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ T))
    (hv_eq 2 1 0 (by ext x; fin_cases x; rfl)) (hv_eq 2 0 1 (by ext x; fin_cases x; rfl))
  let f₀ : Edge v₁ v₂ := Edge.mk (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ T))
    (hv_eq 0 1 1 (by ext x; fin_cases x; rfl)) (hv_eq 0 0 2 (by ext x; fin_cases x; rfl))
  let f₁ : Edge v₀ v₂ := Edge.mk (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ T))
    (hv_eq 1 1 0 (by ext x; fin_cases x; rfl)) (hv_eq 1 0 2 (by ext x; fin_cases x; rfl))
  have hcomp : homMk f₂ ≫ homMk f₀ = homMk f₁ := by
    have hcs : Edge.CompStruct f₂ f₀ f₁ :=
      Edge.CompStruct.mk (SSet.yonedaEquiv T)
        (stdSimplex.yonedaEquiv_δ_comp _ _).symm
        (stdSimplex.yonedaEquiv_δ_comp _ _).symm
        (stdSimplex.yonedaEquiv_δ_comp _ _).symm
    exact SSet.HomotopyCategory.homMk_comp_homMk hcs
  have hc0 : IsCartesianHom t (homMk f₀) :=
    (isCartesianHom_homMk_iff f₀).2 (by simpa [f₀] using hd0)
  have hc1 : IsCartesianHom t (homMk f₁) :=
    (isCartesianHom_homMk_iff f₁).2 (by simpa [f₁] using hd1)
  have hc2 : IsCartesianHom t (homMk f₂) := by
    rw [← hc0.comp_iff, hcomp]
    exact hc1
  have hBaseIso : IsIso ((mapHomotopyCategory t).map (homMk f₂)) := by
    change IsIso (homMk (f₂.map t))
    have hmap_eq : (f₂.map t).edge = (rTop.{u} : SSet.{u + 2}).σ 0 v := by
      have h1 : SSet.yonedaEquiv.symm (f₂.map t).edge = SSet.const v := by
        rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
        simpa [f₂] using hdeg
      have h2 := congrArg SSet.yonedaEquiv h1
      rw [Equiv.apply_symm_apply, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)),
        stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const] at h2
      exact h2
    exact (isIso_homMk_iff_nonempty_invStruct (f₂.map t)).2
      ⟨(Edge.InvStruct.invStructId v).ofEq hmap_eq.symm⟩
  have hf₂Iso : IsIso (homMk f₂) := hc2.isIso hBaseIso
  let sq := (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫ uncurry (stdSimplex.δ (2 : Fin 3) ≫ T)
  have hHoriz : horizontalArrowDiagram sq = stdSimplex.δ (2 : Fin 3) ≫ T :=
    horizontalArrowDiagram_braiding_uncurry _
  have hEdgeIso : ∀ (ep : E ⟶ rTop.{u}) (side : (Δ[1] : SSet.{u + 2}) ⟶ rTop.{u}),
      stdSimplex.δ (2 : Fin 3) ≫ T ≫ ep = side →
      SSet.categoricalEquivalences (edgeFunctor (SSet.yonedaEquiv (side ≫ rTop.{u}.ι))) := by
    intro ep side hside
    have hiso1 : IsIso (homMk (f₂.map ep)) :=
      show IsIso ((mapHomotopyCategory ep).map (homMk f₂)) from inferInstance
    have hedge : (f₂.map ep).edge = SSet.yonedaEquiv side := by
      apply SSet.yonedaEquiv.symm.injective
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Equiv.symm_apply_apply]
      have hf₂e : SSet.yonedaEquiv.symm f₂.edge = stdSimplex.δ (2 : Fin 3) ≫ T :=
        Equiv.symm_apply_apply _ _
      rw [hf₂e, Category.assoc, hside]
    obtain ⟨I⟩ := (isIso_homMk_iff_nonempty_invStruct (f₂.map ep)).1 hiso1
    have hiso2 : IsIso (homMk (Edge.mk' (SSet.yonedaEquiv side))) :=
      (isIso_homMk_iff_nonempty_invStruct _).2 ⟨I.ofEq hedge⟩
    have hsub : (SSet.yonedaEquiv side).1 = SSet.yonedaEquiv (side ≫ rTop.{u}.ι) := by
      rw [SSet.yonedaEquiv_comp]; rfl
    rw [← hsub]
    exact (isIso_homMk_rTop_iff _).1 hiso2
  have hTopRaw : SSet.categoricalEquivalences
      (edgeFunctor (SSet.yonedaEquiv (squareTopEdge sq ≫ rTop.{u}.ι))) :=
    hEdgeIso (arrowEndpoint (rTop.{u} : SSet.{u + 2}) 0) (squareTopEdge sq) (by
      rw [← Category.assoc, ← hHoriz, horizontalArrowDiagram_endpoint_zero]; rfl)
  have hBotRaw : SSet.categoricalEquivalences
      (edgeFunctor (SSet.yonedaEquiv (squareBottomEdge sq ≫ rTop.{u}.ι))) :=
    hEdgeIso (arrowEndpoint (rTop.{u} : SSet.{u + 2}) 1) (squareBottomEdge sq) (by
      rw [← Category.assoc, ← hHoriz, horizontalArrowDiagram_endpoint_one]; rfl)
  exact
    ⟨SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
      (SSet.categoricalEquivalences.comp_mem _ _ hTopRaw (SSet.categoricalEquivalences.of_isIso _)),
     SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
      (SSet.categoricalEquivalences.comp_mem _ _ hBotRaw (SSet.categoricalEquivalences.of_isIso _))⟩

/-! #### Simplicial face/degeneracy identities -/

private theorem δ_comp_δ_eq {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 3))
    (i' : Fin (n + 2)) (j' : Fin (n + 3))
    (h : ∀ k : Fin (n + 1), j.succAbove (i.succAbove k) = j'.succAbove (i'.succAbove k)) :
    (stdSimplex.δ i ≫ stdSimplex.δ j : (Δ[n] : SSet.{u + 2}) ⟶ Δ[n + 2]) =
      stdSimplex.δ i' ≫ stdSimplex.δ j' := by
  change stdSimplex.map (SimplexCategory.δ i) ≫ stdSimplex.map (SimplexCategory.δ j) =
    stdSimplex.map (SimplexCategory.δ i') ≫ stdSimplex.map (SimplexCategory.δ j')
  rw [← Functor.map_comp, ← Functor.map_comp]
  apply congrArg stdSimplex.map
  ext k; exact congrArg Fin.val (h k)

private theorem δ_comp_σ_eq_const {X : SSet.{u + 2}} (e : (Δ[1] : SSet.{u + 2}) ⟶ X)
    (v : X _⦋0⦌) (hv : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e) = v) :
    stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) ≫ e = SSet.const v := by
  have h1 : (stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) :
      (Δ[1] : SSet.{u + 2}) ⟶ Δ[1]) =
      stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2) := by
    change stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫
        stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) =
      stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) ≫
        stdSimplex.map (SimplexCategory.δ (1 : Fin 2))
    rw [← Functor.map_comp, ← Functor.map_comp]
    apply congrArg stdSimplex.map
    ext k; fin_cases k <;> rfl
  rw [← Category.assoc, h1, Category.assoc]
  have h2 : stdSimplex.δ (1 : Fin 2) ≫ e = SSet.const v := by
    apply SSet.yonedaEquiv.injective
    rw [hv, SSet.yonedaEquiv_const]
  rw [h2, SSet.comp_const]

private theorem δ_comp_σ1_eq_const {X : SSet.{u + 2}} (e : (Δ[1] : SSet.{u + 2}) ⟶ X)
    (v : X _⦋0⦌) (hv : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ e) = v) :
    stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) ≫ e = SSet.const v := by
  have h1 : (stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) :
      (Δ[1] : SSet.{u + 2}) ⟶ Δ[1]) =
      stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (0 : Fin 2) := by
    change stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫
        stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) =
      stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) ≫
        stdSimplex.map (SimplexCategory.δ (0 : Fin 2))
    rw [← Functor.map_comp, ← Functor.map_comp]
    apply congrArg stdSimplex.map
    ext k; fin_cases k <;> rfl
  rw [← Category.assoc, h1, Category.assoc]
  have h2 : stdSimplex.δ (0 : Fin 2) ≫ e = SSet.const v := by
    apply SSet.yonedaEquiv.injective
    rw [hv, SSet.yonedaEquiv_const]
  rw [h2, SSet.comp_const]

private theorem δ_comp_σ_id_std (i : Fin 3) (j : Fin 2)
    (h : SimplexCategory.δ i ≫ SimplexCategory.σ j = 𝟙 ⦋1⦌) :
    (stdSimplex.δ i ≫ stdSimplex.σ j : (Δ[1] : SSet.{u + 2}) ⟶ Δ[1]) = 𝟙 Δ[1] := by
  rw [← stdSimplex.map_id]
  change stdSimplex.map (SimplexCategory.δ i) ≫ stdSimplex.map (SimplexCategory.σ j) =
    stdSimplex.map (𝟙 ⦋1⦌)
  rw [← Functor.map_comp, h]

private theorem δ_zero_σ_zero_std :
    (stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) :
      (Δ[1] : SSet.{u + 2}) ⟶ Δ[1]) = 𝟙 Δ[1] :=
  δ_comp_σ_id_std 0 0 (by ext k; fin_cases k <;> rfl)

private theorem δ_one_σ_zero_std :
    (stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) :
      (Δ[1] : SSet.{u + 2}) ⟶ Δ[1]) = 𝟙 Δ[1] :=
  δ_comp_σ_id_std 1 0 (by ext k; fin_cases k <;> rfl)

private theorem δ_one_σ_one_std :
    (stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) :
      (Δ[1] : SSet.{u + 2}) ⟶ Δ[1]) = 𝟙 Δ[1] :=
  δ_comp_σ_id_std 1 1 (by ext k; fin_cases k <;> rfl)

private theorem δ_two_σ_one_std :
    (stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) :
      (Δ[1] : SSet.{u + 2}) ⟶ Δ[1]) = 𝟙 Δ[1] :=
  δ_comp_σ_id_std 2 1 (by ext k; fin_cases k <;> rfl)

/-- Helper identifying the `k`-th face of `horizontalArrowDiagram P` with `horizontalArrowDiagram`
of the corresponding square inclusion. -/
private theorem horizontalArrowDiagram_squareFace {X : SSet.{u + 2}}
    (P : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ X) :
    stdSimplex.δ (0 : Fin 3) ≫ horizontalArrowDiagram P =
      horizontalArrowDiagram (rightSquareInclusion ≫ P) ∧
    stdSimplex.δ (1 : Fin 3) ≫ horizontalArrowDiagram P =
      horizontalArrowDiagram (outerSquareInclusion ≫ P) ∧
    stdSimplex.δ (2 : Fin 3) ≫ horizontalArrowDiagram P =
      horizontalArrowDiagram (leftSquareInclusion ≫ P) :=
  ⟨(horizontalArrowDiagram_comp (stdSimplex.δ (0 : Fin 3)) P).symm,
   (horizontalArrowDiagram_comp (stdSimplex.δ (1 : Fin 3)) P).symm,
   (horizontalArrowDiagram_comp (stdSimplex.δ (2 : Fin 3)) P).symm⟩

/-- For any 2-simplex `T : Δ[2] ⟶ Fun(Δ[1], X)`, the left, right, and outer squares of the
uncurried rectangle `P = (β_ Δ[2] Δ[1]).hom ≫ uncurry T` are the uncurried faces of `T`. -/
private theorem uncurry_prism_faces {X : SSet.{u + 2}}
    (T : (Δ[2] : SSet.{u + 2}) ⟶ (ihom (Δ[1] : SSet.{u + 2})).obj X) :
    let P := (β_ (Δ[2] : SSet.{u + 2}) Δ[1]).hom ≫ uncurry T
    leftSquareInclusion ≫ P = (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫ uncurry (stdSimplex.δ (2 : Fin 3) ≫ T) ∧
    rightSquareInclusion ≫ P = (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫ uncurry (stdSimplex.δ (0 : Fin 3) ≫ T) ∧
    outerSquareInclusion ≫ P = (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫ uncurry (stdSimplex.δ (1 : Fin 3) ≫ T) := by
  intro P
  have hP : horizontalArrowDiagram P = T := horizontalArrowDiagram_braiding_uncurry T
  have hface (k : Fin 3) :
      ((stdSimplex.δ k ▷ (Δ[1] : SSet.{u + 2})) ≫ P) =
        (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫ uncurry (stdSimplex.δ k ≫ T) := by
    rw [← uncurry_horizontalArrowDiagram ((stdSimplex.δ k ▷ Δ[1]) ≫ P),
      horizontalArrowDiagram_comp, hP]
  exact ⟨hface 2, hface 0, hface 1⟩

/-- Helper identifying the `2`-vertex of `horizontalArrowDiagram R` with `rectangleRightEdge R`. -/
private theorem horizontalArrowDiagram_vertex_two {X : SSet.{u + 2}}
    (R : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ X) :
    (β_ (Δ[0] : SSet.{u + 2}) (Δ[1] : SSet.{u + 2})).hom ≫
        uncurry (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫ horizontalArrowDiagram R) =
      snd (Δ[0] : SSet.{u + 2}) Δ[1] ≫ leftCylinderEndpoint 1 Δ[1] ≫ rightSquareInclusion ≫ R := by
  have hShape : (stdSimplex.δ (0 : Fin 2) ▷ (Δ[1] : SSet.{u + 2})) =
      snd (Δ[0] : SSet.{u + 2}) Δ[1] ≫ leftCylinderEndpoint 1 Δ[1] := by
    apply CartesianMonoidalCategory.hom_ext
    · apply NatTrans.ext; funext ⟨⟨d⟩⟩; apply ConcreteCategory.hom_ext; rintro ⟨x, y⟩
      apply stdSimplex.ext; intro k
      change (SimplexCategory.δ (0 : Fin 2)).toOrderHom (x.down.toOrderHom k) = 1
      have hx : x.down.toOrderHom k = 0 := Fin.eq_zero _
      rw [hx]; rfl
    · apply NatTrans.ext; funext ⟨⟨d⟩⟩; apply ConcreteCategory.hom_ext; rintro ⟨x, y⟩
      rfl
  rw [(horizontalArrowDiagram_squareFace R).1, uncurry_natural_left,
    ← BraidedCategory.braiding_naturality_left_assoc, uncurry_horizontalArrowDiagram,
    ← Category.assoc (snd _ _), ← hShape]

/-- Bundled output of the four base-simplex fillings in `C` connecting two 2-simplices `b_can`
and `b_R` that share their `(0 → 1)` edge `f_edge` and final vertex `z`. -/
private structure BaseComparisonData {C : SSet.{u + 2}}
    (b_can b_R : (Δ[2] : SSet.{u + 2}) ⟶ C) (f_edge : (Δ[1] : SSet.{u + 2}) ⟶ C)
    (y' y'' : C _⦋0⦌) where
  b_tri0 : (Δ[2] : SSet.{u + 2}) ⟶ C
  b_tri1 : (Δ[2] : SSet.{u + 2}) ⟶ C
  b_tet0 : (Δ[3] : SSet.{u + 2}) ⟶ C
  b_tet1 : (Δ[3] : SSet.{u + 2}) ⟶ C
  b_diag : (Δ[2] : SSet.{u + 2}) ⟶ C
  tri0_0 : stdSimplex.δ (0 : Fin 3) ≫ b_tri0 = stdSimplex.δ (0 : Fin 3) ≫ b_can
  tri0_1 : stdSimplex.δ (1 : Fin 3) ≫ b_tri0 = stdSimplex.δ (0 : Fin 3) ≫ b_R
  tri0_2 : stdSimplex.δ (2 : Fin 3) ≫ b_tri0 = SSet.const y'
  tri1_0 : stdSimplex.δ (0 : Fin 3) ≫ b_tri1 = stdSimplex.δ (1 : Fin 3) ≫ b_can
  tri1_1 : stdSimplex.δ (1 : Fin 3) ≫ b_tri1 = stdSimplex.δ (1 : Fin 3) ≫ b_R
  tri1_2 : stdSimplex.δ (2 : Fin 3) ≫ b_tri1 = SSet.const y''
  tet0_0 : stdSimplex.δ (0 : Fin 4) ≫ b_tet0 = b_can
  tet0_1 : stdSimplex.δ (1 : Fin 4) ≫ b_tet0 = b_diag
  tet0_2 : stdSimplex.δ (2 : Fin 4) ≫ b_tet0 = b_tri1
  tet0_3 : stdSimplex.δ (3 : Fin 4) ≫ b_tet0 = stdSimplex.σ (0 : Fin 2) ≫ f_edge
  tet1_0 : stdSimplex.δ (0 : Fin 4) ≫ b_tet1 = b_tri0
  tet1_1 : stdSimplex.δ (1 : Fin 4) ≫ b_tet1 = b_diag
  tet1_2 : stdSimplex.δ (2 : Fin 4) ≫ b_tet1 = b_R

/-- Build the four connecting base simplices in any quasicategory `C` with a final vertex `z`. -/
private theorem exists_baseComparisonData {C : SSet.{u + 2}} [C.Quasicategory] {z : C _⦋0⦌}
    (hz : IsFinal C z)
    (b_can b_R : (Δ[2] : SSet.{u + 2}) ⟶ C) (f_edge : (Δ[1] : SSet.{u + 2}) ⟶ C)
    (h_d2_bR : stdSimplex.δ (2 : Fin 3) ≫ b_R = f_edge)
    (h_d2_bcan : stdSimplex.δ (2 : Fin 3) ≫ b_can = f_edge)
    (h_b_v2 : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫ b_can) = z)
    (h_b_v2_eq : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫ b_can =
      stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫ b_R) :
    Nonempty (BaseComparisonData b_can b_R f_edge
      (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ f_edge))
      (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ f_edge))) := by
  let y' : C _⦋0⦌ := SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ f_edge)
  let y'' : C _⦋0⦌ := SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ f_edge)
  have hy'_bcan0 : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫ b_can = SSet.const y' := by
    rw [← Category.assoc, δ_comp_δ_eq 1 0 0 2 (by decide), Category.assoc, h_d2_bcan]
    apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
  have hy'_bR0 : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫ b_R = SSet.const y' := by
    rw [← Category.assoc, δ_comp_δ_eq 1 0 0 2 (by decide), Category.assoc, h_d2_bR]
    apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
  have hy''_bcan1 : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) ≫ b_can = SSet.const y'' := by
    rw [← Category.assoc, δ_comp_δ_eq 1 1 1 2 (by decide), Category.assoc, h_d2_bcan]
    apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
  have hy''_bR1 : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) ≫ b_R = SSet.const y'' := by
    rw [← Category.assoc, δ_comp_δ_eq 1 1 1 2 (by decide), Category.assoc, h_d2_bR]
    apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
  have hδ01 : (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) :
      (Δ[0] : SSet.{u + 2}) ⟶ Δ[2]) = stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) :=
    δ_comp_δ_eq 0 1 0 0 (by decide)
  have h_b_v2_d1 : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) ≫ b_can =
      stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) ≫ b_R := by
    rw [← Category.assoc, hδ01, Category.assoc, h_b_v2_eq, ← Category.assoc, ← hδ01, Category.assoc]
  obtain ⟨b_tri0, hb_tri0_0, hb_tri0_1, hb_tri0_2⟩ := exists_twoSimplex_of_isFinal
    hz (stdSimplex.δ (0 : Fin 3) ≫ b_can) (stdSimplex.δ (0 : Fin 3) ≫ b_R)
    (SSet.const y') h_b_v2_eq (by rw [hy'_bcan0, SSet.comp_const])
    (by rw [hy'_bR0, SSet.comp_const]) h_b_v2
  obtain ⟨b_tri1, hb_tri1_0, hb_tri1_1, hb_tri1_2⟩ := exists_twoSimplex_of_isFinal
    hz (stdSimplex.δ (1 : Fin 3) ≫ b_can) (stdSimplex.δ (1 : Fin 3) ≫ b_R)
    (SSet.const y'') h_b_v2_d1 (by rw [hy''_bcan1, SSet.comp_const])
    (by rw [hy''_bR1, SSet.comp_const]) (by rw [← Category.assoc, hδ01, Category.assoc]; exact h_b_v2)
  obtain ⟨b_tet0, hb_tet0_0, hb_tet0_2, hb_tet0_3⟩ := exists_threeSimplex_of_horn31
    b_can b_tri1 (stdSimplex.σ (0 : Fin 2) ≫ f_edge)
    hb_tri1_0
    (by rw [← Category.assoc, δ_zero_σ_zero_std, Category.id_comp, h_d2_bcan])
    (by rw [hb_tri1_2]; exact δ_comp_σ_eq_const f_edge y'' rfl)
  let b_diag : (Δ[2] : SSet.{u + 2}) ⟶ C := stdSimplex.δ (1 : Fin 4) ≫ b_tet0
  have hb_diag_0 : stdSimplex.δ (0 : Fin 3) ≫ b_diag = stdSimplex.δ (0 : Fin 3) ≫ b_can := by
    dsimp only [b_diag]
    rw [← Category.assoc, δ_comp_δ_eq 0 1 0 0 (by decide), Category.assoc, hb_tet0_0]
  have hb_diag_1 : stdSimplex.δ (1 : Fin 3) ≫ b_diag = stdSimplex.δ (1 : Fin 3) ≫ b_R := by
    dsimp only [b_diag]
    rw [← Category.assoc, δ_comp_δ_eq 1 1 1 2 (by decide), Category.assoc, hb_tet0_2, hb_tri1_1]
  have hb_diag_2 : stdSimplex.δ (2 : Fin 3) ≫ b_diag = f_edge := by
    dsimp only [b_diag]
    rw [← Category.assoc, δ_comp_δ_eq 2 1 1 3 (by decide), Category.assoc,
      hb_tet0_3, ← Category.assoc, δ_one_σ_zero_std, Category.id_comp]
  obtain ⟨b_tet1, hb_tet1_0, hb_tet1_1, hb_tet1_2, _⟩ := exists_threeSimplex_of_isFinal
    hz b_tri0 b_diag b_R (stdSimplex.σ (1 : Fin 2) ≫ f_edge)
    (by rw [hb_diag_0, hb_tri0_0])
    (by rw [hb_tri0_1])
    (by rw [hb_tri0_2]; exact δ_comp_σ1_eq_const f_edge y' rfl)
    (by rw [hb_diag_1])
    (by rw [← Category.assoc, δ_one_σ_one_std, Category.id_comp, hb_diag_2])
    (by rw [← Category.assoc, δ_two_σ_one_std, Category.id_comp, h_d2_bR])
    (by rw [hb_tri0_0]; exact h_b_v2)
  exact ⟨⟨b_tri0, b_tri1, b_tet0, b_tet1, b_diag,
    hb_tri0_0, hb_tri0_1, hb_tri0_2,
    hb_tri1_0, hb_tri1_1, hb_tri1_2,
    hb_tet0_0, rfl, hb_tet0_2, hb_tet0_3,
    hb_tet1_0, hb_tet1_1, hb_tet1_2⟩⟩

/-- Two horizontal prisms `P₀, P₁` in `rTop.{u}` connecting `leftSquareInclusion ≫ R_can` to
`leftSquareInclusion ≫ R` through horizontal categorical equivalences. -/
private structure ComparisonPrisms (R_can R : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u}) where
  P₀ : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u}
  P₁ : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u}
  right0 : rightSquareInclusion ≫ P₀ = leftSquareInclusion ≫ R_can
  left1 : leftSquareInclusion ≫ P₁ = leftSquareInclusion ≫ R
  outerEq : outerSquareInclusion ≫ P₁ = outerSquareInclusion ≫ P₀
  left0_topEq : SSet.categoricalEquivalences (ProperGeometricMorphisms.squareTop (leftSquareInclusion ≫ P₀))
  left0_botEq : SSet.categoricalEquivalences (ProperGeometricMorphisms.squareBottom (leftSquareInclusion ≫ P₀))
  right1_topEq : SSet.categoricalEquivalences (ProperGeometricMorphisms.squareTop (rightSquareInclusion ≫ P₁))
  right1_botEq : SSet.categoricalEquivalences (ProperGeometricMorphisms.squareBottom (rightSquareInclusion ≫ P₁))

/-- The two vertical comparison triangles `T_right` and `T_outer` in `Fun(Δ[1], rTop)` comparing
Cartesian lifts of `R_can` and `R` over `b_tri0` and `b_tri1`. -/
private structure ComparisonTriangles
    (R_can R : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u})
    (b_tri0 b_tri1 : (Δ[2] : SSet.{u + 2}) ⟶ rTop.{u}) where
  T_right : (Δ[2] : SSet.{u + 2}) ⟶ (ihom (Δ[1] : SSet.{u + 2})).obj (rTop.{u} : SSet.{u + 2})
  T_outer : (Δ[2] : SSet.{u + 2}) ⟶ (ihom (Δ[1] : SSet.{u + 2})).obj (rTop.{u} : SSet.{u + 2})
  Tr_0 : stdSimplex.δ (0 : Fin 3) ≫ T_right = stdSimplex.δ (0 : Fin 3) ≫ horizontalArrowDiagram R_can
  Tr_1 : stdSimplex.δ (1 : Fin 3) ≫ T_right = stdSimplex.δ (0 : Fin 3) ≫ horizontalArrowDiagram R
  Tr_p : T_right ≫ arrowEndpoint (rTop.{u} : SSet.{u + 2}) 1 = b_tri0
  To_0 : stdSimplex.δ (0 : Fin 3) ≫ T_outer = stdSimplex.δ (1 : Fin 3) ≫ horizontalArrowDiagram R_can
  To_1 : stdSimplex.δ (1 : Fin 3) ≫ T_outer = stdSimplex.δ (1 : Fin 3) ≫ horizontalArrowDiagram R
  To_p : T_outer ≫ arrowEndpoint (rTop.{u} : SSet.{u + 2}) 1 = b_tri1
  e₁_topEq : SSet.categoricalEquivalences
    (ProperGeometricMorphisms.squareTop
      ((β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫ uncurry (stdSimplex.δ (2 : Fin 3) ≫ T_right)))
  e₁_botEq : SSet.categoricalEquivalences
    (ProperGeometricMorphisms.squareBottom
      ((β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫ uncurry (stdSimplex.δ (2 : Fin 3) ≫ T_right)))
  e₀_topEq : SSet.categoricalEquivalences
    (ProperGeometricMorphisms.squareTop
      ((β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫ uncurry (stdSimplex.δ (2 : Fin 3) ≫ T_outer)))
  e₀_botEq : SSet.categoricalEquivalences
    (ProperGeometricMorphisms.squareBottom
      ((β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫ uncurry (stdSimplex.δ (2 : Fin 3) ≫ T_outer)))

/-- Construct `ComparisonTriangles` via two Cartesian `Λ²₂` horn lifts. -/
private theorem exists_comparisonTriangles
    (R_can R : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u})
    (f_edge : (Δ[1] : SSet.{u + 2}) ⟶ rTop.{u})
    (hFR_cart0 : IsCartesianEdge (arrowEndpoint (rTop.{u} : SSet.{u + 2}) 1)
      (stdSimplex.δ (0 : Fin 3) ≫ horizontalArrowDiagram R))
    (hFR_cart1 : IsCartesianEdge (arrowEndpoint (rTop.{u} : SSet.{u + 2}) 1)
      (stdSimplex.δ (1 : Fin 3) ≫ horizontalArrowDiagram R))
    (hFcan_cart0 : IsCartesianEdge (arrowEndpoint (rTop.{u} : SSet.{u + 2}) 1)
      (stdSimplex.δ (0 : Fin 3) ≫ horizontalArrowDiagram R_can))
    (hFcan_cart1 : IsCartesianEdge (arrowEndpoint (rTop.{u} : SSet.{u + 2}) 1)
      (stdSimplex.δ (1 : Fin 3) ≫ horizontalArrowDiagram R_can))
    (h_F_v2 : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫ horizontalArrowDiagram R_can =
      stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫ horizontalArrowDiagram R)
    (B : BaseComparisonData
      (horizontalArrowDiagram R_can ≫ arrowEndpoint (rTop.{u} : SSet.{u + 2}) 1)
      (horizontalArrowDiagram R ≫ arrowEndpoint (rTop.{u} : SSet.{u + 2}) 1)
      f_edge
      (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ f_edge))
      (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ f_edge))) :
    Nonempty (ComparisonTriangles R_can R B.b_tri0 B.b_tri1) := by
  let t := arrowEndpoint (rTop.{u} : SSet.{u + 2}) 1
  have : InnerFibration t := arrowTarget_innerFibration
  let F_R := horizontalArrowDiagram R
  let F_can := horizontalArrowDiagram R_can
  let y' := SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ f_edge)
  let y'' := SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ f_edge)
  have h_F_v2_d1 : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) ≫ F_can =
      stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) ≫ F_R := by
    have hδ : (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) :
        (Δ[0] : SSet.{u + 2}) ⟶ Δ[2]) = stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) :=
      δ_comp_δ_eq 0 1 0 0 (by decide)
    rw [← Category.assoc, hδ, Category.assoc, h_F_v2, ← Category.assoc, ← hδ, Category.assoc]
  obtain ⟨T_right, hTr_0, hTr_1, hTr_p⟩ := exists_lift_horn22_of_isCartesian t
    (stdSimplex.δ (0 : Fin 3) ≫ F_can) (stdSimplex.δ (0 : Fin 3) ≫ F_R) B.b_tri0
    hFcan_cart0 h_F_v2
    (by rw [Category.assoc, B.tri0_0]) (by rw [Category.assoc, B.tri0_1])
  have he₁_deg : (stdSimplex.δ (2 : Fin 3) ≫ T_right) ≫ t = SSet.const y' := by
    rw [Category.assoc, hTr_p, B.tri0_2]
  have he₁_equiv := horizontal_categoricalEquivalences_of_cartesian_triangle T_right
    (hTr_0.symm ▸ hFcan_cart0) (hTr_1.symm ▸ hFR_cart0) y' he₁_deg
  obtain ⟨T_outer, hTo_0, hTo_1, hTo_p⟩ := exists_lift_horn22_of_isCartesian t
    (stdSimplex.δ (1 : Fin 3) ≫ F_can) (stdSimplex.δ (1 : Fin 3) ≫ F_R) B.b_tri1
    hFcan_cart1 h_F_v2_d1
    (by rw [Category.assoc, B.tri1_0]) (by rw [Category.assoc, B.tri1_1])
  have he₀_deg : (stdSimplex.δ (2 : Fin 3) ≫ T_outer) ≫ t = SSet.const y'' := by
    rw [Category.assoc, hTo_p, B.tri1_2]
  have he₀_equiv := horizontal_categoricalEquivalences_of_cartesian_triangle T_outer
    (hTo_0.symm ▸ hFcan_cart1) (hTo_1.symm ▸ hFR_cart1) y'' he₀_deg
  exact ⟨⟨T_right, T_outer, hTr_0, hTr_1, hTr_p, hTo_0, hTo_1, hTo_p,
    he₁_equiv.1, he₁_equiv.2, he₀_equiv.1, he₀_equiv.2⟩⟩

/-- Construct `ComparisonPrisms R_can R` from `ComparisonTriangles` via three horn fillings
(`Λ²₁`, `Λ³₁`, and Cartesian `Λ³₃`) in `Fun(Δ[1], rTop)` over `arrowEndpoint rTop 1`. -/
private theorem exists_comparisonPrisms
    (R_can R : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u})
    (f_edge : (Δ[1] : SSet.{u + 2}) ⟶ rTop.{u})
    (hFR_cart0 : IsCartesianEdge (arrowEndpoint (rTop.{u} : SSet.{u + 2}) 1)
      (stdSimplex.δ (0 : Fin 3) ≫ horizontalArrowDiagram R))
    (hFR_cart1 : IsCartesianEdge (arrowEndpoint (rTop.{u} : SSet.{u + 2}) 1)
      (stdSimplex.δ (1 : Fin 3) ≫ horizontalArrowDiagram R))
    (hFcan_cart0 : IsCartesianEdge (arrowEndpoint (rTop.{u} : SSet.{u + 2}) 1)
      (stdSimplex.δ (0 : Fin 3) ≫ horizontalArrowDiagram R_can))
    (hFcan_cart1 : IsCartesianEdge (arrowEndpoint (rTop.{u} : SSet.{u + 2}) 1)
      (stdSimplex.δ (1 : Fin 3) ≫ horizontalArrowDiagram R_can))
    (h_d2_bcan : stdSimplex.δ (2 : Fin 3) ≫
      (horizontalArrowDiagram R_can ≫ arrowEndpoint (rTop.{u} : SSet.{u + 2}) 1) = f_edge)
    (h_F_v2 : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫ horizontalArrowDiagram R_can =
      stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫ horizontalArrowDiagram R)
    (B : BaseComparisonData
      (horizontalArrowDiagram R_can ≫ arrowEndpoint (rTop.{u} : SSet.{u + 2}) 1)
      (horizontalArrowDiagram R ≫ arrowEndpoint (rTop.{u} : SSet.{u + 2}) 1)
      f_edge
      (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ f_edge))
      (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ f_edge))) :
    Nonempty (ComparisonPrisms R_can R) := by
  obtain ⟨CT⟩ := exists_comparisonTriangles R_can R f_edge
    hFR_cart0 hFR_cart1 hFcan_cart0 hFcan_cart1 h_F_v2 B
  let E := (ihom (Δ[1] : SSet.{u + 2})).obj (rTop.{u} : SSet.{u + 2})
  let t : E ⟶ rTop.{u} := arrowEndpoint (rTop.{u} : SSet.{u + 2}) 1
  have : InnerFibration t := arrowTarget_innerFibration
  let F_R : (Δ[2] : SSet.{u + 2}) ⟶ E := horizontalArrowDiagram R
  let F_can : (Δ[2] : SSet.{u + 2}) ⟶ E := horizontalArrowDiagram R_can
  let y'' : (rTop.{u} : SSet.{u + 2}) _⦋0⦌ := SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ f_edge)
  let e₁ : (Δ[1] : SSet.{u + 2}) ⟶ E := stdSimplex.δ (2 : Fin 3) ≫ CT.T_right
  let e₀ : (Δ[1] : SSet.{u + 2}) ⟶ E := stdSimplex.δ (2 : Fin 3) ≫ CT.T_outer
  have he₀_deg : e₀ ≫ t = SSet.const y'' := by
    dsimp only [e₀]; rw [Category.assoc, CT.To_p, B.tri1_2]
  have h02_T0 : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ F_can =
      stdSimplex.δ (0 : Fin 2) ≫ e₀ := by
    dsimp only [e₀]
    rw [← Category.assoc, δ_comp_δ_eq 1 2 1 1 (by decide), Category.assoc,
      ← Category.assoc (stdSimplex.δ (0 : Fin 2)), δ_comp_δ_eq 0 2 1 0 (by decide),
      Category.assoc, CT.To_0]
  obtain ⟨T₀, hT0_0, hT0_2, hT0_p⟩ := exists_lift_horn21 t
    (stdSimplex.δ (2 : Fin 3) ≫ F_can) e₀ (stdSimplex.σ (0 : Fin 2) ≫ f_edge) h02_T0
    (by rw [Category.assoc, ← Category.assoc (stdSimplex.δ (0 : Fin 3)), δ_zero_σ_zero_std,
      Category.id_comp, h_d2_bcan])
    (by rw [he₀_deg, δ_comp_σ_eq_const f_edge y'' rfl])
  let diag : (Δ[1] : SSet.{u + 2}) ⟶ E := stdSimplex.δ (1 : Fin 3) ≫ T₀
  obtain ⟨U₀, hU0_0, hU0_2, hU0_3, hU0_p⟩ := exists_lift_horn31 t
    F_can CT.T_outer T₀ B.b_tet0
    CT.To_0 hT0_0 hT0_2
    (by rw [B.tet0_0]) (by rw [CT.To_p, B.tet0_2]) (by rw [hT0_p, B.tet0_3])
  let T_diag : (Δ[2] : SSet.{u + 2}) ⟶ E := stdSimplex.δ (1 : Fin 4) ≫ U₀
  have hTdiag_0 : stdSimplex.δ (0 : Fin 3) ≫ T_diag = stdSimplex.δ (0 : Fin 3) ≫ F_can := by
    dsimp only [T_diag]
    rw [← Category.assoc, δ_comp_δ_eq 0 1 0 0 (by decide), Category.assoc, hU0_0]
  have hTdiag_1 : stdSimplex.δ (1 : Fin 3) ≫ T_diag = stdSimplex.δ (1 : Fin 3) ≫ F_R := by
    dsimp only [T_diag]
    rw [← Category.assoc, δ_comp_δ_eq 1 1 1 2 (by decide), Category.assoc, hU0_2, CT.To_1]
  have hTdiag_2 : stdSimplex.δ (2 : Fin 3) ≫ T_diag = diag := by
    dsimp only [T_diag, diag]
    rw [← Category.assoc, δ_comp_δ_eq 2 1 1 3 (by decide), Category.assoc, hU0_3]
  have hTdiag_p : T_diag ≫ t = B.b_diag := by
    dsimp only [T_diag]
    rw [Category.assoc, hU0_p, B.tet0_1]
  obtain ⟨U₁, hU1_0, hU1_1, hU1_2, _⟩ := exists_lift_horn33_of_isCartesian t
    CT.T_right T_diag F_R B.b_tet1
    (CT.Tr_0.symm ▸ hFcan_cart0)
    (by rw [hTdiag_0, CT.Tr_0])
    CT.Tr_1.symm
    (by rw [hTdiag_1])
    (by rw [CT.Tr_p, B.tet1_0])
    (by rw [hTdiag_p, B.tet1_1])
    (by rw [B.tet1_2])
  let T₁ : (Δ[2] : SSet.{u + 2}) ⟶ E := stdSimplex.δ (3 : Fin 4) ≫ U₁
  have hT1_0 : stdSimplex.δ (0 : Fin 3) ≫ T₁ = e₁ := by
    dsimp only [T₁, e₁]
    rw [← Category.assoc, δ_comp_δ_eq 0 3 2 0 (by decide), Category.assoc, hU1_0]
  have hT1_1 : stdSimplex.δ (1 : Fin 3) ≫ T₁ = diag := by
    dsimp only [T₁]
    rw [← Category.assoc, δ_comp_δ_eq 1 3 2 1 (by decide), Category.assoc, hU1_1, hTdiag_2]
  have hT1_2 : stdSimplex.δ (2 : Fin 3) ≫ T₁ = stdSimplex.δ (2 : Fin 3) ≫ F_R := by
    dsimp only [T₁]
    rw [← Category.assoc, δ_comp_δ_eq 2 3 2 2 (by decide), Category.assoc, hU1_2]
  let P₀ : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u} := (β_ (Δ[2] : SSet.{u + 2}) Δ[1]).hom ≫ uncurry T₀
  let P₁ : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u} := (β_ (Δ[2] : SSet.{u + 2}) Δ[1]).hom ≫ uncurry T₁
  obtain ⟨hP0_L', hP0_R', hP0_O⟩ := uncurry_prism_faces T₀
  obtain ⟨hP1_L', hP1_R', hP1_O'⟩ := uncurry_prism_faces T₁
  have hP0_L : leftSquareInclusion ≫ P₀ = (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫ uncurry e₀ := by
    rw [hP0_L', hT0_2]
  have hP0_R : rightSquareInclusion ≫ P₀ = leftSquareInclusion ≫ R_can := by
    rw [hP0_R', hT0_0, (horizontalArrowDiagram_squareFace R_can).2.2, uncurry_horizontalArrowDiagram]
  have hP1_L : leftSquareInclusion ≫ P₁ = leftSquareInclusion ≫ R := by
    rw [hP1_L', hT1_2, (horizontalArrowDiagram_squareFace R).2.2, uncurry_horizontalArrowDiagram]
  have hP1_R : rightSquareInclusion ≫ P₁ = (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫ uncurry e₁ := by
    rw [hP1_R', hT1_0]
  have hOuterEq : outerSquareInclusion ≫ P₁ = outerSquareInclusion ≫ P₀ := by
    rw [hP1_O', hT1_1, hP0_O]
  exact ⟨⟨P₀, P₁, hP0_R, hP1_L, hOuterEq,
    hP0_L.symm ▸ CT.e₀_topEq, hP0_L.symm ▸ CT.e₀_botEq,
    hP1_R.symm ▸ CT.e₁_topEq, hP1_R.symm ▸ CT.e₁_botEq⟩⟩

/-- Transfer left adjointability from `leftSquareInclusion ≫ R_can` to `leftSquareInclusion ≫ R`
given `ComparisonPrisms R_can R`. -/
private theorem transfer_leftAdjointable_of_comparisonPrisms
    {R_can R : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u}}
    (hR_can_leftAdj : IsLeftAdjointableToposSquare (leftSquareInclusion ≫ R_can))
    (C : ComparisonPrisms R_can R) :
    IsLeftAdjointableToposSquare (leftSquareInclusion ≫ R) := by
  have hO0 : IsLeftAdjointableToposSquare (outerSquareInclusion ≫ C.P₀) :=
    isLeftAdjointableToposSquare_outer_of_left_right C.P₀
      (isLeftAdjointableToposSquare_of_isEquivalence_horizontal _ C.left0_topEq C.left0_botEq)
      (C.right0.symm ▸ hR_can_leftAdj)
  rw [← C.left1]
  exact isLeftAdjointableToposSquare_left_of_outer_right_equiv C.P₁
    (C.outerEq.symm ▸ hO0) C.right1_topEq C.right1_botEq

/-- Let `X` be a small space such that, for every geometric morphism `f_* : 𝒴'' ⟶ 𝒴'`, the
strictly commuting square of global sections `Shv(X; 𝒴'') ⟶ Shv(X; 𝒴')` over `f_*` is left
adjointable. Then every Cartesian rectangle `R` in `rTop.{u}` with rightmost vertical edge
`Γ : Shv(X) ⟶ 𝒮` has a left adjointable left square. -/
private theorem isLeftAdjointableToposSquare_of_cartesianRectangle
    (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X]
    (hSq : ∀ {𝒴'' 𝒴' : SSet.{u + 1}} (f : GeometricMorphism.{u, u + 1} 𝒴'' 𝒴'),
      IsLeftAdjointableSquare (strictSquareIso
        (sheavesPostcompose_globalSections (X := X) f.adjunction)))
    (R : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u})
    (hR : IsCartesianRectangle R)
    (hRight : rectangleRightEdge R =
      geometricMorphismEdge (sheafGlobalSectionsGeometricMorphism X isInfinityTopos_spaces.{u})) :
    IsLeftAdjointableToposSquare (leftSquareInclusion ≫ R) := by
  obtain ⟨𝒴'', 𝒴', f, hf_edge⟩ :=
    exists_geometricMorphismEdge_eq (squareBottomEdge (leftSquareInclusion ≫ R))
  obtain ⟨π'⟩ := f.targetTopos.nonempty_geometricMorphism_to_spaces
  let R_can := canonicalSheafRectangle X f π'
  have hR_can_cart : IsCartesianRectangle R_can :=
    isCartesianRectangle_canonicalSheafRectangle X f π'
  have hR_can_leftAdj : IsLeftAdjointableToposSquare (leftSquareInclusion ≫ R_can) :=
    isLeftAdjointableToposSquare_canonicalSheafRectangle_left X f π' (hSq f)
  have hR_can_bot : squareBottomEdge (leftSquareInclusion ≫ R_can) = geometricMorphismEdge f :=
    canonicalSheafRectangle_left_bottom X f π'
  have hR_can_right : rectangleRightEdge R_can =
      geometricMorphismEdge (sheafGlobalSectionsGeometricMorphism X isInfinityTopos_spaces.{u}) :=
    canonicalSheafRectangle_rightEdge X f π'
  let t := arrowEndpoint (rTop.{u} : SSet.{u + 2}) 1
  have hR_out : IsPullbackSquare (outerSquareInclusion ≫ R) :=
    ((isCartesianRectangle_iff_right_and_outer R).1 hR).2
  have hR_can_out : IsPullbackSquare (outerSquareInclusion ≫ R_can) :=
    ((isCartesianRectangle_iff_right_and_outer R_can).1 hR_can_cart).2
  have hFR_cart0 : IsCartesianEdge t (stdSimplex.δ (0 : Fin 3) ≫ horizontalArrowDiagram R) := by
    rw [(horizontalArrowDiagram_squareFace R).1]
    exact (isCartesianEdge_horizontalArrowDiagram_iff _).2 hR.2
  have hFR_cart1 : IsCartesianEdge t (stdSimplex.δ (1 : Fin 3) ≫ horizontalArrowDiagram R) := by
    rw [(horizontalArrowDiagram_squareFace R).2.1]
    exact (isCartesianEdge_horizontalArrowDiagram_iff _).2 hR_out
  have hFcan_cart0 : IsCartesianEdge t (stdSimplex.δ (0 : Fin 3) ≫ horizontalArrowDiagram R_can) := by
    rw [(horizontalArrowDiagram_squareFace R_can).1]
    exact (isCartesianEdge_horizontalArrowDiagram_iff _).2 hR_can_cart.2
  have hFcan_cart1 : IsCartesianEdge t (stdSimplex.δ (1 : Fin 3) ≫ horizontalArrowDiagram R_can) := by
    rw [(horizontalArrowDiagram_squareFace R_can).2.1]
    exact (isCartesianEdge_horizontalArrowDiagram_iff _).2 hR_can_out
  have h_d2_bR : stdSimplex.δ (2 : Fin 3) ≫ (horizontalArrowDiagram R ≫ t) =
      geometricMorphismEdge f := by
    rw [← Category.assoc, (horizontalArrowDiagram_squareFace R).2.2,
      horizontalArrowDiagram_endpoint_one]
    exact hf_edge.symm
  have h_d2_bcan : stdSimplex.δ (2 : Fin 3) ≫ (horizontalArrowDiagram R_can ≫ t) =
      geometricMorphismEdge f := by
    rw [← Category.assoc, (horizontalArrowDiagram_squareFace R_can).2.2,
      horizontalArrowDiagram_endpoint_one]
    exact hR_can_bot
  have h_F_v2 : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫ horizontalArrowDiagram R_can =
      stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫ horizontalArrowDiagram R := by
    apply uncurry_injective
    apply (cancel_epi (β_ (Δ[0] : SSet.{u + 2}) (Δ[1] : SSet.{u + 2})).hom).1
    rw [horizontalArrowDiagram_vertex_two R_can, horizontalArrowDiagram_vertex_two R]
    exact congrArg (snd (Δ[0] : SSet.{u + 2}) Δ[1] ≫ ·) (hR_can_right.trans hRight.symm)
  have h_b_v2 : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫
      (horizontalArrowDiagram R_can ≫ t)) = spacesRTopVertex.{u} := by
    have h1 : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫
        (horizontalArrowDiagram R_can ≫ t) = stdSimplex.δ (0 : Fin 2) ≫ rectangleRightEdge R_can := by
      rw [← Category.assoc (stdSimplex.δ (0 : Fin 3)), (horizontalArrowDiagram_squareFace R_can).1,
        horizontalArrowDiagram_endpoint_one]
      have hmap : stdSimplex.δ (0 : Fin 2) ≫ SSet.ι₁ =
          stdSimplex.δ (0 : Fin 2) ≫ leftCylinderEndpoint 1 (Δ[1] : SSet.{u + 2}) := by
        apply CartesianMonoidalCategory.hom_ext <;> apply SSet.yonedaEquiv.injective <;>
          apply stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl
      rw [← Category.assoc, hmap, Category.assoc]; rfl
    rw [h1, hR_can_right]
    apply Subtype.ext
    apply catInfinity.vertexEquiv.{u + 1}.injective
    have hsub : (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫
        geometricMorphismEdge (sheafGlobalSectionsGeometricMorphism X isInfinityTopos_spaces.{u}))).val =
        SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫
          geometricMorphismEdge (sheafGlobalSectionsGeometricMorphism X isInfinityTopos_spaces.{u}) ≫
            rTop.{u}.ι) := by
      rw [← Category.assoc, SSet.yonedaEquiv_comp]; rfl
    rw [hsub, stdSimplex.yonedaEquiv_δ_comp]
    obtain ⟨_, h₀, _⟩ := edgeFunctor_geometricMorphismEdge
      (sheafGlobalSectionsGeometricMorphism X isInfinityTopos_spaces.{u})
    exact h₀.trans (Equiv.apply_symm_apply catInfinity.vertexEquiv.{u + 1} _).symm
  have h_b_v2_eq : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫
      (horizontalArrowDiagram R_can ≫ t) =
      stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫ (horizontalArrowDiagram R ≫ t) := by
    calc stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫ (horizontalArrowDiagram R_can ≫ t)
        = (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫ horizontalArrowDiagram R_can) ≫ t := by
          simp only [Category.assoc]
      _ = (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫ horizontalArrowDiagram R) ≫ t := by
          rw [h_F_v2]
      _ = stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫ (horizontalArrowDiagram R ≫ t) := by
          simp only [Category.assoc]
  obtain ⟨B⟩ := exists_baseComparisonData isFinal_spaces_rTop.{u}
    (horizontalArrowDiagram R_can ≫ t) (horizontalArrowDiagram R ≫ t)
    (geometricMorphismEdge f) h_d2_bR h_d2_bcan h_b_v2 h_b_v2_eq
  obtain ⟨C⟩ := exists_comparisonPrisms R_can R (geometricMorphismEdge f)
    hFR_cart0 hFR_cart1 hFcan_cart0 hFcan_cart1 h_d2_bcan h_F_v2 B
  exact transfer_leftAdjointable_of_comparisonPrisms hR_can_leftAdj C

end ComparisonFillings

/-! ### Section 4: HTT Corollary 7.3.4.11 -/

/-- **Properness from the global sections squares.** Let `X` be a small topological space such
that, for every geometric morphism `f_* : 𝒴'' ⟶ 𝒴'` of ∞-topoi, the strictly commuting square
```
  Shv(X; 𝒴'') --f_*--> Shv(X; 𝒴')
      |Γ                   |Γ
      𝒴''  -----f_*----->  𝒴'
```
is left adjointable. Then `Γ : Shv(X) ⟶ 𝒮` is proper in the sense of HTT Definition 7.3.1.4. This is
the common part of the proofs of HTT Corollaries 7.3.4.11 and 7.3.5.3. -/
theorem isProperGeometricMorphism_sheafGlobalSections_of_isLeftAdjointableSquare
    (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X]
    (hSq : ∀ {𝒴'' 𝒴' : SSet.{u + 1}} (f : GeometricMorphism.{u, u + 1} 𝒴'' 𝒴'),
      IsLeftAdjointableSquare (strictSquareIso
        (sheavesPostcompose_globalSections (X := X) f.adjunction))) :
    IsProperGeometricMorphism
      (SheafToposProducts.sheafGlobalSectionsGeometricMorphism X isInfinityTopos_spaces.{u}) :=
  fun R hR hRight ↦ isLeftAdjointableToposSquare_of_cartesianRectangle X hSq R hR hRight

/-- **HTT Corollary 7.3.4.11.** Let `X` be a small compact Hausdorff topological space. Then the
global sections geometric morphism `Γ : Shv(X) ⟶ 𝒮`
(`SheafToposProducts.sheafGlobalSectionsGeometricMorphism X isInfinityTopos_spaces.{u}`) is
proper (`ProperGeometricMorphisms.IsProperGeometricMorphism`). -/
theorem isProperGeometricMorphism_sheafGlobalSections
    (X : Type (u + 1)) [TopologicalSpace X] [T2Space X] [CompactSpace X] [Small.{u} X] :
    IsProperGeometricMorphism
      (SheafToposProducts.sheafGlobalSectionsGeometricMorphism X isInfinityTopos_spaces.{u}) :=
  isProperGeometricMorphism_sheafGlobalSections_of_isLeftAdjointableSquare X fun f ↦
    isLeftAdjointableSquare_sheafGlobalSections_compactHausdorff_geometricMorphism (X := X) f

/-- **HTT Corollary 7.3.4.11 (arbitrary geometric morphism `Shv(X) ⟶ 𝒮`).** For any small compact
Hausdorff topological space `X`, every geometric morphism `p : Shv(X) ⟶ 𝒮` (which is unique up to
homotopy by HTT Proposition 6.3.4.1) is proper. -/
theorem isProperGeometricMorphism_of_sheavesOfSpace_to_spaces
    (X : Type (u + 1)) [TopologicalSpace X] [T2Space X] [CompactSpace X] [Small.{u} X]
    (p : GeometricMorphism.{u, u + 1} (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) spaces.{u}) :
    IsProperGeometricMorphism p :=
  (isProperGeometricMorphism_iff_of_areHomotopic
    (areHomotopic_pushforward_to_spaces
      (SheafToposProducts.sheafGlobalSectionsGeometricMorphism X isInfinityTopos_spaces.{u}) p)).1
    (isProperGeometricMorphism_sheafGlobalSections X)

/-- **HTT Corollary 7.3.4.11 (`CellLikeShapeEquivalence` presentation).** For any small compact
Hausdorff topological space `X`, `CellLikeShapeEquivalence.sheafGlobalSectionsGeometricMorphism X`
is proper. -/
theorem isProperGeometricMorphism_cellLikeSheafGlobalSections
    (X : Type (u + 1)) [TopologicalSpace X] [T2Space X] [CompactSpace X] [Small.{u} X] :
    IsProperGeometricMorphism (CellLikeShapeEquivalence.sheafGlobalSectionsGeometricMorphism X) :=
  isProperGeometricMorphism_of_sheavesOfSpace_to_spaces X
    (CellLikeShapeEquivalence.sheafGlobalSectionsGeometricMorphism X)

end

end HigherToposTheory.CompactHausdorffProperGlobalSections
