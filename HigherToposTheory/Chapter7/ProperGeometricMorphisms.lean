module

public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter3.CatInfinity
public import HigherToposTheory.Chapter4.PushoutPasting
public import HigherToposTheory.Chapter6.GeometricMorphismComposition
public import HigherToposTheory.Chapter7.LeftAdjointableSquares

import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
import HigherToposTheory.Chapter1.EquivalenceCore
import HigherToposTheory.Chapter1.HomotopyCategoryUniverseLift
import HigherToposTheory.Chapter3.CatInfinityTriangles
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.AdjunctionTriangleComponents
import HigherToposTheory.Chapter6.ArrowSquares
import HigherToposTheory.Chapter6.GeometricMorphismUniqueness
import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism
import HigherToposTheory.Chapter6.SquareShapeComparison
import HigherToposTheory.Chapter6.ToposFibrations
import HigherToposTheory.Chapter7.LeftAdjointableReflections
import HigherToposTheory.Chapter7.PullbackSquareFibres

/-!
# Proper Geometric Morphisms of ∞-Topoi (HTT Definition 7.3.1.4)

Formalization of [HTT Definition 7.3.1.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=769)
(April 9, 2017, printed pp. 751–752, PDF pp. 769–770), together with closure under identities,
equivalences, homotopy invariance, and pullback/base change (HTT Proposition 7.3.1.6(1)–(3)):

1. **The ∞-category `rTop` of ∞-topoi and geometric morphisms** (scoped in
   `HigherToposTheory.ProperGeometricMorphisms`):
   - `rTop.{u} : (largeCatInfinity.{u}).Subcomplex` is the subcategory of `largeCatInfinity.{u}`
     spanned by ∞-topoi (`IsInfinityTopos.{u, u + 1}`) and pushforwards of geometric morphisms
     (`GeometricMorphism.{u, u + 1}`).
   - `innerFibration_rTop_ι` and `quasicategory_rTop`: `rTop.{u} ↪ largeCatInfinity.{u}` is an
     inner fibration and `rTop.{u}` is a quasicategory, using `catInfinity.twoSimplexEquiv`,
     `GeometricMorphism.comp`, and `exists_pushforward_eq_iff_of_areHomotopic`.
   - `isIso_homMk_rTop_iff`: equivalences in `rTop.{u}` are precisely categorical equivalences
     of ∞-topoi.
2. **Left adjointable squares in `rTop`** (connecting HTT Definition 7.3.1.2 to `rTop`):
   - Every square `σ : Δ[1] ⊗ Δ[1] ⟶ rTop.{u}` extracts its four corner ∞-topoi, four boundary
     geometric morphisms, and the canonical homotopy-category commuting isomorphism
     `toposSquareIso σ`.
   - `IsLeftAdjointableToposSquare σ` is `IsLeftAdjointableSquare (toposSquareIso σ)`.
   - `isLeftAdjointable_of_isEquivalence_vertical` and
     `isLeftAdjointableToposSquare_of_isEquivalence_vertical`: a square whose horizontal maps
     admit left adjoints and whose vertical maps are equivalences is left adjointable.
3. **Cartesian rectangles and proper geometric morphisms (HTT Definition 7.3.1.4)**:
   - `IsCartesianRectangle R`: a rectangle `R : Δ[2] ⊗ Δ[1] ⟶ rTop.{u}` whose left and right
     squares are pullback squares in `rTop.{u}` (proved equivalent to right and outer squares
     being pullbacks via `isPullbackSquare_left_iff_outer_of_right`).
   - `IsProperGeometricMorphism p`: condition `(*)` of HTT Definition 7.3.1.4 — for every
     Cartesian rectangle `R` in `rTop.{u}` whose rightmost vertical edge is `p_*`, the left square
     `leftSquareInclusion ≫ R` is left adjointable (`IsLeftAdjointableToposSquare`).
4. **Closure properties (HTT Proposition 7.3.1.6(1)–(3))**:
   - `isProperGeometricMorphism_of_equivalence` (clause (1)): every equivalence of ∞-topoi is
     proper.
   - `isProperGeometricMorphism_id`: every identity geometric morphism is proper.
   - `isProperGeometricMorphism_of_isPullbackSquare` (clause (3)): proper geometric morphisms are
     stable under pullback/base change in `rTop.{u}`.
   - `isProperGeometricMorphism_iff_of_areHomotopic` (clause (2)): properness is invariant under
     homotopy of geometric morphisms.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
  (arrowEndpoint leftCylinderEndpoint simplicialHomotopyOfCylinder)
open HigherToposTheory.SliceClassification
  (IsCartesianHom isCartesianHom_homMk_iff isCartesianHom_of_isIso isIso_arrowHom
    isIso_top_of_isPullbackSquare)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.ProperGeometricMorphisms

noncomputable section

/-! ### Section 1: Auxiliary Helpers on Ordinary Left Adjointability and `largeCatInfinity` -/

/-- A square of ordinary categories
```
C' --q'--> D'
|          |
p'         p
v          v
C  --q---> D
```
commuting up to `η : q' ⋙ p ≅ p' ⋙ q`, where `q` and `q'` admit left adjoints `qL ⊣ q` and
`q'L ⊣ q'` and the vertical functors `p` and `p'` are equivalences, is left adjointable. -/
theorem isLeftAdjointable_of_isEquivalence_vertical
    {C' D' C D : Type*} [Category* C'] [Category* D'] [Category* C] [Category* D]
    {p' : C' ⥤ C} {q' : C' ⥤ D'} {p : D' ⥤ D} {q : C ⥤ D}
    [p'.IsEquivalence] [p.IsEquivalence]
    {qL : D ⥤ C} {q'L : D' ⥤ C'} (adj : qL ⊣ q) (adj' : q'L ⊣ q')
    (η : q' ⋙ p ≅ p' ⋙ q) :
    IsLeftAdjointable η := by
  rw [isLeftAdjointable_iff_isIso_pushPullTransform adj adj', NatTrans.isIso_iff_isIso_app]
  intro X
  have hBij : ∀ Z : C, Function.Bijective
      (fun f : p'.obj (q'L.obj X) ⟶ Z ↦ (pushPullTransform adj adj' η.hom).app X ≫ f) := by
    intro Z
    let eZ : p'.obj (p'.inv.obj Z) ≅ Z := p'.asEquivalence.counitIso.app Z
    have hPost : ∀ Y : C',
        (fun g : p'.obj (q'L.obj X) ⟶ p'.obj Y ↦
          (pushPullTransform adj adj' η.hom).app X ≫ g) =
        fun g ↦
          (adj.homEquiv (p.obj X) (p'.obj Y)).symm
            (p.map (adj'.homEquiv X Y (p'.preimage g)) ≫ η.hom.app Y) := by
      intro Y
      funext g
      apply (adj.homEquiv (p.obj X) (p'.obj Y)).injective
      rw [Equiv.apply_symm_apply, Adjunction.homEquiv_naturality_right]
      dsimp only [Functor.comp_obj]
      rw [adj_homEquiv_pushPullTransform, Category.assoc]
      have hnat := η.hom.naturality (p'.preimage g)
      dsimp only [Functor.comp_obj, Functor.comp_map] at hnat
      rw [Functor.map_preimage] at hnat
      rw [← hnat, ← Category.assoc, ← p.map_comp, adj'.homEquiv_unit]
    have hBijY : ∀ Y : C', Function.Bijective
        (fun g : p'.obj (q'L.obj X) ⟶ p'.obj Y ↦
          (pushPullTransform adj adj' η.hom).app X ≫ g) := by
      intro Y
      rw [hPost Y]
      have h1 : Function.Bijective (fun g : p'.obj (q'L.obj X) ⟶ p'.obj Y ↦ p'.preimage g) :=
        ⟨fun g₁ g₂ h ↦ by
            have := congrArg p'.map h
            simpa using this,
         fun f ↦ ⟨p'.map f, by simp⟩⟩
      have h2 : Function.Bijective (adj'.homEquiv X Y) := (adj'.homEquiv X Y).bijective
      have h3 : Function.Bijective (fun f : X ⟶ q'.obj Y ↦ p.map f) :=
        ⟨fun f₁ f₂ h ↦ p.map_injective h, fun g ↦ ⟨p.preimage g, by simp⟩⟩
      have h4 : Function.Bijective (fun f : p.obj X ⟶ p.obj (q'.obj Y) ↦ f ≫ η.hom.app Y) :=
        ⟨fun f₁ f₂ h ↦ (cancel_mono (η.hom.app Y)).1 h,
         fun g ↦ ⟨g ≫ η.inv.app Y, by simp⟩⟩
      have h5 : Function.Bijective (adj.homEquiv (p.obj X) (p'.obj Y)).symm :=
        (adj.homEquiv (p.obj X) (p'.obj Y)).symm.bijective
      exact h5.comp (h4.comp (h3.comp (h2.comp h1)))
    have hComp : (fun f : p'.obj (q'L.obj X) ⟶ Z ↦ (pushPullTransform adj adj' η.hom).app X ≫ f) =
        (fun g : qL.obj (p.obj X) ⟶ p'.obj (p'.inv.obj Z) ↦ g ≫ eZ.hom) ∘
        (fun g : p'.obj (q'L.obj X) ⟶ p'.obj (p'.inv.obj Z) ↦
          (pushPullTransform adj adj' η.hom).app X ≫ g) ∘
        (fun f : p'.obj (q'L.obj X) ⟶ Z ↦ f ≫ eZ.inv) := by
      funext f
      simp [Category.assoc]
    rw [hComp]
    have hL : Function.Bijective (fun g : qL.obj (p.obj X) ⟶ p'.obj (p'.inv.obj Z) ↦ g ≫ eZ.hom) :=
      ⟨fun g₁ g₂ h ↦ (cancel_mono eZ.hom).1 h, fun g ↦ ⟨g ≫ eZ.inv, by simp⟩⟩
    have hR : Function.Bijective (fun f : p'.obj (q'L.obj X) ⟶ Z ↦ f ≫ eZ.inv) :=
      ⟨fun f₁ f₂ h ↦ (cancel_mono eZ.inv).1 h, fun g ↦ ⟨g ≫ eZ.hom, by simp⟩⟩
    exact hL.comp ((hBijY (p'.inv.obj Z)).comp hR)
  obtain ⟨inv, hinv⟩ := (hBij (qL.obj (p.obj X))).2 (𝟙 _)
  dsimp only [Functor.comp_obj] at hinv
  refine ⟨inv, hinv, ?_⟩
  apply (hBij (p'.obj (q'L.obj X))).1
  dsimp only [Functor.comp_obj]
  rw [← Category.assoc, hinv, Category.id_comp, Category.comp_id]

/-- An ∞-topos is a quasicategory (self-contained extraction from `IsInfinityTopos`). -/
theorem quasicategory_of_isInfinityTopos {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) : X.Quasicategory := by
  obtain ⟨_, _, _, _, _, _, hL, _⟩ := hX
  exact hL.2.1

theorem isQuasicategoryLeftAdjoint_id_of_isInfinityTopos {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) : IsQuasicategoryLeftAdjoint (𝟙 X) (𝟙 X) :=
  have : X.Quasicategory := quasicategory_of_isInfinityTopos hX
  isQuasicategoryLeftAdjoint_of_areHomotopic_id
    (by rw [Category.comp_id]; exact AreHomotopic.refl _)
    (by rw [Category.comp_id]; exact AreHomotopic.refl _)

theorem isLeftExact_id_of_isInfinityTopos {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) : IsLeftExact (𝟙 X) := by
  have : X.Quasicategory := quasicategory_of_isInfinityTopos hX
  have : X.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  exact (isKappaLeftExact_iff_op (𝟙 X) _).2
    (isKappaRightExact_of_isIso Cardinal.isRegular_aleph0 (SSet.opFunctor.map (𝟙 X)))

/-- Identity geometric morphism on an ∞-topos. -/
@[expose] def identityGeometricMorphism {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) :
    GeometricMorphism.{u, u + 1} X X where
  sourceTopos := hX
  targetTopos := hX
  pushforward := 𝟙 X
  inverseImage := 𝟙 X
  adjunction := isQuasicategoryLeftAdjoint_id_of_isInfinityTopos hX
  leftExact := isLeftExact_id_of_isInfinityTopos hX

@[simp]
theorem identityGeometricMorphism_pushforward {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) :
    (identityGeometricMorphism hX).pushforward = 𝟙 X := rfl

@[simp]
theorem identityGeometricMorphism_inverseImage {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) :
    (identityGeometricMorphism hX).inverseImage = 𝟙 X := rfl

/-- An object of `SmallQuasicategory.{u + 1}` from an ∞-topos. -/
@[expose] def toSmallQuasicategory {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) :
    SmallQuasicategory.{u + 1} :=
  ⟨X, quasicategory_of_isInfinityTopos hX⟩

/-- Extract the underlying quasicategory of a vertex of `largeCatInfinity.{u}`. -/
abbrev vertexCarrier (v : (largeCatInfinity.{u}) _⦋0⦌) : SSet.{u + 1} :=
  (catInfinity.vertexEquiv.{u + 1} v).1

instance vertexCarrier_quasicategory (v : (largeCatInfinity.{u}) _⦋0⦌) :
    (vertexCarrier v).Quasicategory :=
  (catInfinity.vertexEquiv.{u + 1} v).2

/-- View a 1-simplex `e` of `largeCatInfinity.{u}` as a `CoherentNerveEdge` between its endpoints. -/
@[expose] def coherentEdgeOfSimplex (e : (largeCatInfinity.{u}) _⦋1⦌) :
    CoherentNerveEdge (show catInfinitySimplicial.{u + 1} from
        catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 1 e))
      (catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 0 e)) :=
  ⟨SSet.yonedaEquiv.symm e,
   by
     change catInfinity.vertexEquiv.{u + 1}
         (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e)) = _
     rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply],
   by
     change catInfinity.vertexEquiv.{u + 1}
         (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e)) = _
     rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]⟩

/-- The functor `X ⟶ Y` represented by a 1-simplex of `largeCatInfinity.{u}`. -/
@[expose] def edgeFunctor (e : (largeCatInfinity.{u}) _⦋1⦌) :
    vertexCarrier ((largeCatInfinity.{u}).δ 1 e) ⟶ vertexCarrier ((largeCatInfinity.{u}).δ 0 e) :=
  catInfinity.edgeEquiv.{u + 1} _ _ (coherentEdgeOfSimplex e)

private theorem edgeFunctor_congr_endpoints {A B C D : SmallQuasicategory.{u + 1}}
    (hA : A = C) (hB : B = D)
    (e' : CoherentNerveEdge (show catInfinitySimplicial.{u + 1} from A) B)
    (e'' : CoherentNerveEdge (show catInfinitySimplicial.{u + 1} from C) D)
    (he : e'.val = e''.val) :
    catInfinity.edgeEquiv.{u + 1} C D e'' =
      eqToHom (congrArg Subtype.val hA).symm ≫
        catInfinity.edgeEquiv.{u + 1} A B e' ≫ eqToHom (congrArg Subtype.val hB) := by
  subst hA hB
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact congrArg _ (Subtype.ext he.symm)

private theorem coherentEdge_eq_symm {A B : SmallQuasicategory.{u + 1}}
    (e : (Δ[1] : SSet.{u + 2}) ⟶ largeCatInfinity.{u})
    (hsrc : catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 1 (SSet.yonedaEquiv e)) = A)
    (htgt : catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 0 (SSet.yonedaEquiv e)) = B) :
    e = ((catInfinity.edgeEquiv.{u + 1} A B).symm
      (eqToHom (congrArg Subtype.val hsrc).symm ≫
        edgeFunctor (SSet.yonedaEquiv e) ≫
        eqToHom (congrArg Subtype.val htgt))).val := by
  have hce : (catInfinity.edgeEquiv.{u + 1} A B)
      ⟨e, by
        change catInfinity.vertexEquiv.{u + 1} (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e)) = A
        rw [stdSimplex.yonedaEquiv_δ_comp]; exact hsrc,
       by
        change catInfinity.vertexEquiv.{u + 1} (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ e)) = B
        rw [stdSimplex.yonedaEquiv_δ_comp]; exact htgt⟩ =
      eqToHom (congrArg Subtype.val hsrc).symm ≫
        edgeFunctor (SSet.yonedaEquiv e) ≫ eqToHom (congrArg Subtype.val htgt) := by
    exact edgeFunctor_congr_endpoints hsrc htgt (coherentEdgeOfSimplex (SSet.yonedaEquiv e)) _
      (Equiv.symm_apply_apply _ _)
  exact (congrArg Subtype.val ((catInfinity.edgeEquiv.{u + 1} A B).symm_apply_eq.2 hce.symm)).symm

private theorem coherentEdgeOfSimplex_symm {C D : SmallQuasicategory.{u + 1}} (f : C.1 ⟶ D.1) :
    ∃ h₁ : catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 1
        (SSet.yonedaEquiv ((catInfinity.edgeEquiv.{u + 1} C D).symm f).val)) = C,
    ∃ h₀ : catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 0
        (SSet.yonedaEquiv ((catInfinity.edgeEquiv.{u + 1} C D).symm f).val)) = D,
      edgeFunctor (SSet.yonedaEquiv ((catInfinity.edgeEquiv.{u + 1} C D).symm f).val) =
        eqToHom (congrArg Subtype.val h₁) ≫ f ≫ eqToHom (congrArg Subtype.val h₀).symm := by
  let ce := (catInfinity.edgeEquiv.{u + 1} C D).symm f
  have h₁ : catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 1
      (SSet.yonedaEquiv ce.val)) = C := by
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    exact ce.property.1
  have h₀ : catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 0
      (SSet.yonedaEquiv ce.val)) = D := by
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    exact ce.property.2
  refine ⟨h₁, h₀, ?_⟩
  have heq := edgeFunctor_congr_endpoints h₁ h₀ (coherentEdgeOfSimplex (SSet.yonedaEquiv ce.val)) ce
    (Equiv.symm_apply_apply _ _)
  have hf : catInfinity.edgeEquiv.{u + 1} C D ce = f :=
    (catInfinity.edgeEquiv.{u + 1} C D).apply_symm_apply f
  rw [hf] at heq
  unfold edgeFunctor
  calc catInfinity.edgeEquiv.{u + 1} _ _ (coherentEdgeOfSimplex (SSet.yonedaEquiv ce.val))
      = eqToHom (congrArg Subtype.val h₁) ≫
          (eqToHom (congrArg Subtype.val h₁).symm ≫
            catInfinity.edgeEquiv.{u + 1} _ _ (coherentEdgeOfSimplex (SSet.yonedaEquiv ce.val)) ≫
            eqToHom (congrArg Subtype.val h₀)) ≫ eqToHom (congrArg Subtype.val h₀).symm := by
        simp [Category.assoc]
    _ = eqToHom (congrArg Subtype.val h₁) ≫ f ≫ eqToHom (congrArg Subtype.val h₀).symm := by
        rw [← heq]

private theorem δ_one_σ_zero (v : (largeCatInfinity.{u}) _⦋0⦌) :
    (largeCatInfinity.{u}).δ 1 ((largeCatInfinity.{u}).σ 0 v) = v := by
  have := ConcreteCategory.congr_hom
    (SimplicialObject.δ_comp_σ_succ (X := largeCatInfinity.{u}) (i := (0 : Fin 1))) v
  simpa using this

private theorem δ_zero_σ_zero (v : (largeCatInfinity.{u}) _⦋0⦌) :
    (largeCatInfinity.{u}).δ 0 ((largeCatInfinity.{u}).σ 0 v) = v := by
  have := ConcreteCategory.congr_hom
    (SimplicialObject.δ_comp_σ_self (X := largeCatInfinity.{u}) (i := (0 : Fin 1))) v
  simpa using this

set_option backward.isDefEq.respectTransparency false in
private theorem edgeEquiv_symm_id_eq_degenerate (v : (largeCatInfinity.{u}) _⦋0⦌) :
    ((catInfinity.edgeEquiv.{u + 1} (catInfinity.vertexEquiv.{u + 1} v)
      (catInfinity.vertexEquiv.{u + 1} v)).symm (𝟙 (vertexCarrier v))).val =
      SSet.yonedaEquiv.symm ((largeCatInfinity.{u}).σ 0 v) := by
  let C : SmallQuasicategory.{u + 1} := catInfinity.vertexEquiv.{u + 1} v
  let eDeg : CoherentNerveEdge (show catInfinitySimplicial.{u + 1} from C) C :=
    ⟨SSet.yonedaEquiv.symm ((largeCatInfinity.{u}).σ 0 v),
     by
       change catInfinity.vertexEquiv.{u + 1}
           (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm _)) = C
       rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, δ_one_σ_zero],
     by
       change catInfinity.vertexEquiv.{u + 1}
           (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm _)) = C
       rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, δ_zero_σ_zero]⟩
  have heq : catInfinity.edgeEquiv.{u + 1} C C eDeg = 𝟙 C.1 := by
    rw [catInfinity.edgeEquiv, Equiv.trans_apply]
    have h1 : coherentNerveEdgeEquiv (C := catInfinitySimplicial.{u + 1}) C C eDeg =
        (catInfinity.homVertexEquiv.{u + 1} C C).symm (𝟙 C.1) := by
      have hid : (catInfinity.homVertexEquiv.{u + 1} C C).symm (𝟙 C.1) =
          SSet.unitHomEquiv _ (eId SSet.{u + 2} C) := by
        change SSet.unitHomEquiv _ (catInfinity.homPointEquiv.{u + 1} C C (𝟙 C.1)) = _
        rw [catInfinity.homPointEquiv_id]
      rw [hid, coherentNerveEdgeEquiv_apply]
      congr 1
      have hσ_eq : SSet.yonedaEquiv eDeg.val = (largeCatInfinity.{u}).σ 0 v :=
        Equiv.apply_symm_apply _ _
      have hmap : LeanFormalizations.Quasicategories.RightMappingComparison.homMap
          (SSet.yonedaEquiv eDeg.val)
          ((coherentNerveEdge_source eDeg.val).symm.trans eDeg.property.1)
          ((coherentNerveEdge_target eDeg.val).symm.trans eDeg.property.2) =
          (coherentIntervalPathIso.{u + 2}.inv ≫ eId SSet.{u + 2} C) := by
        have haux : ∀ (F : cosimplicialThickening.{u + 2}.obj ⦋1⦌ ⟶ catInfinitySimplicial.{u + 1})
            (h1 : F.obj coherentIntervalSource = C) (h2 : F.obj coherentIntervalTarget = C),
            F = cosimplicialThickening.{u + 2}.map (SimplexCategory.σ (0 : Fin 1)) ≫ v →
            LeanFormalizations.Quasicategories.RightMappingComparison.homMap F h1 h2 =
              coherentIntervalPathIso.{u + 2}.inv ≫ eId SSet.{u + 2} C := by
          rintro F h1 h2 rfl
          simp only [LeanFormalizations.Quasicategories.RightMappingComparison.homMap]
          have hsub : Subsingleton (SimplicialThickening.Path
              ((cosimplicialThickening.{u + 2}.map (SimplexCategory.σ (0 : Fin 1))).obj
                coherentIntervalSource).as
              ((cosimplicialThickening.{u + 2}.map (SimplexCategory.σ (0 : Fin 1))).obj
                coherentIntervalTarget).as) :=
            SimplicialThickening.Path.subsingleton_of_forall_not_lt fun ⟨i⟩ h₀ h₁ ↦ by
              exact (show ∀ i : Fin 1, 0 < i → ¬ i < 0 by decide) i h₀ h₁
          have h1' : ((cosimplicialThickening.{u + 2}.map (SimplexCategory.σ (0 : Fin 1))).map
              coherentIntervalSource coherentIntervalTarget) =
              coherentIntervalPathIso.{u + 2}.inv ≫
                eId SSet.{u + 2} (SimplicialThickening.mk (ULift.up.{u + 2} (0 : Fin 1))) :=
            SimplicialThickening.hom_ext_of_subsingleton _ _
          have hunit : (cosimplicialThickening.{u + 2}.map (SimplexCategory.σ (0 : Fin 1))).map
              coherentIntervalSource coherentIntervalTarget ≫
              v.map ((cosimplicialThickening.{u + 2}.map (SimplexCategory.σ (0 : Fin 1))).obj
                coherentIntervalSource)
                ((cosimplicialThickening.{u + 2}.map (SimplexCategory.σ (0 : Fin 1))).obj
                coherentIntervalTarget) =
              coherentIntervalPathIso.{u + 2}.inv ≫
                eId SSet.{u + 2} (v.obj (SimplicialThickening.mk (ULift.up.{u + 2} (0 : Fin 1)))) := by
            rw [h1', Category.assoc]
            change coherentIntervalPathIso.{u + 2}.inv ≫
              eId SSet.{u + 2} (SimplicialThickening.mk (ULift.up.{u + 2} (0 : Fin 1))) ≫
              v.map (SimplicialThickening.mk (ULift.up.{u + 2} (0 : Fin 1)))
                (SimplicialThickening.mk (ULift.up.{u + 2} (0 : Fin 1))) = _
            rw [EnrichedFunctor.map_id]
          have hgen : ∀ (X : catInfinitySimplicial.{u + 1}) (hx1 hx2 : X = C)
              (g : (coherentIntervalSource ⟶[SSet.{u + 2}] coherentIntervalTarget) ⟶
                (X ⟶[SSet.{u + 2}] X)),
              g = coherentIntervalPathIso.{u + 2}.inv ≫ eId SSet.{u + 2} X →
              g ≫ eqToHom (congrArg₂ (fun x y : catInfinitySimplicial.{u + 1} ↦
                x ⟶[SSet.{u + 2}] y) hx1 hx2) =
              coherentIntervalPathIso.{u + 2}.inv ≫ eId SSet.{u + 2} C := by
            rintro X rfl hx2 g rfl
            simp
          exact hgen (v.obj (SimplicialThickening.mk (ULift.up.{u + 2} (0 : Fin 1)))) h1 h2 _ hunit
        exact haux (SSet.yonedaEquiv eDeg.val) _ _ hσ_eq
      rw [hmap, Iso.hom_inv_id_assoc]
    rw [h1, Equiv.apply_symm_apply]
  exact congrArg Subtype.val ((catInfinity.edgeEquiv.{u + 1} C C).symm_apply_eq.2 heq.symm)

private theorem edgeFunctor_degenerate (v : (largeCatInfinity.{u}) _⦋0⦌) :
    edgeFunctor ((largeCatInfinity.{u}).σ 0 v) =
      eqToHom (congrArg vertexCarrier (δ_one_σ_zero v)) ≫ 𝟙 (vertexCarrier v) ≫
        eqToHom (congrArg vertexCarrier (δ_zero_σ_zero v)).symm := by
  let C : SmallQuasicategory.{u + 1} := catInfinity.vertexEquiv.{u + 1} v
  obtain ⟨h₁, h₀, heq⟩ := coherentEdgeOfSimplex_symm (C := C) (D := C) (𝟙 C.1)
  have hsim : SSet.yonedaEquiv ((catInfinity.edgeEquiv.{u + 1} C C).symm (𝟙 C.1)).val =
      (largeCatInfinity.{u}).σ 0 v := by
    rw [edgeEquiv_symm_id_eq_degenerate v, Equiv.apply_symm_apply]
  have : ∀ {e₁ e₂ : (largeCatInfinity.{u}) _⦋1⦌} (he : e₁ = e₂)
      (h1 : vertexCarrier ((largeCatInfinity.{u}).δ 1 e₁) = C.1)
      (h0 : vertexCarrier ((largeCatInfinity.{u}).δ 0 e₁) = C.1)
      (h1' : vertexCarrier ((largeCatInfinity.{u}).δ 1 e₂) = C.1)
      (h0' : vertexCarrier ((largeCatInfinity.{u}).δ 0 e₂) = C.1),
      edgeFunctor e₁ = eqToHom h1 ≫ 𝟙 C.1 ≫ eqToHom h0.symm →
      edgeFunctor e₂ = eqToHom h1' ≫ 𝟙 C.1 ≫ eqToHom h0'.symm := by
    intro e₁ e₂ he _ _ _ _ h
    subst he; exact h
  exact this hsim (congrArg Subtype.val h₁) (congrArg Subtype.val h₀)
    (congrArg vertexCarrier (δ_one_σ_zero v)) (congrArg vertexCarrier (δ_zero_σ_zero v)) heq

/-! #### From edges of `catInfinity.funSpace` to `AreHomotopic` and homotopy-category isos -/

set_option backward.isDefEq.respectTransparency false in
/-- Drop a homotopy between universe-lifted maps to a natural isomorphism of homotopy categories. -/
private def natIsoOfULiftHomotopy {C D : SmallQuasicategory.{u + 1}} {f g : C.1 ⟶ D.1}
    (H : SSet.Homotopy ((SSet.uliftFunctor.{u + 2, u + 1}).map f)
      ((SSet.uliftFunctor.{u + 2, u + 1}).map g))
    (hH : ∀ x : (catInfinity.lift C) _⦋0⦌,
      IsIso (homMk (Edge.ofSimplicialObjectHomotopy H.toSimplicialObjectHomotopy x))) :
    mapHomotopyCategory f ≅ mapHomotopyCategory g := by
  let α : mapHomotopyCategory ((SSet.uliftFunctor.{u + 2, u + 1}).map f) ≅
      mapHomotopyCategory ((SSet.uliftFunctor.{u + 2, u + 1}).map g) :=
    homotopyNatIsoOfHomotopy H hH
  exact Truncated.HomotopyCategory.mkNatIso
    (fun x ↦ (homotopyCategoryULiftDown.{u + 2} D.1).mapIso
      (α.app (HomotopyCategory.mk (ULift.up x))))
    (fun {x y} e ↦ by
      let e' : Edge x y := Edge.ofTruncated e
      have hnat := congrArg (homotopyCategoryULiftDown.{u + 2} D.1).map
        (α.hom.naturality (homMk (edgeULiftUp.{u + 2} e')))
      simp only [Functor.map_comp] at hnat
      have hl : (mapHomotopyCategory ((SSet.uliftFunctor.{u + 2, u + 1}).map f)).map
          (homMk (edgeULiftUp.{u + 2} e')) =
          homMk (edgeULiftUp.{u + 2} (e'.map f)) := by
        exact mapHomotopyCategory_map_homMk _ (edgeULiftUp.{u + 2} e')
      have hr : (mapHomotopyCategory ((SSet.uliftFunctor.{u + 2, u + 1}).map g)).map
          (homMk (edgeULiftUp.{u + 2} e')) =
          homMk (edgeULiftUp.{u + 2} (e'.map g)) := by
        exact mapHomotopyCategory_map_homMk _ (edgeULiftUp.{u + 2} e')
      rw [hl, hr, homotopyCategoryULiftDown_map, homotopyCategoryULiftDown_map] at hnat
      have hf_eq : (mapHomotopyCategory f).map (Truncated.HomotopyCategory.homMk e) =
          homMk (edgeULiftDown.{u + 2} (edgeULiftUp.{u + 2} (e'.map f))) := by
        exact mapHomotopyCategory_map_homMk f e'
      have hg_eq : (mapHomotopyCategory g).map (Truncated.HomotopyCategory.homMk e) =
          homMk (edgeULiftDown.{u + 2} (edgeULiftUp.{u + 2} (e'.map g))) := by
        exact mapHomotopyCategory_map_homMk g e'
      rw [hf_eq, hg_eq]
      exact hnat)

set_option backward.isDefEq.respectTransparency false in
/-- From an invertible edge in `catInfinity.funSpace C D` between lifted functors `h` and `k`,
extract a canonical natural isomorphism `mapHomotopyCategory h ≅ mapHomotopyCategory k`. -/
private def natIsoOfFunSpaceEdge {C D : SmallQuasicategory.{u + 1}} {h k : C.1 ⟶ D.1}
    (e : Edge
      (SSet.unitHomEquiv (catInfinity.funSpace C D)
        (curry' ((SSet.uliftFunctor.{u + 2, u + 1}).map h)))
      (SSet.unitHomEquiv (catInfinity.funSpace C D)
        (curry' ((SSet.uliftFunctor.{u + 2, u + 1}).map k))))
    (he : IsIso (homMk e)) :
    mapHomotopyCategory h ≅ mapHomotopyCategory k := by
  let fEdge : (Δ[1] : SSet.{u + 2}) ⟶ (ihom (catInfinity.lift C)).obj (catInfinity.lift D) :=
    SSet.yonedaEquiv.symm e.edge
  let Hcyl : catInfinity.lift C ⊗ (Δ[1] : SSet.{u + 2}) ⟶ catInfinity.lift D :=
    uncurry fEdge
  have hpoint : ∀ (g : catInfinity.lift C ⟶ catInfinity.lift D)
      (u : (Δ[0] : SSet.{u + 2}) ⟶ (ihom (catInfinity.lift C)).obj (catInfinity.lift D)),
      SSet.yonedaEquiv u = SSet.unitHomEquiv _ (curry' g) →
      (ρ_ (catInfinity.lift C)).inv ≫ (catInfinity.lift C ◁ stdSimplex.isTerminalObj₀.from _) ≫
        uncurry u = g := by
    intro g u hu
    have hu' : stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u + 2}) ≫ u = curry' g := by
      apply (SSet.unitHomEquiv _).injective
      rw [← hu]
      change u.app (op ⦋0⦌) _ = u.app (op ⦋0⦌) _
      congr 1
      apply stdSimplex.ext; intro i; fin_cases i; rfl
    rw [← uncurry_natural_left, hu']
    exact MonoidalClosed.uncurry'_curry' g
  have h₀ : SSet.ι₀ ≫ Hcyl = (SSet.uliftFunctor.{u + 2, u + 1}).map h := by
    have hsrc : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ fEdge) =
        SSet.unitHomEquiv _ (curry' ((SSet.uliftFunctor.{u + 2, u + 1}).map h)) := by
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, e.src_eq]
    have hι : SSet.ι₀ = (ρ_ (catInfinity.lift C)).inv ≫
        (catInfinity.lift C ◁ stdSimplex.isTerminalObj₀.from _) ≫
        (catInfinity.lift C ◁ stdSimplex.δ (1 : Fin 2)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.ι₀, ← Functor.map_comp]
      · simp [SSet.ι₀]
        ext ⟨n⟩ x
        apply stdSimplex.ext; intro j; rfl
    rw [hι, Category.assoc, Category.assoc]
    dsimp only [Hcyl]
    rw [← uncurry_natural_left]
    exact hpoint _ _ hsrc
  have h₁ : SSet.ι₁ ≫ Hcyl = (SSet.uliftFunctor.{u + 2, u + 1}).map k := by
    have htgt : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ fEdge) =
        SSet.unitHomEquiv _ (curry' ((SSet.uliftFunctor.{u + 2, u + 1}).map k)) := by
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, e.tgt_eq]
    have hι : SSet.ι₁ = (ρ_ (catInfinity.lift C)).inv ≫
        (catInfinity.lift C ◁ stdSimplex.isTerminalObj₀.from _) ≫
        (catInfinity.lift C ◁ stdSimplex.δ (0 : Fin 2)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.ι₁, ← Functor.map_comp]
      · simp [SSet.ι₁]
        ext ⟨n⟩ x
        apply stdSimplex.ext; intro j; rfl
    rw [hι, Category.assoc, Category.assoc]
    dsimp only [Hcyl]
    rw [← uncurry_natural_left]
    exact hpoint _ _ htgt
  let H : SSet.Homotopy ((SSet.uliftFunctor.{u + 2, u + 1}).map h)
      ((SSet.uliftFunctor.{u + 2, u + 1}).map k) :=
    ⟨Hcyl, h₀, h₁, by ext ⟨n⟩ ⟨⟨x, hx⟩, _⟩; exact hx.elim⟩
  refine natIsoOfULiftHomotopy H (fun x ↦ ?_)
  have hev : IsIso ((mapHomotopyCategory (evalAtVertex x (catInfinity.lift D))).map (homMk e)) :=
    Functor.map_isIso _ _
  have heq : (e.map (evalAtVertex x (catInfinity.lift D))).edge =
      (Edge.ofSimplicialObjectHomotopy H.toSimplicialObjectHomotopy x).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
    have hcomp : fEdge ≫ evalAtVertex x (catInfinity.lift D) =
        CartesianMonoidalCategory.lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u + 2})) ≫ H.h :=
      comp_evalAtVertex x fEdge
    exact hcomp.trans (simplicialHomotopy_component_yoneda H x).symm
  have h1 : homMk (e.map (evalAtVertex x (catInfinity.lift D))) =
      (mapHomotopyCategory (evalAtVertex x (catInfinity.lift D))).map (homMk e) :=
    (mapHomotopyCategory_map_homMk _ e).symm
  have h2 : IsIso (homMk (e.map (evalAtVertex x (catInfinity.lift D)))) := by rw [h1]; exact hev
  obtain ⟨I⟩ := (isIso_homMk_iff_nonempty_invStruct _).1 h2
  exact (isIso_homMk_iff_nonempty_invStruct _).2 ⟨I.ofEq heq⟩

private theorem simplicialULiftExpComparison_app_vertex {C D : SmallQuasicategory.{u + 1}}
    (f : C.1 ⟶ D.1) :
    (simplicialULiftExpComparison.{u + 1, u + 2} C.1 D.1).app (op ⦋0⦌)
        (ULift.up ((functorSimplicialSetVertexEquiv C.1 D.1).symm f)) =
      SSet.unitHomEquiv (catInfinity.funSpace C D)
        (curry' ((SSet.uliftFunctor.{u + 2, u + 1}).map f)) := by
  let F := SSet.uliftFunctor.{u + 2, u + 1}
  have hv : (functorSimplicialSetVertexEquiv C.1 D.1).symm f =
      SSet.unitHomEquiv ((ihom C.1).obj D.1) (curry' f) := by
    apply (functorSimplicialSetVertexEquiv C.1 D.1).injective
    rw [Equiv.apply_symm_apply]
    have hy : SSet.yonedaEquiv.symm (SSet.unitHomEquiv ((ihom C.1).obj D.1) (curry' f)) =
        (stdSimplex.isTerminalObj₀.uniqueUpToIso
          CartesianMonoidalCategory.isTerminalTensorUnit).hom ≫ curry' f := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      change SSet.unitHomEquiv _ (curry' f) = ((curry' f).app (op ⦋0⦌)) _
      rfl
    change f = ((Iso.refl C.1 ⊗ᵢ stdSimplex.isTerminalObj₀.uniqueUpToIso
      CartesianMonoidalCategory.isTerminalTensorUnit) ≪≫ ρ_ C.1).inv ≫
        uncurry (SSet.yonedaEquiv.symm (SSet.unitHomEquiv ((ihom C.1).obj D.1) (curry' f))) ≫ 𝟙 D.1
    rw [hy, uncurry_natural_left]
    simp only [Iso.refl_inv, tensorIso_inv, Iso.trans_inv, id_tensorHom, Category.assoc]
    rw [← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp, Category.comp_id]
    exact (MonoidalClosed.uncurry'_curry' f).symm
  rw [hv]
  have hcur : Functor.LaxMonoidal.ε F ≫ F.map (curry' f) ≫
      simplicialULiftExpComparison.{u + 1, u + 2} C.1 D.1 = curry' (F.map f) := by
    apply uncurry'_injective
    rw [MonoidalClosed.uncurry'_curry']
    change (ρ_ (F.obj C.1)).inv ≫ uncurry (Functor.LaxMonoidal.ε F ≫ F.map (curry' f) ≫
      simplicialULiftExpComparison.{u + 1, u + 2} C.1 D.1) = F.map f
    rw [uncurry_natural_left, uncurry_natural_left, simplicialULiftExpComparison, uncurry_curry]
    rw [Functor.LaxMonoidal.μ_natural_right_assoc, ← Functor.map_comp, ← uncurry_eq,
      Functor.LaxMonoidal.right_unitality_inv_assoc, ← Functor.map_comp]
    exact congrArg F.map (MonoidalClosed.uncurry'_curry' f)
  have happ := congrArg (SSet.unitHomEquiv (catInfinity.funSpace C D)) hcur
  exact happ

set_option backward.isDefEq.respectTransparency false in
/-- An edge in the hom Kan complex `C ⟶[SSet.{u + 2}] D` witnesses `AreHomotopic` between the
corresponding functors `C.1 ⟶ D.1`. -/
private theorem areHomotopic_of_homEdge {C D : SmallQuasicategory.{u + 1}} {h k : C.1 ⟶ D.1}
    (e : Edge ((catInfinity.homVertexEquiv.{u + 1} C D).symm h)
      ((catInfinity.homVertexEquiv.{u + 1} C D).symm k)) :
    AreHomotopic h k := by
  have : D.1.Quasicategory := D.2
  have : (functorSimplicialSet C.1 D.1).Quasicategory := functorSimplicialSet_quasicategory C.1 D.1
  let φ := catInfinity.homIsoULiftEquivalenceCore.{u + 1} C D
  let e' := e.map (φ.hom ≫ (SSet.uliftFunctor.{u + 2, u + 1}).map
    (equivalenceCore ((ihom C.1).obj D.1)).ι)
  let eDown := edgeULiftDown.{u + 2} e'
  have hmem : eDown.edge ∈ (equivalenceCore ((ihom C.1).obj D.1)).obj (op ⦋1⦌) :=
    ((φ.hom.app (op ⦋1⦌) e.edge).down).property
  have hiso : IsIso (homMk (Edge.mk' eDown.edge)) :=
    (isIso_homMk_iff_nonempty_invStruct (Edge.mk' eDown.edge)).2
      (SSet.edge_mem_equivalenceCore_iff.1 hmem)
  have hv (f : C.1 ⟶ D.1) :
      ((φ.hom ≫ (SSet.uliftFunctor.{u + 2, u + 1}).map
        (equivalenceCore ((ihom C.1).obj D.1)).ι).app (op ⦋0⦌)
        ((catInfinity.homVertexEquiv.{u + 1} C D).symm f)).down =
      (functorSimplicialSetVertexEquiv C.1 D.1).symm f := by
    have hcomp := catInfinity.homIsoULiftEquivalenceCore_hom_comp.{u + 1} C D
    have happ := ConcreteCategory.congr_hom (NatTrans.congr_app hcomp (op ⦋0⦌))
      ((catInfinity.homVertexEquiv.{u + 1} C D).symm f)
    rw [catInfinity.homInclusion_app_vertex, Equiv.apply_symm_apply] at happ
    have := isIso_simplicialULiftExpComparison.{u + 1, u + 2} C.1 D.1
    have hinj := (mono_iff_injective _).1
      ((NatTrans.mono_iff_mono_app _).1
        (inferInstance : Mono (simplicialULiftExpComparison.{u + 1, u + 2} C.1 D.1)) (op ⦋0⦌))
    exact congrArg ULift.down (hinj (happ.trans (simplicialULiftExpComparison_app_vertex f).symm))
  rw [areHomotopic_iff_exists_equivalenceEdge]
  exact ⟨eDown.edge,
    (congrArg ULift.down e'.src_eq).trans (hv h),
    (congrArg ULift.down e'.tgt_eq).trans (hv k),
    hiso⟩

set_option backward.isDefEq.respectTransparency false in
/-- Conversely, `AreHomotopic h k` produces an edge in `C ⟶[SSet.{u + 2}] D` between the vertices
of `h` and `k`. -/
private theorem exists_homEdge_of_areHomotopic {C D : SmallQuasicategory.{u + 1}} {h k : C.1 ⟶ D.1}
    (H : AreHomotopic h k) :
    Nonempty (Edge ((catInfinity.homVertexEquiv.{u + 1} C D).symm h)
      ((catInfinity.homVertexEquiv.{u + 1} C D).symm k)) := by
  have : D.1.Quasicategory := D.2
  have : (functorSimplicialSet C.1 D.1).Quasicategory := functorSimplicialSet_quasicategory C.1 D.1
  obtain ⟨e, hsrc, htgt, hiso⟩ := (areHomotopic_iff_exists_equivalenceEdge h k).1 H
  have hmem : e ∈ (equivalenceCore ((ihom C.1).obj D.1)).obj (op ⦋1⦌) :=
    SSet.edge_mem_equivalenceCore_iff.2 ((isIso_homMk_iff_nonempty_invStruct (Edge.mk' e)).1 hiso)
  let φ := catInfinity.homIsoULiftEquivalenceCore.{u + 1} C D
  let eUp : ((SSet.uliftFunctor.{u + 2, u + 1}).obj
      (equivalenceCore ((ihom C.1).obj D.1) : SSet.{u + 1})) _⦋1⦌ :=
    ULift.up ⟨e, hmem⟩
  let eHom := φ.inv.app (op ⦋1⦌) eUp
  have hvert (f : C.1 ⟶ D.1) (hf : (functorSimplicialSetVertexEquiv C.1 D.1).symm f ∈
      (equivalenceCore ((ihom C.1).obj D.1)).obj (op ⦋0⦌)) :
      φ.inv.app (op ⦋0⦌) (ULift.up ⟨(functorSimplicialSetVertexEquiv C.1 D.1).symm f, hf⟩) =
        (catInfinity.homVertexEquiv.{u + 1} C D).symm f := by
    apply (mono_iff_injective _).1
      ((NatTrans.mono_iff_mono_app _).1
        (inferInstance : Mono (catInfinity.homInclusion C D)) (op ⦋0⦌))
    have hcomp := ConcreteCategory.congr_hom
      (NatTrans.congr_app (catInfinity.homIsoULiftEquivalenceCore_hom_comp.{u + 1} C D) (op ⦋0⦌))
      (φ.inv.app (op ⦋0⦌) (ULift.up ⟨(functorSimplicialSetVertexEquiv C.1 D.1).symm f, hf⟩))
    rw [← hcomp]
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
    have hinv : φ.hom.app (op ⦋0⦌) (φ.inv.app (op ⦋0⦌)
        (ULift.up ⟨(functorSimplicialSetVertexEquiv C.1 D.1).symm f, hf⟩)) =
        ULift.up ⟨(functorSimplicialSetVertexEquiv C.1 D.1).symm f, hf⟩ :=
      ConcreteCategory.congr_hom (NatTrans.congr_app φ.inv_hom_id (op ⦋0⦌)) _
    rw [hinv, catInfinity.homInclusion_app_vertex, Equiv.apply_symm_apply]
    exact simplicialULiftExpComparison_app_vertex f
  refine ⟨Edge.mk eHom ?_ ?_⟩
  · have hnat := ConcreteCategory.congr_hom (φ.inv.naturality (SimplexCategory.δ (1 : Fin 2)).op) eUp
    change ((C ⟶[SSet.{u + 2}] D).map (SimplexCategory.δ (1 : Fin 2)).op) (φ.inv.app (op ⦋1⦌) eUp) = _
    rw [← ConcreteCategory.comp_apply, ← hnat]
    have h1 : ((SSet.uliftFunctor.{u + 2, u + 1}).obj
        (equivalenceCore ((ihom C.1).obj D.1) : SSet.{u + 1})).map (SimplexCategory.δ (1 : Fin 2)).op eUp =
        ULift.up ⟨(functorSimplicialSetVertexEquiv C.1 D.1).symm h, hsrc ▸ (equivalenceCore _).map _ hmem⟩ := by
      apply ULift.ext; apply Subtype.ext; exact hsrc
    exact (congrArg (φ.inv.app (op ⦋0⦌)) h1).trans (hvert h _)
  · have hnat := ConcreteCategory.congr_hom (φ.inv.naturality (SimplexCategory.δ (0 : Fin 2)).op) eUp
    change ((C ⟶[SSet.{u + 2}] D).map (SimplexCategory.δ (0 : Fin 2)).op) (φ.inv.app (op ⦋1⦌) eUp) = _
    rw [← ConcreteCategory.comp_apply, ← hnat]
    have h0 : ((SSet.uliftFunctor.{u + 2, u + 1}).obj
        (equivalenceCore ((ihom C.1).obj D.1) : SSet.{u + 1})).map (SimplexCategory.δ (0 : Fin 2)).op eUp =
        ULift.up ⟨(functorSimplicialSetVertexEquiv C.1 D.1).symm k, htgt ▸ (equivalenceCore _).map _ hmem⟩ := by
      apply ULift.ext; apply Subtype.ext; exact htgt
    exact (congrArg (φ.inv.app (op ⦋0⦌)) h0).trans (hvert k _)

/-- From a 2-simplex `τ : Δ[2] ⟶ largeCatInfinity.{u}` with faces `(f, g, h)`, deduce
`AreHomotopic h (f ≫ g)`. -/
private theorem areHomotopic_of_twoSimplex {C₀ C₁ C₂ : SmallQuasicategory.{u + 1}}
    {f : C₀.1 ⟶ C₁.1} {g : C₁.1 ⟶ C₂.1} {h : C₀.1 ⟶ C₂.1}
    (τ : (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u})
    (hf : stdSimplex.δ (2 : Fin 3) ≫ τ = ((catInfinity.edgeEquiv.{u + 1} C₀ C₁).symm f).val)
    (hg : stdSimplex.δ (0 : Fin 3) ≫ τ = ((catInfinity.edgeEquiv.{u + 1} C₁ C₂).symm g).val)
    (hh : stdSimplex.δ (1 : Fin 3) ≫ τ = ((catInfinity.edgeEquiv.{u + 1} C₀ C₂).symm h).val) :
    AreHomotopic h (f ≫ g) := by
  let b : (∂Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} := (boundary 2).ι ≫ τ
  have hbf : boundary.ι 2 ≫ b = ((catInfinity.edgeEquiv.{u + 1} C₀ C₁).symm f).val := by
    dsimp only [b]; rw [← Category.assoc, boundary.ι_ι]; exact hf
  have hbg : boundary.ι 0 ≫ b = ((catInfinity.edgeEquiv.{u + 1} C₁ C₂).symm g).val := by
    dsimp only [b]; rw [← Category.assoc, boundary.ι_ι]; exact hg
  have hbh : boundary.ι 1 ≫ b = ((catInfinity.edgeEquiv.{u + 1} C₀ C₂).symm h).val := by
    dsimp only [b]; rw [← Category.assoc, boundary.ι_ι]; exact hh
  exact areHomotopic_of_homEdge (catInfinity.twoSimplexEquiv.{u + 1} b hbf hbg hbh ⟨τ, rfl⟩)

/-- From a 2-simplex `τ : Δ[2] ⟶ largeCatInfinity.{u}` with faces `(f, g, h)`, extract the
canonical homotopy-category natural isomorphism `mapHomotopyCategory h ≅ mapHomotopyCategory f ⋙
mapHomotopyCategory g`. -/
private def natIsoOfTwoSimplex {C₀ C₁ C₂ : SmallQuasicategory.{u + 1}}
    {f : C₀.1 ⟶ C₁.1} {g : C₁.1 ⟶ C₂.1} {h : C₀.1 ⟶ C₂.1}
    (τ : (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u})
    (hf : stdSimplex.δ (2 : Fin 3) ≫ τ = ((catInfinity.edgeEquiv.{u + 1} C₀ C₁).symm f).val)
    (hg : stdSimplex.δ (0 : Fin 3) ≫ τ = ((catInfinity.edgeEquiv.{u + 1} C₁ C₂).symm g).val)
    (hh : stdSimplex.δ (1 : Fin 3) ≫ τ = ((catInfinity.edgeEquiv.{u + 1} C₀ C₂).symm h).val) :
    mapHomotopyCategory h ≅ mapHomotopyCategory f ⋙ mapHomotopyCategory g := by
  let b : (∂Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} := (boundary 2).ι ≫ τ
  have hbf : boundary.ι 2 ≫ b = ((catInfinity.edgeEquiv.{u + 1} C₀ C₁).symm f).val := by
    dsimp only [b]; rw [← Category.assoc, boundary.ι_ι]; exact hf
  have hbg : boundary.ι 0 ≫ b = ((catInfinity.edgeEquiv.{u + 1} C₁ C₂).symm g).val := by
    dsimp only [b]; rw [← Category.assoc, boundary.ι_ι]; exact hg
  have hbh : boundary.ι 1 ≫ b = ((catInfinity.edgeEquiv.{u + 1} C₀ C₂).symm h).val := by
    dsimp only [b]; rw [← Category.assoc, boundary.ι_ι]; exact hh
  let e' := catInfinity.twoSimplexEquiv.{u + 1} b hbf hbg hbh ⟨τ, rfl⟩
  have hv (k : C₀.1 ⟶ C₂.1) : (catInfinity.homInclusion C₀ C₂).app _
      ((catInfinity.homVertexEquiv C₀ C₂).symm k) =
      SSet.unitHomEquiv _ (curry' ((SSet.uliftFunctor.{u + 2, u + 1}).map k)) := by
    rw [catInfinity.homInclusion_app_vertex, Equiv.apply_symm_apply]
  let e := (e'.map (catInfinity.homInclusion C₀ C₂)).ofEq (hv h) (hv (f ≫ g))
  have he : IsIso (homMk e) :=
    (catInfinity.edge_mem_range_homInclusion_iff C₀ C₂ e).1 ⟨e'.edge, rfl⟩
  exact natIsoOfFunSpaceEdge e he ≪≫
    eqToIso (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp f g))

private theorem horn21_le_boundary2 : (horn 2 (1 : Fin 3) : (Δ[2] : SSet.{u + 2}).Subcomplex) ≤
    boundary 2 := by
  intro n s hs
  rw [horn_obj] at hs
  intro hsurj
  apply hs
  rw [hsurj.range_eq, Set.univ_union]

/-- Build a map `b : ∂Δ[2] ⟶ X` from three edges `ef, eg, eh : Δ[1] ⟶ X` matching on vertices. -/
private def mkBoundary2 {X : SSet.{u + 2}} (ef eg eh : (Δ[1] : SSet.{u + 2}) ⟶ X)
    (h0 : stdSimplex.δ (1 : Fin 2) ≫ ef = stdSimplex.δ (1 : Fin 2) ≫ eh)
    (h1 : stdSimplex.δ (0 : Fin 2) ≫ ef = stdSimplex.δ (1 : Fin 2) ≫ eg)
    (h2 : stdSimplex.δ (0 : Fin 2) ≫ eg = stdSimplex.δ (0 : Fin 2) ≫ eh) :
    (∂Δ[2] : SSet.{u + 2}) ⟶ X := by
  let faces : ∀ j : Fin 3, j ≠ (1 : Fin 3) → ((Δ[1] : SSet.{u + 2}) ⟶ X) :=
    fun j _ ↦ if j = 0 then eg else ef
  have hcompat : horn.IsCompatible faces := by
    intro i j hi hj hij
    fin_cases i <;> fin_cases j <;> try contradiction
    dsimp [faces]
    exact h1.symm
  let hMap : (Λ[2, 1] : SSet.{u + 2}) ⟶ X := hcompat.desc
  have hMap0 : horn.ι (1 : Fin 3) 0 (by decide) ≫ hMap = eg := hcompat.ι_desc 0 (by decide)
  have hMap2 : horn.ι (1 : Fin 3) 2 (by decide) ≫ hMap = ef := hcompat.ι_desc 2 (by decide)
  let A : (∂Δ[2] : SSet.{u + 2}).Subcomplex :=
    Subcomplex.range (Subcomplex.homOfLE horn21_le_boundary2)
  let B : (∂Δ[2] : SSet.{u + 2}).Subcomplex :=
    Subcomplex.range (boundary.ι (1 : Fin 3))
  have hsup : A ⊔ B = ⊤ := by
    apply top_le_iff.mp
    rintro ⟨⟨d⟩⟩ ⟨x, hx⟩ -
    change ⟨x, hx⟩ ∈ A.obj _ ∨ ⟨x, hx⟩ ∈ B.obj _
    have hex : ∃ k : Fin 3, ∀ j : Fin (d + 1), stdSimplex.asOrderHom x j ≠ k := by
      by_contra hall; push Not at hall; exact hx hall
    obtain ⟨k, hk⟩ := hex
    fin_cases k
    · left
      exact ⟨⟨x, fun hu ↦ by
        have h0' : (0 : Fin 3) ∈ Set.range (stdSimplex.asOrderHom x) ∪ {1} := by rw [hu]; trivial
        rcases h0' with ⟨j, hj⟩ | h01
        · exact hk j hj
        · exact absurd h01 (by decide)⟩, Subtype.ext rfl⟩
    · right
      obtain ⟨y, hy⟩ := SimplexCategory.eq_comp_δ_of_not_surjective' (stdSimplex.objEquiv x) 1 hk
      refine ⟨stdSimplex.objEquiv.symm y, Subtype.ext ?_⟩
      change (stdSimplex.δ (1 : Fin 3)).app _ (stdSimplex.objEquiv.symm y) = x
      apply stdSimplex.objEquiv.injective
      change y ≫ SimplexCategory.δ (1 : Fin 3) = stdSimplex.objEquiv x
      exact hy.symm
    · left
      exact ⟨⟨x, fun hu ↦ by
        have h2' : (2 : Fin 3) ∈ Set.range (stdSimplex.asOrderHom x) ∪ {1} := by rw [hu]; trivial
        rcases h2' with ⟨j, hj⟩ | h21
        · exact hk j hj
        · exact absurd h21 (by decide)⟩, Subtype.ext rfl⟩
  have hinf : A ⊓ B = Subcomplex.range ((boundary 1).ι ≫ boundary.ι (1 : Fin 3)) := by
    ext ⟨⟨d⟩⟩ ⟨x, hx⟩
    constructor
    · rintro ⟨⟨⟨x₁, hx₁⟩, h1⟩, ⟨y, hy⟩⟩
      have hx_eq : x₁ = x := congrArg Subtype.val h1
      subst hx_eq
      have hy_eq : (stdSimplex.δ (1 : Fin 3)).app _ y = x₁ := congrArg Subtype.val hy
      have hnb : ¬ Function.Surjective (stdSimplex.asOrderHom y) := by
        intro hsurj
        apply hx₁
        apply Set.eq_univ_iff_forall.2
        intro k
        fin_cases k
        · left
          obtain ⟨j, hj⟩ := hsurj 0
          refine ⟨j, ?_⟩
          rw [← hy_eq]
          change (SimplexCategory.δ (1 : Fin 3)).toOrderHom (stdSimplex.asOrderHom y j) = 0
          rw [hj]; rfl
        · right; rfl
        · left
          obtain ⟨j, hj⟩ := hsurj 1
          refine ⟨j, ?_⟩
          rw [← hy_eq]
          change (SimplexCategory.δ (1 : Fin 3)).toOrderHom (stdSimplex.asOrderHom y j) = 2
          rw [hj]; rfl
      exact ⟨⟨y, hnb⟩, hy⟩
    · rintro ⟨⟨y, hy⟩, hyx⟩
      refine ⟨?_, ⟨y, hyx⟩⟩
      have hyx' : (stdSimplex.δ (1 : Fin 3)).app _ y = x := congrArg Subtype.val hyx
      refine ⟨⟨x, ?_⟩, Subtype.ext rfl⟩
      intro hu
      apply hy
      intro j
      fin_cases j
      · have h0' : (0 : Fin 3) ∈ Set.range (stdSimplex.asOrderHom x) ∪ {1} := by rw [hu]; trivial
        rcases h0' with ⟨i, hi⟩ | h01
        · refine ⟨i, ?_⟩
          rw [← hyx'] at hi
          change (SimplexCategory.δ (1 : Fin 3)).toOrderHom (stdSimplex.asOrderHom y i) = 0 at hi
          generalize ht : stdSimplex.asOrderHom y i = t at hi ⊢
          fin_cases t
          · rfl
          · exact absurd hi (by decide)
        · exact absurd h01 (by decide)
      · have h2' : (2 : Fin 3) ∈ Set.range (stdSimplex.asOrderHom x) ∪ {1} := by rw [hu]; trivial
        rcases h2' with ⟨i, hi⟩ | h21
        · refine ⟨i, ?_⟩
          rw [← hyx'] at hi
          change (SimplexCategory.δ (1 : Fin 3)).toOrderHom (stdSimplex.asOrderHom y i) = 2 at hi
          generalize ht : stdSimplex.asOrderHom y i = t at hi ⊢
          fin_cases t
          · exact absurd hi (by decide)
          · rfl
        · exact absurd h21 (by decide)
  let topMap : (∂Δ[1] : SSet.{u + 2}) ⟶ (Λ[2, 1] : SSet.{u + 2}) :=
    Subcomplex.lift ((boundary 1).ι ≫ stdSimplex.δ (1 : Fin 3)) (by
      rintro ⟨⟨d⟩⟩ _ ⟨⟨y, hy⟩, rfl⟩
      intro hu
      apply hy
      intro j
      fin_cases j
      · have h0' : (0 : Fin 3) ∈
            Set.range (stdSimplex.asOrderHom (((boundary 1).ι ≫ stdSimplex.δ (1 : Fin 3)).app _ ⟨y, hy⟩)) ∪ {1} := by
          rw [hu]; trivial
        rcases h0' with ⟨i, hi⟩ | h01
        · refine ⟨i, ?_⟩
          change (SimplexCategory.δ (1 : Fin 3)).toOrderHom (stdSimplex.asOrderHom y i) = 0 at hi
          generalize ht : stdSimplex.asOrderHom y i = t at hi ⊢
          fin_cases t
          · rfl
          · exact absurd hi (by decide)
        · exact absurd h01 (by decide)
      · have h2' : (2 : Fin 3) ∈
            Set.range (stdSimplex.asOrderHom (((boundary 1).ι ≫ stdSimplex.δ (1 : Fin 3)).app _ ⟨y, hy⟩)) ∪ {1} := by
          rw [hu]; trivial
        rcases h2' with ⟨i, hi⟩ | h21
        · refine ⟨i, ?_⟩
          change (SimplexCategory.δ (1 : Fin 3)).toOrderHom (stdSimplex.asOrderHom y i) = 2 at hi
          generalize ht : stdSimplex.asOrderHom y i = t at hi ⊢
          fin_cases t
          · exact absurd hi (by decide)
          · rfl
        · exact absurd h21 (by decide))
  haveI : Mono topMap := by
    have hfac : topMap ≫ (horn 2 (1 : Fin 3)).ι = (boundary 1).ι ≫ stdSimplex.δ (1 : Fin 3) :=
      Subcomplex.lift_ι _ _
    exact mono_of_mono_fac hfac
  have hsq : CommSq topMap (boundary 1).ι
      (Subcomplex.homOfLE horn21_le_boundary2) (boundary.ι (1 : Fin 3)) :=
    ⟨(cancel_mono (boundary 2).ι).1 (by
      simp only [Category.assoc, Subcomplex.homOfLE_ι, boundary.ι_ι]
      exact Subcomplex.lift_ι _ _)⟩
  have hpo : IsPushout topMap (boundary 1).ι
      (Subcomplex.homOfLE horn21_le_boundary2) (boundary.ι (1 : Fin 3)) := by
    let P := (∂Δ[2] : SSet.{u + 2})
    have h := Subcomplex.isPushout_of_range_sup_inf hsq hsup hinf
    exact h.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (asIso (⊤ : P.Subcomplex).ι)
      (by simp) (by simp) (by simp) (by simp)
  refine hpo.desc hMap eh ?_
  apply NatTrans.ext; funext ⟨⟨d⟩⟩; ext ⟨y, hy⟩
  have hconst : (∀ k, stdSimplex.asOrderHom y k = 0) ∨ (∀ k, stdSimplex.asOrderHom y k = 1) := by
    have hex : ∃ v : Fin 2, ∀ k : Fin (d + 1), stdSimplex.asOrderHom y k ≠ v := by
      by_contra hall; push Not at hall; exact hy hall
    obtain ⟨v, hv⟩ := hex
    fin_cases v
    · right; intro k; generalize ht : stdSimplex.asOrderHom y k = t
      fin_cases t; exact (hv k ht).elim; rfl
    · left; intro k; generalize ht : stdSimplex.asOrderHom y k = t
      fin_cases t; rfl; exact (hv k ht).elim
  rcases hconst with h0' | h1'
  · let z0 : (Δ[0] : SSet.{u + 2}) _⦋d⦌ :=
      (Δ[0] : SSet.{u + 2}).map (SimplexCategory.const ⦋d⦌ ⦋0⦌ 0).op (stdSimplex.obj₀Equiv.symm 0)
    have hy0 : y = (stdSimplex.δ (1 : Fin 2)).app (op ⦋d⦌) z0 := by
      apply stdSimplex.ext; intro k; exact h0' k
    have htop0 : topMap.app (op ⦋d⦌) ⟨y, hy⟩ =
        (stdSimplex.δ (1 : Fin 2) ≫ horn.ι (1 : Fin 3) 2 (by decide)).app (op ⦋d⦌) z0 := by
      apply Subtype.ext; apply stdSimplex.ext; intro k
      change (SimplexCategory.δ (1 : Fin 3)).toOrderHom (stdSimplex.asOrderHom y k) = 0
      rw [h0' k]; rfl
    have hL : (topMap ≫ hMap).app (op ⦋d⦌) ⟨y, hy⟩ =
        (stdSimplex.δ (1 : Fin 2) ≫ ef).app (op ⦋d⦌) z0 := by
      change hMap.app _ (topMap.app _ ⟨y, hy⟩) = _
      rw [htop0, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, Category.assoc, hMap2]
    have hR : ((boundary 1).ι ≫ eh).app (op ⦋d⦌) ⟨y, hy⟩ =
        (stdSimplex.δ (1 : Fin 2) ≫ eh).app (op ⦋d⦌) z0 := by
      change eh.app _ y = _
      rw [hy0]; rfl
    exact hL.trans ((congrArg (fun m : (Δ[0] : SSet.{u + 2}) ⟶ X ↦ m.app (op ⦋d⦌) z0) h0).trans hR.symm)
  · let z0 : (Δ[0] : SSet.{u + 2}) _⦋d⦌ :=
      (Δ[0] : SSet.{u + 2}).map (SimplexCategory.const ⦋d⦌ ⦋0⦌ 0).op (stdSimplex.obj₀Equiv.symm 0)
    have hy1 : y = (stdSimplex.δ (0 : Fin 2)).app (op ⦋d⦌) z0 := by
      apply stdSimplex.ext; intro k; exact h1' k
    have htop1 : topMap.app (op ⦋d⦌) ⟨y, hy⟩ =
        (stdSimplex.δ (0 : Fin 2) ≫ horn.ι (1 : Fin 3) 0 (by decide)).app (op ⦋d⦌) z0 := by
      apply Subtype.ext; apply stdSimplex.ext; intro k
      change (SimplexCategory.δ (1 : Fin 3)).toOrderHom (stdSimplex.asOrderHom y k) = 2
      rw [h1' k]; rfl
    have hL : (topMap ≫ hMap).app (op ⦋d⦌) ⟨y, hy⟩ =
        (stdSimplex.δ (0 : Fin 2) ≫ eg).app (op ⦋d⦌) z0 := by
      change hMap.app _ (topMap.app _ ⟨y, hy⟩) = _
      rw [htop1, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, Category.assoc, hMap0]
    have hR : ((boundary 1).ι ≫ eh).app (op ⦋d⦌) ⟨y, hy⟩ =
        (stdSimplex.δ (0 : Fin 2) ≫ eh).app (op ⦋d⦌) z0 := by
      change eh.app _ y = _
      rw [hy1]; rfl
    exact hL.trans ((congrArg (fun m : (Δ[0] : SSet.{u + 2}) ⟶ X ↦ m.app (op ⦋d⦌) z0) h2).trans hR.symm)

private theorem boundary_ι_mkBoundary2 {X : SSet.{u + 2}} (ef eg eh : (Δ[1] : SSet.{u + 2}) ⟶ X)
    (h0 : stdSimplex.δ (1 : Fin 2) ≫ ef = stdSimplex.δ (1 : Fin 2) ≫ eh)
    (h1 : stdSimplex.δ (0 : Fin 2) ≫ ef = stdSimplex.δ (1 : Fin 2) ≫ eg)
    (h2 : stdSimplex.δ (0 : Fin 2) ≫ eg = stdSimplex.δ (0 : Fin 2) ≫ eh) :
    boundary.ι 2 ≫ mkBoundary2 ef eg eh h0 h1 h2 = ef ∧
    boundary.ι 0 ≫ mkBoundary2 ef eg eh h0 h1 h2 = eg ∧
    boundary.ι 1 ≫ mkBoundary2 ef eg eh h0 h1 h2 = eh := by
  dsimp only [mkBoundary2]
  refine ⟨?_, ?_, IsPushout.inr_desc _ _ _ _⟩
  · have hι2 : boundary.ι (2 : Fin 3) =
        horn.ι (1 : Fin 3) 2 (by decide) ≫ Subcomplex.homOfLE horn21_le_boundary2 := by
      apply (cancel_mono (boundary 2).ι).1
      rw [boundary.ι_ι, Category.assoc, Subcomplex.homOfLE_ι, horn.ι_ι]
    rw [hι2, Category.assoc, IsPushout.inl_desc]
    exact horn.IsCompatible.ι_desc _ (j := 2) (by decide)
  · have hι0 : boundary.ι (0 : Fin 3) =
        horn.ι (1 : Fin 3) 0 (by decide) ≫ Subcomplex.homOfLE horn21_le_boundary2 := by
      apply (cancel_mono (boundary 2).ι).1
      rw [boundary.ι_ι, Category.assoc, Subcomplex.homOfLE_ι, horn.ι_ι]
    rw [hι0, Category.assoc, IsPushout.inl_desc]
    exact horn.IsCompatible.ι_desc _ (j := 0) (by decide)

/-- Build a 2-simplex `τ : Δ[2] ⟶ largeCatInfinity.{u}` from three functors `(f, g, h)` with
`AreHomotopic h (f ≫ g)`. -/
private theorem exists_twoSimplex_of_areHomotopic {C₀ C₁ C₂ : SmallQuasicategory.{u + 1}}
    {f : C₀.1 ⟶ C₁.1} {g : C₁.1 ⟶ C₂.1} {h : C₀.1 ⟶ C₂.1} (H : AreHomotopic h (f ≫ g)) :
    ∃ τ : (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u},
      stdSimplex.δ (2 : Fin 3) ≫ τ = ((catInfinity.edgeEquiv.{u + 1} C₀ C₁).symm f).val ∧
      stdSimplex.δ (0 : Fin 3) ≫ τ = ((catInfinity.edgeEquiv.{u + 1} C₁ C₂).symm g).val ∧
      stdSimplex.δ (1 : Fin 3) ≫ τ = ((catInfinity.edgeEquiv.{u + 1} C₀ C₂).symm h).val := by
  let ef := (catInfinity.edgeEquiv.{u + 1} C₀ C₁).symm f
  let eg := (catInfinity.edgeEquiv.{u + 1} C₁ C₂).symm g
  let eh := (catInfinity.edgeEquiv.{u + 1} C₀ C₂).symm h
  have h0 : stdSimplex.δ (1 : Fin 2) ≫ ef.val = stdSimplex.δ (1 : Fin 2) ≫ eh.val := by
    apply SSet.yonedaEquiv.injective
    apply catInfinity.vertexEquiv.{u + 1}.injective
    exact ef.property.1.trans eh.property.1.symm
  have h1 : stdSimplex.δ (0 : Fin 2) ≫ ef.val = stdSimplex.δ (1 : Fin 2) ≫ eg.val := by
    apply SSet.yonedaEquiv.injective
    apply catInfinity.vertexEquiv.{u + 1}.injective
    exact ef.property.2.trans eg.property.1.symm
  have h2 : stdSimplex.δ (0 : Fin 2) ≫ eg.val = stdSimplex.δ (0 : Fin 2) ≫ eh.val := by
    apply SSet.yonedaEquiv.injective
    apply catInfinity.vertexEquiv.{u + 1}.injective
    exact eg.property.2.trans eh.property.2.symm
  let b : (∂Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} := mkBoundary2 ef.val eg.val eh.val h0 h1 h2
  obtain ⟨hbf, hbg, hbh⟩ := boundary_ι_mkBoundary2 ef.val eg.val eh.val h0 h1 h2
  obtain ⟨e⟩ := exists_homEdge_of_areHomotopic H
  let τ := (catInfinity.twoSimplexEquiv.{u + 1} b hbf hbg hbh).symm e
  refine ⟨τ.1, ?_, ?_, ?_⟩
  · rw [← boundary.ι_ι, Category.assoc, τ.2]; exact hbf
  · rw [← boundary.ι_ι, Category.assoc, τ.2]; exact hbg
  · rw [← boundary.ι_ι, Category.assoc, τ.2]; exact hbh

/-! ### Section 2: The ∞-Category `rTop ⊆ largeCatInfinity` of ∞-Topoi and Geometric Morphisms -/

/-- A 1-simplex of `largeCatInfinity.{u}` is a geometric morphism edge if its associated functor
is the pushforward of a `GeometricMorphism.{u, u + 1}` between ∞-topoi. -/
@[expose] def IsGeometricMorphismEdge (e : (largeCatInfinity.{u}) _⦋1⦌) : Prop :=
  ∃ φ : GeometricMorphism.{u, u + 1}
      (vertexCarrier ((largeCatInfinity.{u}).δ 1 e))
      (vertexCarrier ((largeCatInfinity.{u}).δ 0 e)),
    φ.pushforward = edgeFunctor e

private theorem sset_map_comp_apply {X : SSet.{u + 2}} {a b c : SimplexCategory}
    (f : a ⟶ b) (g : b ⟶ c) (x : X.obj (op c)) :
    X.map f.op (X.map g.op x) = X.map (f ≫ g).op x := by
  rw [← ConcreteCategory.comp_apply, ← X.map_comp, ← op_comp]

private theorem sset_map_id_apply {X : SSet.{u + 2}} {a : SimplexCategory} (x : X.obj (op a)) :
    X.map (𝟙 a).op x = x := by
  rw [op_id, X.map_id]; rfl

private theorem isGeometricMorphismEdge_degenerate {v : (largeCatInfinity.{u}) _⦋0⦌}
    (hv : IsInfinityTopos.{u, u + 1} (vertexCarrier v)) :
    IsGeometricMorphismEdge ((largeCatInfinity.{u}).σ 0 v) := by
  have heq := edgeFunctor_degenerate v
  have h1 : (largeCatInfinity.{u}).δ 1 ((largeCatInfinity.{u}).σ 0 v) = v := δ_one_σ_zero v
  have h0 : (largeCatInfinity.{u}).δ 0 ((largeCatInfinity.{u}).σ 0 v) = v := δ_zero_σ_zero v
  let e1 : vertexCarrier ((largeCatInfinity.{u}).δ 1 ((largeCatInfinity.{u}).σ 0 v)) ≅
      vertexCarrier v := eqToIso (congrArg vertexCarrier h1)
  let e0 : vertexCarrier v ≅
      vertexCarrier ((largeCatInfinity.{u}).δ 0 ((largeCatInfinity.{u}).σ 0 v)) :=
    eqToIso (congrArg vertexCarrier h0).symm
  have hv1 : IsInfinityTopos.{u, u + 1}
      (vertexCarrier ((largeCatInfinity.{u}).δ 1 ((largeCatInfinity.{u}).σ 0 v))) :=
    h1.symm ▸ hv
  have hv0 : IsInfinityTopos.{u, u + 1}
      (vertexCarrier ((largeCatInfinity.{u}).δ 0 ((largeCatInfinity.{u}).σ 0 v))) :=
    h0.symm ▸ hv
  obtain ⟨φ, hφ, -, -⟩ := exists_geometricMorphism_of_equivalence hv1 hv0
    (SSet.categoricalEquivalences.of_isIso (e1.hom ≫ 𝟙 (vertexCarrier v) ≫ e0.hom))
  refine ⟨φ, hφ.trans heq.symm⟩

/-- The subcategory `RTop ⊆ Cat∞_large` (HTT Definition 6.3.1.5, scoped to
`HigherToposTheory.ProperGeometricMorphisms`): an `n`-simplex of `largeCatInfinity.{u}` belongs
to `rTop.{u}` iff every vertex is an ∞-topos and every edge is a geometric morphism pushforward. -/
@[expose] def rTop : (largeCatInfinity.{u}).Subcomplex where
  obj n := { σ |
    (∀ i : Fin (n.unop.len + 1),
      IsInfinityTopos.{u, u + 1}
        (vertexCarrier ((largeCatInfinity.{u}).map (SimplexCategory.const ⦋0⦌ n.unop i).op σ))) ∧
    (∀ α : ⦋1⦌ ⟶ n.unop,
      IsGeometricMorphismEdge ((largeCatInfinity.{u}).map α.op σ)) }
  map {n m} β := by
    rintro σ ⟨hv, he⟩
    refine ⟨fun i ↦ ?_, fun α ↦ ?_⟩
    · have hconst : (SimplexCategory.const ⦋0⦌ m.unop i) ≫ β.unop =
          SimplexCategory.const ⦋0⦌ n.unop (β.unop.toOrderHom i) := by
        ext k; fin_cases k; rfl
      have hmap : (largeCatInfinity.{u}).map (SimplexCategory.const ⦋0⦌ m.unop i).op
          ((largeCatInfinity.{u}).map β σ) =
          (largeCatInfinity.{u}).map (SimplexCategory.const ⦋0⦌ n.unop (β.unop.toOrderHom i)).op σ := by
        have h1 := sset_map_comp_apply (SimplexCategory.const ⦋0⦌ m.unop i) β.unop σ
        rw [hconst] at h1
        exact h1
      rw [hmap]
      exact hv (β.unop.toOrderHom i)
    · have hmap : (largeCatInfinity.{u}).map α.op ((largeCatInfinity.{u}).map β σ) =
          (largeCatInfinity.{u}).map (α ≫ β.unop).op σ :=
        sset_map_comp_apply α β.unop σ
      rw [hmap]
      exact he (α ≫ β.unop)

/-- Every vertex of `rTop.{u}` is an ∞-topos. -/
theorem isInfinityTopos_of_mem_rTop (v : (rTop.{u} : SSet.{u + 2}) _⦋0⦌) :
    IsInfinityTopos.{u, u + 1} (vertexCarrier v.1) := by
  have h := v.2.1 0
  have hid : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by
    ext k; fin_cases k; rfl
  rwa [hid, sset_map_id_apply] at h

/-- Every 1-simplex of `rTop.{u}` is a geometric morphism pushforward. -/
theorem isGeometricMorphismEdge_of_mem_rTop (e : (rTop.{u} : SSet.{u + 2}) _⦋1⦌) :
    IsGeometricMorphismEdge e.1 := by
  have h := e.2.2 (𝟙 ⦋1⦌)
  rwa [sset_map_id_apply] at h

/-- The inclusion `rTop.{u} ↪ largeCatInfinity.{u}` is an inner fibration. -/
theorem innerFibration_rTop_ι : InnerFibration rTop.{u}.ι := by
  apply (innerFibration_iff _).mpr
  rintro _ _ _ ⟨i, hi0, hin⟩
  refine ⟨fun {f g} sq ↦ ?_⟩
  rename_i n
  have hgf : (horn (n + 2) i).ι ≫ g = f ≫ rTop.{u}.ι := sq.w.symm
  have hrange : Subcomplex.range g ≤ rTop.{u} := by
    rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff]
    let σ : (largeCatInfinity.{u}) _⦋n + 2⦌ := SSet.yonedaEquiv g
    have hface : ∀ (j : Fin (n + 3)), j ≠ i →
        (largeCatInfinity.{u}).δ j σ ∈ rTop.{u}.obj (op ⦋n + 1⦌) := by
      intro j hj
      have hδ : stdSimplex.δ j ≫ g = (horn.ι i j hj ≫ f) ≫ rTop.{u}.ι := by
        rw [← horn.ι_ι i j hj, Category.assoc, hgf, Category.assoc]
      have hmem : SSet.yonedaEquiv (stdSimplex.δ j ≫ g) ∈ rTop.{u}.obj (op ⦋n + 1⦌) := by
        rw [hδ, SSet.yonedaEquiv_comp]
        exact (SSet.yonedaEquiv (horn.ι i j hj ≫ f)).property
      rwa [stdSimplex.yonedaEquiv_δ_comp] at hmem
    have hmiss : ∀ {k : SimplexCategory} (α : k ⟶ ⦋n + 2⦌) (j : Fin (n + 3)), j ≠ i →
        (∀ x : Fin (k.len + 1), α.toOrderHom x ≠ j) →
        (largeCatInfinity.{u}).map α.op σ ∈ rTop.{u}.obj (op k) := by
      intro k α j hj hne
      obtain ⟨β, hβ⟩ := SimplexCategory.eq_comp_δ_of_not_surjective' α j hne
      rw [hβ, ← sset_map_comp_apply]
      exact rTop.{u}.map β.op (hface j hj)
    have hv : ∀ v : Fin (n + 3),
        IsInfinityTopos.{u, u + 1}
          (vertexCarrier ((largeCatInfinity.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ v).op σ)) := by
      intro v
      obtain ⟨j, hj1, hj2⟩ : ∃ j : Fin (n + 3), j ≠ i ∧ j ≠ v := by
        by_cases h0 : (0 : Fin (n + 3)) ≠ v
        · exact ⟨0, fun h ↦ hi0.ne' h.symm, h0⟩
        · exact ⟨Fin.last (n + 2), fun h ↦ hin.ne' h,
            fun h ↦ by
              push Not at h0
              have : (0 : ℕ) = n + 2 := congrArg Fin.val (h0.trans h.symm)
              omega⟩
      have hmem := hmiss (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ v) j hj1 (fun x ↦ by
        fin_cases x; exact hj2.symm)
      have hv0 := hmem.1 0
      have hid : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by ext k; fin_cases k; rfl
      rwa [hid, sset_map_id_apply] at hv0
    refine ⟨hv, fun α ↦ ?_⟩
    by_cases hdeg : α.toOrderHom 0 = α.toOrderHom 1
    · have hfac : α = SimplexCategory.σ (0 : Fin 1) ≫
          SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ (α.toOrderHom 0) := by
        ext x; fin_cases x; rfl; exact congrArg Fin.val hdeg.symm
      rw [hfac, ← sset_map_comp_apply]
      exact isGeometricMorphismEdge_degenerate (hv (α.toOrderHom 0))
    · cases n with
      | succ m =>
        have hex : ∃ j : Fin (m + 4), j ≠ i ∧ j ≠ α.toOrderHom 0 ∧ j ≠ α.toOrderHom 1 := by
          have hcard : ({i, α.toOrderHom 0, α.toOrderHom 1} : Finset (Fin (m + 4))).card ≤ 3 :=
            (Finset.card_insert_le _ _).trans
              (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
          have hlt : ({i, α.toOrderHom 0, α.toOrderHom 1} : Finset (Fin (m + 4))).card <
              (Finset.univ : Finset (Fin (m + 4))).card := by
            rw [Finset.card_univ, Fintype.card_fin]; omega
          obtain ⟨j, -, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          exact ⟨j, hj.1, hj.2.1, hj.2.2⟩
        obtain ⟨j, hji, hj0, hj1⟩ := hex
        have hmem := hmiss α j hji (fun x ↦ by
          fin_cases x; exact hj0.symm; exact hj1.symm)
        have he := hmem.2 (𝟙 ⦋1⦌)
        rwa [sset_map_id_apply] at he
      | zero =>
        have hi : i = (1 : Fin 3) := by ext; exact Nat.le_antisymm (Nat.lt_succ_iff.mp hin) hi0
        subst hi
        by_cases h02 : α.toOrderHom 0 = 0 ∧ α.toOrderHom 1 = 2
        · have hα : α = SimplexCategory.δ (1 : Fin 3) := by
            ext x; fin_cases x
            · exact congrArg Fin.val h02.1
            · exact congrArg Fin.val h02.2
          rw [hα]
          have hd2 : (largeCatInfinity.{u}).δ 2 σ ∈ rTop.{u}.obj (op ⦋1⦌) := hface 2 (by decide)
          have hd0 : (largeCatInfinity.{u}).δ 0 σ ∈ rTop.{u}.obj (op ⦋1⦌) := hface 0 (by decide)
          have hgm2 : IsGeometricMorphismEdge ((largeCatInfinity.{u}).δ 2 σ) := by
            have := hd2.2 (𝟙 ⦋1⦌); rwa [sset_map_id_apply] at this
          have hgm0 : IsGeometricMorphismEdge ((largeCatInfinity.{u}).δ 0 σ) := by
            have := hd0.2 (𝟙 ⦋1⦌); rwa [sset_map_id_apply] at this
          obtain ⟨φ₂, hφ₂⟩ := hgm2
          obtain ⟨φ₀, hφ₀⟩ := hgm0
          let C₀ := catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 1 ((largeCatInfinity.{u}).δ 2 σ))
          let C₁ := catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 0 ((largeCatInfinity.{u}).δ 2 σ))
          let C₂ := catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 0 ((largeCatInfinity.{u}).δ 0 σ))
          have hC₁ : catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 1 ((largeCatInfinity.{u}).δ 0 σ)) = C₁ := by
            congr 1
            exact (ConcreteCategory.congr_hom
              (SimplicialObject.δ_comp_δ (X := largeCatInfinity.{u}) (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)) σ).symm
          have hC₀ : catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 1 ((largeCatInfinity.{u}).δ 1 σ)) = C₀ := by
            congr 1
            exact (ConcreteCategory.congr_hom
              (SimplicialObject.δ_comp_δ (X := largeCatInfinity.{u}) (i := (1 : Fin 2)) (j := (1 : Fin 2)) (by decide)) σ).symm
          have hC₂ : catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 0 ((largeCatInfinity.{u}).δ 1 σ)) = C₂ := by
            congr 1
            exact ConcreteCategory.congr_hom
              (SimplicialObject.δ_comp_δ (X := largeCatInfinity.{u}) (i := (0 : Fin 2)) (j := (0 : Fin 2)) (by decide)) σ
          have heq2 : SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ g) = (largeCatInfinity.{u}).δ 2 σ :=
            stdSimplex.yonedaEquiv_δ_comp _ _
          have heq0 : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ g) = (largeCatInfinity.{u}).δ 0 σ :=
            stdSimplex.yonedaEquiv_δ_comp _ _
          have heq1 : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ g) = (largeCatInfinity.{u}).δ 1 σ :=
            stdSimplex.yonedaEquiv_δ_comp _ _
          have hdg2 := coherentEdge_eq_symm (stdSimplex.δ (2 : Fin 3) ≫ g) (A := C₀) (B := C₁)
            (by rw [heq2]) (by rw [heq2])
          have hdg0 := coherentEdge_eq_symm (stdSimplex.δ (0 : Fin 3) ≫ g) (A := C₁) (B := C₂)
            (by rw [heq0]; exact hC₁) (by rw [heq0])
          have hdg1 := coherentEdge_eq_symm (stdSimplex.δ (1 : Fin 3) ≫ g) (A := C₀) (B := C₂)
            (by rw [heq1]; exact hC₀) (by rw [heq1]; exact hC₂)
          have hhom := areHomotopic_of_twoSimplex g hdg2 hdg0 hdg1
          have hfun_eq : ∀ {e₁ e₂ : (largeCatInfinity.{u}) _⦋1⦌} (he : e₁ = e₂)
              {A B : SmallQuasicategory.{u + 1}}
              (hs₁ : catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 1 e₁) = A)
              (ht₁ : catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 0 e₁) = B)
              (hs₂ : catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 1 e₂) = A)
              (ht₂ : catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 0 e₂) = B),
              eqToHom (congrArg Subtype.val hs₁).symm ≫ edgeFunctor e₁ ≫ eqToHom (congrArg Subtype.val ht₁) =
              eqToHom (congrArg Subtype.val hs₂).symm ≫ edgeFunctor e₂ ≫ eqToHom (congrArg Subtype.val ht₂) := by
            rintro e₁ e₂ rfl _ _ _ _ _ _; rfl
          have hf'_eq : eqToHom (congrArg Subtype.val (show catInfinity.vertexEquiv.{u + 1}
              ((largeCatInfinity.{u}).δ 1 (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ g))) = C₀ from
              by rw [heq2])).symm ≫ edgeFunctor (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ g)) ≫
              eqToHom (congrArg Subtype.val (show catInfinity.vertexEquiv.{u + 1}
              ((largeCatInfinity.{u}).δ 0 (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ g))) = C₁ from
              by rw [heq2])) = edgeFunctor ((largeCatInfinity.{u}).δ 2 σ) := by
            rw [hfun_eq heq2 (by rw [heq2]) (by rw [heq2]) rfl rfl]; simp
          have hg'_eq : eqToHom (congrArg Subtype.val (show catInfinity.vertexEquiv.{u + 1}
              ((largeCatInfinity.{u}).δ 1 (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ g))) = C₁ from
              by rw [heq0]; exact hC₁)).symm ≫ edgeFunctor (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ g)) ≫
              eqToHom (congrArg Subtype.val (show catInfinity.vertexEquiv.{u + 1}
              ((largeCatInfinity.{u}).δ 0 (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ g))) = C₂ from
              by rw [heq0])) =
              eqToHom (congrArg Subtype.val hC₁).symm ≫ edgeFunctor ((largeCatInfinity.{u}).δ 0 σ) := by
            rw [hfun_eq heq0 (by rw [heq0]; exact hC₁) (by rw [heq0]) hC₁ rfl]; simp
          have hh'_eq : eqToHom (congrArg Subtype.val (show catInfinity.vertexEquiv.{u + 1}
              ((largeCatInfinity.{u}).δ 1 (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ g))) = C₀ from
              by rw [heq1]; exact hC₀)).symm ≫ edgeFunctor (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ g)) ≫
              eqToHom (congrArg Subtype.val (show catInfinity.vertexEquiv.{u + 1}
              ((largeCatInfinity.{u}).δ 0 (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ g))) = C₂ from
              by rw [heq1]; exact hC₂)) =
              eqToHom (congrArg Subtype.val hC₀).symm ≫ edgeFunctor ((largeCatInfinity.{u}).δ 1 σ) ≫
                eqToHom (congrArg Subtype.val hC₂) :=
            hfun_eq heq1 (by rw [heq1]; exact hC₀) (by rw [heq1]; exact hC₂) hC₀ hC₂
          rw [hf'_eq, hg'_eq, hh'_eq] at hhom
          obtain ⟨φiso, hφiso, -, -⟩ := exists_geometricMorphism_of_equivalence φ₂.targetTopos φ₀.sourceTopos
            (SSet.categoricalEquivalences.of_isIso (eqToHom (congrArg Subtype.val hC₁).symm))
          obtain ⟨ψ, hψ⟩ := (exists_pushforward_eq_iff_of_areHomotopic hhom).2
            ⟨φ₂.comp (φiso.comp φ₀), by dsimp only [GeometricMorphism.comp]; rw [hφ₂, hφiso, hφ₀]⟩
          have hT0 : IsInfinityTopos.{u, u + 1}
              (vertexCarrier ((largeCatInfinity.{u}).δ 1 ((largeCatInfinity.{u}).δ 1 σ))) :=
            Eq.mpr (congrArg (fun Z ↦ IsInfinityTopos.{u, u + 1} Z) (congrArg Subtype.val hC₀))
              ψ.sourceTopos
          have hT2 : IsInfinityTopos.{u, u + 1}
              (vertexCarrier ((largeCatInfinity.{u}).δ 0 ((largeCatInfinity.{u}).δ 1 σ))) :=
            Eq.mpr (congrArg (fun Z ↦ IsInfinityTopos.{u, u + 1} Z) (congrArg Subtype.val hC₂))
              ψ.targetTopos
          obtain ⟨φL, hφL, -, -⟩ := exists_geometricMorphism_of_equivalence hT0 ψ.sourceTopos
            (SSet.categoricalEquivalences.of_isIso (eqToHom (congrArg Subtype.val hC₀)))
          obtain ⟨φR, hφR, -, -⟩ := exists_geometricMorphism_of_equivalence ψ.targetTopos hT2
            (SSet.categoricalEquivalences.of_isIso (eqToHom (congrArg Subtype.val hC₂).symm))
          refine ⟨(φL.comp ψ).comp φR, ?_⟩
          dsimp only [GeometricMorphism.comp]
          rw [hφL, hψ, hφR]
          calc (eqToHom (congrArg Subtype.val hC₀) ≫
                (eqToHom (congrArg Subtype.val hC₀).symm ≫
                  edgeFunctor ((largeCatInfinity.{u}).δ 1 σ) ≫
                  eqToHom (congrArg Subtype.val hC₂))) ≫
                eqToHom (congrArg Subtype.val hC₂).symm
              = (eqToHom (congrArg Subtype.val hC₀) ≫ eqToHom (congrArg Subtype.val hC₀).symm) ≫
                  edgeFunctor ((largeCatInfinity.{u}).δ 1 σ) ≫
                  (eqToHom (congrArg Subtype.val hC₂) ≫ eqToHom (congrArg Subtype.val hC₂).symm) := by
                simp only [Category.assoc]
            _ = edgeFunctor ((largeCatInfinity.{u}).δ 1 σ) := by
                rw [eqToHom_trans, eqToHom_refl, eqToHom_trans, eqToHom_refl,
                  Category.id_comp, Category.comp_id]
        · have hlt : α.toOrderHom 0 < α.toOrderHom 1 :=
            lt_of_le_of_ne (α.toOrderHom.monotone (by decide)) hdeg
          have hcase : (α.toOrderHom 0 = 0 ∧ α.toOrderHom 1 = 1) ∨
              (α.toOrderHom 0 = 1 ∧ α.toOrderHom 1 = 2) := by
            generalize ha : α.toOrderHom 0 = a at hlt h02
            generalize hb : α.toOrderHom 1 = b at hlt h02
            fin_cases a <;> fin_cases b <;> simp_all
          rcases hcase with ⟨h0, h1⟩ | ⟨h0, h1⟩
          · have hmem := hmiss α 2 (by decide) (fun x ↦ by fin_cases x <;> simp [h0, h1])
            have he := hmem.2 (𝟙 ⦋1⦌); rwa [sset_map_id_apply] at he
          · have hmem := hmiss α 0 (by decide) (fun x ↦ by fin_cases x <;> simp [h0, h1])
            have he := hmem.2 (𝟙 ⦋1⦌); rwa [sset_map_id_apply] at he
  let l := Subcomplex.lift g hrange
  have hl : l ≫ rTop.{u}.ι = g := Subcomplex.lift_ι g hrange
  exact CommSq.HasLift.mk' ⟨l, (cancel_mono rTop.{u}.ι).1 (by rw [Category.assoc, hl, hgf]), hl⟩

/-- `rTop.{u}` is a quasicategory (closed under composition and homotopies of geometric
morphisms in `largeCatInfinity.{u}`). -/
instance quasicategory_rTop : (rTop.{u} : SSet.{u + 2}).Quasicategory :=
  letI := innerFibration_rTop_ι.{u}
  quasicategory_of_innerFibration rTop.{u}.ι

/-- The vertex of `rTop.{u}` corresponding to an ∞-topos `X`. -/
@[expose] def toposVertex {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) :
    (rTop.{u} : SSet.{u + 2}) _⦋0⦌ :=
  ⟨catInfinity.vertexEquiv.{u + 1}.symm (toSmallQuasicategory hX),
   ⟨fun i ↦ by
      have hid : SimplexCategory.const ⦋0⦌ ⦋0⦌ i = 𝟙 ⦋0⦌ := by
        ext k; fin_cases k; fin_cases i; rfl
      rw [hid, sset_map_id_apply, vertexCarrier, Equiv.apply_symm_apply]
      exact hX,
    fun α ↦ by
      have hfac : α = SimplexCategory.σ (0 : Fin 1) := by
        ext k
        exact (Nat.lt_one_iff.mp (α.toOrderHom k).isLt).trans
          (Nat.lt_one_iff.mp ((SimplexCategory.σ (0 : Fin 1)).toOrderHom k).isLt).symm
      rw [hfac]
      exact isGeometricMorphismEdge_degenerate (by
        rw [vertexCarrier, Equiv.apply_symm_apply]; exact hX)⟩⟩

/-- The 1-simplex (as a map `Δ[1] ⟶ rTop.{u}`) corresponding to a geometric morphism `p`. -/
@[expose] def geometricMorphismEdge {X Y : SSet.{u + 1}} (p : GeometricMorphism.{u, u + 1} X Y) :
    (Δ[1] : SSet.{u + 2}) ⟶ rTop.{u} :=
  Subcomplex.lift
    ((catInfinity.edgeEquiv.{u + 1} (toSmallQuasicategory p.sourceTopos)
      (toSmallQuasicategory p.targetTopos)).symm p.pushforward).val
    (by
      rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff]
      obtain ⟨h₁, h₀, heq⟩ := coherentEdgeOfSimplex_symm
        (C := toSmallQuasicategory p.sourceTopos)
        (D := toSmallQuasicategory p.targetTopos) p.pushforward
      let e₀ := SSet.yonedaEquiv ((catInfinity.edgeEquiv.{u + 1}
        (toSmallQuasicategory p.sourceTopos)
        (toSmallQuasicategory p.targetTopos)).symm p.pushforward).val
      have hv0 : IsInfinityTopos.{u, u + 1} (vertexCarrier ((largeCatInfinity.{u}).δ 1 e₀)) :=
        Eq.mpr (congrArg (fun Z ↦ IsInfinityTopos.{u, u + 1} Z) (congrArg Subtype.val h₁))
          p.sourceTopos
      have hv1 : IsInfinityTopos.{u, u + 1} (vertexCarrier ((largeCatInfinity.{u}).δ 0 e₀)) :=
        Eq.mpr (congrArg (fun Z ↦ IsInfinityTopos.{u, u + 1} Z) (congrArg Subtype.val h₀))
          p.targetTopos
      have hvert : ∀ i : Fin 2, IsInfinityTopos.{u, u + 1}
          (vertexCarrier ((largeCatInfinity.{u}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op e₀)) := by
        intro i
        fin_cases i
        · have hc : SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2) = SimplexCategory.δ (1 : Fin 2) := by
            ext k; fin_cases k; rfl
          change IsInfinityTopos.{u, u + 1}
            (vertexCarrier ((largeCatInfinity.{u}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)).op e₀))
          rw [hc]; exact hv0
        · have hc : SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2) = SimplexCategory.δ (0 : Fin 2) := by
            ext k; fin_cases k; rfl
          change IsInfinityTopos.{u, u + 1}
            (vertexCarrier ((largeCatInfinity.{u}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)).op e₀))
          rw [hc]; exact hv1
      refine ⟨hvert, fun α ↦ ?_⟩
      by_cases hdeg : α.toOrderHom 0 = α.toOrderHom 1
      · have hfac : α = SimplexCategory.σ (0 : Fin 1) ≫
            SimplexCategory.const ⦋0⦌ ⦋1⦌ (α.toOrderHom 0) := by
          ext x; fin_cases x; rfl; exact congrArg Fin.val hdeg.symm
        rw [hfac, ← sset_map_comp_apply]
        exact isGeometricMorphismEdge_degenerate (hvert (α.toOrderHom 0))
      · have hid : α = 𝟙 ⦋1⦌ := by
          have hlt : α.toOrderHom 0 < α.toOrderHom 1 :=
            lt_of_le_of_ne (α.toOrderHom.monotone (by decide)) hdeg
          ext x
          have h0 : α.toOrderHom 0 = 0 := by
            generalize ha : α.toOrderHom 0 = a at hlt
            generalize hb : α.toOrderHom 1 = b at hlt
            fin_cases a <;> fin_cases b <;> simp_all
          have h1 : α.toOrderHom 1 = 1 := by
            generalize ha : α.toOrderHom 0 = a at hlt
            generalize hb : α.toOrderHom 1 = b at hlt
            fin_cases a <;> fin_cases b <;> simp_all
          fin_cases x
          · exact congrArg Fin.val h0
          · exact congrArg Fin.val h1
        rw [hid, sset_map_id_apply]
        obtain ⟨φL, hφL, -, -⟩ := exists_geometricMorphism_of_equivalence hv0 p.sourceTopos
          (SSet.categoricalEquivalences.of_isIso (eqToHom (congrArg Subtype.val h₁)))
        obtain ⟨φR, hφR, -, -⟩ := exists_geometricMorphism_of_equivalence p.targetTopos hv1
          (SSet.categoricalEquivalences.of_isIso (eqToHom (congrArg Subtype.val h₀).symm))
        refine ⟨(φL.comp p).comp φR, ?_⟩
        dsimp only [GeometricMorphism.comp, e₀]
        rw [hφL, hφR, heq]
        exact Category.assoc _ _ _)

@[simp]
theorem geometricMorphismEdge_ι {X Y : SSet.{u + 1}} (p : GeometricMorphism.{u, u + 1} X Y) :
    geometricMorphismEdge p ≫ rTop.ι =
      ((catInfinity.edgeEquiv.{u + 1} (toSmallQuasicategory p.sourceTopos)
        (toSmallQuasicategory p.targetTopos)).symm p.pushforward).val :=
  Subcomplex.lift_ι _ _

/-- The functor extracted from `geometricMorphismEdge p` agrees with `p.pushforward` up to the
canonical endpoint identifications. -/
theorem edgeFunctor_geometricMorphismEdge {X Y : SSet.{u + 1}}
    (p : GeometricMorphism.{u, u + 1} X Y) :
    ∃ h₁ : catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 1
        (SSet.yonedaEquiv (geometricMorphismEdge p ≫ rTop.ι))) =
        toSmallQuasicategory p.sourceTopos,
    ∃ h₀ : catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 0
        (SSet.yonedaEquiv (geometricMorphismEdge p ≫ rTop.ι))) =
        toSmallQuasicategory p.targetTopos,
      edgeFunctor (SSet.yonedaEquiv (geometricMorphismEdge p ≫ rTop.ι)) =
        eqToHom (congrArg Subtype.val h₁) ≫ p.pushforward ≫ eqToHom (congrArg Subtype.val h₀).symm := by
  have hgen : ∀ (e : (Δ[1] : SSet.{u + 2}) ⟶ largeCatInfinity.{u}),
      e = ((catInfinity.edgeEquiv.{u + 1} (toSmallQuasicategory p.sourceTopos)
        (toSmallQuasicategory p.targetTopos)).symm p.pushforward).val →
      ∃ h₁ : catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 1 (SSet.yonedaEquiv e)) =
          toSmallQuasicategory p.sourceTopos,
      ∃ h₀ : catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 0 (SSet.yonedaEquiv e)) =
          toSmallQuasicategory p.targetTopos,
        edgeFunctor (SSet.yonedaEquiv e) =
          eqToHom (congrArg Subtype.val h₁) ≫ p.pushforward ≫ eqToHom (congrArg Subtype.val h₀).symm := by
    rintro e rfl
    exact coherentEdgeOfSimplex_symm (C := toSmallQuasicategory p.sourceTopos)
      (D := toSmallQuasicategory p.targetTopos) p.pushforward
  exact hgen (geometricMorphismEdge p ≫ rTop.ι) (geometricMorphismEdge_ι p)

private theorem mem_rTop_edge_of_geometricMorphism {A B : SmallQuasicategory.{u + 1}}
    (p : GeometricMorphism.{u, u + 1} A.1 B.1) :
    SSet.yonedaEquiv ((catInfinity.edgeEquiv.{u + 1} A B).symm p.pushforward).val ∈
      rTop.{u}.obj (op ⦋1⦌) := by
  have hmem := (SSet.yonedaEquiv (geometricMorphismEdge p)).property
  have heq : (SSet.yonedaEquiv (geometricMorphismEdge p)).1 =
      SSet.yonedaEquiv (geometricMorphismEdge p ≫ rTop.ι) := by
    rw [SSet.yonedaEquiv_comp]; rfl
  rw [heq, geometricMorphismEdge_ι] at hmem
  exact hmem

private theorem mem_rTop_twoSimplex_of_edges {A B D : SmallQuasicategory.{u + 1}}
    (τ : (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u})
    (p₁ : GeometricMorphism.{u, u + 1} A.1 B.1)
    (p₂ : GeometricMorphism.{u, u + 1} B.1 D.1)
    (p₃ : GeometricMorphism.{u, u + 1} A.1 D.1)
    (h₂ : stdSimplex.δ (2 : Fin 3) ≫ τ = ((catInfinity.edgeEquiv.{u + 1} A B).symm p₁.pushforward).val)
    (h₀ : stdSimplex.δ (0 : Fin 3) ≫ τ = ((catInfinity.edgeEquiv.{u + 1} B D).symm p₂.pushforward).val)
    (h₁ : stdSimplex.δ (1 : Fin 3) ≫ τ = ((catInfinity.edgeEquiv.{u + 1} A D).symm p₃.pushforward).val) :
    SSet.yonedaEquiv τ ∈ rTop.{u}.obj (op ⦋2⦌) := by
  have hd2 : (largeCatInfinity.{u}).δ 2 (SSet.yonedaEquiv τ) ∈ rTop.{u}.obj (op ⦋1⦌) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, h₂]; exact mem_rTop_edge_of_geometricMorphism p₁
  have hd0 : (largeCatInfinity.{u}).δ 0 (SSet.yonedaEquiv τ) ∈ rTop.{u}.obj (op ⦋1⦌) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, h₀]; exact mem_rTop_edge_of_geometricMorphism p₂
  have hd1 : (largeCatInfinity.{u}).δ 1 (SSet.yonedaEquiv τ) ∈ rTop.{u}.obj (op ⦋1⦌) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, h₁]; exact mem_rTop_edge_of_geometricMorphism p₃
  have hvert : ∀ k : Fin 3, IsInfinityTopos.{u, u + 1}
      (vertexCarrier ((largeCatInfinity.{u}).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ k).op
        (SSet.yonedaEquiv τ))) := by
    intro k
    fin_cases k
    · have hc : SimplexCategory.const ⦋0⦌ ⦋2⦌ (0 : Fin 3) =
          SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ SimplexCategory.δ (2 : Fin 3) := by
        ext x; fin_cases x; rfl
      change IsInfinityTopos.{u, u + 1}
        (vertexCarrier ((largeCatInfinity.{u}).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ (0 : Fin 3)).op _))
      rw [hc, ← sset_map_comp_apply]; exact hd2.1 0
    · have hc : SimplexCategory.const ⦋0⦌ ⦋2⦌ (1 : Fin 3) =
          SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 ≫ SimplexCategory.δ (2 : Fin 3) := by
        ext x; fin_cases x; rfl
      change IsInfinityTopos.{u, u + 1}
        (vertexCarrier ((largeCatInfinity.{u}).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ (1 : Fin 3)).op _))
      rw [hc, ← sset_map_comp_apply]; exact hd2.1 1
    · have hc : SimplexCategory.const ⦋0⦌ ⦋2⦌ (2 : Fin 3) =
          SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 ≫ SimplexCategory.δ (0 : Fin 3) := by
        ext x; fin_cases x; rfl
      change IsInfinityTopos.{u, u + 1}
        (vertexCarrier ((largeCatInfinity.{u}).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ (2 : Fin 3)).op _))
      rw [hc, ← sset_map_comp_apply]; exact hd0.1 1
  refine ⟨hvert, fun α ↦ ?_⟩
  by_cases hdeg : α.toOrderHom 0 = α.toOrderHom 1
  · have hfac : α = SimplexCategory.σ (0 : Fin 1) ≫
        SimplexCategory.const ⦋0⦌ ⦋2⦌ (α.toOrderHom 0) := by
      ext x; fin_cases x; rfl; exact congrArg Fin.val hdeg.symm
    rw [hfac, ← sset_map_comp_apply]
    exact isGeometricMorphismEdge_degenerate (hvert (α.toOrderHom 0))
  · have hlt : α.toOrderHom 0 < α.toOrderHom 1 :=
      lt_of_le_of_ne (α.toOrderHom.monotone (by decide)) hdeg
    have hcases : α = SimplexCategory.δ (2 : Fin 3) ∨
        α = SimplexCategory.δ (0 : Fin 3) ∨ α = SimplexCategory.δ (1 : Fin 3) := by
      generalize ha : α.toOrderHom 0 = a at hlt
      generalize hb : α.toOrderHom 1 = b at hlt
      fin_cases a <;> fin_cases b <;> simp_all
      · left; ext x; fin_cases x; exact congrArg Fin.val ha; exact congrArg Fin.val hb
      · right; right; ext x; fin_cases x; exact congrArg Fin.val ha; exact congrArg Fin.val hb
      · right; left; ext x; fin_cases x; exact congrArg Fin.val ha; exact congrArg Fin.val hb
    rcases hcases with rfl | rfl | rfl
    · have := hd2.2 (𝟙 ⦋1⦌); rwa [sset_map_id_apply] at this
    · have := hd0.2 (𝟙 ⦋1⦌); rwa [sset_map_id_apply] at this
    · have := hd1.2 (𝟙 ⦋1⦌); rwa [sset_map_id_apply] at this

/-- An edge in `rTop.{u}` is an isomorphism in the homotopy category of `rTop.{u}` if and only if
its underlying functor is a categorical equivalence of ∞-topoi. -/
theorem isIso_homMk_rTop_iff (e : (rTop.{u} : SSet.{u + 2}) _⦋1⦌) :
    IsIso (homMk (Edge.mk' e)) ↔ SSet.categoricalEquivalences (edgeFunctor e.1) := by
  have : (vertexCarrier ((largeCatInfinity.{u}).δ 1 e.1)).Quasicategory := inferInstance
  have : (vertexCarrier ((largeCatInfinity.{u}).δ 0 e.1)).Quasicategory := inferInstance
  constructor
  · intro hiso
    obtain ⟨I⟩ := (isIso_homMk_iff_nonempty_invStruct (Edge.mk' e)).1 hiso
    let C₀ := catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 1 e.1)
    let C₁ := catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 0 e.1)
    have hinv_src : (largeCatInfinity.{u}).δ 1 I.inv.edge.1 = (largeCatInfinity.{u}).δ 0 e.1 :=
      congrArg Subtype.val I.inv.src_eq
    have hinv_tgt : (largeCatInfinity.{u}).δ 0 I.inv.edge.1 = (largeCatInfinity.{u}).δ 1 e.1 :=
      congrArg Subtype.val I.inv.tgt_eq
    let g : C₁.1 ⟶ C₀.1 := eqToHom (congrArg vertexCarrier hinv_src).symm ≫
      edgeFunctor I.inv.edge.1 ≫ eqToHom (congrArg vertexCarrier hinv_tgt)
    have hδ_symm : ∀ (j : Fin 3) (s : (largeCatInfinity.{u}) _⦋2⦌),
        stdSimplex.δ j ≫ SSet.yonedaEquiv.symm s =
          SSet.yonedaEquiv.symm ((largeCatInfinity.{u}).δ j s) := by
      intro j s
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have hhom1 : AreHomotopic (𝟙 C₀.1) (edgeFunctor e.1 ≫ g) := by
      let τ : (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} :=
        SSet.yonedaEquiv.symm I.homInvId.simplex.1
      have hd2_val : (largeCatInfinity.{u}).δ 2 I.homInvId.simplex.1 = e.1 :=
        congrArg Subtype.val I.homInvId.d₂
      have hd0_val : (largeCatInfinity.{u}).δ 0 I.homInvId.simplex.1 = I.inv.edge.1 :=
        congrArg Subtype.val I.homInvId.d₀
      have hd1_val : (largeCatInfinity.{u}).δ 1 I.homInvId.simplex.1 =
          (largeCatInfinity.{u}).σ 0 ((largeCatInfinity.{u}).δ 1 e.1) :=
        congrArg Subtype.val I.homInvId.d₁
      have hd2 : stdSimplex.δ (2 : Fin 3) ≫ τ =
          ((catInfinity.edgeEquiv.{u + 1} C₀ C₁).symm (edgeFunctor e.1)).val := by
        rw [hδ_symm, hd2_val]
        have := congrArg Subtype.val ((catInfinity.edgeEquiv.{u + 1} C₀ C₁).symm_apply_apply
          (coherentEdgeOfSimplex e.1))
        exact this.symm
      have hd0 : stdSimplex.δ (0 : Fin 3) ≫ τ =
          ((catInfinity.edgeEquiv.{u + 1} C₁ C₀).symm g).val := by
        have h0' : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ τ) = I.inv.edge.1 := by
          rw [hδ_symm, hd0_val, Equiv.apply_symm_apply]
        have hce := coherentEdge_eq_symm (stdSimplex.δ (0 : Fin 3) ≫ τ) (A := C₁) (B := C₀)
          (by rw [h0']; exact congrArg (catInfinity.vertexEquiv.{u + 1}) hinv_src)
          (by rw [h0']; exact congrArg (catInfinity.vertexEquiv.{u + 1}) hinv_tgt)
        have hfun : eqToHom (congrArg Subtype.val (show catInfinity.vertexEquiv.{u + 1}
            ((largeCatInfinity.{u}).δ 1 (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ τ))) = C₁ from
            by rw [h0']; exact congrArg (catInfinity.vertexEquiv.{u + 1}) hinv_src)).symm ≫
            edgeFunctor (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ τ)) ≫
            eqToHom (congrArg Subtype.val (show catInfinity.vertexEquiv.{u + 1}
            ((largeCatInfinity.{u}).δ 0 (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ τ))) = C₀ from
            by rw [h0']; exact congrArg (catInfinity.vertexEquiv.{u + 1}) hinv_tgt)) = g := by
          have : ∀ {e₁ e₂ : (largeCatInfinity.{u}) _⦋1⦌} (he : e₁ = e₂)
              (hs₁ : catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 1 e₁) = C₁)
              (ht₁ : catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 0 e₁) = C₀)
              (hs₂ : catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 1 e₂) = C₁)
              (ht₂ : catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 0 e₂) = C₀),
              eqToHom (congrArg Subtype.val hs₁).symm ≫ edgeFunctor e₁ ≫ eqToHom (congrArg Subtype.val ht₁) =
              eqToHom (congrArg Subtype.val hs₂).symm ≫ edgeFunctor e₂ ≫ eqToHom (congrArg Subtype.val ht₂) := by
            rintro e₁ e₂ rfl _ _ _ _; rfl
          exact this h0'
            (by rw [h0']; exact congrArg (catInfinity.vertexEquiv.{u + 1}) hinv_src)
            (by rw [h0']; exact congrArg (catInfinity.vertexEquiv.{u + 1}) hinv_tgt)
            (congrArg (catInfinity.vertexEquiv.{u + 1}) hinv_src)
            (congrArg (catInfinity.vertexEquiv.{u + 1}) hinv_tgt)
        rwa [hfun] at hce
      have hd1 : stdSimplex.δ (1 : Fin 3) ≫ τ =
          ((catInfinity.edgeEquiv.{u + 1} C₀ C₀).symm (𝟙 C₀.1)).val := by
        rw [hδ_symm, hd1_val]
        exact (edgeEquiv_symm_id_eq_degenerate ((largeCatInfinity.{u}).δ 1 e.1)).symm
      exact areHomotopic_of_twoSimplex τ hd2 hd0 hd1
    have hhom2 : AreHomotopic (𝟙 C₁.1) (g ≫ edgeFunctor e.1) := by
      let τ : (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} :=
        SSet.yonedaEquiv.symm I.invHomId.simplex.1
      have hd2_val : (largeCatInfinity.{u}).δ 2 I.invHomId.simplex.1 = I.inv.edge.1 :=
        congrArg Subtype.val I.invHomId.d₂
      have hd0_val : (largeCatInfinity.{u}).δ 0 I.invHomId.simplex.1 = e.1 :=
        congrArg Subtype.val I.invHomId.d₀
      have hd1_val : (largeCatInfinity.{u}).δ 1 I.invHomId.simplex.1 =
          (largeCatInfinity.{u}).σ 0 ((largeCatInfinity.{u}).δ 0 e.1) :=
        congrArg Subtype.val I.invHomId.d₁
      have hd2 : stdSimplex.δ (2 : Fin 3) ≫ τ =
          ((catInfinity.edgeEquiv.{u + 1} C₁ C₀).symm g).val := by
        have h2' : SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ τ) = I.inv.edge.1 := by
          rw [hδ_symm, hd2_val, Equiv.apply_symm_apply]
        have hce := coherentEdge_eq_symm (stdSimplex.δ (2 : Fin 3) ≫ τ) (A := C₁) (B := C₀)
          (by rw [h2']; exact congrArg (catInfinity.vertexEquiv.{u + 1}) hinv_src)
          (by rw [h2']; exact congrArg (catInfinity.vertexEquiv.{u + 1}) hinv_tgt)
        have hfun : eqToHom (congrArg Subtype.val (show catInfinity.vertexEquiv.{u + 1}
            ((largeCatInfinity.{u}).δ 1 (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ τ))) = C₁ from
            by rw [h2']; exact congrArg (catInfinity.vertexEquiv.{u + 1}) hinv_src)).symm ≫
            edgeFunctor (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ τ)) ≫
            eqToHom (congrArg Subtype.val (show catInfinity.vertexEquiv.{u + 1}
            ((largeCatInfinity.{u}).δ 0 (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ τ))) = C₀ from
            by rw [h2']; exact congrArg (catInfinity.vertexEquiv.{u + 1}) hinv_tgt)) = g := by
          have : ∀ {e₁ e₂ : (largeCatInfinity.{u}) _⦋1⦌} (he : e₁ = e₂)
              (hs₁ : catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 1 e₁) = C₁)
              (ht₁ : catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 0 e₁) = C₀)
              (hs₂ : catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 1 e₂) = C₁)
              (ht₂ : catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 0 e₂) = C₀),
              eqToHom (congrArg Subtype.val hs₁).symm ≫ edgeFunctor e₁ ≫ eqToHom (congrArg Subtype.val ht₁) =
              eqToHom (congrArg Subtype.val hs₂).symm ≫ edgeFunctor e₂ ≫ eqToHom (congrArg Subtype.val ht₂) := by
            rintro e₁ e₂ rfl _ _ _ _; rfl
          exact this h2'
            (by rw [h2']; exact congrArg (catInfinity.vertexEquiv.{u + 1}) hinv_src)
            (by rw [h2']; exact congrArg (catInfinity.vertexEquiv.{u + 1}) hinv_tgt)
            (congrArg (catInfinity.vertexEquiv.{u + 1}) hinv_src)
            (congrArg (catInfinity.vertexEquiv.{u + 1}) hinv_tgt)
        rwa [hfun] at hce
      have hd0 : stdSimplex.δ (0 : Fin 3) ≫ τ =
          ((catInfinity.edgeEquiv.{u + 1} C₀ C₁).symm (edgeFunctor e.1)).val := by
        rw [hδ_symm, hd0_val]
        have := congrArg Subtype.val ((catInfinity.edgeEquiv.{u + 1} C₀ C₁).symm_apply_apply
          (coherentEdgeOfSimplex e.1))
        exact this.symm
      have hd1 : stdSimplex.δ (1 : Fin 3) ≫ τ =
          ((catInfinity.edgeEquiv.{u + 1} C₁ C₁).symm (𝟙 C₁.1)).val := by
        rw [hδ_symm, hd1_val]
        exact (edgeEquiv_symm_id_eq_degenerate ((largeCatInfinity.{u}).δ 0 e.1)).symm
      exact areHomotopic_of_twoSimplex τ hd2 hd0 hd1
    exact (SSet.categoricalEquivalences_iff_exists_inverse _).2
      ⟨g, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hhom1.symm,
          (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hhom2.symm⟩
  · intro heq
    obtain ⟨φ, hφ⟩ := isGeometricMorphismEdge_of_mem_rTop e
    obtain ⟨ψ, hψ, hfg, hgf⟩ := exists_geometricMorphism_of_equivalence φ.sourceTopos φ.targetTopos heq
    have hinv_eq : SSet.categoricalEquivalences ψ.inverseImage :=
      (SSet.categoricalEquivalences_iff_exists_inverse _).2
        ⟨edgeFunctor e.1,
         (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 (hψ ▸ hgf),
         (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 (hψ ▸ hfg)⟩
    obtain ⟨ψInv, hψInv, -, -⟩ :=
      exists_geometricMorphism_of_equivalence φ.targetTopos φ.sourceTopos hinv_eq
    let C₀ := catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 1 e.1)
    let C₁ := catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 0 e.1)
    obtain ⟨τ₁, hτ₁₂, hτ₁₀, hτ₁₁⟩ := exists_twoSimplex_of_areHomotopic (C₀ := C₀) (C₁ := C₁)
      (C₂ := C₀) (f := edgeFunctor e.1) (g := ψInv.pushforward) (h := 𝟙 C₀.1)
      (by rw [hψInv]; exact hfg.symm)
    obtain ⟨τ₂, hτ₂₂, hτ₂₀, hτ₂₁⟩ := exists_twoSimplex_of_areHomotopic (C₀ := C₁) (C₁ := C₀)
      (C₂ := C₁) (f := ψInv.pushforward) (g := edgeFunctor e.1) (h := 𝟙 C₁.1)
      (by rw [hψInv]; exact hgf.symm)
    have hτ₁_mem : SSet.yonedaEquiv τ₁ ∈ rTop.{u}.obj (op ⦋2⦌) :=
      mem_rTop_twoSimplex_of_edges τ₁ φ ψInv (identityGeometricMorphism φ.sourceTopos)
        (by rw [hφ]; exact hτ₁₂) hτ₁₀ hτ₁₁
    have hτ₂_mem : SSet.yonedaEquiv τ₂ ∈ rTop.{u}.obj (op ⦋2⦌) :=
      mem_rTop_twoSimplex_of_edges τ₂ ψInv φ (identityGeometricMorphism φ.targetTopos)
        hτ₂₂ (by rw [hφ]; exact hτ₂₀) hτ₂₁
    have hinv_mem : SSet.yonedaEquiv ((catInfinity.edgeEquiv.{u + 1} C₁ C₀).symm ψInv.pushforward).val ∈
        rTop.{u}.obj (op ⦋1⦌) := mem_rTop_edge_of_geometricMorphism ψInv
    have hsrc_inv : (rTop.{u} : SSet.{u + 2}).δ 1 ⟨_, hinv_mem⟩ = (rTop.{u} : SSet.{u + 2}).δ 0 e := by
      apply Subtype.ext
      apply catInfinity.vertexEquiv.{u + 1}.injective
      change catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 1 _) = C₁
      rw [← stdSimplex.yonedaEquiv_δ_comp]
      exact ((catInfinity.edgeEquiv.{u + 1} C₁ C₀).symm ψInv.pushforward).property.1
    have htgt_inv : (rTop.{u} : SSet.{u + 2}).δ 0 ⟨_, hinv_mem⟩ = (rTop.{u} : SSet.{u + 2}).δ 1 e := by
      apply Subtype.ext
      apply catInfinity.vertexEquiv.{u + 1}.injective
      change catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 0 _) = C₀
      rw [← stdSimplex.yonedaEquiv_δ_comp]
      exact ((catInfinity.edgeEquiv.{u + 1} C₁ C₀).symm ψInv.pushforward).property.2
    let eInv : Edge ((rTop.{u} : SSet.{u + 2}).δ 0 e) ((rTop.{u} : SSet.{u + 2}).δ 1 e) :=
      Edge.mk ⟨_, hinv_mem⟩ hsrc_inv htgt_inv
    have hdeg_id : ∀ (v : (largeCatInfinity.{u}) _⦋0⦌),
        SSet.yonedaEquiv ((catInfinity.edgeEquiv.{u + 1}
          (catInfinity.vertexEquiv.{u + 1} v) (catInfinity.vertexEquiv.{u + 1} v)).symm
          (𝟙 (vertexCarrier v))).val = (largeCatInfinity.{u}).σ 0 v := by
      intro v
      rw [edgeEquiv_symm_id_eq_degenerate v, Equiv.apply_symm_apply]
    have he_eq : SSet.yonedaEquiv ((catInfinity.edgeEquiv.{u + 1} C₀ C₁).symm (edgeFunctor e.1)).val =
        e.1 := by
      have := congrArg (fun x ↦ SSet.yonedaEquiv x.val)
        ((catInfinity.edgeEquiv.{u + 1} C₀ C₁).symm_apply_apply (coherentEdgeOfSimplex e.1))
      exact this.trans (Equiv.apply_symm_apply _ _)
    refine (isIso_homMk_iff_nonempty_invStruct (Edge.mk' e)).2 ⟨⟨eInv, ?_, ?_⟩⟩
    · refine Edge.CompStruct.mk ⟨SSet.yonedaEquiv τ₁, hτ₁_mem⟩ ?_ ?_ ?_
      · apply Subtype.ext
        change (largeCatInfinity.{u}).δ 2 (SSet.yonedaEquiv τ₁) = e.1
        rw [← stdSimplex.yonedaEquiv_δ_comp, hτ₁₂, he_eq]
      · apply Subtype.ext
        change (largeCatInfinity.{u}).δ 0 (SSet.yonedaEquiv τ₁) = _
        rw [← stdSimplex.yonedaEquiv_δ_comp, hτ₁₀]; rfl
      · apply Subtype.ext
        change (largeCatInfinity.{u}).δ 1 (SSet.yonedaEquiv τ₁) =
          (largeCatInfinity.{u}).σ 0 ((largeCatInfinity.{u}).δ 1 e.1)
        rw [← stdSimplex.yonedaEquiv_δ_comp, hτ₁₁, hdeg_id]
    · refine Edge.CompStruct.mk ⟨SSet.yonedaEquiv τ₂, hτ₂_mem⟩ ?_ ?_ ?_
      · apply Subtype.ext
        change (largeCatInfinity.{u}).δ 2 (SSet.yonedaEquiv τ₂) = _
        rw [← stdSimplex.yonedaEquiv_δ_comp, hτ₂₂]; rfl
      · apply Subtype.ext
        change (largeCatInfinity.{u}).δ 0 (SSet.yonedaEquiv τ₂) = e.1
        rw [← stdSimplex.yonedaEquiv_δ_comp, hτ₂₀, he_eq]
      · apply Subtype.ext
        change (largeCatInfinity.{u}).δ 1 (SSet.yonedaEquiv τ₂) =
          (largeCatInfinity.{u}).σ 0 ((largeCatInfinity.{u}).δ 0 e.1)
        rw [← stdSimplex.yonedaEquiv_δ_comp, hτ₂₁, hdeg_id]

/-! ### Section 3: Squares in `rTop` and Left Adjointability (HTT Definition 7.3.1.2) -/

/-- The upper triangle `Δ[2] ⟶ Δ[1] ⊗ Δ[1]` sending `0 ↦ (0, 0)`, `1 ↦ (1, 0)`, `2 ↦ (1, 1)`. -/
@[expose] def squareUpperTriangle : (Δ[2] : SSet.{u + 2}) ⟶ (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] :=
  lift (stdSimplex.map (SimplexCategory.Hom.mk ⟨![0, 1, 1], by decide⟩))
       (stdSimplex.map (SimplexCategory.Hom.mk ⟨![0, 0, 1], by decide⟩))

/-- The lower triangle `Δ[2] ⟶ Δ[1] ⊗ Δ[1]` sending `0 ↦ (0, 0)`, `1 ↦ (0, 1)`, `2 ↦ (1, 1)`. -/
@[expose] def squareLowerTriangle : (Δ[2] : SSet.{u + 2}) ⟶ (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] :=
  lift (stdSimplex.map (SimplexCategory.Hom.mk ⟨![0, 0, 1], by decide⟩))
       (stdSimplex.map (SimplexCategory.Hom.mk ⟨![0, 1, 1], by decide⟩))

/-- The diagonal `Δ[1] ⟶ Δ[1] ⊗ Δ[1]` sending `0 ↦ (0, 0)`, `1 ↦ (1, 1)`. -/
@[expose] def squareDiag : (Δ[1] : SSet.{u + 2}) ⟶ (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] :=
  lift (𝟙 _) (𝟙 _)

private theorem δ_two_squareUpperTriangle :
    stdSimplex.δ (2 : Fin 3) ≫ squareUpperTriangle.{u} = SSet.ι₀ := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, squareUpperTriangle, lift_fst, SSet.ι₀, lift_fst]
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
  · rw [Category.assoc, squareUpperTriangle, lift_snd, SSet.ι₀, lift_snd]
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl

private theorem δ_zero_squareUpperTriangle :
    stdSimplex.δ (0 : Fin 3) ≫ squareUpperTriangle.{u} = leftCylinderEndpoint 1 Δ[1] := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, squareUpperTriangle, lift_fst]
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
  · rw [Category.assoc, squareUpperTriangle, lift_snd]
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl

private theorem δ_one_squareUpperTriangle :
    stdSimplex.δ (1 : Fin 3) ≫ squareUpperTriangle.{u} = squareDiag.{u} := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, squareUpperTriangle, lift_fst, squareDiag, lift_fst]
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
  · rw [Category.assoc, squareUpperTriangle, lift_snd, squareDiag, lift_snd]
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl

private theorem δ_two_squareLowerTriangle :
    stdSimplex.δ (2 : Fin 3) ≫ squareLowerTriangle.{u} = leftCylinderEndpoint 0 Δ[1] := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, squareLowerTriangle, lift_fst]
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
  · rw [Category.assoc, squareLowerTriangle, lift_snd]
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl

private theorem δ_zero_squareLowerTriangle :
    stdSimplex.δ (0 : Fin 3) ≫ squareLowerTriangle.{u} = SSet.ι₁ := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, squareLowerTriangle, lift_fst, SSet.ι₁, lift_fst]
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
  · rw [Category.assoc, squareLowerTriangle, lift_snd, SSet.ι₁, lift_snd]
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl

private theorem δ_one_squareLowerTriangle :
    stdSimplex.δ (1 : Fin 3) ≫ squareLowerTriangle.{u} = squareDiag.{u} := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, squareLowerTriangle, lift_fst, squareDiag, lift_fst]
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
  · rw [Category.assoc, squareLowerTriangle, lift_snd, squareDiag, lift_snd]
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl

section ToposSquare

variable (σ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u})

/-- The four corner vertices of a square `σ : Δ[1] ⊗ Δ[1] ⟶ rTop.{u}` in `largeCatInfinity.{u}`. -/
@[expose] def squareCornerVertex (i j : Fin 2) : (largeCatInfinity.{u}) _⦋0⦌ :=
  (σ ≫ rTop.ι).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm j)

/-- The four corner ∞-topoi of a square `σ : Δ[1] ⊗ Δ[1] ⟶ rTop.{u}`:
`(0, 0)` top-left (`X'`), `(1, 0)` top-right (`X`), `(0, 1)` bottom-left (`Y'`),
`(1, 1)` bottom-right (`Y`). -/
abbrev squareCorner (i j : Fin 2) : SSet.{u + 1} :=
  vertexCarrier (squareCornerVertex σ i j)

/-- The top horizontal edge `(0, 0) ⟶ (1, 0)` of `σ` as a map `Δ[1] ⟶ rTop.{u}`. -/
@[expose] def squareTopEdge : (Δ[1] : SSet.{u + 2}) ⟶ rTop.{u} := SSet.ι₀ ≫ σ

/-- The bottom horizontal edge `(0, 1) ⟶ (1, 1)` of `σ` as a map `Δ[1] ⟶ rTop.{u}`. -/
@[expose] def squareBottomEdge : (Δ[1] : SSet.{u + 2}) ⟶ rTop.{u} := SSet.ι₁ ≫ σ

/-- The left vertical edge `(0, 0) ⟶ (0, 1)` of `σ` as a map `Δ[1] ⟶ rTop.{u}`. -/
@[expose] def squareLeftEdge : (Δ[1] : SSet.{u + 2}) ⟶ rTop.{u} := leftCylinderEndpoint 0 Δ[1] ≫ σ

/-- The right vertical edge `(1, 0) ⟶ (1, 1)` of `σ` as a map `Δ[1] ⟶ rTop.{u}`. -/
@[expose] def squareRightEdge : (Δ[1] : SSet.{u + 2}) ⟶ rTop.{u} := leftCylinderEndpoint 1 Δ[1] ≫ σ

/-- The diagonal edge `(0, 0) ⟶ (1, 1)` of `σ` as a map `Δ[1] ⟶ rTop.{u}`. -/
@[expose] def squareDiagEdge : (Δ[1] : SSet.{u + 2}) ⟶ rTop.{u} := squareDiag ≫ σ

theorem squareTopEdge_src :
    catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 1
      (SSet.yonedaEquiv (squareTopEdge σ ≫ rTop.ι))) =
    catInfinity.vertexEquiv.{u + 1} (squareCornerVertex σ 0 0) := by
  congr 1
  rw [← stdSimplex.yonedaEquiv_δ_comp, squareTopEdge, Category.assoc,
    ← Category.assoc (stdSimplex.δ (1 : Fin 2)), SSet.yonedaEquiv_comp]
  apply congrArg ((σ ≫ rTop.ι).app (op ⦋0⦌))
  apply Prod.ext <;> apply stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl

theorem squareTopEdge_tgt :
    catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 0
      (SSet.yonedaEquiv (squareTopEdge σ ≫ rTop.ι))) =
    catInfinity.vertexEquiv.{u + 1} (squareCornerVertex σ 1 0) := by
  congr 1
  rw [← stdSimplex.yonedaEquiv_δ_comp, squareTopEdge, Category.assoc,
    ← Category.assoc (stdSimplex.δ (0 : Fin 2)), SSet.yonedaEquiv_comp]
  apply congrArg ((σ ≫ rTop.ι).app (op ⦋0⦌))
  apply Prod.ext <;> apply stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl

theorem squareBottomEdge_src :
    catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 1
      (SSet.yonedaEquiv (squareBottomEdge σ ≫ rTop.ι))) =
    catInfinity.vertexEquiv.{u + 1} (squareCornerVertex σ 0 1) := by
  congr 1
  rw [← stdSimplex.yonedaEquiv_δ_comp, squareBottomEdge, Category.assoc,
    ← Category.assoc (stdSimplex.δ (1 : Fin 2)), SSet.yonedaEquiv_comp]
  apply congrArg ((σ ≫ rTop.ι).app (op ⦋0⦌))
  apply Prod.ext <;> apply stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl

theorem squareBottomEdge_tgt :
    catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 0
      (SSet.yonedaEquiv (squareBottomEdge σ ≫ rTop.ι))) =
    catInfinity.vertexEquiv.{u + 1} (squareCornerVertex σ 1 1) := by
  congr 1
  rw [← stdSimplex.yonedaEquiv_δ_comp, squareBottomEdge, Category.assoc,
    ← Category.assoc (stdSimplex.δ (0 : Fin 2)), SSet.yonedaEquiv_comp]
  apply congrArg ((σ ≫ rTop.ι).app (op ⦋0⦌))
  apply Prod.ext <;> apply stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl

theorem squareLeftEdge_src :
    catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 1
      (SSet.yonedaEquiv (squareLeftEdge σ ≫ rTop.ι))) =
    catInfinity.vertexEquiv.{u + 1} (squareCornerVertex σ 0 0) := by
  congr 1
  rw [← stdSimplex.yonedaEquiv_δ_comp, squareLeftEdge, Category.assoc,
    ← Category.assoc (stdSimplex.δ (1 : Fin 2)), SSet.yonedaEquiv_comp]
  apply congrArg ((σ ≫ rTop.ι).app (op ⦋0⦌))
  apply Prod.ext <;> apply stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl

theorem squareLeftEdge_tgt :
    catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 0
      (SSet.yonedaEquiv (squareLeftEdge σ ≫ rTop.ι))) =
    catInfinity.vertexEquiv.{u + 1} (squareCornerVertex σ 0 1) := by
  congr 1
  rw [← stdSimplex.yonedaEquiv_δ_comp, squareLeftEdge, Category.assoc,
    ← Category.assoc (stdSimplex.δ (0 : Fin 2)), SSet.yonedaEquiv_comp]
  apply congrArg ((σ ≫ rTop.ι).app (op ⦋0⦌))
  apply Prod.ext <;> apply stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl

theorem squareRightEdge_src :
    catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 1
      (SSet.yonedaEquiv (squareRightEdge σ ≫ rTop.ι))) =
    catInfinity.vertexEquiv.{u + 1} (squareCornerVertex σ 1 0) := by
  congr 1
  rw [← stdSimplex.yonedaEquiv_δ_comp, squareRightEdge, Category.assoc,
    ← Category.assoc (stdSimplex.δ (1 : Fin 2)), SSet.yonedaEquiv_comp]
  apply congrArg ((σ ≫ rTop.ι).app (op ⦋0⦌))
  apply Prod.ext <;> apply stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl

theorem squareRightEdge_tgt :
    catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 0
      (SSet.yonedaEquiv (squareRightEdge σ ≫ rTop.ι))) =
    catInfinity.vertexEquiv.{u + 1} (squareCornerVertex σ 1 1) := by
  congr 1
  rw [← stdSimplex.yonedaEquiv_δ_comp, squareRightEdge, Category.assoc,
    ← Category.assoc (stdSimplex.δ (0 : Fin 2)), SSet.yonedaEquiv_comp]
  apply congrArg ((σ ≫ rTop.ι).app (op ⦋0⦌))
  apply Prod.ext <;> apply stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl

theorem squareDiagEdge_src :
    catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 1
      (SSet.yonedaEquiv (squareDiagEdge σ ≫ rTop.ι))) =
    catInfinity.vertexEquiv.{u + 1} (squareCornerVertex σ 0 0) := by
  congr 1
  rw [← stdSimplex.yonedaEquiv_δ_comp, squareDiagEdge, Category.assoc,
    ← Category.assoc (stdSimplex.δ (1 : Fin 2)), SSet.yonedaEquiv_comp]
  apply congrArg ((σ ≫ rTop.ι).app (op ⦋0⦌))
  apply Prod.ext <;> apply stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl

theorem squareDiagEdge_tgt :
    catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 0
      (SSet.yonedaEquiv (squareDiagEdge σ ≫ rTop.ι))) =
    catInfinity.vertexEquiv.{u + 1} (squareCornerVertex σ 1 1) := by
  congr 1
  rw [← stdSimplex.yonedaEquiv_δ_comp, squareDiagEdge, Category.assoc,
    ← Category.assoc (stdSimplex.δ (0 : Fin 2)), SSet.yonedaEquiv_comp]
  apply congrArg ((σ ≫ rTop.ι).app (op ⦋0⦌))
  apply Prod.ext <;> apply stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl

/-- The top horizontal functor `q'_* : X' ⟶ X` of a square `σ : Δ[1] ⊗ Δ[1] ⟶ rTop.{u}`. -/
@[expose] def squareTop : squareCorner σ 0 0 ⟶ squareCorner σ 1 0 :=
  eqToHom (congrArg Subtype.val (squareTopEdge_src σ)).symm ≫
    edgeFunctor (SSet.yonedaEquiv (squareTopEdge σ ≫ rTop.ι)) ≫
    eqToHom (congrArg Subtype.val (squareTopEdge_tgt σ))

/-- The bottom horizontal functor `q_* : Y' ⟶ Y` of a square `σ : Δ[1] ⊗ Δ[1] ⟶ rTop.{u}`. -/
@[expose] def squareBottom : squareCorner σ 0 1 ⟶ squareCorner σ 1 1 :=
  eqToHom (congrArg Subtype.val (squareBottomEdge_src σ)).symm ≫
    edgeFunctor (SSet.yonedaEquiv (squareBottomEdge σ ≫ rTop.ι)) ≫
    eqToHom (congrArg Subtype.val (squareBottomEdge_tgt σ))

/-- The left vertical functor `p'_* : X' ⟶ Y'` of a square `σ : Δ[1] ⊗ Δ[1] ⟶ rTop.{u}`. -/
@[expose] def squareLeft : squareCorner σ 0 0 ⟶ squareCorner σ 0 1 :=
  eqToHom (congrArg Subtype.val (squareLeftEdge_src σ)).symm ≫
    edgeFunctor (SSet.yonedaEquiv (squareLeftEdge σ ≫ rTop.ι)) ≫
    eqToHom (congrArg Subtype.val (squareLeftEdge_tgt σ))

/-- The right vertical functor `p_* : X ⟶ Y` of a square `σ : Δ[1] ⊗ Δ[1] ⟶ rTop.{u}`. -/
@[expose] def squareRight : squareCorner σ 1 0 ⟶ squareCorner σ 1 1 :=
  eqToHom (congrArg Subtype.val (squareRightEdge_src σ)).symm ≫
    edgeFunctor (SSet.yonedaEquiv (squareRightEdge σ ≫ rTop.ι)) ≫
    eqToHom (congrArg Subtype.val (squareRightEdge_tgt σ))

/-- The diagonal functor `d_* : X' ⟶ Y` of a square `σ : Δ[1] ⊗ Δ[1] ⟶ rTop.{u}`. -/
@[expose] def squareDiagonal : squareCorner σ 0 0 ⟶ squareCorner σ 1 1 :=
  eqToHom (congrArg Subtype.val (squareDiagEdge_src σ)).symm ≫
    edgeFunctor (SSet.yonedaEquiv (squareDiagEdge σ ≫ rTop.ι)) ≫
    eqToHom (congrArg Subtype.val (squareDiagEdge_tgt σ))

/-- The canonical homotopy-category commuting isomorphism
`ho(q'_*) ⋙ ho(p_*) ≅ ho(p'_*) ⋙ ho(q_*)` extracted from the two 2-simplices of a square
`σ : Δ[1] ⊗ Δ[1] ⟶ rTop.{u}`. -/
def toposSquareIso :
    mapHomotopyCategory (squareTop σ) ⋙ mapHomotopyCategory (squareRight σ) ≅
      mapHomotopyCategory (squareLeft σ) ⋙ mapHomotopyCategory (squareBottom σ) := by
  let isoUpper : mapHomotopyCategory (squareDiagonal σ) ≅
      mapHomotopyCategory (squareTop σ) ⋙ mapHomotopyCategory (squareRight σ) :=
    natIsoOfTwoSimplex (squareUpperTriangle ≫ σ ≫ rTop.ι)
      (by
        rw [← Category.assoc, δ_two_squareUpperTriangle, ← Category.assoc]
        exact coherentEdge_eq_symm (squareTopEdge σ ≫ rTop.ι)
          (squareTopEdge_src σ) (squareTopEdge_tgt σ))
      (by
        rw [← Category.assoc, δ_zero_squareUpperTriangle, ← Category.assoc]
        exact coherentEdge_eq_symm (squareRightEdge σ ≫ rTop.ι)
          (squareRightEdge_src σ) (squareRightEdge_tgt σ))
      (by
        rw [← Category.assoc, δ_one_squareUpperTriangle, ← Category.assoc]
        exact coherentEdge_eq_symm (squareDiagEdge σ ≫ rTop.ι)
          (squareDiagEdge_src σ) (squareDiagEdge_tgt σ))
  let isoLower : mapHomotopyCategory (squareDiagonal σ) ≅
      mapHomotopyCategory (squareLeft σ) ⋙ mapHomotopyCategory (squareBottom σ) :=
    natIsoOfTwoSimplex (squareLowerTriangle ≫ σ ≫ rTop.ι)
      (by
        rw [← Category.assoc, δ_two_squareLowerTriangle, ← Category.assoc]
        exact coherentEdge_eq_symm (squareLeftEdge σ ≫ rTop.ι)
          (squareLeftEdge_src σ) (squareLeftEdge_tgt σ))
      (by
        rw [← Category.assoc, δ_zero_squareLowerTriangle, ← Category.assoc]
        exact coherentEdge_eq_symm (squareBottomEdge σ ≫ rTop.ι)
          (squareBottomEdge_src σ) (squareBottomEdge_tgt σ))
      (by
        rw [← Category.assoc, δ_one_squareLowerTriangle, ← Category.assoc]
        exact coherentEdge_eq_symm (squareDiagEdge σ ≫ rTop.ι)
          (squareDiagEdge_src σ) (squareDiagEdge_tgt σ))
  exact isoUpper.symm ≪≫ isoLower

/-- **HTT Definition 7.3.1.2 applied to a square in `rTop`.** A square `σ : Δ[1] ⊗ Δ[1] ⟶ rTop.{u}`
of geometric morphisms of ∞-topoi is *left adjointable* if its induced homotopy-commutative square
of ∞-categories is left adjointable (`IsLeftAdjointableSquare (toposSquareIso σ)`). -/
@[expose] def IsLeftAdjointableToposSquare : Prop :=
  IsLeftAdjointableSquare (toposSquareIso σ)

/-- Both horizontal edges of a square in `rTop.{u}` admit left adjoints on homotopy categories. -/
private theorem exists_horizontal_adjunctions :
    (∃ (qL : (squareCorner σ 1 1).HomotopyCategory ⥤ (squareCorner σ 0 1).HomotopyCategory),
      Nonempty (qL ⊣ mapHomotopyCategory (squareBottom σ))) ∧
    (∃ (q'L : (squareCorner σ 1 0).HomotopyCategory ⥤ (squareCorner σ 0 0).HomotopyCategory),
      Nonempty (q'L ⊣ mapHomotopyCategory (squareTop σ))) := by
  have hadj : ∀ (e : (Δ[1] : SSet.{u + 2}) ⟶ rTop.{u})
      {A B : SmallQuasicategory.{u + 1}}
      (hsrc : catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 1 (SSet.yonedaEquiv (e ≫ rTop.ι))) = A)
      (htgt : catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 0 (SSet.yonedaEquiv (e ≫ rTop.ι))) = B),
      ∃ L : B.1.HomotopyCategory ⥤ A.1.HomotopyCategory,
        Nonempty (L ⊣ mapHomotopyCategory
          (eqToHom (congrArg Subtype.val hsrc).symm ≫
            edgeFunctor (SSet.yonedaEquiv (e ≫ rTop.ι)) ≫
            eqToHom (congrArg Subtype.val htgt))) := by
    intro e A B hsrc htgt
    have : A.1.Quasicategory := A.2
    have : B.1.Quasicategory := B.2
    have he : SSet.yonedaEquiv (e ≫ rTop.ι) = (SSet.yonedaEquiv e).1 := by
      rw [SSet.yonedaEquiv_comp]; rfl
    have hgm : IsGeometricMorphismEdge (SSet.yonedaEquiv (e ≫ rTop.ι)) :=
      he.symm ▸ isGeometricMorphismEdge_of_mem_rTop (SSet.yonedaEquiv e)
    obtain ⟨φ, hφ⟩ := hgm
    have hL : IsQuasicategoryLeftAdjoint
        (eqToHom (congrArg Subtype.val htgt).symm ≫ φ.inverseImage ≫ eqToHom (congrArg Subtype.val hsrc))
        (eqToHom (congrArg Subtype.val hsrc).symm ≫ edgeFunctor (SSet.yonedaEquiv (e ≫ rTop.ι)) ≫
          eqToHom (congrArg Subtype.val htgt)) := by
      have h1 := isQuasicategoryLeftAdjoint_of_areHomotopic_id
        (f := eqToHom (congrArg Subtype.val htgt).symm)
        (g := eqToHom (congrArg Subtype.val htgt))
        (by simp; exact AreHomotopic.refl _) (by simp; exact AreHomotopic.refl _)
      have h2 := isQuasicategoryLeftAdjoint_of_areHomotopic_id
        (f := eqToHom (congrArg Subtype.val hsrc))
        (g := eqToHom (congrArg Subtype.val hsrc).symm)
        (by simp; exact AreHomotopic.refl _) (by simp; exact AreHomotopic.refl _)
      have hcomp := isQuasicategoryLeftAdjoint_comp _ _ _ _
        (isQuasicategoryLeftAdjoint_comp _ _ _ _ h1 φ.adjunction) h2
      simpa [hφ, Category.assoc] using hcomp
    exact ⟨_, hL.nonempty_adjunction⟩
  exact ⟨hadj (squareBottomEdge σ) (squareBottomEdge_src σ) (squareBottomEdge_tgt σ),
         hadj (squareTopEdge σ) (squareTopEdge_src σ) (squareTopEdge_tgt σ)⟩

/-- If both vertical geometric morphisms of a square `σ : Δ[1] ⊗ Δ[1] ⟶ rTop.{u}` are categorical
equivalences, then `σ` is left adjointable. -/
theorem isLeftAdjointableToposSquare_of_isEquivalence_vertical
    (hLeft : SSet.categoricalEquivalences (squareLeft σ))
    (hRight : SSet.categoricalEquivalences (squareRight σ)) :
    IsLeftAdjointableToposSquare σ := by
  have : (mapHomotopyCategory (squareLeft σ)).IsEquivalence :=
    ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
      hLeft).isEquivalence_mapHomotopyCategory
  have : (mapHomotopyCategory (squareRight σ)).IsEquivalence :=
    ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
      hRight).isEquivalence_mapHomotopyCategory
  obtain ⟨⟨qL, ⟨adj⟩⟩, ⟨q'L, ⟨adj'⟩⟩⟩ := exists_horizontal_adjunctions σ
  exact isLeftAdjointable_of_isEquivalence_vertical adj adj' (toposSquareIso σ)

/-- If both horizontal geometric morphisms of a square `σ : Δ[1] ⊗ Δ[1] ⟶ rTop.{u}` are categorical
equivalences, then `σ` is left adjointable. -/
theorem isLeftAdjointableToposSquare_of_isEquivalence_horizontal
    (hTop : SSet.categoricalEquivalences (squareTop σ))
    (hBottom : SSet.categoricalEquivalences (squareBottom σ)) :
    IsLeftAdjointableToposSquare σ := by
  have : (mapHomotopyCategory (squareTop σ)).IsEquivalence :=
    ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
      hTop).isEquivalence_mapHomotopyCategory
  have : (mapHomotopyCategory (squareBottom σ)).IsEquivalence :=
    ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
      hBottom).isEquivalence_mapHomotopyCategory
  exact isLeftAdjointable_of_isEquivalence (toposSquareIso σ)

/-- A square in `rTop.{u}` whose top and bottom horizontal edges are categorical equivalences is a
pullback square in `rTop.{u}`. -/
theorem isPullbackSquare_of_isEquivalence_horizontal
    (hTop : SSet.categoricalEquivalences (squareTop σ))
    (hBottom : SSet.categoricalEquivalences (squareBottom σ)) :
    IsPullbackSquare σ := by
  have : InnerFibration (arrowEndpoint (rTop.{u} : SSet.{u + 2}) 1) := arrowTarget_innerFibration
  have : ((ihom (Δ[1] : SSet.{u + 2})).obj (rTop.{u} : SSet.{u + 2})).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  rw [← isCartesianEdge_horizontalArrowDiagram_iff]
  let F := horizontalArrowDiagram σ
  let eF : Edge _ _ := Edge.mk' (SSet.yonedaEquiv F)
  have hF_eq : SSet.yonedaEquiv.symm eF.edge = F := Equiv.symm_apply_apply _ _
  change IsCartesianEdge (arrowEndpoint (rTop.{u} : SSet.{u + 2}) 1) F
  rw [← hF_eq, ← isCartesianHom_homMk_iff]
  refine isCartesianHom_of_isIso (isIso_arrowHom (homMk eF) ?_ ?_)
  · have htop_eq : (eF.map (arrowEndpoint (rTop.{u} : SSet.{u + 2}) 0)).edge =
        SSet.yonedaEquiv (squareTopEdge σ) := by
      apply SSet.yonedaEquiv.symm.injective
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, hF_eq, Equiv.symm_apply_apply]
      exact horizontalArrowDiagram_endpoint_zero σ
    have hiso : IsIso (homMk (Edge.mk' (SSet.yonedaEquiv (squareTopEdge σ)))) := by
      rw [isIso_homMk_rTop_iff]
      have hsub : (SSet.yonedaEquiv (squareTopEdge σ)).1 =
          SSet.yonedaEquiv (squareTopEdge σ ≫ rTop.ι) := by
        rw [SSet.yonedaEquiv_comp]; rfl
      rw [hsub]
      have heq : edgeFunctor (SSet.yonedaEquiv (squareTopEdge σ ≫ rTop.ι)) =
          eqToHom (congrArg Subtype.val (squareTopEdge_src σ)) ≫
            squareTop σ ≫ eqToHom (congrArg Subtype.val (squareTopEdge_tgt σ)).symm := by
        simp [squareTop, Category.assoc]
      rw [heq]
      exact SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
        (SSet.categoricalEquivalences.comp_mem _ _ hTop (SSet.categoricalEquivalences.of_isIso _))
    obtain ⟨I⟩ := (isIso_homMk_iff_nonempty_invStruct _).1 hiso
    have hiso' : IsIso (homMk (eF.map (arrowEndpoint (rTop.{u} : SSet.{u + 2}) 0))) :=
      (isIso_homMk_iff_nonempty_invStruct _).2 ⟨I.ofEq htop_eq.symm⟩
    simpa [SliceClassification.sourceMap, mapHomotopyCategory_map_homMk] using hiso'
  · have hbot_eq : (eF.map (arrowEndpoint (rTop.{u} : SSet.{u + 2}) 1)).edge =
        SSet.yonedaEquiv (squareBottomEdge σ) := by
      apply SSet.yonedaEquiv.symm.injective
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, hF_eq, Equiv.symm_apply_apply]
      exact horizontalArrowDiagram_endpoint_one σ
    have hiso : IsIso (homMk (Edge.mk' (SSet.yonedaEquiv (squareBottomEdge σ)))) := by
      rw [isIso_homMk_rTop_iff]
      have hsub : (SSet.yonedaEquiv (squareBottomEdge σ)).1 =
          SSet.yonedaEquiv (squareBottomEdge σ ≫ rTop.ι) := by
        rw [SSet.yonedaEquiv_comp]; rfl
      rw [hsub]
      have heq : edgeFunctor (SSet.yonedaEquiv (squareBottomEdge σ ≫ rTop.ι)) =
          eqToHom (congrArg Subtype.val (squareBottomEdge_src σ)) ≫
            squareBottom σ ≫ eqToHom (congrArg Subtype.val (squareBottomEdge_tgt σ)).symm := by
        simp [squareBottom, Category.assoc]
      rw [heq]
      exact SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
        (SSet.categoricalEquivalences.comp_mem _ _ hBottom (SSet.categoricalEquivalences.of_isIso _))
    obtain ⟨I⟩ := (isIso_homMk_iff_nonempty_invStruct _).1 hiso
    have hiso' : IsIso (homMk (eF.map (arrowEndpoint (rTop.{u} : SSet.{u + 2}) 1))) :=
      (isIso_homMk_iff_nonempty_invStruct _).2 ⟨I.ofEq hbot_eq.symm⟩
    simpa [SliceClassification.targetMap, mapHomotopyCategory_map_homMk] using hiso'

end ToposSquare

private theorem mono_squareUpperTriangle : Mono squareUpperTriangle.{u} := by
  have : ∀ X : SimplexCategoryᵒᵖ, Mono (squareUpperTriangle.{u}.app X) := by
    intro ⟨⟨d⟩⟩
    rw [mono_iff_injective]
    intro z₁ z₂ h
    apply stdSimplex.ext; intro k
    have h1 := congrArg (fun p : ((Δ[1] : SSet.{u + 2}) ⊗ Δ[1]) _⦋d⦌ ↦ p.1.down.toOrderHom k) h
    have h2 := congrArg (fun p : ((Δ[1] : SSet.{u + 2}) ⊗ Δ[1]) _⦋d⦌ ↦ p.2.down.toOrderHom k) h
    have hinj : ∀ a b : Fin 3, (![0, 1, 1] : Fin 3 → Fin 2) a = ![0, 1, 1] b →
        (![0, 0, 1] : Fin 3 → Fin 2) a = ![0, 0, 1] b → a = b := by decide
    exact hinj _ _ h1 h2
  exact NatTrans.mono_of_mono_app squareUpperTriangle.{u}

private theorem mono_squareLowerTriangle : Mono squareLowerTriangle.{u} := by
  have : ∀ X : SimplexCategoryᵒᵖ, Mono (squareLowerTriangle.{u}.app X) := by
    intro ⟨⟨d⟩⟩
    rw [mono_iff_injective]
    intro z₁ z₂ h
    apply stdSimplex.ext; intro k
    have h1 := congrArg (fun p : ((Δ[1] : SSet.{u + 2}) ⊗ Δ[1]) _⦋d⦌ ↦ p.1.down.toOrderHom k) h
    have h2 := congrArg (fun p : ((Δ[1] : SSet.{u + 2}) ⊗ Δ[1]) _⦋d⦌ ↦ p.2.down.toOrderHom k) h
    have hinj : ∀ a b : Fin 3, (![0, 0, 1] : Fin 3 → Fin 2) a = ![0, 0, 1] b →
        (![0, 1, 1] : Fin 3 → Fin 2) a = ![0, 1, 1] b → a = b := by decide
    exact hinj _ _ h1 h2
  exact NatTrans.mono_of_mono_app squareLowerTriangle.{u}

private theorem square_range_sup :
    Subcomplex.range squareUpperTriangle.{u} ⊔ Subcomplex.range squareLowerTriangle.{u} = ⊤ := by
  apply top_le_iff.mp
  rintro ⟨⟨d⟩⟩ ⟨x, y⟩ -
  by_cases h : ∀ k : Fin (d + 1), y.down.toOrderHom k = 1 → x.down.toOrderHom k = 1
  · left
    let z : (Δ[2] : SSet.{u + 2}) _⦋d⦌ := stdSimplex.objEquiv.symm
      (SimplexCategory.Hom.mk ⟨fun k ↦
        if x.down.toOrderHom k = 0 then 0 else if y.down.toOrderHom k = 0 then 1 else 2,
        fun i j hij ↦ by
          have hmono : ∀ (a b c d' : Fin 2), a ≤ b → c ≤ d' →
              (if a = 0 then (0 : Fin 3) else if c = 0 then 1 else 2) ≤
              (if b = 0 then 0 else if d' = 0 then 1 else 2) := by decide
          exact hmono _ _ _ _ (x.down.toOrderHom.monotone hij) (y.down.toOrderHom.monotone hij)⟩)
    refine ⟨z, Prod.ext ?_ ?_⟩
    · apply stdSimplex.ext; intro k
      have hval : ∀ (a c : Fin 2),
          (![0, 1, 1] : Fin 3 → Fin 2) (if a = 0 then 0 else if c = 0 then 1 else 2) = a := by decide
      exact hval (x.down.toOrderHom k) (y.down.toOrderHom k)
    · apply stdSimplex.ext; intro k
      have hval : ∀ (a c : Fin 2), (c = 1 → a = 1) →
          (![0, 0, 1] : Fin 3 → Fin 2) (if a = 0 then 0 else if c = 0 then 1 else 2) = c := by decide
      exact hval (x.down.toOrderHom k) (y.down.toOrderHom k) (h k)
  · right
    push Not at h
    obtain ⟨k₀, hk₀y, hk₀x⟩ := h
    have hk₀x0 : x.down.toOrderHom k₀ = 0 := by
      generalize ha : x.down.toOrderHom k₀ = a at hk₀x
      fin_cases a; rfl; contradiction
    have hle_yx : ∀ k : Fin (d + 1), x.down.toOrderHom k = 1 → y.down.toOrderHom k = 1 := by
      intro k hkx
      have hk₀k : k₀ ≤ k := by
        by_contra hlt
        have := x.down.toOrderHom.monotone (le_of_not_ge hlt)
        rw [hkx, hk₀x0] at this
        exact absurd this (by decide)
      have := y.down.toOrderHom.monotone hk₀k
      rw [hk₀y] at this
      exact le_antisymm (Fin.le_last _) this
    let z : (Δ[2] : SSet.{u + 2}) _⦋d⦌ := stdSimplex.objEquiv.symm
      (SimplexCategory.Hom.mk ⟨fun k ↦
        if y.down.toOrderHom k = 0 then 0 else if x.down.toOrderHom k = 0 then 1 else 2,
        fun i j hij ↦ by
          have hmono : ∀ (a b c d' : Fin 2), a ≤ b → c ≤ d' →
              (if c = 0 then (0 : Fin 3) else if a = 0 then 1 else 2) ≤
              (if d' = 0 then 0 else if b = 0 then 1 else 2) := by decide
          exact hmono _ _ _ _ (x.down.toOrderHom.monotone hij) (y.down.toOrderHom.monotone hij)⟩)
    refine ⟨z, Prod.ext ?_ ?_⟩
    · apply stdSimplex.ext; intro k
      have hval : ∀ (a c : Fin 2), (a = 1 → c = 1) →
          (![0, 0, 1] : Fin 3 → Fin 2) (if c = 0 then 0 else if a = 0 then 1 else 2) = a := by decide
      exact hval (x.down.toOrderHom k) (y.down.toOrderHom k) (hle_yx k)
    · apply stdSimplex.ext; intro k
      have hval : ∀ (a c : Fin 2),
          (![0, 1, 1] : Fin 3 → Fin 2) (if c = 0 then 0 else if a = 0 then 1 else 2) = c := by decide
      exact hval (x.down.toOrderHom k) (y.down.toOrderHom k)

private theorem square_range_inf :
    Subcomplex.range squareUpperTriangle.{u} ⊓ Subcomplex.range squareLowerTriangle.{u} =
      Subcomplex.range squareDiag.{u} := by
  ext ⟨⟨d⟩⟩ ⟨x, y⟩
  constructor
  · rintro ⟨⟨zU, hzU⟩, ⟨zL, hzL⟩⟩
    refine ⟨x, Prod.ext rfl ?_⟩
    apply stdSimplex.ext; intro k
    have h1 := congrArg (fun p : ((Δ[1] : SSet.{u + 2}) ⊗ Δ[1]) _⦋d⦌ ↦ p.1.down.toOrderHom k) hzU
    have h2 := congrArg (fun p : ((Δ[1] : SSet.{u + 2}) ⊗ Δ[1]) _⦋d⦌ ↦ p.2.down.toOrderHom k) hzU
    have h3 := congrArg (fun p : ((Δ[1] : SSet.{u + 2}) ⊗ Δ[1]) _⦋d⦌ ↦ p.1.down.toOrderHom k) hzL
    have h4 := congrArg (fun p : ((Δ[1] : SSet.{u + 2}) ⊗ Δ[1]) _⦋d⦌ ↦ p.2.down.toOrderHom k) hzL
    have heq : ∀ (a b : Fin 3) (u v : Fin 2),
        (![0, 1, 1] : Fin 3 → Fin 2) a = u → (![0, 0, 1] : Fin 3 → Fin 2) a = v →
        (![0, 0, 1] : Fin 3 → Fin 2) b = u → (![0, 1, 1] : Fin 3 → Fin 2) b = v →
        u = v := by decide
    exact heq (zU.down.toOrderHom k) (zL.down.toOrderHom k)
      (x.down.toOrderHom k) (y.down.toOrderHom k) h1 h2 h3 h4
  · rintro ⟨w, hw⟩
    refine ⟨⟨(stdSimplex.δ (1 : Fin 3)).app _ w, ?_⟩, ⟨(stdSimplex.δ (1 : Fin 3)).app _ w, ?_⟩⟩
    · have h := ConcreteCategory.congr_hom
        (NatTrans.congr_app δ_one_squareUpperTriangle.{u} (op ⦋d⦌)) w
      exact h.trans hw
    · have h := ConcreteCategory.congr_hom
        (NatTrans.congr_app δ_one_squareLowerTriangle.{u} (op ⦋d⦌)) w
      exact h.trans hw

private theorem square_isPushout :
    IsPushout (stdSimplex.δ (1 : Fin 3)) (stdSimplex.δ (1 : Fin 3))
      squareUpperTriangle.{u} squareLowerTriangle.{u} := by
  have : Mono squareUpperTriangle.{u} := mono_squareUpperTriangle
  have : Mono squareLowerTriangle.{u} := mono_squareLowerTriangle
  let P := (Δ[1] : SSet.{u + 2}) ⊗ Δ[1]
  have h := Subcomplex.isPushout_of_range_sup_inf
    ⟨δ_one_squareUpperTriangle.{u}.trans δ_one_squareLowerTriangle.{u}.symm⟩
    square_range_sup.{u}
    (square_range_inf.{u}.trans (congrArg Subcomplex.range δ_one_squareUpperTriangle.{u}.symm))
  exact h.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (asIso (⊤ : P.Subcomplex).ι)
    (by simp) (by simp) (by simp) (by simp)

/-- Constructing a square `σ : Δ[1] ⊗ Δ[1] ⟶ rTop.{u}` from four geometric morphisms and a
homotopy `AreHomotopic (q'.pushforward ≫ p.pushforward) (p'.pushforward ≫ q.pushforward)`. -/
theorem exists_toposSquare_of_areHomotopic {X' X Y' Y : SSet.{u + 1}}
    (q' : GeometricMorphism.{u, u + 1} X' X)
    (p' : GeometricMorphism.{u, u + 1} X' Y')
    (p : GeometricMorphism.{u, u + 1} X Y)
    (q : GeometricMorphism.{u, u + 1} Y' Y)
    (H : AreHomotopic (q'.pushforward ≫ p.pushforward) (p'.pushforward ≫ q.pushforward)) :
    ∃ σ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u},
      squareTopEdge σ = geometricMorphismEdge q' ∧
      squareBottomEdge σ = geometricMorphismEdge q ∧
      squareLeftEdge σ = geometricMorphismEdge p' ∧
      squareRightEdge σ = geometricMorphismEdge p := by
  let CX' := toSmallQuasicategory q'.sourceTopos
  let CX := toSmallQuasicategory q'.targetTopos
  let CY' := toSmallQuasicategory p'.targetTopos
  let CY := toSmallQuasicategory p.targetTopos
  let qp := q'.comp p
  obtain ⟨τU, hU2, hU0, hU1⟩ := exists_twoSimplex_of_areHomotopic (C₀ := CX') (C₁ := CX) (C₂ := CY)
    (f := q'.pushforward) (g := p.pushforward) (h := qp.pushforward)
    (AreHomotopic.refl _)
  obtain ⟨τL, hL2, hL0, hL1⟩ := exists_twoSimplex_of_areHomotopic (C₀ := CX') (C₁ := CY') (C₂ := CY)
    (f := p'.pushforward) (g := q.pushforward) (h := qp.pushforward) H
  let σ₀ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ largeCatInfinity.{u} :=
    square_isPushout.{u}.desc τU τL (hU1.trans hL1.symm)
  have hσU : squareUpperTriangle.{u} ≫ σ₀ = τU := square_isPushout.{u}.inl_desc _ _ _
  have hσL : squareLowerTriangle.{u} ≫ σ₀ = τL := square_isPushout.{u}.inr_desc _ _ _
  have hU_range : Subcomplex.range τU ≤ rTop.{u} := by
    rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff]
    exact mem_rTop_twoSimplex_of_edges (A := CX') (B := CX) (D := CY) τU q' p qp hU2 hU0 hU1
  have hL_range : Subcomplex.range τL ≤ rTop.{u} := by
    rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff]
    exact mem_rTop_twoSimplex_of_edges (A := CX') (B := CY') (D := CY) τL p' q qp hL2 hL0 hL1
  have hrange : Subcomplex.range σ₀ ≤ rTop.{u} := by
    rintro n _ ⟨x, rfl⟩
    have hx : x ∈ (Subcomplex.range squareUpperTriangle.{u} ⊔
        Subcomplex.range squareLowerTriangle.{u}).obj n := by rw [square_range_sup]; trivial
    rcases hx with ⟨z, rfl⟩ | ⟨z, rfl⟩
    · rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, hσU]
      exact hU_range n ⟨z, rfl⟩
    · rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, hσL]
      exact hL_range n ⟨z, rfl⟩
  let σ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u} := Subcomplex.lift σ₀ hrange
  have hσ_ι : σ ≫ rTop.ι = σ₀ := Subcomplex.lift_ι σ₀ hrange
  refine ⟨σ, ?_, ?_, ?_, ?_⟩
  · apply (cancel_mono rTop.ι).1
    rw [squareTopEdge, Category.assoc, hσ_ι, ← δ_two_squareUpperTriangle,
      Category.assoc, hσU, hU2, geometricMorphismEdge_ι]
  · apply (cancel_mono rTop.ι).1
    rw [squareBottomEdge, Category.assoc, hσ_ι, ← δ_zero_squareLowerTriangle,
      Category.assoc, hσL, hL0, geometricMorphismEdge_ι]
  · apply (cancel_mono rTop.ι).1
    rw [squareLeftEdge, Category.assoc, hσ_ι, ← δ_two_squareLowerTriangle,
      Category.assoc, hσL, hL2, geometricMorphismEdge_ι]
  · apply (cancel_mono rTop.ι).1
    rw [squareRightEdge, Category.assoc, hσ_ι, ← δ_zero_squareUpperTriangle,
      Category.assoc, hσU, hU0, geometricMorphismEdge_ι]

/-! ### Section 4: Cartesian Rectangles and Proper Geometric Morphisms (HTT Definition 7.3.1.4) -/

/-- A rectangle `R : Δ[2] ⊗ Δ[1] ⟶ rTop.{u}` of ∞-topoi is *Cartesian* if both its left square
and its right square are pullback squares in `rTop.{u}`. -/
@[expose] def IsCartesianRectangle (R : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u}) : Prop :=
  IsPullbackSquare (leftSquareInclusion ≫ R) ∧ IsPullbackSquare (rightSquareInclusion ≫ R)

/-- By the pullback pasting law (`isPullbackSquare_left_iff_outer_of_right`), a rectangle in
`rTop.{u}` is Cartesian if and only if its right and outer squares are pullback squares. -/
theorem isCartesianRectangle_iff_right_and_outer
    (R : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u}) :
    IsCartesianRectangle R ↔
      IsPullbackSquare (rightSquareInclusion ≫ R) ∧ IsPullbackSquare (outerSquareInclusion ≫ R) :=
  ⟨fun ⟨hL, hR⟩ ↦ ⟨hR, (isPullbackSquare_left_iff_outer_of_right R hR).1 hL⟩,
   fun ⟨hR, hO⟩ ↦ ⟨(isPullbackSquare_left_iff_outer_of_right R hR).2 hO, hR⟩⟩

/-- The rightmost vertical edge `{2} × Δ[1] ⟶ Δ[2] ⊗ Δ[1] ⟶ rTop.{u}` of a rectangle `R`. -/
@[expose] def rectangleRightEdge (R : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u}) :
    (Δ[1] : SSet.{u + 2}) ⟶ rTop.{u} :=
  squareRightEdge (rightSquareInclusion ≫ R)

/-- **HTT Definition 7.3.1.4.** A geometric morphism `p_* : X ⟶ Y` of ∞-topoi is *proper* if
for every Cartesian rectangle
```
X'' ----> X' ----> X
 |        |        | p_*
 v        v        v
Y'' ----> Y' ----> Y
```
of ∞-topoi in `rTop.{u}` with rightmost vertical edge `p_*`, the left square is left adjointable. -/
@[expose] def IsProperGeometricMorphism {X Y : SSet.{u + 1}}
    (p : GeometricMorphism.{u, u + 1} X Y) : Prop :=
  ∀ (R : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u}),
    IsCartesianRectangle R →
    rectangleRightEdge R = geometricMorphismEdge p →
    IsLeftAdjointableToposSquare (leftSquareInclusion ≫ R)

/-! ### Section 5: Closure Properties (HTT Proposition 7.3.1.6(1)–(3)) -/

/-- In a pullback square `σ : Δ[1] ⊗ Δ[1] ⟶ rTop.{u}`, if the right vertical edge is a categorical
equivalence, then so is the left vertical edge. -/
theorem isCategoricalEquivalence_squareLeft_of_isPullbackSquare
    (σ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u}) (hσ : IsPullbackSquare σ)
    (hRight : SSet.categoricalEquivalences (squareRight σ)) :
    SSet.categoricalEquivalences (squareLeft σ) := by
  let x := σ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0)
  let a := σ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 0)
  let b := σ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1)
  let c := σ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 1)
  let xa : Edge x a := Edge.mk (SSet.yonedaEquiv (squareTopEdge σ))
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, squareTopEdge, ← Category.assoc, SSet.yonedaEquiv_comp]
      apply congrArg (σ.app (op ⦋0⦌)); apply Prod.ext <;> apply stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl)
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, squareTopEdge, ← Category.assoc, SSet.yonedaEquiv_comp]
      apply congrArg (σ.app (op ⦋0⦌)); apply Prod.ext <;> apply stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl)
  let xb : Edge x b := Edge.mk (SSet.yonedaEquiv (squareLeftEdge σ))
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, squareLeftEdge, ← Category.assoc, SSet.yonedaEquiv_comp]
      apply congrArg (σ.app (op ⦋0⦌)); apply Prod.ext <;> apply stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl)
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, squareLeftEdge, ← Category.assoc, SSet.yonedaEquiv_comp]
      apply congrArg (σ.app (op ⦋0⦌)); apply Prod.ext <;> apply stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl)
  let ac : Edge a c := Edge.mk (SSet.yonedaEquiv (squareRightEdge σ))
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, squareRightEdge, ← Category.assoc, SSet.yonedaEquiv_comp]
      apply congrArg (σ.app (op ⦋0⦌)); apply Prod.ext <;> apply stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl)
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, squareRightEdge, ← Category.assoc, SSet.yonedaEquiv_comp]
      apply congrArg (σ.app (op ⦋0⦌)); apply Prod.ext <;> apply stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl)
  let bc : Edge b c := Edge.mk (SSet.yonedaEquiv (squareBottomEdge σ))
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, squareBottomEdge, ← Category.assoc, SSet.yonedaEquiv_comp]
      apply congrArg (σ.app (op ⦋0⦌)); apply Prod.ext <;> apply stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl)
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, squareBottomEdge, ← Category.assoc, SSet.yonedaEquiv_comp]
      apply congrArg (σ.app (op ⦋0⦌)); apply Prod.ext <;> apply stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl)
  have hSides : IsSquareWithSides σ xa xb ac bc :=
    ⟨Equiv.symm_apply_apply _ _, Equiv.symm_apply_apply _ _,
     Equiv.symm_apply_apply _ _, Equiv.symm_apply_apply _ _⟩
  have hRightIso : IsIso (homMk ac) := by
    have h1 : IsIso (homMk (Edge.mk' (SSet.yonedaEquiv (squareRightEdge σ)))) := by
      rw [isIso_homMk_rTop_iff]
      have hsub : (SSet.yonedaEquiv (squareRightEdge σ)).1 =
          SSet.yonedaEquiv (squareRightEdge σ ≫ rTop.ι) := by
        rw [SSet.yonedaEquiv_comp]; rfl
      rw [hsub]
      have heq : edgeFunctor (SSet.yonedaEquiv (squareRightEdge σ ≫ rTop.ι)) =
          eqToHom (congrArg Subtype.val (squareRightEdge_src σ)) ≫
            squareRight σ ≫ eqToHom (congrArg Subtype.val (squareRightEdge_tgt σ)).symm := by
        simp [squareRight, Category.assoc]
      rw [heq]
      exact SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
        (SSet.categoricalEquivalences.comp_mem _ _ hRight (SSet.categoricalEquivalences.of_isIso _))
    obtain ⟨I⟩ := (isIso_homMk_iff_nonempty_invStruct _).1 h1
    exact (isIso_homMk_iff_nonempty_invStruct ac).2 ⟨I.ofEq rfl⟩
  have hLeftIso : IsIso (homMk xb) := isIso_top_of_isPullbackSquare hSides hσ hRightIso
  have hLeftEq : SSet.categoricalEquivalences
      (edgeFunctor (SSet.yonedaEquiv (squareLeftEdge σ ≫ rTop.ι))) := by
    have hsub : (SSet.yonedaEquiv (squareLeftEdge σ)).1 =
        SSet.yonedaEquiv (squareLeftEdge σ ≫ rTop.ι) := by
      rw [SSet.yonedaEquiv_comp]; rfl
    rw [← hsub]
    obtain ⟨I⟩ := (isIso_homMk_iff_nonempty_invStruct xb).1 hLeftIso
    exact (isIso_homMk_rTop_iff _).1 ((isIso_homMk_iff_nonempty_invStruct _).2 ⟨I.ofEq rfl⟩)
  exact SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
    (SSet.categoricalEquivalences.comp_mem _ _ hLeftEq (SSet.categoricalEquivalences.of_isIso _))

/-- **HTT Proposition 7.3.1.6(1).** Every equivalence of ∞-topoi is a proper geometric morphism. -/
theorem isProperGeometricMorphism_of_equivalence {X Y : SSet.{u + 1}}
    (p : GeometricMorphism.{u, u + 1} X Y)
    (hp : SSet.categoricalEquivalences p.pushforward) :
    IsProperGeometricMorphism p := by
  intro R ⟨hL, hR⟩ hEdge
  have hRightIso : IsIso (homMk (Edge.mk' (SSet.yonedaEquiv (squareRightEdge (rightSquareInclusion ≫ R))))) := by
    change IsIso (homMk (Edge.mk' (SSet.yonedaEquiv (rectangleRightEdge R))))
    rw [hEdge, isIso_homMk_rTop_iff]
    have hsub : (SSet.yonedaEquiv (geometricMorphismEdge p)).1 =
        SSet.yonedaEquiv (geometricMorphismEdge p ≫ rTop.ι) := by
      rw [SSet.yonedaEquiv_comp]; rfl
    rw [hsub, geometricMorphismEdge_ι]
    obtain ⟨h₁, h₀, heq⟩ := coherentEdgeOfSimplex_symm
      (C := toSmallQuasicategory p.sourceTopos)
      (D := toSmallQuasicategory p.targetTopos) p.pushforward
    rw [heq]
    exact SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
      (SSet.categoricalEquivalences.comp_mem _ _ hp (SSet.categoricalEquivalences.of_isIso _))
  have hRightEq : SSet.categoricalEquivalences (squareRight (rightSquareInclusion ≫ R)) := by
    have hsub : (SSet.yonedaEquiv (squareRightEdge (rightSquareInclusion ≫ R))).1 =
        SSet.yonedaEquiv (squareRightEdge (rightSquareInclusion ≫ R) ≫ rTop.ι) := by
      rw [SSet.yonedaEquiv_comp]; rfl
    have heq := (isIso_homMk_rTop_iff _).1 hRightIso
    rw [hsub] at heq
    exact SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
      (SSet.categoricalEquivalences.comp_mem _ _ heq (SSet.categoricalEquivalences.of_isIso _))
  have hMidEq : SSet.categoricalEquivalences (squareLeft (rightSquareInclusion ≫ R)) :=
    isCategoricalEquivalence_squareLeft_of_isPullbackSquare _ hR hRightEq
  have hShared : squareRightEdge (leftSquareInclusion ≫ R) =
      squareLeftEdge (rightSquareInclusion ≫ R) := by
    dsimp only [squareRightEdge, squareLeftEdge, leftSquareInclusion, rightSquareInclusion]
    rw [← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ R) (by
      apply CartesianMonoidalCategory.hom_ext <;> apply SSet.yonedaEquiv.injective <;>
        apply stdSimplex.ext <;> intro i <;> fin_cases i <;> rfl)
  have hLeftRightEq : SSet.categoricalEquivalences (squareRight (leftSquareInclusion ≫ R)) := by
    have h1 : IsIso (homMk (Edge.mk' (SSet.yonedaEquiv (squareLeftEdge (rightSquareInclusion ≫ R))))) := by
      rw [isIso_homMk_rTop_iff]
      have hsub : (SSet.yonedaEquiv (squareLeftEdge (rightSquareInclusion ≫ R))).1 =
          SSet.yonedaEquiv (squareLeftEdge (rightSquareInclusion ≫ R) ≫ rTop.ι) := by
        rw [SSet.yonedaEquiv_comp]; rfl
      rw [hsub]
      have heq : edgeFunctor (SSet.yonedaEquiv (squareLeftEdge (rightSquareInclusion ≫ R) ≫ rTop.ι)) =
          eqToHom (congrArg Subtype.val (squareLeftEdge_src _)) ≫
            squareLeft (rightSquareInclusion ≫ R) ≫
            eqToHom (congrArg Subtype.val (squareLeftEdge_tgt _)).symm := by
        simp [squareLeft, Category.assoc]
      rw [heq]
      exact SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
        (SSet.categoricalEquivalences.comp_mem _ _ hMidEq (SSet.categoricalEquivalences.of_isIso _))
    rw [← hShared] at h1
    have hsub : (SSet.yonedaEquiv (squareRightEdge (leftSquareInclusion ≫ R))).1 =
        SSet.yonedaEquiv (squareRightEdge (leftSquareInclusion ≫ R) ≫ rTop.ι) := by
      rw [SSet.yonedaEquiv_comp]; rfl
    have heq := (isIso_homMk_rTop_iff _).1 h1
    rw [hsub] at heq
    exact SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
      (SSet.categoricalEquivalences.comp_mem _ _ heq (SSet.categoricalEquivalences.of_isIso _))
  have hLeftLeftEq : SSet.categoricalEquivalences (squareLeft (leftSquareInclusion ≫ R)) :=
    isCategoricalEquivalence_squareLeft_of_isPullbackSquare _ hL hLeftRightEq
  exact isLeftAdjointableToposSquare_of_isEquivalence_vertical _ hLeftLeftEq hLeftRightEq

/-- Every identity geometric morphism of ∞-topoi is proper. -/
theorem isProperGeometricMorphism_id {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) :
    IsProperGeometricMorphism (identityGeometricMorphism hX) :=
  isProperGeometricMorphism_of_equivalence (identityGeometricMorphism hX)
    (SSet.categoricalEquivalences.id_mem X)

/-- Gluing a 2-simplex `F : Δ[2] ⟶ C` and an edge `G : Δ[1] ⟶ C` matching at vertex `2` / `0`
into a 3-simplex `Q : Δ[3] ⟶ C` in any quasicategory `C`. -/
private theorem exists_paste_threeSimplex {C : SSet.{u + 2}} [C.Quasicategory]
    (F : (Δ[2] : SSet.{u + 2}) ⟶ C) (G : (Δ[1] : SSet.{u + 2}) ⟶ C)
    (hmatch : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫ F =
      stdSimplex.δ (1 : Fin 2) ≫ G) :
    ∃ Q : (Δ[3] : SSet.{u + 2}) ⟶ C,
      stdSimplex.δ (3 : Fin 4) ≫ Q = F ∧
      stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) ≫ Q = G := by
  let fill21 : ∀ (a b : (Δ[1] : SSet.{u + 2}) ⟶ C),
      stdSimplex.δ (0 : Fin 2) ≫ a = stdSimplex.δ (1 : Fin 2) ≫ b →
      ∃ τ : (Δ[2] : SSet.{u + 2}) ⟶ C,
        stdSimplex.δ (2 : Fin 3) ≫ τ = a ∧ stdSimplex.δ (0 : Fin 3) ≫ τ = b := by
    intro a b hab
    let faces : ∀ j : Fin 3, j ≠ (1 : Fin 3) → ((Δ[1] : SSet.{u + 2}) ⟶ C) :=
      fun j _ ↦ if j = 0 then b else a
    have hcompat : horn.IsCompatible faces := by
      intro i j hi hj hij
      fin_cases i <;> fin_cases j <;> try contradiction
      dsimp [faces]
      exact hab.symm
    obtain ⟨τ, hτ⟩ := SSet.Quasicategory.hornFilling (n := 2) (i := 1)
      (by decide) (by decide) hcompat.desc
    refine ⟨τ, ?_, ?_⟩
    · rw [← horn.ι_ι (1 : Fin 3) 2 (by decide), Category.assoc, ← hτ]
      exact hcompat.ι_desc 2 (by decide)
    · rw [← horn.ι_ι (1 : Fin 3) 0 (by decide), Category.assoc, ← hτ]
      exact hcompat.ι_desc 0 (by decide)
  obtain ⟨d₀, hd₀2, hd₀0⟩ := fill21 (stdSimplex.δ (0 : Fin 3) ≫ F) G hmatch
  have hmatch1 : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) ≫ F =
      stdSimplex.δ (1 : Fin 2) ≫ G := by
    have hδ : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
        stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl
    rw [← Category.assoc, hδ, Category.assoc]
    exact hmatch
  obtain ⟨d₁, hd₁2, hd₁0⟩ := fill21 (stdSimplex.δ (1 : Fin 3) ≫ F) G hmatch1
  let faces3 : ∀ j : Fin 4, j ≠ (2 : Fin 4) → ((Δ[2] : SSet.{u + 2}) ⟶ C) :=
    fun j _ ↦ if j = 0 then d₀ else if j = 1 then d₁ else F
  have hcompat3 : horn.IsCompatible faces3 := by
    intro i j hi hj hij
    fin_cases i <;> fin_cases j <;> try contradiction
    · dsimp [faces3]; exact hd₀0.trans hd₁0.symm
    · dsimp [faces3]; exact hd₀2
    · dsimp [faces3]; exact hd₁2
  obtain ⟨Q, hQ⟩ := SSet.Quasicategory.hornFilling (n := 3) (i := 2)
    (by decide) (by decide) hcompat3.desc
  refine ⟨Q, ?_, ?_⟩
  · rw [← horn.ι_ι (2 : Fin 4) 3 (by decide), Category.assoc, ← hQ]
    exact hcompat3.ι_desc 3 (by decide)
  · have hQ0 : stdSimplex.δ (0 : Fin 4) ≫ Q = d₀ := by
      rw [← horn.ι_ι (2 : Fin 4) 0 (by decide), Category.assoc, ← hQ]
      exact hcompat3.ι_desc 0 (by decide)
    rw [hQ0, hd₀0]

/-- **HTT Proposition 7.3.1.6(3).** Proper geometric morphisms are stable under pullback/base change
in `rTop.{u}`: if `σ : Δ[1] ⊗ Δ[1] ⟶ rTop.{u}` is a pullback square with left vertical edge `p'_*`
and right vertical edge `p_*`, and `p_*` is proper, then `p'_*` is proper. -/
theorem isProperGeometricMorphism_of_isPullbackSquare {X' Y' X Y : SSet.{u + 1}}
    {p' : GeometricMorphism.{u, u + 1} X' Y'} {p : GeometricMorphism.{u, u + 1} X Y}
    (σ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u})
    (hσ : IsPullbackSquare σ)
    (hLeft : squareLeftEdge σ = geometricMorphismEdge p')
    (hRight : squareRightEdge σ = geometricMorphismEdge p)
    (hp : IsProperGeometricMorphism p) :
    IsProperGeometricMorphism p' := by
  intro R ⟨hRL, hRR⟩ hREdge
  have : ((ihom (Δ[1] : SSet.{u + 2})).obj (rTop.{u} : SSet.{u + 2})).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let F : (Δ[2] : SSet.{u + 2}) ⟶ (ihom (Δ[1] : SSet.{u + 2})).obj (rTop.{u} : SSet.{u + 2}) :=
    horizontalArrowDiagram R
  let G : (Δ[1] : SSet.{u + 2}) ⟶ (ihom (Δ[1] : SSet.{u + 2})).obj (rTop.{u} : SSet.{u + 2}) :=
    horizontalArrowDiagram σ
  have hmatch : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫ F =
      stdSimplex.δ (1 : Fin 2) ≫ G := by
    apply uncurry_injective
    apply (cancel_epi (β_ (Δ[0] : SSet.{u + 2}) (Δ[1] : SSet.{u + 2})).hom).1
    have h1 : (β_ (Δ[0] : SSet.{u + 2}) (Δ[1] : SSet.{u + 2})).hom ≫
        uncurry (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫ F) =
        snd (Δ[0] : SSet.{u + 2}) Δ[1] ≫ rectangleRightEdge R := by
      rw [← horizontalArrowDiagram_comp, ← horizontalArrowDiagram_comp, uncurry_horizontalArrowDiagram]
      dsimp only [rectangleRightEdge, squareRightEdge, rightSquareInclusion]
      have hmap : (stdSimplex.δ (0 : Fin 2) ▷ (Δ[1] : SSet.{u + 2})) ≫
          (stdSimplex.δ (0 : Fin 3) ▷ Δ[1]) =
          snd (Δ[0] : SSet.{u + 2}) Δ[1] ≫ leftCylinderEndpoint 1 Δ[1] ≫
            (stdSimplex.δ (0 : Fin 3) ⊗ₘ 𝟙 Δ[1]) := by
        apply CartesianMonoidalCategory.hom_ext
        · apply NatTrans.ext; funext ⟨⟨d⟩⟩; apply ConcreteCategory.hom_ext; rintro ⟨x, y⟩
          apply stdSimplex.ext; intro k
          change (SimplexCategory.δ (0 : Fin 3)).toOrderHom
            ((SimplexCategory.δ (0 : Fin 2)).toOrderHom (x.down.toOrderHom k)) = 2
          have hx : x.down.toOrderHom k = 0 := Fin.eq_zero _
          rw [hx]; rfl
        · apply NatTrans.ext; funext ⟨⟨d⟩⟩; apply ConcreteCategory.hom_ext; rintro ⟨x, y⟩
          rfl
      rw [← Category.assoc, hmap]; simp only [Category.assoc]
    have h2 : (β_ (Δ[0] : SSet.{u + 2}) (Δ[1] : SSet.{u + 2})).hom ≫
        uncurry (stdSimplex.δ (1 : Fin 2) ≫ G) =
        snd (Δ[0] : SSet.{u + 2}) Δ[1] ≫ squareLeftEdge σ := by
      rw [← horizontalArrowDiagram_comp, uncurry_horizontalArrowDiagram]
      dsimp only [squareLeftEdge]
      have hmap : (stdSimplex.δ (1 : Fin 2) ▷ (Δ[1] : SSet.{u + 2})) =
          snd (Δ[0] : SSet.{u + 2}) Δ[1] ≫ leftCylinderEndpoint 0 Δ[1] := by
        apply CartesianMonoidalCategory.hom_ext
        · apply NatTrans.ext; funext ⟨⟨d⟩⟩; apply ConcreteCategory.hom_ext; rintro ⟨x, y⟩
          apply stdSimplex.ext; intro k
          change (SimplexCategory.δ (1 : Fin 2)).toOrderHom (x.down.toOrderHom k) = 0
          have hx : x.down.toOrderHom k = 0 := Fin.eq_zero _
          rw [hx]; rfl
        · apply NatTrans.ext; funext ⟨⟨d⟩⟩; apply ConcreteCategory.hom_ext; rintro ⟨x, y⟩
          rfl
      rw [← Category.assoc, hmap, Category.assoc]
    rw [h1, h2, hREdge, hLeft]
  obtain ⟨Q, hQ3, hQ00⟩ := exists_paste_threeSimplex F G hmatch
  let Q' : (Δ[3] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u} :=
    (β_ (Δ[3] : SSet.{u + 2}) (Δ[1] : SSet.{u + 2})).hom ≫ uncurry Q
  have hQ'_horiz : horizontalArrowDiagram Q' = Q := by
    apply uncurry_injective
    apply (cancel_epi (β_ (Δ[3] : SSet.{u + 2}) (Δ[1] : SSet.{u + 2})).hom).1
    exact uncurry_horizontalArrowDiagram Q'
  have hQ'_face : ∀ (k : Fin 4),
      horizontalArrowDiagram ((stdSimplex.δ k ▷ (Δ[1] : SSet.{u + 2})) ≫ Q') =
        stdSimplex.δ k ≫ Q := by
    intro k; rw [horizontalArrowDiagram_comp, hQ'_horiz]
  let R' : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u} :=
    (stdSimplex.δ (2 : Fin 4) ▷ (Δ[1] : SSet.{u + 2})) ≫ Q'
  have hR'_left : leftSquareInclusion ≫ R' = leftSquareInclusion ≫ R := by
    have he : horizontalArrowDiagram (leftSquareInclusion ≫ R') =
        horizontalArrowDiagram (leftSquareInclusion ≫ R) := by
      change horizontalArrowDiagram ((stdSimplex.δ (2 : Fin 3) ▷ Δ[1]) ≫ R') =
        horizontalArrowDiagram ((stdSimplex.δ (2 : Fin 3) ▷ Δ[1]) ≫ R)
      rw [horizontalArrowDiagram_comp, hQ'_face 2, horizontalArrowDiagram_comp]
      have hδ : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (2 : Fin 4) =
          stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (3 : Fin 4) := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k <;> rfl
      rw [← Category.assoc, hδ, Category.assoc, hQ3]
    rw [← uncurry_horizontalArrowDiagram (leftSquareInclusion ≫ R'), he,
      uncurry_horizontalArrowDiagram]
  let face0 : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u} :=
    (stdSimplex.δ (0 : Fin 4) ▷ (Δ[1] : SSet.{u + 2})) ≫ Q'
  have hface0_left : leftSquareInclusion ≫ face0 = rightSquareInclusion ≫ R := by
    have he : horizontalArrowDiagram (leftSquareInclusion ≫ face0) =
        horizontalArrowDiagram (rightSquareInclusion ≫ R) := by
      change horizontalArrowDiagram ((stdSimplex.δ (2 : Fin 3) ▷ Δ[1]) ≫ face0) =
        horizontalArrowDiagram ((stdSimplex.δ (0 : Fin 3) ▷ Δ[1]) ≫ R)
      rw [horizontalArrowDiagram_comp, hQ'_face 0, horizontalArrowDiagram_comp]
      have hδ : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) =
          stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (3 : Fin 4) := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k <;> rfl
      rw [← Category.assoc, hδ, Category.assoc, hQ3]
    rw [← uncurry_horizontalArrowDiagram (leftSquareInclusion ≫ face0), he,
      uncurry_horizontalArrowDiagram]
  have hface0_right : rightSquareInclusion ≫ face0 = σ := by
    have he : horizontalArrowDiagram (rightSquareInclusion ≫ face0) =
        horizontalArrowDiagram σ := by
      change horizontalArrowDiagram ((stdSimplex.δ (0 : Fin 3) ▷ Δ[1]) ≫ face0) = G
      rw [horizontalArrowDiagram_comp, hQ'_face 0, hQ00]
    rw [← uncurry_horizontalArrowDiagram (rightSquareInclusion ≫ face0), he,
      uncurry_horizontalArrowDiagram]
  have hR'_right : rightSquareInclusion ≫ R' = outerSquareInclusion ≫ face0 := by
    have he : horizontalArrowDiagram (rightSquareInclusion ≫ R') =
        horizontalArrowDiagram (outerSquareInclusion ≫ face0) := by
      change horizontalArrowDiagram ((stdSimplex.δ (0 : Fin 3) ▷ Δ[1]) ≫ R') =
        horizontalArrowDiagram ((stdSimplex.δ (1 : Fin 3) ▷ Δ[1]) ≫ face0)
      rw [horizontalArrowDiagram_comp, hQ'_face 2, horizontalArrowDiagram_comp, hQ'_face 0]
      have hδ : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (2 : Fin 4) =
          stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k <;> rfl
      rw [← Category.assoc, ← Category.assoc, hδ]
    rw [← uncurry_horizontalArrowDiagram (rightSquareInclusion ≫ R'), he,
      uncurry_horizontalArrowDiagram]
  have hR'_cart : IsCartesianRectangle R' := by
    refine ⟨hR'_left.symm ▸ hRL, ?_⟩
    rw [hR'_right]
    exact (isPullbackSquare_left_iff_outer_of_right face0 (hface0_right.symm ▸ hσ)).1
      (hface0_left.symm ▸ hRR)
  have hR'_edge : rectangleRightEdge R' = geometricMorphismEdge p := by
    rw [rectangleRightEdge, hR'_right, ← hRight]
    have hside : squareRightEdge (outerSquareInclusion ≫ face0) =
        squareRightEdge (rightSquareInclusion ≫ face0) := by
      have hmap : leftCylinderEndpoint 1 (Δ[1] : SSet.{u + 2}) ≫ outerSquareInclusion =
          leftCylinderEndpoint 1 Δ[1] ≫ rightSquareInclusion := by
        dsimp only [outerSquareInclusion, rightSquareInclusion]
        apply CartesianMonoidalCategory.hom_ext <;> apply SSet.yonedaEquiv.injective <;>
          apply stdSimplex.ext <;> intro i <;> fin_cases i <;> rfl
      calc squareRightEdge (outerSquareInclusion ≫ face0)
          = (leftCylinderEndpoint 1 Δ[1] ≫ outerSquareInclusion) ≫ face0 :=
            (Category.assoc _ _ _).symm
        _ = (leftCylinderEndpoint 1 Δ[1] ≫ rightSquareInclusion) ≫ face0 := by rw [hmap]
        _ = squareRightEdge (rightSquareInclusion ≫ face0) := Category.assoc _ _ _
    rw [hside, hface0_right]
  have hres := hp R' hR'_cart hR'_edge
  rwa [hR'_left] at hres

/-- **HTT Proposition 7.3.1.6(2).** Properness of a geometric morphism depends only on its
homotopy class. -/
theorem isProperGeometricMorphism_iff_of_areHomotopic {X Y : SSet.{u + 1}}
    {p p' : GeometricMorphism.{u, u + 1} X Y}
    (H : AreHomotopic p.pushforward p'.pushforward) :
    IsProperGeometricMorphism p ↔ IsProperGeometricMorphism p' := by
  have hdir : ∀ {a b : GeometricMorphism.{u, u + 1} X Y},
      AreHomotopic a.pushforward b.pushforward →
      IsProperGeometricMorphism a → IsProperGeometricMorphism b := by
    intro a b hab ha
    obtain ⟨σ, hTop, hBot, hLeft, hRight⟩ := exists_toposSquare_of_areHomotopic
      (identityGeometricMorphism a.sourceTopos) b a (identityGeometricMorphism a.targetTopos)
      (by simpa [identityGeometricMorphism] using hab)
    have hTopEq : SSet.categoricalEquivalences (squareTop σ) := by
      have h1 : IsIso (homMk (Edge.mk' (SSet.yonedaEquiv (squareTopEdge σ)))) := by
        rw [hTop, isIso_homMk_rTop_iff]
        have hsub : (SSet.yonedaEquiv (geometricMorphismEdge (identityGeometricMorphism a.sourceTopos))).1 =
            SSet.yonedaEquiv (geometricMorphismEdge (identityGeometricMorphism a.sourceTopos) ≫ rTop.ι) := by
          rw [SSet.yonedaEquiv_comp]; rfl
        rw [hsub, geometricMorphismEdge_ι, identityGeometricMorphism_pushforward]
        obtain ⟨h₁, h₀, heq⟩ := coherentEdgeOfSimplex_symm
          (C := toSmallQuasicategory a.sourceTopos)
          (D := toSmallQuasicategory a.sourceTopos) (𝟙 X)
        rw [heq]
        exact SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
          (SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.id_mem X)
            (SSet.categoricalEquivalences.of_isIso _))
      have hsub : (SSet.yonedaEquiv (squareTopEdge σ)).1 =
          SSet.yonedaEquiv (squareTopEdge σ ≫ rTop.ι) := by
        rw [SSet.yonedaEquiv_comp]; rfl
      have heq := (isIso_homMk_rTop_iff _).1 h1
      rw [hsub] at heq
      exact SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
        (SSet.categoricalEquivalences.comp_mem _ _ heq (SSet.categoricalEquivalences.of_isIso _))
    have hBotEq : SSet.categoricalEquivalences (squareBottom σ) := by
      have h1 : IsIso (homMk (Edge.mk' (SSet.yonedaEquiv (squareBottomEdge σ)))) := by
        rw [hBot, isIso_homMk_rTop_iff]
        have hsub : (SSet.yonedaEquiv (geometricMorphismEdge (identityGeometricMorphism a.targetTopos))).1 =
            SSet.yonedaEquiv (geometricMorphismEdge (identityGeometricMorphism a.targetTopos) ≫ rTop.ι) := by
          rw [SSet.yonedaEquiv_comp]; rfl
        rw [hsub, geometricMorphismEdge_ι, identityGeometricMorphism_pushforward]
        obtain ⟨h₁, h₀, heq⟩ := coherentEdgeOfSimplex_symm
          (C := toSmallQuasicategory a.targetTopos)
          (D := toSmallQuasicategory a.targetTopos) (𝟙 Y)
        rw [heq]
        exact SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
          (SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.id_mem Y)
            (SSet.categoricalEquivalences.of_isIso _))
      have hsub : (SSet.yonedaEquiv (squareBottomEdge σ)).1 =
          SSet.yonedaEquiv (squareBottomEdge σ ≫ rTop.ι) := by
        rw [SSet.yonedaEquiv_comp]; rfl
      have heq := (isIso_homMk_rTop_iff _).1 h1
      rw [hsub] at heq
      exact SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
        (SSet.categoricalEquivalences.comp_mem _ _ heq (SSet.categoricalEquivalences.of_isIso _))
    exact isProperGeometricMorphism_of_isPullbackSquare σ
      (isPullbackSquare_of_isEquivalence_horizontal σ hTopEq hBotEq) hLeft hRight ha
  exact ⟨hdir H, hdir H.symm⟩

end

end HigherToposTheory.ProperGeometricMorphisms
