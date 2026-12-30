module

public import HigherToposTheory.Chapter7.IntrinsicToposShape
public import HigherToposTheory.Chapter7.ToposShape.ShapeFunctorRTop
public import HigherToposTheory.Chapter7.ToposShape.TrivialShape
import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import HigherToposTheory.Chapter6.LeftExactInfinityCategories
import HigherToposTheory.Chapter6.ProductInfinityTopos

/-!
# Unconditional homotopy shape functor, choice-free shape equivalences, and variance guard

Completes every assertion of [HTT Remark 7.1.6.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=732)
(April 9, 2017, printed p. 714; paired with `source:erratum` Hub `#3657`), combining
`ToposShape.shapeFunctorRTop` (`HigherToposTheory.Chapter7.ToposShape.ShapeFunctorRTop`) with
finality of `spaces` in `rTop` (`HigherToposTheory.Chapter6.FinalInfinityTopos`, HTT Proposition
6.3.4.1).

## Main results

1. **Action of `shapeFunctorRTop` on arbitrary geometric morphisms**:
   * `geometricMorphismRTopEdge p`: packages `ProperGeometricMorphisms.geometricMorphismEdge p`
     as an edge `Edge (toposVertex p.sourceTopos) (toposVertex p.targetTopos)` in `rTop.{u}`, with
     homotopy-class characterization (`homMk_geometricMorphismRTopEdge_eq_iff_pushforward`,
     `homMk_geometricMorphismRTopEdge_eq_iff_inverseImage`), identity law
     (`homMk_geometricMorphismRTopEdge_identityMorphism`), and composition law
     (`homMk_geometricMorphismRTopEdge_comp`).
   * `canonicalToSpaces hX` (a chosen witness matching `shapeFunctorRTop`'s internal
     `overSpacesMorphism` choice on the nose via `toposShape_overSpacesMorphism_toposVertex`),
     `shapeFunctorRTopObjIso q`, and `shapeFunctorRTopObjIsoIntrinsic hX`: comparison isomorphisms
     `shapeFunctorRTop.obj (HomotopyCategory.mk (toposVertex q.sourceTopos)) ≅
     HomotopyCategory.mk (toposShape q)` and
     `shapeFunctorRTop.obj (HomotopyCategory.mk (toposVertex hX)) ≅
     HomotopyCategory.mk hX.intrinsicShape` compatible with `ToposShape.shapeIso`
     (`shapeFunctorRTopObjIso_trans_shapeIso`) and `IsInfinityTopos.intrinsicShapeIso`
     (`shapeFunctorRTopObjIsoIntrinsic_trans_intrinsicShapeIso`), identifying
     `shapeFunctorRTop.map (HomotopyCategory.homMk (geometricMorphismRTopEdge p))` with
     `ToposShape.shapeMap p qX qY` (`shapeFunctorRTop_map_geometricMorphismRTopEdge`), with
     `ToposShape.intrinsicShapeMap p.sourceTopos p.targetTopos p`
     (`shapeFunctorRTop_map_geometricMorphismRTopEdge_comp_objIso_intrinsic`,
     `shapeFunctorRTop_map_geometricMorphismRTopEdge_eq_intrinsicShapeMap`,
     `intrinsicShapeMap_eq_shapeFunctorRTop_map`), and with the adjunction-unit transformation
     `q_* q^* ⟶ q_* p_* p^* q^*` when `qY = p.comp qX`
     (`shapeFunctorRTop_map_geometricMorphismRTopEdge_eq_unit`).

2. **Shape equivalences independent of an auxiliary morphism to `spaces` (`IsRTopShapeEquivalence`)**:
   * `IsRTopShapeEquivalence p`: invertibility of
     `shapeFunctorRTop.map (HomotopyCategory.homMk (geometricMorphismRTopEdge p))` in `hPro(𝒮)`,
     with no auxiliary morphism to `spaces` in its signature, proved equivalent to the existing
     intrinsic predicate `ToposShape.IsIntrinsicShapeEquivalence p`
     (`isRTopShapeEquivalence_iff_isIntrinsicShapeEquivalence`).
   * `isRTopShapeEquivalence_tfae`, `isRTopShapeEquivalence_tfae_six`, and companion `iff`s:
     equivalence with `ToposShape.IsIntrinsicShapeEquivalence p`, with universal and existential
     `ToposShape.IsShapeEquivalence p q`, with universal invertibility of `ToposShape.shapeMap`,
     and with edge invertibility under `shapeFunctorRTop`
     (`isIso_shapeFunctorRTop_map_homMk_iff_isRTopShapeEquivalence`).
   * Closure and invariance: compatibility wrappers derived from the existing
     `ToposShape.IsShapeEquivalence` and `ToposShape.IsIntrinsicShapeEquivalence` APIs for identity
     (`isRTopShapeEquivalence_identityMorphism`), composition (`IsRTopShapeEquivalence.comp`),
     homotopy invariance (`isRTopShapeEquivalence_congr`,
     `isRTopShapeEquivalence_congr_inverseImage`), fully faithful inverse images
     (`isRTopShapeEquivalence_of_isFullyFaithful`), categorical equivalences
     (`isRTopShapeEquivalence_of_categoricalEquivalences`,
     `isRTopShapeEquivalence_of_categoricalEquivalences_inverseImage`), and trivial-shape
     characterization (`isRTopShapeEquivalence_to_spaces_iff_hasTrivialShape`,
     `isRTopShapeEquivalence_hasTrivialShape_iff`), together with left/right 2-out-of-3
     cancellation (`isRTopShapeEquivalence_comp_iff_of_left`,
     `isRTopShapeEquivalence_comp_iff_of_right`).

3. **`Pro(𝒮)` variance guard (Hub `#3657`)**:
   * Because `Pro(𝒮)` is a full subcategory of `Fun(𝒮, 𝒮)ᵒᵖ` (HTT Definition 7.1.6.1), the
     unit-induced natural transformation `q_* q^* ⟶ (q ∘ p)_* (q ∘ p)^*` in `Fun(𝒮, 𝒮)` defines a
     covariant morphism `Sh(Y) ⟶ Sh(X)` in `Pro(𝒮)` (matching `Sh : hRTop ⥤ hPro(𝒮)` and the
     shape-equivalence clause at the end of HTT Remark 7.1.6.5), rather than the intermediate
     printed `Sh(X) ⟶ Sh(Y)`.
   * For the degenerate point ∞-topos `Δ[0]` and `degeneratePointMorphism : Δ[0] ⟶ spaces.{u}`,
     the covariant hom-set `Sh(Δ[0]) ⟶ Sh(spaces)` is inhabited
     (`nonempty_covariant_degeneratePoint_toposShape_hom`,
     `nonempty_covariant_degeneratePoint_shapeFunctorRTop_hom`), whereas the reversed hom-set
     `Sh(spaces) ⟶ Sh(Δ[0])` is strictly empty
     (`isEmpty_contravariant_degeneratePoint_toposShape_hom`,
     `isEmpty_contravariant_degeneratePoint_shapeFunctorRTop_hom`).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory.ProperGeometricMorphisms
open scoped Simplicial

universe u

namespace HigherToposTheory.ShapeFunctorRemark

noncomputable section

/-! ### Section 1: Edges of `rTop` from geometric morphisms and homotopy classes -/

private theorem rTop_δ_geometricMorphismEdge_src {Y X : SSet.{u + 1}}
    (p : GeometricMorphism.{u, u + 1} Y X) :
    (rTop.{u} : SSet.{u + 2}).δ 1 (SSet.yonedaEquiv (geometricMorphismEdge p)) =
      toposVertex p.sourceTopos := by
  obtain ⟨h₁, -, -⟩ := edgeFunctor_geometricMorphismEdge p
  apply Subtype.ext
  apply catInfinity.vertexEquiv.{u + 1}.injective
  have hsub : ((rTop.{u} : SSet.{u + 2}).δ 1 (SSet.yonedaEquiv (geometricMorphismEdge p))).1 =
      (largeCatInfinity.{u}).δ 1 (SSet.yonedaEquiv (geometricMorphismEdge p ≫ rTop.{u}.ι)) := by
    rw [SSet.yonedaEquiv_comp]
    rfl
  rw [hsub, h₁]
  exact (Equiv.apply_symm_apply catInfinity.vertexEquiv.{u + 1}
    (toSmallQuasicategory p.sourceTopos)).symm

private theorem rTop_δ_geometricMorphismEdge_tgt {Y X : SSet.{u + 1}}
    (p : GeometricMorphism.{u, u + 1} Y X) :
    (rTop.{u} : SSet.{u + 2}).δ 0 (SSet.yonedaEquiv (geometricMorphismEdge p)) =
      toposVertex p.targetTopos := by
  obtain ⟨-, h₀, -⟩ := edgeFunctor_geometricMorphismEdge p
  apply Subtype.ext
  apply catInfinity.vertexEquiv.{u + 1}.injective
  have hsub : ((rTop.{u} : SSet.{u + 2}).δ 0 (SSet.yonedaEquiv (geometricMorphismEdge p))).1 =
      (largeCatInfinity.{u}).δ 0 (SSet.yonedaEquiv (geometricMorphismEdge p ≫ rTop.{u}.ι)) := by
    rw [SSet.yonedaEquiv_comp]
    rfl
  rw [hsub, h₀]
  exact (Equiv.apply_symm_apply catInfinity.vertexEquiv.{u + 1}
    (toSmallQuasicategory p.targetTopos)).symm

/-- The canonical edge in `rTop.{u}` associated to a geometric morphism `p : Y ⟶ X`, built from
`ProperGeometricMorphisms.geometricMorphismEdge p`. -/
@[expose] def geometricMorphismRTopEdge {Y X : SSet.{u + 1}}
    (p : GeometricMorphism.{u, u + 1} Y X) :
    Edge (toposVertex p.sourceTopos) (toposVertex p.targetTopos) :=
  Edge.mk (SSet.yonedaEquiv (geometricMorphismEdge p))
    (by exact rTop_δ_geometricMorphismEdge_src p)
    (by exact rTop_δ_geometricMorphismEdge_tgt p)

/-- The underlying 1-simplex of `geometricMorphismRTopEdge p` is
`SSet.yonedaEquiv (geometricMorphismEdge p)`. -/
@[simp]
theorem geometricMorphismRTopEdge_edge {Y X : SSet.{u + 1}}
    (p : GeometricMorphism.{u, u + 1} Y X) :
    (geometricMorphismRTopEdge p).edge = SSet.yonedaEquiv (geometricMorphismEdge p) :=
  rfl

/-- Applying `SSet.yonedaEquiv.symm` to `(geometricMorphismRTopEdge p).edge` recovers
`geometricMorphismEdge p`. -/
@[simp]
theorem yonedaEquiv_symm_geometricMorphismRTopEdge_edge {Y X : SSet.{u + 1}}
    (p : GeometricMorphism.{u, u + 1} Y X) :
    SSet.yonedaEquiv.symm (geometricMorphismRTopEdge p).edge = geometricMorphismEdge p :=
  Equiv.symm_apply_apply SSet.yonedaEquiv (geometricMorphismEdge p)

/-- The functor `edgePushforward (geometricMorphismRTopEdge p)` agrees with `p.pushforward` up to
the canonical `vertexCarrier_toposVertex_eq` identifications at source and target. -/
theorem edgePushforward_geometricMorphismRTopEdge {Y X : SSet.{u + 1}}
    (p : GeometricMorphism.{u, u + 1} Y X) :
    ToposShape.edgePushforward (geometricMorphismRTopEdge p) =
      eqToHom (ToposShape.vertexCarrier_toposVertex_eq p.sourceTopos) ≫
        p.pushforward ≫
        eqToHom (ToposShape.vertexCarrier_toposVertex_eq p.targetTopos).symm := by
  obtain ⟨h₁, h₀, heq⟩ := edgeFunctor_geometricMorphismEdge p
  dsimp only [ToposShape.edgePushforward, geometricMorphismRTopEdge]
  have hsub : (SSet.yonedaEquiv (geometricMorphismEdge p)).1 =
      SSet.yonedaEquiv (geometricMorphismEdge p ≫ rTop.{u}.ι) := by
    rw [SSet.yonedaEquiv_comp]
    rfl
  have hgen : ∀ (s : (largeCatInfinity.{u}) _⦋1⦌)
      (hs₁ : vertexCarrier (toposVertex p.sourceTopos).1 =
        vertexCarrier ((largeCatInfinity.{u}).δ 1 s))
      (hs₀ : vertexCarrier ((largeCatInfinity.{u}).δ 0 s) =
        vertexCarrier (toposVertex p.targetTopos).1)
      (ha₁ : vertexCarrier ((largeCatInfinity.{u}).δ 1 s) = Y)
      (ha₀ : vertexCarrier ((largeCatInfinity.{u}).δ 0 s) = X),
      edgeFunctor s = eqToHom ha₁ ≫ p.pushforward ≫ eqToHom ha₀.symm →
      eqToHom hs₁ ≫ edgeFunctor s ≫ eqToHom hs₀ =
        eqToHom (ToposShape.vertexCarrier_toposVertex_eq p.sourceTopos) ≫
          p.pushforward ≫
          eqToHom (ToposShape.vertexCarrier_toposVertex_eq p.targetTopos).symm := by
    intro s hs₁ hs₀ ha₁ ha₀ hfun
    rw [hfun]
    simp [Category.assoc]
  exact hgen (SSet.yonedaEquiv (geometricMorphismEdge p)).1 _ _
    (hsub ▸ congrArg Subtype.val h₁) (hsub ▸ congrArg Subtype.val h₀)
    (by cases hsub; exact heq)

private theorem edgePushforward_eq_catInfinity_edgeFunctor
    {x y : (rTop.{u} : SSet.{u + 2}) _⦋0⦌} (e : Edge x y) :
    ToposShape.edgePushforward e =
      LeftExactInfinityCategories.edgeFunctor (e.map rTop.{u}.ι) := by
  rcases e with ⟨s, rfl, rfl⟩
  change eqToHom rfl ≫ edgeFunctor s.1 ≫ eqToHom rfl =
    catInfinity.edgeEquiv.{u + 1} _ _ _
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

private theorem mem_rTop_twoSimplex_of_faces
    (σ : (largeCatInfinity.{u}) _⦋2⦌)
    (hd2 : (largeCatInfinity.{u}).δ 2 σ ∈ rTop.{u}.obj (op ⦋1⦌))
    (hd0 : (largeCatInfinity.{u}).δ 0 σ ∈ rTop.{u}.obj (op ⦋1⦌))
    (hd1 : (largeCatInfinity.{u}).δ 1 σ ∈ rTop.{u}.obj (op ⦋1⦌)) :
    σ ∈ rTop.{u}.obj (op ⦋2⦌) := by
  have hcomp {a b c : SimplexCategory} (f : a ⟶ b) (g : b ⟶ c)
      (z : (largeCatInfinity.{u}).obj (op c)) :
      (largeCatInfinity.{u}).map f.op ((largeCatInfinity.{u}).map g.op z) =
        (largeCatInfinity.{u}).map (f ≫ g).op z := by
    rw [← ConcreteCategory.comp_apply, ← (largeCatInfinity.{u}).map_comp, ← op_comp]
  have hid {a : SimplexCategory} (z : (largeCatInfinity.{u}).obj (op a)) :
      (largeCatInfinity.{u}).map (𝟙 a).op z = z := by
    rw [op_id, (largeCatInfinity.{u}).map_id]; rfl
  have hvert : ∀ k : Fin 3, IsInfinityTopos.{u, u + 1}
      (vertexCarrier ((largeCatInfinity.{u}).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ k).op σ)) := by
    intro k
    fin_cases k
    · have hc : SimplexCategory.const ⦋0⦌ ⦋2⦌ (0 : Fin 3) =
          SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ SimplexCategory.δ (2 : Fin 3) := by
        ext t; fin_cases t; rfl
      change IsInfinityTopos.{u, u + 1}
        (vertexCarrier ((largeCatInfinity.{u}).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ (0 : Fin 3)).op σ))
      rw [hc, ← hcomp]
      exact hd2.1 0
    · have hc : SimplexCategory.const ⦋0⦌ ⦋2⦌ (1 : Fin 3) =
          SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 ≫ SimplexCategory.δ (2 : Fin 3) := by
        ext t; fin_cases t; rfl
      change IsInfinityTopos.{u, u + 1}
        (vertexCarrier ((largeCatInfinity.{u}).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ (1 : Fin 3)).op σ))
      rw [hc, ← hcomp]
      exact hd2.1 1
    · have hc : SimplexCategory.const ⦋0⦌ ⦋2⦌ (2 : Fin 3) =
          SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 ≫ SimplexCategory.δ (0 : Fin 3) := by
        ext t; fin_cases t; rfl
      change IsInfinityTopos.{u, u + 1}
        (vertexCarrier ((largeCatInfinity.{u}).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ (2 : Fin 3)).op σ))
      rw [hc, ← hcomp]
      exact hd0.1 1
  refine ⟨hvert, fun α ↦ ?_⟩
  by_cases hdeg : α.toOrderHom 0 = α.toOrderHom 1
  · have hfac : α = SimplexCategory.σ (0 : Fin 1) ≫
        SimplexCategory.const ⦋0⦌ ⦋2⦌ (α.toOrderHom 0) := by
      ext t; fin_cases t
      · rfl
      · exact congrArg Fin.val hdeg.symm
    rw [hfac, ← hcomp]
    let v : (rTop.{u} : SSet.{u + 2}) _⦋0⦌ :=
      ⟨(largeCatInfinity.{u}).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ (α.toOrderHom 0)).op σ,
        (mem_rTop_vertex_iff _).2 (hvert (α.toOrderHom 0))⟩
    exact isGeometricMorphismEdge_of_mem_rTop ((rTop.{u} : SSet.{u + 2}).σ 0 v)
  · have hlt : α.toOrderHom 0 < α.toOrderHom 1 :=
      lt_of_le_of_ne (α.toOrderHom.monotone (by decide)) hdeg
    have hcases : α = SimplexCategory.δ (2 : Fin 3) ∨
        α = SimplexCategory.δ (0 : Fin 3) ∨ α = SimplexCategory.δ (1 : Fin 3) := by
      generalize ha : α.toOrderHom 0 = a at hlt
      generalize hb : α.toOrderHom 1 = b at hlt
      fin_cases a <;> fin_cases b <;> simp_all
      · left; ext t; fin_cases t; exact congrArg Fin.val ha; exact congrArg Fin.val hb
      · right; right; ext t; fin_cases t; exact congrArg Fin.val ha; exact congrArg Fin.val hb
      · right; left; ext t; fin_cases t; exact congrArg Fin.val ha; exact congrArg Fin.val hb
    rcases hcases with rfl | rfl | rfl
    · have := hd2.2 (𝟙 ⦋1⦌); rwa [hid] at this
    · have := hd0.2 (𝟙 ⦋1⦌); rwa [hid] at this
    · have := hd1.2 (𝟙 ⦋1⦌); rwa [hid] at this

/-- Parallel edges of `rTop.{u}` determine the same morphism in `rTop.{u}.HomotopyCategory` if and
only if their underlying pushforward functors are homotopic. -/
theorem homMk_eq_iff_areHomotopic_edgePushforward
    {x y : (rTop.{u} : SSet.{u + 2}) _⦋0⦌} (e₁ e₂ : Edge x y) :
    HomotopyCategory.homMk e₁ = HomotopyCategory.homMk e₂ ↔
      AreHomotopic (ToposShape.edgePushforward e₁) (ToposShape.edgePushforward e₂) := by
  rw [edgePushforward_eq_catInfinity_edgeFunctor e₁,
    edgePushforward_eq_catInfinity_edgeFunctor e₂]
  refine Iff.trans ?_
    (LeftExactInfinityCategories.homMk_eq_iff_areHomotopic_edgeFunctor
      (e₁.map rTop.{u}.ι) (e₂.map rTop.{u}.ι))
  constructor
  · intro h
    have hmap := congrArg (mapHomotopyCategory rTop.{u}.ι).map h
    rwa [mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk] at hmap
  · intro h
    have hquot : (homotopyCategoryIsoEdgeHomotopyCategory (largeCatInfinity.{u})).hom.toFunctor.map
        (HomotopyCategory.homMk (e₁.map rTop.{u}.ι)) =
      (homotopyCategoryIsoEdgeHomotopyCategory (largeCatInfinity.{u})).hom.toFunctor.map
        (HomotopyCategory.homMk (e₂.map rTop.{u}.ι)) :=
      congrArg (homotopyCategoryIsoEdgeHomotopyCategory (largeCatInfinity.{u})).hom.toFunctor.map h
    rw [homotopyCategoryIsoEdgeHomotopyCategory_hom_map,
      homotopyCategoryIsoEdgeHomotopyCategory_hom_map] at hquot
    obtain ⟨t⟩ : TargetHomotopic (e₁.map rTop.{u}.ι) (e₂.map rTop.{u}.ι) := Quotient.exact hquot
    have hmem : t.simplex ∈ rTop.{u}.obj (op ⦋2⦌) :=
      mem_rTop_twoSimplex_of_faces t.simplex
        (t.d₂.symm ▸ e₁.edge.2)
        (t.d₀.symm ▸ ((Edge.id y).edge.2))
        (t.d₁.symm ▸ e₂.edge.2)
    have ht : Edge.CompStruct e₁ (Edge.id y) e₂ :=
      Edge.CompStruct.mk ⟨t.simplex, hmem⟩
        (Subtype.ext t.d₂) (Subtype.ext t.d₀) (Subtype.ext t.d₁)
    rw [← HomotopyCategory.homMk_comp_homMk ht, HomotopyCategory.homMk_id, Category.comp_id]

private theorem areHomotopic_conj_eqToHom {Y' Y X' X : SSet.{u + 1}}
    [X.Quasicategory] [X'.Quasicategory]
    (hY : Y' = Y) (hX : X' = X) (f g : Y ⟶ X) :
    AreHomotopic (eqToHom hY ≫ f ≫ eqToHom hX.symm)
        (eqToHom hY ≫ g ≫ eqToHom hX.symm) ↔
      AreHomotopic f g := by
  subst hY hX
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Two geometric morphisms `p₁, p₂ : Y ⟶ X` determine the same morphism in
`rTop.{u}.HomotopyCategory` if and only if their pushforwards are homotopic. -/
theorem homMk_geometricMorphismRTopEdge_eq_iff_pushforward {Y X : SSet.{u + 1}}
    (p₁ p₂ : GeometricMorphism.{u, u + 1} Y X) :
    HomotopyCategory.homMk (geometricMorphismRTopEdge p₁) =
        HomotopyCategory.homMk (geometricMorphismRTopEdge p₂) ↔
      AreHomotopic p₁.pushforward p₂.pushforward := by
  have : X.Quasicategory := quasicategory_of_isInfinityTopos p₁.targetTopos
  rw [homMk_eq_iff_areHomotopic_edgePushforward,
    edgePushforward_geometricMorphismRTopEdge,
    edgePushforward_geometricMorphismRTopEdge]
  exact areHomotopic_conj_eqToHom
    (ToposShape.vertexCarrier_toposVertex_eq p₁.sourceTopos)
    (ToposShape.vertexCarrier_toposVertex_eq p₁.targetTopos)
    p₁.pushforward p₂.pushforward

/-- Two geometric morphisms `p₁, p₂ : Y ⟶ X` determine the same morphism in
`rTop.{u}.HomotopyCategory` if and only if their inverse images are homotopic. -/
theorem homMk_geometricMorphismRTopEdge_eq_iff_inverseImage {Y X : SSet.{u + 1}}
    (p₁ p₂ : GeometricMorphism.{u, u + 1} Y X) :
    HomotopyCategory.homMk (geometricMorphismRTopEdge p₁) =
        HomotopyCategory.homMk (geometricMorphismRTopEdge p₂) ↔
      AreHomotopic p₁.inverseImage p₂.inverseImage :=
  (homMk_geometricMorphismRTopEdge_eq_iff_pushforward p₁ p₂).trans
    (p₁.areHomotopic_pushforward_iff_inverseImage p₂)

/-- The identity geometric morphism `ToposShape.identityMorphism hX` maps to the identity morphism
in `rTop.{u}.HomotopyCategory`. -/
theorem homMk_geometricMorphismRTopEdge_identityMorphism {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) :
    HomotopyCategory.homMk (geometricMorphismRTopEdge (ToposShape.identityMorphism hX)) =
      𝟙 (HomotopyCategory.mk (toposVertex hX)) := by
  have : X.Quasicategory := quasicategory_of_isInfinityTopos hX
  rw [← HomotopyCategory.homMk_id (toposVertex hX), homMk_eq_iff_areHomotopic_edgePushforward,
    edgePushforward_geometricMorphismRTopEdge, ToposShape.edgePushforward_id]
  change AreHomotopic
    (eqToHom (ToposShape.vertexCarrier_toposVertex_eq hX) ≫ 𝟙 X ≫
      eqToHom (ToposShape.vertexCarrier_toposVertex_eq hX).symm)
    (𝟙 _)
  simp only [Category.id_comp, eqToHom_trans, eqToHom_refl]
  exact .refl _

/-- `geometricMorphismRTopEdge` is functorial on `rTop.{u}.HomotopyCategory`: a composite geometric
morphism `p'.comp p` maps to the composite of the homotopy classes of `p'` and `p`. -/
theorem homMk_geometricMorphismRTopEdge_comp {Z Y X : SSet.{u + 1}}
    (p' : GeometricMorphism.{u, u + 1} Z Y) (p : GeometricMorphism.{u, u + 1} Y X) :
    HomotopyCategory.homMk (geometricMorphismRTopEdge (p'.comp p)) =
      HomotopyCategory.homMk (geometricMorphismRTopEdge p') ≫
        HomotopyCategory.homMk (geometricMorphismRTopEdge p) := by
  obtain ⟨e₀₂, he₀₂⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom
    (HomotopyCategory.homMk (geometricMorphismRTopEdge p') ≫
      HomotopyCategory.homMk (geometricMorphismRTopEdge p))
  rw [← he₀₂]
  refine (homMk_eq_iff_areHomotopic_edgePushforward
    (geometricMorphismRTopEdge (p'.comp p)) e₀₂).2 ?_
  have : X.Quasicategory := quasicategory_of_isInfinityTopos p.targetTopos
  let faces : ∀ j : Fin 3, j ≠ (1 : Fin 3) → ((Δ[1] : SSet.{u + 2}) ⟶ rTop.{u}) :=
    fun j _ ↦ if j = 0 then geometricMorphismEdge p else geometricMorphismEdge p'
  have hcompat : horn.IsCompatible faces := by
    intro i j hi hj hij
    fin_cases i <;> fin_cases j <;> try contradiction
    dsimp [faces]
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp]
    exact (rTop_δ_geometricMorphismEdge_src p).trans
      (rTop_δ_geometricMorphismEdge_tgt p').symm
  obtain ⟨g, hg⟩ := SSet.Quasicategory.hornFilling
    (by decide : (0 : Fin 3) < 1) (by decide : (1 : Fin 3) < Fin.last 2) hcompat.desc
  let τ : (rTop.{u} : SSet.{u + 2}) _⦋2⦌ := SSet.yonedaEquiv g
  have hd2 : (rTop.{u} : SSet.{u + 2}).δ 2 τ = (geometricMorphismRTopEdge p').edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    have h : stdSimplex.δ (2 : Fin 3) ≫ g = geometricMorphismEdge p' := by
      rw [← horn.ι_ι (1 : Fin 3) 2 (by decide), Category.assoc, ← hg]
      exact hcompat.ι_desc 2 (by decide)
    rw [h]
    rfl
  have hd0 : (rTop.{u} : SSet.{u + 2}).δ 0 τ = (geometricMorphismRTopEdge p).edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    have h : stdSimplex.δ (0 : Fin 3) ≫ g = geometricMorphismEdge p := by
      rw [← horn.ι_ι (1 : Fin 3) 0 (by decide), Category.assoc, ← hg]
      exact hcompat.ι_desc 0 (by decide)
    rw [h]
    rfl
  let eLong : Edge (toposVertex (p'.comp p).sourceTopos) (toposVertex (p'.comp p).targetTopos) :=
    Edge.mk ((rTop.{u} : SSet.{u + 2}).δ 1 τ)
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc,
          show (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u + 2}) ⟶ Δ[1]) ≫
              stdSimplex.δ (1 : Fin 3) =
            stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) by
            apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl,
          Category.assoc, stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp, hd2]
        exact (geometricMorphismRTopEdge p').src_eq)
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc,
          show (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u + 2}) ⟶ Δ[1]) ≫
              stdSimplex.δ (1 : Fin 3) =
            stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) by
            apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl,
          Category.assoc, stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp, hd0]
        exact (geometricMorphismRTopEdge p).tgt_eq)
  have hcs : Edge.CompStruct (geometricMorphismRTopEdge p') (geometricMorphismRTopEdge p) eLong :=
    Edge.CompStruct.mk τ hd2 hd0 rfl
  have heLong_eq : HomotopyCategory.homMk eLong = HomotopyCategory.homMk e₀₂ :=
    (HomotopyCategory.homMk_comp_homMk hcs).symm.trans he₀₂.symm
  have hpush_eLong := ToposShape.areHomotopic_edgePushforward_comp hcs
  have hpush_e₀₂ : AreHomotopic (ToposShape.edgePushforward eLong)
      (ToposShape.edgePushforward e₀₂) :=
    (homMk_eq_iff_areHomotopic_edgePushforward eLong e₀₂).1 heLong_eq
  have hcomp_eq : ToposShape.edgePushforward (geometricMorphismRTopEdge (p'.comp p)) =
      ToposShape.edgePushforward (geometricMorphismRTopEdge p') ≫
        ToposShape.edgePushforward (geometricMorphismRTopEdge p) := by
    rw [edgePushforward_geometricMorphismRTopEdge,
      edgePushforward_geometricMorphismRTopEdge,
      edgePushforward_geometricMorphismRTopEdge]
    change eqToHom _ ≫ (p'.pushforward ≫ p.pushforward) ≫ eqToHom _ = _
    simp [Category.assoc]
  rw [hcomp_eq]
  exact hpush_eLong.symm.trans hpush_e₀₂

private theorem isIso_homMk_rTop_edge_aux {x y : (rTop.{u} : SSet.{u + 2}) _⦋0⦌}
    (s : (rTop.{u} : SSet.{u + 2}) _⦋1⦌)
    (hs : (rTop.{u} : SSet.{u + 2}).δ 1 s = x)
    (ht : (rTop.{u} : SSet.{u + 2}).δ 0 s = y) :
    IsIso (HomotopyCategory.homMk (Edge.mk s hs ht)) ↔
      SSet.categoricalEquivalences (ToposShape.edgePushforward (Edge.mk s hs ht)) := by
  subst hs ht
  change IsIso (HomotopyCategory.homMk (Edge.mk' s)) ↔
    SSet.categoricalEquivalences (eqToHom rfl ≫ edgeFunctor s.1 ≫ eqToHom rfl)
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact isIso_homMk_rTop_iff s

private theorem isIso_homMk_rTop_edge_iff {x y : (rTop.{u} : SSet.{u + 2}) _⦋0⦌}
    (e : Edge x y) :
    IsIso (HomotopyCategory.homMk e) ↔
      SSet.categoricalEquivalences (ToposShape.edgePushforward e) := by
  have he : e = Edge.mk e.edge e.src_eq e.tgt_eq := Edge.ext rfl
  rw [he]
  exact isIso_homMk_rTop_edge_aux e.edge e.src_eq e.tgt_eq

private theorem categoricalEquivalences_conj_eqToHom {Y' Y X' X : SSet.{u + 1}}
    (hY : Y' = Y) (hX : X' = X) (f : Y ⟶ X) :
    SSet.categoricalEquivalences (eqToHom hY ≫ f ≫ eqToHom hX.symm) ↔
      SSet.categoricalEquivalences f := by
  subst hY hX
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- The morphism `HomotopyCategory.homMk (geometricMorphismRTopEdge p)` in
`rTop.{u}.HomotopyCategory` is an isomorphism if and only if `p.pushforward` is a categorical
equivalence of ∞-topoi. -/
theorem isIso_homMk_geometricMorphismRTopEdge_iff {Y X : SSet.{u + 1}}
    (p : GeometricMorphism.{u, u + 1} Y X) :
    IsIso (HomotopyCategory.homMk (geometricMorphismRTopEdge p)) ↔
      SSet.categoricalEquivalences p.pushforward := by
  rw [isIso_homMk_rTop_edge_iff, edgePushforward_geometricMorphismRTopEdge]
  exact categoricalEquivalences_conj_eqToHom
    (ToposShape.vertexCarrier_toposVertex_eq p.sourceTopos)
    (ToposShape.vertexCarrier_toposVertex_eq p.targetTopos)
    p.pushforward

/-! ### Section 2: Unconditional action of `shapeFunctorRTop` on geometric morphisms -/

/-- A geometric morphism `X ⟶ spaces.{u}` obtained by transporting
`ToposShape.overSpacesMorphism (toposVertex hX)` along `vertexCarrier_toposVertex_eq hX`.
Like `IsInfinityTopos.toSpacesGeometricMorphism`, this uses an internal choice (via
`overSpacesMorphism` / `Exists.choose`); its purpose is to match `ToposShape.shapeFunctorRTop`'s
internal choice on the nose (`toposShape_overSpacesMorphism_toposVertex`), while the resulting
shape-equivalence predicate `IsRTopShapeEquivalence` is independent of any choice of morphism to
`spaces.{u}`. -/
def canonicalToSpaces {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) :
    GeometricMorphism.{u, u + 1} X spaces.{u} :=
  GeometricMorphism.comp
    { sourceTopos := hX
      targetTopos := isInfinityTopos_of_mem_rTop (toposVertex hX)
      pushforward := eqToHom (ToposShape.vertexCarrier_toposVertex_eq hX).symm
      inverseImage := eqToHom (ToposShape.vertexCarrier_toposVertex_eq hX)
      adjunction := by
        have : X.Quasicategory := quasicategory_of_isInfinityTopos hX
        exact isQuasicategoryLeftAdjoint_of_iso
          (eqToIso (ToposShape.vertexCarrier_toposVertex_eq hX))
      leftExact := by
        have : X.Quasicategory := quasicategory_of_isInfinityTopos hX
        exact isLeftExact_of_isIso (eqToHom (ToposShape.vertexCarrier_toposVertex_eq hX)) }
    (ToposShape.overSpacesMorphism (toposVertex hX))

private theorem proVertex_congr {F G : spaces.{u} ⟶ spaces.{u}} (hFG : F = G)
    (hF : ToposShape.IsProSpace F) (hG : ToposShape.IsProSpace G) :
    ToposShape.proVertex F hF = ToposShape.proVertex G hG := by
  subst hFG
  rfl

/-- The shape pro-space of `overSpacesMorphism (toposVertex hX)` coincides on the nose with the
shape pro-space of `canonicalToSpaces hX`. -/
theorem toposShape_overSpacesMorphism_toposVertex {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) :
    ToposShape.toposShape (ToposShape.overSpacesMorphism (toposVertex hX)) =
      ToposShape.toposShape (canonicalToSpaces hX) := by
  refine proVertex_congr ?_ _ _
  dsimp only [canonicalToSpaces, GeometricMorphism.comp]
  simp

/-- Canonical isomorphism between `shapeFunctorRTop.obj (HomotopyCategory.mk (toposVertex q.sourceTopos))`
and `HomotopyCategory.mk (toposShape q)` for any geometric morphism `q : X ⟶ spaces.{u}`. -/
@[expose] def shapeFunctorRTopObjIso {X : SSet.{u + 1}}
    (q : GeometricMorphism.{u, u + 1} X spaces.{u}) :
    ToposShape.shapeFunctorRTop.obj (HomotopyCategory.mk (toposVertex q.sourceTopos)) ≅
      HomotopyCategory.mk (ToposShape.toposShape q) :=
  eqToIso (congrArg HomotopyCategory.mk (toposShape_overSpacesMorphism_toposVertex q.sourceTopos)) ≪≫
    ToposShape.shapeIso (canonicalToSpaces q.sourceTopos) q

/-- `shapeFunctorRTopObjIso` is coherent with `ToposShape.shapeIso` under a change of geometric
morphism `X ⟶ spaces.{u}`. -/
theorem shapeFunctorRTopObjIso_trans_shapeIso {X : SSet.{u + 1}}
    (q q' : GeometricMorphism.{u, u + 1} X spaces.{u}) :
    shapeFunctorRTopObjIso q ≪≫ ToposShape.shapeIso q q' = shapeFunctorRTopObjIso q' := by
  apply Iso.ext
  dsimp only [shapeFunctorRTopObjIso, Iso.trans_hom]
  rw [Category.assoc, ToposShape.shapeIso_hom, ToposShape.shapeIso_hom, ToposShape.shapeIso_hom,
    ToposShape.shapeMap_comp]
  have hid : AreHomotopic
      ((ToposShape.identityMorphism q.sourceTopos).comp
        (ToposShape.identityMorphism (canonicalToSpaces q.sourceTopos).sourceTopos)).inverseImage
      (ToposShape.identityMorphism (canonicalToSpaces q.sourceTopos).sourceTopos).inverseImage := by
    have : X.Quasicategory := quasicategory_of_isInfinityTopos q.sourceTopos
    change AreHomotopic (𝟙 X ≫ 𝟙 X) (𝟙 X)
    rw [Category.comp_id]
    exact .refl _
  rw [ToposShape.shapeMap_congr _ _ _ hid]

/-- Canonical comparison isomorphism in `hPro(𝒮)` between
`shapeFunctorRTop.obj (HomotopyCategory.mk (toposVertex hX))` and
`HomotopyCategory.mk hX.intrinsicShape`. -/
@[expose] def shapeFunctorRTopObjIsoIntrinsic {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) :
    ToposShape.shapeFunctorRTop.obj (HomotopyCategory.mk (toposVertex hX)) ≅
      HomotopyCategory.mk hX.intrinsicShape :=
  shapeFunctorRTopObjIso hX.toSpacesGeometricMorphism

/-- Coherence of `shapeFunctorRTopObjIsoIntrinsic` with `IsInfinityTopos.intrinsicShapeIso`. -/
theorem shapeFunctorRTopObjIsoIntrinsic_trans_intrinsicShapeIso
    {X : SSet.{u + 1}} (q : GeometricMorphism.{u, u + 1} X spaces.{u}) :
    shapeFunctorRTopObjIsoIntrinsic q.sourceTopos ≪≫ q.sourceTopos.intrinsicShapeIso q =
      shapeFunctorRTopObjIso q :=
  shapeFunctorRTopObjIso_trans_shapeIso q.sourceTopos.toSpacesGeometricMorphism q

private theorem geometricMorphism_ext {Y X : SSet.{u + 1}}
    {p₁ p₂ : GeometricMorphism.{u, u + 1} Y X}
    (hp : p₁.pushforward = p₂.pushforward) (hi : p₁.inverseImage = p₂.inverseImage) :
    p₁ = p₂ := by
  cases p₁
  cases p₂
  dsimp at hp hi
  subst hp hi
  rfl

private theorem shapeMap_carrier_transport {Y Y' X X' : SSet.{u + 1}}
    (hY : Y' = Y) (hX : X' = X)
    (p : GeometricMorphism.{u, u + 1} Y X)
    (p' : GeometricMorphism.{u, u + 1} Y' X')
    (hp : p'.pushforward = eqToHom hY ≫ p.pushforward ≫ eqToHom hX.symm)
    (mX : GeometricMorphism.{u, u + 1} X' spaces.{u})
    (mY : GeometricMorphism.{u, u + 1} Y' spaces.{u})
    (cX : GeometricMorphism.{u, u + 1} X spaces.{u})
    (cY : GeometricMorphism.{u, u + 1} Y spaces.{u})
    (hcXp : cX.pushforward = eqToHom hX.symm ≫ mX.pushforward)
    (hcXi : cX.inverseImage = mX.inverseImage ≫ eqToHom hX)
    (hcYp : cY.pushforward = eqToHom hY.symm ≫ mY.pushforward)
    (hcYi : cY.inverseImage = mY.inverseImage ≫ eqToHom hY)
    (hsX : ToposShape.toposShape mX = ToposShape.toposShape cX)
    (hsY : ToposShape.toposShape mY = ToposShape.toposShape cY) :
    ToposShape.shapeMap p' mX mY ≫ eqToHom (congrArg HomotopyCategory.mk hsX) =
      eqToHom (congrArg HomotopyCategory.mk hsY) ≫ ToposShape.shapeMap p cX cY := by
  subst hY hX
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hp hcXp hcXi hcYp hcYi ⊢
  obtain rfl : cX = mX := geometricMorphism_ext hcXp hcXi
  obtain rfl : cY = mY := geometricMorphism_ext hcYp hcYi
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  have := quasicategory_of_isInfinityTopos p.targetTopos
  refine ToposShape.shapeMap_congr _ _ p ((p'.areHomotopic_pushforward_iff_inverseImage p).1 ?_)
  rw [hp]
  exact .refl _

/-- **HTT Remark 7.1.6.5 (naturality under endpoint identifications).**
For any geometric morphism `p : Y ⟶ X` and any choices `qX : X ⟶ spaces.{u}` and
`qY : Y ⟶ spaces.{u}`, the unconditional map
`shapeFunctorRTop.map (HomotopyCategory.homMk (geometricMorphismRTopEdge p))` commutes with
`ToposShape.shapeMap p qX qY` via `shapeFunctorRTopObjIso`. -/
theorem shapeFunctorRTop_map_geometricMorphismRTopEdge_comp_objIso {Y X : SSet.{u + 1}}
    (p : GeometricMorphism.{u, u + 1} Y X)
    (qX : GeometricMorphism.{u, u + 1} X spaces.{u})
    (qY : GeometricMorphism.{u, u + 1} Y spaces.{u}) :
    ToposShape.shapeFunctorRTop.map (HomotopyCategory.homMk (geometricMorphismRTopEdge p)) ≫
        (shapeFunctorRTopObjIso qX).hom =
      (shapeFunctorRTopObjIso qY).hom ≫ ToposShape.shapeMap p qX qY := by
  obtain ⟨p', hp'⟩ := ToposShape.exists_geometricMorphism_pushforward_eq
    (geometricMorphismRTopEdge p)
  have hmap : ToposShape.shapeFunctorRTop.map
      (HomotopyCategory.homMk (geometricMorphismRTopEdge p)) =
      ToposShape.shapeMap p'
        (ToposShape.overSpacesMorphism (toposVertex p.targetTopos))
        (ToposShape.overSpacesMorphism (toposVertex p.sourceTopos)) :=
    ToposShape.shapeFunctorRTop_map_homMk (geometricMorphismRTopEdge p) p'
      (hp' ▸ .refl _)
  rw [hmap]
  change ToposShape.shapeMap p'
      (ToposShape.overSpacesMorphism (toposVertex p.targetTopos))
      (ToposShape.overSpacesMorphism (toposVertex p.sourceTopos)) ≫
        (eqToHom (congrArg HomotopyCategory.mk
          (toposShape_overSpacesMorphism_toposVertex qX.sourceTopos)) ≫
        (ToposShape.shapeIso (canonicalToSpaces qX.sourceTopos) qX).hom) =
    (eqToHom (congrArg HomotopyCategory.mk
      (toposShape_overSpacesMorphism_toposVertex qY.sourceTopos)) ≫
      (ToposShape.shapeIso (canonicalToSpaces qY.sourceTopos) qY).hom) ≫
        ToposShape.shapeMap p qX qY
  have htr := shapeMap_carrier_transport
    (ToposShape.vertexCarrier_toposVertex_eq p.sourceTopos)
    (ToposShape.vertexCarrier_toposVertex_eq p.targetTopos)
    p p' (hp'.trans (edgePushforward_geometricMorphismRTopEdge p))
    (ToposShape.overSpacesMorphism (toposVertex p.targetTopos))
    (ToposShape.overSpacesMorphism (toposVertex p.sourceTopos))
    (canonicalToSpaces p.targetTopos)
    (canonicalToSpaces p.sourceTopos)
    rfl rfl rfl rfl
    (toposShape_overSpacesMorphism_toposVertex p.targetTopos)
    (toposShape_overSpacesMorphism_toposVertex p.sourceTopos)
  rw [← Category.assoc, htr, Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·)
    (ToposShape.shapeIso_hom_comp_shapeMap p
      (canonicalToSpaces p.targetTopos) qX
      (canonicalToSpaces p.sourceTopos) qY).symm

/-- **HTT Remark 7.1.6.5.** Explicit formula for the unconditional action of `shapeFunctorRTop`
on a geometric morphism `p : Y ⟶ X` in terms of `ToposShape.shapeMap p qX qY` for arbitrary
`qX : X ⟶ spaces.{u}` and `qY : Y ⟶ spaces.{u}`. -/
theorem shapeFunctorRTop_map_geometricMorphismRTopEdge {Y X : SSet.{u + 1}}
    (p : GeometricMorphism.{u, u + 1} Y X)
    (qX : GeometricMorphism.{u, u + 1} X spaces.{u})
    (qY : GeometricMorphism.{u, u + 1} Y spaces.{u}) :
    ToposShape.shapeFunctorRTop.map (HomotopyCategory.homMk (geometricMorphismRTopEdge p)) =
      (shapeFunctorRTopObjIso qY).hom ≫
        ToposShape.shapeMap p qX qY ≫
        (shapeFunctorRTopObjIso qX).inv := by
  calc ToposShape.shapeFunctorRTop.map (HomotopyCategory.homMk (geometricMorphismRTopEdge p))
      = (ToposShape.shapeFunctorRTop.map (HomotopyCategory.homMk (geometricMorphismRTopEdge p)) ≫
          (shapeFunctorRTopObjIso qX).hom) ≫ (shapeFunctorRTopObjIso qX).inv := by simp
    _ = ((shapeFunctorRTopObjIso qY).hom ≫ ToposShape.shapeMap p qX qY) ≫
          (shapeFunctorRTopObjIso qX).inv :=
        congrArg (· ≫ (shapeFunctorRTopObjIso qX).inv)
          (shapeFunctorRTop_map_geometricMorphismRTopEdge_comp_objIso p qX qY)
    _ = (shapeFunctorRTopObjIso qY).hom ≫
          ToposShape.shapeMap p qX qY ≫ (shapeFunctorRTopObjIso qX).inv :=
        Category.assoc _ _ _

/-- Naturality comparing `shapeFunctorRTop.map (HomotopyCategory.homMk (geometricMorphismRTopEdge p))`
with `ToposShape.intrinsicShapeMap p.sourceTopos p.targetTopos p` via the endpoint isomorphisms
`shapeFunctorRTopObjIsoIntrinsic`. -/
theorem shapeFunctorRTop_map_geometricMorphismRTopEdge_comp_objIso_intrinsic
    {Y X : SSet.{u + 1}} (p : GeometricMorphism.{u, u + 1} Y X) :
    ToposShape.shapeFunctorRTop.map (HomotopyCategory.homMk (geometricMorphismRTopEdge p)) ≫
        (shapeFunctorRTopObjIsoIntrinsic p.targetTopos).hom =
      (shapeFunctorRTopObjIsoIntrinsic p.sourceTopos).hom ≫
        ToposShape.intrinsicShapeMap p.sourceTopos p.targetTopos p :=
  shapeFunctorRTop_map_geometricMorphismRTopEdge_comp_objIso p
    p.targetTopos.toSpacesGeometricMorphism p.sourceTopos.toSpacesGeometricMorphism

/-- Explicit identification of
`shapeFunctorRTop.map (HomotopyCategory.homMk (geometricMorphismRTopEdge p))` with
`ToposShape.intrinsicShapeMap p.sourceTopos p.targetTopos p` conjugated by
`shapeFunctorRTopObjIsoIntrinsic`. -/
theorem shapeFunctorRTop_map_geometricMorphismRTopEdge_eq_intrinsicShapeMap
    {Y X : SSet.{u + 1}} (p : GeometricMorphism.{u, u + 1} Y X) :
    ToposShape.shapeFunctorRTop.map (HomotopyCategory.homMk (geometricMorphismRTopEdge p)) =
      (shapeFunctorRTopObjIsoIntrinsic p.sourceTopos).hom ≫
        ToposShape.intrinsicShapeMap p.sourceTopos p.targetTopos p ≫
        (shapeFunctorRTopObjIsoIntrinsic p.targetTopos).inv :=
  shapeFunctorRTop_map_geometricMorphismRTopEdge p
    p.targetTopos.toSpacesGeometricMorphism p.sourceTopos.toSpacesGeometricMorphism

/-- Inverse comparison expressing `ToposShape.intrinsicShapeMap p.sourceTopos p.targetTopos p`
as `shapeFunctorRTop.map (HomotopyCategory.homMk (geometricMorphismRTopEdge p))` conjugated by
`shapeFunctorRTopObjIsoIntrinsic`. -/
theorem intrinsicShapeMap_eq_shapeFunctorRTop_map
    {Y X : SSet.{u + 1}} (p : GeometricMorphism.{u, u + 1} Y X) :
    ToposShape.intrinsicShapeMap p.sourceTopos p.targetTopos p =
      (shapeFunctorRTopObjIsoIntrinsic p.sourceTopos).inv ≫
        ToposShape.shapeFunctorRTop.map
          (HomotopyCategory.homMk (geometricMorphismRTopEdge p)) ≫
        (shapeFunctorRTopObjIsoIntrinsic p.targetTopos).hom := by
  rw [shapeFunctorRTop_map_geometricMorphismRTopEdge_comp_objIso_intrinsic p,
    Iso.inv_hom_id_assoc]

/-- **HTT Remark 7.1.6.5 (unit presentation of the unconditional shape functor).**
Conjugating `shapeFunctorRTop.map (HomotopyCategory.homMk (geometricMorphismRTopEdge p))` by
`shapeFunctorRTopObjIso (p.comp qX)` and `shapeFunctorRTopObjIso qX` recovers the morphism in
`hPro(𝒮)` dual to `q_* q^* ⟶ q_* p_* p^* q^*` induced by any adjunction unit `η` of `p^* ⊣ p_*`. -/
theorem shapeFunctorRTop_map_geometricMorphismRTopEdge_eq_unit {Y X : SSet.{u + 1}}
    [X.Quasicategory] [Y.Quasicategory]
    (p : GeometricMorphism.{u, u + 1} Y X)
    (qX : GeometricMorphism.{u, u + 1} X spaces.{u})
    (η : AdjunctionUnitTransformation p.inverseImage p.pushforward) (hη : η.IsUnit) :
    (shapeFunctorRTopObjIso (p.comp qX)).inv ≫
        ToposShape.shapeFunctorRTop.map (HomotopyCategory.homMk (geometricMorphismRTopEdge p)) ≫
        (shapeFunctorRTopObjIso qX).hom =
      ToposShape.proHomEquiv
        (ToposShape.isProSpace_shapeFunctor qX)
        (ToposShape.isProSpace_shapeFunctor (p.comp qX))
        ((mapHomotopyCategory ((pre qX.inverseImage).app spaces.{u})).map
          ((mapHomotopyCategory ((ihom X).map qX.pushforward)).map
            (ToposShape.unitClass η))) := by
  rw [shapeFunctorRTop_map_geometricMorphismRTopEdge_comp_objIso p qX (p.comp qX),
    Iso.inv_hom_id_assoc, ToposShape.shapeMap_eq_unit p qX η hη]

/-- `shapeFunctorRTop` sends `ToposShape.identityMorphism hX` to the identity morphism in
`hPro(𝒮)`. -/
theorem shapeFunctorRTop_map_geometricMorphismRTopEdge_identityMorphism {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) :
    ToposShape.shapeFunctorRTop.map
        (HomotopyCategory.homMk (geometricMorphismRTopEdge (ToposShape.identityMorphism hX))) =
      𝟙 (ToposShape.shapeFunctorRTop.obj (HomotopyCategory.mk (toposVertex hX))) := by
  rw [homMk_geometricMorphismRTopEdge_identityMorphism, CategoryTheory.Functor.map_id]

/-- `shapeFunctorRTop` preserves composition of geometric morphisms unconditionally. -/
theorem shapeFunctorRTop_map_geometricMorphismRTopEdge_comp {Z Y X : SSet.{u + 1}}
    (p' : GeometricMorphism.{u, u + 1} Z Y) (p : GeometricMorphism.{u, u + 1} Y X) :
    ToposShape.shapeFunctorRTop.map
        (HomotopyCategory.homMk (geometricMorphismRTopEdge (p'.comp p))) =
      ToposShape.shapeFunctorRTop.map (HomotopyCategory.homMk (geometricMorphismRTopEdge p')) ≫
        ToposShape.shapeFunctorRTop.map (HomotopyCategory.homMk (geometricMorphismRTopEdge p)) := by
  rw [homMk_geometricMorphismRTopEdge_comp, CategoryTheory.Functor.map_comp]

/-- Geometric morphisms with homotopic pushforwards induce equal morphisms under
`shapeFunctorRTop`. -/
theorem shapeFunctorRTop_map_geometricMorphismRTopEdge_congr_pushforward {Y X : SSet.{u + 1}}
    {p₁ p₂ : GeometricMorphism.{u, u + 1} Y X}
    (h : AreHomotopic p₁.pushforward p₂.pushforward) :
    ToposShape.shapeFunctorRTop.map (HomotopyCategory.homMk (geometricMorphismRTopEdge p₁)) =
      ToposShape.shapeFunctorRTop.map (HomotopyCategory.homMk (geometricMorphismRTopEdge p₂)) :=
  congrArg ToposShape.shapeFunctorRTop.map
    ((homMk_geometricMorphismRTopEdge_eq_iff_pushforward p₁ p₂).2 h)

/-- Geometric morphisms with homotopic inverse images induce equal morphisms under
`shapeFunctorRTop`. -/
theorem shapeFunctorRTop_map_geometricMorphismRTopEdge_congr_inverseImage {Y X : SSet.{u + 1}}
    {p₁ p₂ : GeometricMorphism.{u, u + 1} Y X}
    (h : AreHomotopic p₁.inverseImage p₂.inverseImage) :
    ToposShape.shapeFunctorRTop.map (HomotopyCategory.homMk (geometricMorphismRTopEdge p₁)) =
      ToposShape.shapeFunctorRTop.map (HomotopyCategory.homMk (geometricMorphismRTopEdge p₂)) :=
  congrArg ToposShape.shapeFunctorRTop.map
    ((homMk_geometricMorphismRTopEdge_eq_iff_inverseImage p₁ p₂).2 h)

/-! ### Section 3: Choice-free unconditional shape equivalences -/

/-- **Shape equivalence via `shapeFunctorRTop` (HTT Remark 7.1.6.5).** Predicate on a geometric
morphism `p : Y ⟶ X` independent of any auxiliary choice of geometric morphism to `spaces.{u}`:
the homotopy functor `shapeFunctorRTop` maps `p` to an isomorphism `Sh(Y) ⟶ Sh(X)` in `hPro(𝒮)`.
Equivalent to the existing intrinsic predicate `ToposShape.IsIntrinsicShapeEquivalence p` via
`isRTopShapeEquivalence_iff_isIntrinsicShapeEquivalence`. -/
@[expose] def IsRTopShapeEquivalence {Y X : SSet.{u + 1}}
    (p : GeometricMorphism.{u, u + 1} Y X) : Prop :=
  IsIso (ToposShape.shapeFunctorRTop.map (HomotopyCategory.homMk (geometricMorphismRTopEdge p)))

/-- Definitional unfolding of `IsRTopShapeEquivalence`. -/
theorem isRTopShapeEquivalence_iff_isIso_shapeFunctorRTop_map {Y X : SSet.{u + 1}}
    (p : GeometricMorphism.{u, u + 1} Y X) :
    IsRTopShapeEquivalence p ↔
      IsIso (ToposShape.shapeFunctorRTop.map
        (HomotopyCategory.homMk (geometricMorphismRTopEdge p))) :=
  Iff.rfl

/-- `p` is a choice-free shape equivalence if and only if `ToposShape.shapeMap p qX qY` is an
isomorphism for any given `qX : X ⟶ spaces.{u}` and `qY : Y ⟶ spaces.{u}`. -/
theorem isRTopShapeEquivalence_iff_isIso_shapeMap {Y X : SSet.{u + 1}}
    (p : GeometricMorphism.{u, u + 1} Y X)
    (qX : GeometricMorphism.{u, u + 1} X spaces.{u})
    (qY : GeometricMorphism.{u, u + 1} Y spaces.{u}) :
    IsRTopShapeEquivalence p ↔ IsIso (ToposShape.shapeMap p qX qY) := by
  rw [IsRTopShapeEquivalence, shapeFunctorRTop_map_geometricMorphismRTopEdge p qX qY]
  constructor
  · intro h
    have h₁ : IsIso (ToposShape.shapeMap p qX qY ≫ (shapeFunctorRTopObjIso qX).inv) :=
      IsIso.of_isIso_comp_left (shapeFunctorRTopObjIso qY).hom _
    exact IsIso.of_isIso_comp_right _ (shapeFunctorRTopObjIso qX).inv
  · intro h
    infer_instance

/-- `p` is a choice-free shape equivalence if and only if `ToposShape.IsShapeEquivalence p q` holds
for any given `q : X ⟶ spaces.{u}`. -/
theorem isRTopShapeEquivalence_iff_isShapeEquivalence {Y X : SSet.{u + 1}}
    (p : GeometricMorphism.{u, u + 1} Y X)
    (q : GeometricMorphism.{u, u + 1} X spaces.{u}) :
    IsRTopShapeEquivalence p ↔ ToposShape.IsShapeEquivalence p q :=
  isRTopShapeEquivalence_iff_isIso_shapeMap p q (p.comp q)

/-- `p` is a choice-free shape equivalence if and only if `ToposShape.IsShapeEquivalence p q` holds
for every geometric morphism `q : X ⟶ spaces.{u}`. -/
theorem isRTopShapeEquivalence_iff_forall_isShapeEquivalence {Y X : SSet.{u + 1}}
    (p : GeometricMorphism.{u, u + 1} Y X) :
    IsRTopShapeEquivalence p ↔
      ∀ q : GeometricMorphism.{u, u + 1} X spaces.{u}, ToposShape.IsShapeEquivalence p q :=
  ⟨fun h q ↦ (isRTopShapeEquivalence_iff_isShapeEquivalence p q).1 h,
   fun h ↦ (isRTopShapeEquivalence_iff_isShapeEquivalence p
     (canonicalToSpaces p.targetTopos)).2 (h _)⟩

/-- `p` is a choice-free shape equivalence if and only if `ToposShape.IsShapeEquivalence p q` holds
for some geometric morphism `q : X ⟶ spaces.{u}` (using HTT Proposition 6.3.4.1 for existence). -/
theorem isRTopShapeEquivalence_iff_exists_isShapeEquivalence {Y X : SSet.{u + 1}}
    (p : GeometricMorphism.{u, u + 1} Y X) :
    IsRTopShapeEquivalence p ↔
      ∃ q : GeometricMorphism.{u, u + 1} X spaces.{u}, ToposShape.IsShapeEquivalence p q :=
  ⟨fun h ↦ ⟨canonicalToSpaces p.targetTopos,
     (isRTopShapeEquivalence_iff_isShapeEquivalence p _).1 h⟩,
   fun ⟨q, hq⟩ ↦ (isRTopShapeEquivalence_iff_isShapeEquivalence p q).2 hq⟩

/-- `p` is a choice-free shape equivalence if and only if `ToposShape.shapeMap p qX qY` is an
isomorphism for all `qX : X ⟶ spaces.{u}` and `qY : Y ⟶ spaces.{u}`. -/
theorem isRTopShapeEquivalence_iff_forall_isIso_shapeMap {Y X : SSet.{u + 1}}
    (p : GeometricMorphism.{u, u + 1} Y X) :
    IsRTopShapeEquivalence p ↔
      ∀ (qX : GeometricMorphism.{u, u + 1} X spaces.{u})
        (qY : GeometricMorphism.{u, u + 1} Y spaces.{u}),
        IsIso (ToposShape.shapeMap p qX qY) :=
  ⟨fun h qX qY ↦ (isRTopShapeEquivalence_iff_isIso_shapeMap p qX qY).1 h,
   fun h ↦ (isRTopShapeEquivalence_iff_isIso_shapeMap p
     (canonicalToSpaces p.targetTopos) (canonicalToSpaces p.sourceTopos)).2 (h _ _)⟩

/-- `p` is an `IsRTopShapeEquivalence` if and only if it satisfies the existing intrinsic
shape-equivalence predicate `ToposShape.IsIntrinsicShapeEquivalence p` (both predicates are
independent of any auxiliary choice of geometric morphism to `spaces.{u}`). -/
theorem isRTopShapeEquivalence_iff_isIntrinsicShapeEquivalence {Y X : SSet.{u + 1}}
    (p : GeometricMorphism.{u, u + 1} Y X) :
    IsRTopShapeEquivalence p ↔ ToposShape.IsIntrinsicShapeEquivalence p :=
  (isRTopShapeEquivalence_iff_isShapeEquivalence p (canonicalToSpaces p.targetTopos)).trans
    (ToposShape.isShapeEquivalence_iff_isIntrinsicShapeEquivalence p _)

/-- Six-way equivalence of all intrinsic, `shapeFunctorRTop`, and parameterized shape-equivalence
formulations. -/
theorem isRTopShapeEquivalence_tfae_six {Y X : SSet.{u + 1}}
    (p : GeometricMorphism.{u, u + 1} Y X) :
    [IsRTopShapeEquivalence p,
      IsIso (ToposShape.shapeFunctorRTop.map
        (HomotopyCategory.homMk (geometricMorphismRTopEdge p))),
      ∀ q : GeometricMorphism.{u, u + 1} X spaces.{u}, ToposShape.IsShapeEquivalence p q,
      ∃ q : GeometricMorphism.{u, u + 1} X spaces.{u}, ToposShape.IsShapeEquivalence p q,
      ∀ (qX : GeometricMorphism.{u, u + 1} X spaces.{u})
        (qY : GeometricMorphism.{u, u + 1} Y spaces.{u}),
        IsIso (ToposShape.shapeMap p qX qY),
      ToposShape.IsIntrinsicShapeEquivalence p].TFAE := by
  tfae_have 1 ↔ 2 := isRTopShapeEquivalence_iff_isIso_shapeFunctorRTop_map p
  tfae_have 1 ↔ 3 := isRTopShapeEquivalence_iff_forall_isShapeEquivalence p
  tfae_have 1 ↔ 4 := isRTopShapeEquivalence_iff_exists_isShapeEquivalence p
  tfae_have 1 ↔ 5 := isRTopShapeEquivalence_iff_forall_isIso_shapeMap p
  tfae_have 1 ↔ 6 := isRTopShapeEquivalence_iff_isIntrinsicShapeEquivalence p
  tfae_finish

/-- Multi-way equivalence of all choice-free and parameterized shape-equivalence formulations. -/
theorem isRTopShapeEquivalence_tfae {Y X : SSet.{u + 1}}
    (p : GeometricMorphism.{u, u + 1} Y X) :
    [IsRTopShapeEquivalence p,
      IsIso (ToposShape.shapeFunctorRTop.map
        (HomotopyCategory.homMk (geometricMorphismRTopEdge p))),
      ∀ q : GeometricMorphism.{u, u + 1} X spaces.{u}, ToposShape.IsShapeEquivalence p q,
      ∃ q : GeometricMorphism.{u, u + 1} X spaces.{u}, ToposShape.IsShapeEquivalence p q,
      ∀ (qX : GeometricMorphism.{u, u + 1} X spaces.{u})
        (qY : GeometricMorphism.{u, u + 1} Y spaces.{u}),
        IsIso (ToposShape.shapeMap p qX qY)].TFAE :=
  (isRTopShapeEquivalence_tfae_six p).subset
    (List.subset_append_left _ [ToposShape.IsIntrinsicShapeEquivalence p])

/-- An arbitrary edge `e : Edge x y` of `rTop.{u}` maps to an isomorphism under `shapeFunctorRTop`
if and only if any geometric morphism `p` whose pushforward is homotopic to `edgePushforward e`
satisfies `IsRTopShapeEquivalence p` (eliminating the auxiliary `q` parameter of
`ToposShape.isIso_shapeFunctorRTop_map_homMk_iff`). -/
theorem isIso_shapeFunctorRTop_map_homMk_iff_isRTopShapeEquivalence
    {x y : (rTop.{u} : SSet.{u + 2}) _⦋0⦌} (e : Edge x y)
    (p : GeometricMorphism.{u, u + 1} (vertexCarrier x.1) (vertexCarrier y.1))
    (hp : AreHomotopic p.pushforward (ToposShape.edgePushforward e)) :
    IsIso (ToposShape.shapeFunctorRTop.map (HomotopyCategory.homMk e)) ↔
      IsRTopShapeEquivalence p :=
  (ToposShape.isIso_shapeFunctorRTop_map_homMk_iff e p hp (ToposShape.overSpacesMorphism y)).trans
    (isRTopShapeEquivalence_iff_isShapeEquivalence p (ToposShape.overSpacesMorphism y)).symm

/-- Every identity geometric morphism is an `IsRTopShapeEquivalence` (compatibility wrapper derived
from `ToposShape.intrinsicShapeMap_identityMorphism`). -/
theorem isRTopShapeEquivalence_identityMorphism {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) :
    IsRTopShapeEquivalence (ToposShape.identityMorphism hX) := by
  rw [isRTopShapeEquivalence_iff_isIntrinsicShapeEquivalence,
    ToposShape.IsIntrinsicShapeEquivalence, ToposShape.intrinsicShapeMap_identityMorphism]
  infer_instance

/-- Composites of shape equivalences are shape equivalences (compatibility wrapper derived from
`ToposShape.IsShapeEquivalence.comp`). -/
theorem IsRTopShapeEquivalence.comp {Z Y X : SSet.{u + 1}}
    {p' : GeometricMorphism.{u, u + 1} Z Y} {p : GeometricMorphism.{u, u + 1} Y X}
    (hp' : IsRTopShapeEquivalence p') (hp : IsRTopShapeEquivalence p) :
    IsRTopShapeEquivalence (p'.comp p) :=
  let q := canonicalToSpaces p.targetTopos
  (isRTopShapeEquivalence_iff_isShapeEquivalence (p'.comp p) q).2
    (((isRTopShapeEquivalence_iff_isShapeEquivalence p' (p.comp q)).1 hp').comp
      ((isRTopShapeEquivalence_iff_isShapeEquivalence p q).1 hp))

/-- **2-out-of-3 (left cancellation) for `IsRTopShapeEquivalence`.** When `p' : Z ⟶ Y` satisfies
`IsRTopShapeEquivalence`, a composite `p'.comp p : Z ⟶ X` satisfies `IsRTopShapeEquivalence`
precisely when `p` does. -/
theorem isRTopShapeEquivalence_comp_iff_of_left {Z Y X : SSet.{u + 1}}
    {p' : GeometricMorphism.{u, u + 1} Z Y} (p : GeometricMorphism.{u, u + 1} Y X)
    (hp' : IsRTopShapeEquivalence p') :
    IsRTopShapeEquivalence (p'.comp p) ↔ IsRTopShapeEquivalence p := by
  have : IsIso (ToposShape.shapeFunctorRTop.map
      (HomotopyCategory.homMk (geometricMorphismRTopEdge p'))) := hp'
  refine ⟨fun h ↦ ?_, fun hp ↦ hp'.comp hp⟩
  rw [IsRTopShapeEquivalence, shapeFunctorRTop_map_geometricMorphismRTopEdge_comp] at h
  exact IsIso.of_isIso_comp_left
    (ToposShape.shapeFunctorRTop.map (HomotopyCategory.homMk (geometricMorphismRTopEdge p'))) _

/-- **2-out-of-3 (right cancellation) for `IsRTopShapeEquivalence`.** When `p : Y ⟶ X` satisfies
`IsRTopShapeEquivalence`, a composite `p'.comp p : Z ⟶ X` satisfies `IsRTopShapeEquivalence`
precisely when `p'` does. -/
theorem isRTopShapeEquivalence_comp_iff_of_right {Z Y X : SSet.{u + 1}}
    (p' : GeometricMorphism.{u, u + 1} Z Y) {p : GeometricMorphism.{u, u + 1} Y X}
    (hp : IsRTopShapeEquivalence p) :
    IsRTopShapeEquivalence (p'.comp p) ↔ IsRTopShapeEquivalence p' := by
  have : IsIso (ToposShape.shapeFunctorRTop.map
      (HomotopyCategory.homMk (geometricMorphismRTopEdge p))) := hp
  refine ⟨fun h ↦ ?_, fun hp' ↦ hp'.comp hp⟩
  rw [IsRTopShapeEquivalence, shapeFunctorRTop_map_geometricMorphismRTopEdge_comp] at h
  exact IsIso.of_isIso_comp_right _
    (ToposShape.shapeFunctorRTop.map (HomotopyCategory.homMk (geometricMorphismRTopEdge p)))

/-- Homotopic pushforwards preserve `IsRTopShapeEquivalence` (compatibility wrapper derived from
`ToposShape.intrinsicShapeMap_congr_pushforward`). -/
theorem isRTopShapeEquivalence_congr {Y X : SSet.{u + 1}}
    {p₁ p₂ : GeometricMorphism.{u, u + 1} Y X}
    (h : AreHomotopic p₁.pushforward p₂.pushforward) :
    IsRTopShapeEquivalence p₁ ↔ IsRTopShapeEquivalence p₂ := by
  rw [isRTopShapeEquivalence_iff_isIntrinsicShapeEquivalence,
    isRTopShapeEquivalence_iff_isIntrinsicShapeEquivalence,
    ToposShape.IsIntrinsicShapeEquivalence, ToposShape.IsIntrinsicShapeEquivalence,
    ToposShape.intrinsicShapeMap_congr_pushforward p₁.sourceTopos p₁.targetTopos h]

/-- Homotopic inverse images preserve `IsRTopShapeEquivalence` (compatibility wrapper derived from
`ToposShape.intrinsicShapeMap_congr`). -/
theorem isRTopShapeEquivalence_congr_inverseImage {Y X : SSet.{u + 1}}
    {p₁ p₂ : GeometricMorphism.{u, u + 1} Y X}
    (h : AreHomotopic p₁.inverseImage p₂.inverseImage) :
    IsRTopShapeEquivalence p₁ ↔ IsRTopShapeEquivalence p₂ := by
  rw [isRTopShapeEquivalence_iff_isIntrinsicShapeEquivalence,
    isRTopShapeEquivalence_iff_isIntrinsicShapeEquivalence,
    ToposShape.IsIntrinsicShapeEquivalence, ToposShape.IsIntrinsicShapeEquivalence,
    ToposShape.intrinsicShapeMap_congr p₁.sourceTopos p₁.targetTopos h]

/-- A geometric morphism with fully faithful inverse image is a shape equivalence (compatibility
wrapper derived from `ToposShape.isShapeEquivalence_of_isFullyFaithful`). -/
theorem isRTopShapeEquivalence_of_isFullyFaithful {Y X : SSet.{u + 1}}
    {p : GeometricMorphism.{u, u + 1} Y X}
    (hp : SimplicialMap.IsFullyFaithful p.inverseImage) :
    IsRTopShapeEquivalence p :=
  (isRTopShapeEquivalence_iff_isShapeEquivalence p (canonicalToSpaces p.targetTopos)).2
    (ToposShape.isShapeEquivalence_of_isFullyFaithful p _ hp)

/-- Every categorical equivalence of ∞-topoi (tested on `p.pushforward`) is a shape equivalence
(compatibility wrapper derived from
`ToposShape.isIso_intrinsicShapeMap_of_categoricalEquivalences_pushforward`). -/
theorem isRTopShapeEquivalence_of_categoricalEquivalences {Y X : SSet.{u + 1}}
    {p : GeometricMorphism.{u, u + 1} Y X}
    (hp : SSet.categoricalEquivalences p.pushforward) :
    IsRTopShapeEquivalence p :=
  (isRTopShapeEquivalence_iff_isIntrinsicShapeEquivalence p).2
    (ToposShape.isIso_intrinsicShapeMap_of_categoricalEquivalences_pushforward
      p.sourceTopos p.targetTopos p hp)

/-- Every categorical equivalence of ∞-topoi (tested on `p.inverseImage`) is a shape equivalence
(compatibility wrapper derived from `ToposShape.isShapeEquivalence_of_categoricalEquivalences`). -/
theorem isRTopShapeEquivalence_of_categoricalEquivalences_inverseImage {Y X : SSet.{u + 1}}
    {p : GeometricMorphism.{u, u + 1} Y X}
    (hp : SSet.categoricalEquivalences p.inverseImage) :
    IsRTopShapeEquivalence p :=
  (isRTopShapeEquivalence_iff_isShapeEquivalence p (canonicalToSpaces p.targetTopos)).2
    (ToposShape.isShapeEquivalence_of_categoricalEquivalences p _ hp)

/-- A geometric morphism `q : X ⟶ spaces.{u}` is a choice-free shape equivalence if and only if
its source ∞-topos `X` has trivial shape (`ToposShape.HasTrivialShape X`). -/
theorem isRTopShapeEquivalence_to_spaces_iff_hasTrivialShape {X : SSet.{u + 1}}
    (q : GeometricMorphism.{u, u + 1} X spaces.{u}) :
    IsRTopShapeEquivalence q ↔ ToposShape.HasTrivialShape X :=
  (isRTopShapeEquivalence_iff_isShapeEquivalence q
    (ToposShape.identityMorphism q.targetTopos)).trans
    ((ToposShape.isShapeEquivalence_identityMorphism_iff q).trans
      (ToposShape.hasTrivialShape_iff_isFullyFaithful q).symm)

/-- Unconditional invariance of `ToposShape.HasTrivialShape` along any choice-free shape
equivalence `p : Y ⟶ X` (requiring no chosen geometric morphism to `spaces`). -/
theorem isRTopShapeEquivalence_hasTrivialShape_iff {Y X : SSet.{u + 1}}
    {p : GeometricMorphism.{u, u + 1} Y X} (hp : IsRTopShapeEquivalence p) :
    ToposShape.HasTrivialShape Y ↔ ToposShape.HasTrivialShape X := by
  let q := canonicalToSpaces p.targetTopos
  rw [← isRTopShapeEquivalence_to_spaces_iff_hasTrivialShape (p.comp q),
    ← isRTopShapeEquivalence_to_spaces_iff_hasTrivialShape q]
  exact isRTopShapeEquivalence_comp_iff_of_left q hp

/-! ### Section 4: `Pro(𝒮)` variance guard (Hub `#3657`) via the degenerate point ∞-topos -/

private def emptySpacesProductIsoPoint :
    (∏ᶜ fun _ : PEmpty.{u + 2} ↦ spaces.{u}) ≅ (Δ[0] : SSet.{u + 1}) where
  hom := stdSimplex.isTerminalObj₀.from _
  inv := Pi.lift fun i ↦ i.elim
  hom_inv_id := Pi.hom_ext _ _ fun i ↦ i.elim
  inv_hom_id := stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem isInfinityTopos_of_iso_local {P X : SSet.{u + 1}} [X.Quasicategory]
    (hP : IsInfinityTopos.{u, u + 1} P) (e : P ≅ X) :
    IsInfinityTopos.{u, u + 1} X := by
  have : P.Quasicategory := quasicategory_of_isInfinityTopos hP
  obtain ⟨C, hC, L, R, hAdj, hFF, hLex, κ, hκ⟩ := hP
  have : (PresheafAmbient.presheaves.{u, u + 1} C).Quasicategory := by
    obtain ⟨M, -, -⟩ := hAdj; exact M.sourceQuasicategory
  refine ⟨C, hC, L ≫ e.hom, e.inv ≫ R,
    isQuasicategoryLeftAdjoint_comp _ _ _ _ hAdj (isQuasicategoryLeftAdjoint_of_iso e),
    HigherToposTheory.SimplicialMap.IsFullyFaithful.comp
      ((SimplicialFunctor.isGeometricEquivalence_iff _).1
        (SimplicialMap.IsCategoricalEquivalence.of_isIso e.inv)).1 hFF,
    hLex.comp (isLeftExact_of_isIso e.hom), κ, ?_⟩
  have hcomp : (L ≫ e.hom) ≫ e.inv ≫ R = L ≫ R := by simp [Category.assoc]
  rwa [hcomp]

/-- The degenerate point ∞-category `Δ[0] : SSet.{u + 1}` is an ∞-topos (isomorphic to the empty
product of `spaces.{u}`). -/
theorem isInfinityTopos_degeneratePoint : IsInfinityTopos.{u, u + 1} (Δ[0] : SSet.{u + 1}) :=
  haveI : (Δ[0] : SSet.{u + 1}).Quasicategory := quasicategory_stdSimplex 0
  isInfinityTopos_of_iso_local (isInfinityTopos_pi (ι := PEmpty.{u + 2}) fun i ↦ i.elim)
    emptySpacesProductIsoPoint

/-- The canonical geometric morphism `Δ[0] ⟶ spaces.{u}` from the degenerate point ∞-topos to
`spaces.{u}`, with constant-point pushforward and terminal-projection inverse image. -/
@[expose] def degeneratePointMorphism :
    GeometricMorphism.{u, u + 1} (Δ[0] : SSet.{u + 1}) spaces.{u} where
  sourceTopos := isInfinityTopos_degeneratePoint
  targetTopos := isInfinityTopos_spaces
  pushforward := SSet.const (spaces.ofKan onePointSpace.{u})
  inverseImage := stdSimplex.isTerminalObj₀.from spaces.{u}
  adjunction := by exact isQuasicategoryLeftAdjoint_const_of_isFinal isFinal_onePointSpace
  leftExact := by
    have : (∏ᶜ fun _ : PEmpty.{u + 2} ↦ spaces.{u}).Quasicategory :=
      quasicategory_of_isInfinityTopos (isInfinityTopos_pi (ι := PEmpty.{u + 2}) fun i ↦ i.elim)
    have hEq : stdSimplex.isTerminalObj₀.from spaces.{u} =
        (Pi.lift fun i : PEmpty.{u + 2} ↦ i.elim) ≫ emptySpacesProductIsoPoint.hom :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hEq]
    have hLift : IsLeftExact
        (Pi.lift fun i : PEmpty.{u + 2} ↦ (i.elim : spaces.{u} ⟶ spaces.{u})) :=
      ((isLeftExact_and_preservesColimits_pi_iff isInfinityTopos_spaces
        (fun i : PEmpty.{u + 2} ↦ i.elim) _).2 fun i ↦ i.elim).1
    exact hLift.comp (isLeftExact_of_isIso emptySpacesProductIsoPoint.hom)

/-- The shape endofunctor `q_* q^* : spaces.{u} ⟶ spaces.{u}` of `degeneratePointMorphism` is the
constant functor at `onePointSpace`. -/
theorem degeneratePointMorphism_shapeFunctor :
    degeneratePointMorphism.{u}.inverseImage ≫ degeneratePointMorphism.{u}.pushforward =
      SSet.const (spaces.ofKan onePointSpace.{u}) :=
  SSet.comp_const _ _

/-- **Covariant direction is inhabited (`toposShape` form).** For `p = degeneratePointMorphism :
Δ[0] ⟶ spaces.{u}`, the covariant hom-set `Sh(Δ[0]) ⟶ Sh(spaces)` in `hPro(𝒮)` is nonempty. -/
theorem nonempty_covariant_degeneratePoint_toposShape_hom :
    Nonempty (HomotopyCategory.mk (ToposShape.toposShape degeneratePointMorphism.{u}) ⟶
      HomotopyCategory.mk
        (ToposShape.toposShape (ToposShape.identityMorphism isInfinityTopos_spaces.{u}))) :=
  ⟨ToposShape.shapeMap degeneratePointMorphism.{u}
    (ToposShape.identityMorphism isInfinityTopos_spaces.{u}) degeneratePointMorphism.{u}⟩

/-- **Covariant direction is inhabited (`shapeFunctorRTop` form).** In `hPro(𝒮)`, there is a
morphism from `shapeFunctorRTop.obj [Δ[0]]` to `shapeFunctorRTop.obj [spaces]` given by
`shapeFunctorRTop.map (HomotopyCategory.homMk (geometricMorphismRTopEdge degeneratePointMorphism))`. -/
theorem nonempty_covariant_degeneratePoint_shapeFunctorRTop_hom :
    Nonempty
      (ToposShape.shapeFunctorRTop.obj
          (HomotopyCategory.mk (toposVertex degeneratePointMorphism.{u}.sourceTopos)) ⟶
        ToposShape.shapeFunctorRTop.obj (HomotopyCategory.mk spacesRTopVertex.{u})) :=
  ⟨ToposShape.shapeFunctorRTop.map
    (HomotopyCategory.homMk (geometricMorphismRTopEdge degeneratePointMorphism.{u}))⟩

/-- **Hub `#3657` `Pro(𝒮)` variance guard (`toposShape` form).**
The opposite (misprinted intermediate) hom-set `Sh(spaces) ⟶ Sh(Δ[0])` in `hPro(𝒮)` is strictly
empty: by `proHomEquiv`, any such morphism would correspond to a natural transformation from the
constant-point functor `Sh(Δ[0])` to `𝟙 spaces` in `hFun(𝒮, 𝒮)`, whose evaluation on `π₀` at the
empty discrete space `discreteKan PEmpty` would map a point into `PEmpty`. -/
theorem isEmpty_contravariant_degeneratePoint_toposShape_hom :
    IsEmpty (HomotopyCategory.mk
        (ToposShape.toposShape (ToposShape.identityMorphism isInfinityTopos_spaces.{u})) ⟶
      HomotopyCategory.mk (ToposShape.toposShape degeneratePointMorphism.{u})) := by
  refine ⟨fun α ↦ ?_⟩
  let β := (ToposShape.proHomEquiv
    (ToposShape.isProSpace_shapeFunctor degeneratePointMorphism.{u})
    (ToposShape.isProSpace_shapeFunctor
      (ToposShape.identityMorphism isInfinityTopos_spaces.{u}))).symm α
  let v₀ : spaces.{u} _⦋0⦌ := spaces.ofKan (discreteKan PEmpty.{u + 1})
  let evFun : ((ihom spaces.{u}).obj spaces.{u}).HomotopyCategory ⥤ Type u :=
    mapHomotopyCategory (evalAtVertex v₀ spaces.{u}) ⋙ spacesπ₀
  have hsrc : evFun.obj (HomotopyCategory.mk (functionSpaceVertexEquiv spaces.{u} spaces.{u}
      (degeneratePointMorphism.{u}.inverseImage ≫ degeneratePointMorphism.{u}.pushforward))) =
      π₀ onePointSpace.{u}.obj := by
    change spacesπ₀.obj (HomotopyCategory.mk ((evalAtVertex v₀ spaces.{u}).app (op ⦋0⦌)
      (functionSpaceVertexEquiv spaces.{u} spaces.{u}
        (degeneratePointMorphism.{u}.inverseImage ≫ degeneratePointMorphism.{u}.pushforward)))) = _
    rw [evalAtVertex_app_functionSpaceVertexEquiv, degeneratePointMorphism_shapeFunctor]
    have hconst : (SSet.const (spaces.ofKan onePointSpace.{u}) : spaces.{u} ⟶ spaces.{u}).app
        (op ⦋0⦌) v₀ = spaces.ofKan onePointSpace.{u} := by
      change spaces.{u}.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op
        (spaces.ofKan onePointSpace.{u}) = _
      have hid : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by
        ext i; fin_cases i; rfl
      rw [hid, op_id, spaces.{u}.map_id]
      rfl
    rw [hconst, spacesπ₀_obj, spaces.vertexEquiv_ofKan]
  have htgt : evFun.obj (HomotopyCategory.mk (functionSpaceVertexEquiv spaces.{u} spaces.{u}
      ((ToposShape.identityMorphism isInfinityTopos_spaces.{u}).inverseImage ≫
        (ToposShape.identityMorphism isInfinityTopos_spaces.{u}).pushforward))) =
      π₀ (discreteKan PEmpty.{u + 1}).obj := by
    change spacesπ₀.obj (HomotopyCategory.mk ((evalAtVertex v₀ spaces.{u}).app (op ⦋0⦌)
      (functionSpaceVertexEquiv spaces.{u} spaces.{u} (𝟙 spaces.{u} ≫ 𝟙 spaces.{u})))) = _
    rw [Category.comp_id, evalAtVertex_app_functionSpaceVertexEquiv]
    rfl
  let f : π₀ onePointSpace.{u}.obj ⟶ π₀ (discreteKan PEmpty.{u + 1}).obj :=
    eqToHom hsrc.symm ≫ evFun.map β ≫ eqToHom htgt
  exact PEmpty.elim (π₀DiscreteKanEquiv PEmpty.{u + 1} ((ConcreteCategory.hom f) (π₀.mk PUnit.unit)))

/-- **Hub `#3657` `Pro(𝒮)` variance guard (`shapeFunctorRTop` form).**
In `hPro(𝒮)`, the hom-set from `shapeFunctorRTop.obj [spaces]` to `shapeFunctorRTop.obj [Δ[0]]` is
strictly empty. -/
theorem isEmpty_contravariant_degeneratePoint_shapeFunctorRTop_hom :
    IsEmpty
      (ToposShape.shapeFunctorRTop.obj (HomotopyCategory.mk spacesRTopVertex.{u}) ⟶
        ToposShape.shapeFunctorRTop.obj
          (HomotopyCategory.mk (toposVertex degeneratePointMorphism.{u}.sourceTopos))) :=
  ⟨fun f ↦ isEmpty_contravariant_degeneratePoint_toposShape_hom.false
    ((shapeFunctorRTopObjIso (ToposShape.identityMorphism isInfinityTopos_spaces.{u})).inv ≫
      f ≫ (shapeFunctorRTopObjIso degeneratePointMorphism.{u}).hom)⟩

/-- `degeneratePointMorphism : Δ[0] ⟶ spaces.{u}` is not a shape equivalence. -/
theorem not_isRTopShapeEquivalence_degeneratePointMorphism :
    ¬ IsRTopShapeEquivalence degeneratePointMorphism.{u} := fun h ↦
  haveI : IsIso (ToposShape.shapeFunctorRTop.map
      (HomotopyCategory.homMk (geometricMorphismRTopEdge degeneratePointMorphism.{u}))) := h
  isEmpty_contravariant_degeneratePoint_shapeFunctorRTop_hom.false
    (inv (ToposShape.shapeFunctorRTop.map
      (HomotopyCategory.homMk (geometricMorphismRTopEdge degeneratePointMorphism.{u}))))

/-- The degenerate point ∞-topos `Δ[0]` does not have trivial shape. -/
theorem not_hasTrivialShape_degeneratePoint :
    ¬ ToposShape.HasTrivialShape (Δ[0] : SSet.{u + 1}) :=
  (isRTopShapeEquivalence_to_spaces_iff_hasTrivialShape degeneratePointMorphism.{u}).not.1
    not_isRTopShapeEquivalence_degeneratePointMorphism

end

end HigherToposTheory.ShapeFunctorRemark
