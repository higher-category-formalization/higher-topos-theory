module

public import HigherToposTheory.Chapter6.OriginalHemisphereUniverseLiftExactness
import all HigherToposTheory.Chapter6.OriginalHemisphereUniverseLiftExactness
public import HigherToposTheory.Chapter5.PresheafSmallLimits
public import HigherToposTheory.Chapter6.UniversalColimitsLocalization
import all HigherToposTheory.Chapter6.UniversalColimitsLocalization
public import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import all HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
public import HigherToposTheory.Chapter6.RelativeHomotopyReflection
import all HigherToposTheory.Chapter6.RelativeHomotopyReflection
public import HigherToposTheory.Chapter6.SliceConnectivity
import all HigherToposTheory.Chapter6.SliceConnectivity

/-!
# Long exact sequence in presheaves and ∞-topoi (HTT Remark 6.5.1.5)

This module completes the reduction of
[HTT Remark 6.5.1.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=678)
(April 2017, printed p. 660), together with an auxiliary vanishing lemma,
from an arbitrary ∞-topos (presented as an accessible left-exact presheaf
localization `L : P(A) ⟶ X` with fully faithful right adjoint `G : X ⟶ P(A)`)
via presheaves `P(A)` (`OriginalHemispherePresheafExactness`,
`OriginalHemisphereUniverseLiftExactness`) to the quasicategory `spaces.{u}`
of small spaces:

1. **Point-slice invariance** (`isExactPointedPair_pointSlice_iff_map_projection`):
   unconditional equivalence between pointed exactness in a point slice
   `pointSlice C x` and pointed exactness after projecting along
   `simplicialOvercategoryProjection (pointClass x) : pointSlice C x ⟶ C`.
2. **Equivalence-cylinder transport** (`IsExactPointedPair.of_equivalenceCylinder`):
   transport of `IsExactPointedPair` along any equivalence cylinder.
3. **Reflective left-exact localization reduction**
   (`isExactPointedPair_of_leftExactLocalization`,
   `isExactPointedPair_pointSlice_of_leftExactLocalization`,
   `isExactPointedPair_of_presheafLocalization_pointwise`):
   exactness in `X` (and in `pointSlice X x`) follows from exactness of the
   image under `G` in `P`, and for `P = PresheafAmbient.presheaves.{u, w} A`
   from pointwise exactness in `spaces.{u}`.
4. **Auxiliary vanishing lemma**
   (`isTruncatedObject_neg_two_of_leftExactLocalization`,
   `SphereTruncation.hasTrivialHomotopyGroup_of_exact_ends`):
   in any ∞-topos `X` (or point slice `pointSlice X x`), a `0`-truncated vertex
   (in particular a `SphereTruncation` object `τ.object`) sitting in the middle of
   a pointed pair whose `G`-image is exact in `P(A)` with `(-2)`-truncated ends is
   `(-2)`-truncated (`HasTrivialHomotopyGroup`). Exactness is assumed here. This is an
   auxiliary lemma, not HTT Proposition 6.5.1.16(5), which compares the connectivity of
   `g` and `h` given that `f` is `n`-connective.

These are reduction lemmas: they transport exactness of a given pointed pair (exactness of pointed
objects, i.e. kernel equals image) between `X`, `P(A)` and `spaces.{u}`. They do not construct
the sequence `π_n(f) → π_n(g ∘ f) → f^* π_n(g) → π_{n-1}(f)` inside an ∞-topos.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory
  HomotopicalAlgebra Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.EquivalenceCylinderBoundaryReduction
  (IsEquivalenceCylinder isEquivalenceCylinder_iff)
open scoped Simplicial CategoryTheory.Prod

universe u v w

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

set_option backward.isDefEq.respectTransparency false

section PointSliceAndLocalization

/-- Build the cospan map `Λ[2, 2] ⟶ C` from two edges `f : a → c` and `g : b → c`. -/
private def cospanEdges {C : SSet.{u}} {a b c : C _⦋0⦌} (f : Edge a c) (g : Edge b c) :
    (Λ[2, 2] : SSet.{u}) ⟶ C :=
  SSet.horn₂₂.isPushout.desc (SSet.yonedaEquiv.symm f.edge) (SSet.yonedaEquiv.symm g.edge) (by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact f.tgt_eq.trans g.tgt_eq.symm)

private theorem cospanEdges_postcomp {C D : SSet.{u}} (F : C ⟶ D) {a b c : C _⦋0⦌}
    (f : Edge a c) (g : Edge b c) :
    cospanEdges f g ≫ F = cospanEdges (f.map F) (g.map F) := by
  apply SSet.horn₂₂.isPushout.hom_ext
  · rw [cospanEdges, cospanEdges, ← Category.assoc, SSet.horn₂₂.isPushout.inl_desc,
      SSet.horn₂₂.isPushout.inl_desc, SSet.yonedaEquiv_symm_comp]; rfl
  · rw [cospanEdges, cospanEdges, ← Category.assoc, SSet.horn₂₂.isPushout.inr_desc,
      SSet.horn₂₂.isPushout.inr_desc, SSet.yonedaEquiv_symm_comp]; rfl

private theorem simplicialJoinInr_horn22LeftConeIsoSquare_local :
    simplicialJoinInr (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫
        horn22LeftConeIsoSquare.hom ≫ squareIsoNerve.hom =
      horn22IsoNerveCospan.hom ≫
        nerveMap (Join.inclRight (Discrete PUnit.{u + 1}) CospanPoset.{u}) ≫
        joinCospanNerveIsoSquare.hom := by
  dsimp only [horn22LeftConeIsoSquare, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  rw [Iso.prod_hom, Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, ← Category.assoc, ← Category.assoc, simplicialJoinInr_naturality,
    Category.assoc, Category.assoc, ← Category.assoc (simplicialJoinInr _ _)]
  exact congrArg (fun m ↦ horn22IsoNerveCospan.hom ≫ m ≫ joinCospanNerveIsoSquare.hom)
    (LeanFormalizations.Quasicategories.nerveJoinIso_inr (Discrete PUnit.{u + 1}) CospanPoset.{u})

/-- The two legs of `simplicialJoinInr Δ⁰ Λ[2, 2] ≫ arrowCoherentSquare E` are the bottom edge
`E ≫ arrowEndpoint C 1` and the right vertical edge `arrowVertexEquiv C (δ 0 ≫ E)`. -/
private theorem arrowCoherentSquare_cospan_legs {C : SSet.{u}}
    (E : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C) :
    (SSet.horn₂₂.ι₀₂ ≫ simplicialJoinInr (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫
        arrowCoherentSquare E = E ≫ arrowEndpoint C 1) ∧
    (SSet.horn₂₂.ι₁₂ ≫ simplicialJoinInr (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫
        arrowCoherentSquare E =
      arrowVertexEquiv C (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ E))) := by
  have h1 : SSet.horn₂₂.ι₀₂ ≫ simplicialJoinInr (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫
      horn22LeftConeIsoSquare.hom =
      lift (SSet.const (MonomorphismCriteria.iv (1 : Fin 2))) (𝟙 (Δ[1] : SSet.{u})) := by
    apply (cancel_mono squareIsoNerve.{u}.hom).1
    rw [Category.assoc, Category.assoc, simplicialJoinInr_horn22LeftConeIsoSquare_local]
    apply SSet.yonedaEquiv.injective
    refine ComposableArrows.ext (fun i ↦ ?_) (fun i hi ↦ Subsingleton.elim _ _)
    fin_cases i <;> rfl
  have h2 : SSet.horn₂₂.ι₁₂ ≫ simplicialJoinInr (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫
      horn22LeftConeIsoSquare.hom =
      lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from Δ[1] ≫ stdSimplex.δ (0 : Fin 2)) := by
    apply (cancel_mono squareIsoNerve.{u}.hom).1
    rw [Category.assoc, Category.assoc, simplicialJoinInr_horn22LeftConeIsoSquare_local]
    apply SSet.yonedaEquiv.injective
    refine ComposableArrows.ext (fun i ↦ ?_) (fun i hi ↦ Subsingleton.elim _ _)
    fin_cases i <;> rfl
  constructor
  · rw [arrowCoherentSquare_eq_horn22LeftConeIsoSquare, ← Category.assoc, ← Category.assoc,
      Category.assoc SSet.horn₂₂.ι₀₂, h1]
    exact (MonomorphismCriteria.curry_arrowEndpoint_eq E 1).symm
  · rw [arrowCoherentSquare_eq_horn22LeftConeIsoSquare, ← Category.assoc, ← Category.assoc,
      Category.assoc SSet.horn₂₂.ι₁₂, h2, arrowVertexEquiv_δ_comp E 0]

/-- Right fibrations detect and preserve `Λ[2, 2]`-limit diagrams (HTT Proposition 2.1.2.5 /
`isRightFibration` pullback reflection). -/
theorem isLimitDiagram_iff_comp_horn22_of_isRightFibration
    {E C : SSet.{u}} [E.Quasicategory] [C.Quasicategory] {F : E ⟶ C}
    (hF : IsRightFibration F) (q : simplicialLeftCone (Λ[2, 2] : SSet.{u}) ⟶ E) :
    IsLimitDiagram q ↔ IsLimitDiagram (q ≫ F) := by
  let e : simplicialRightCone (∂Δ[1] : SSet.{u}) ≅ (Λ[2, 2] : SSet.{u}) :=
    suffixPointJoinBoundaryIso.{u} 0
  have hL : IsLimitDiagram q ↔
      IsLimitDiagram (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ e.hom) ≫ q) :=
    isLimitDiagram_iff_of_iso e q
  have hR : IsLimitDiagram (q ≫ F) ↔
      IsLimitDiagram (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ e.hom) ≫ q ≫ F) :=
    isLimitDiagram_iff_of_iso e (q ≫ F)
  have hAssoc : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ e.hom) ≫ q ≫ F =
      (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ e.hom) ≫ q) ≫ F := by
    rw [Category.assoc]
  exact hL.trans ((hF.isLimitDiagram_iff_comp_rightCone _).trans (hAssoc ▸ hR.symm))

/-- Right fibrations detect and preserve Cartesian edges of `arrowEndpoint _ 1` (pullback squares). -/
theorem isCartesianEdge_arrowEndpoint_one_iff_comp_of_isRightFibration
    {E C : SSet.{u}} [E.Quasicategory] [C.Quasicategory] {F : E ⟶ C}
    (hF : IsRightFibration F) (sq : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj E) :
    IsCartesianEdge (arrowEndpoint E 1) sq ↔
      IsCartesianEdge (arrowEndpoint C 1) (sq ≫ (ihom (Δ[1] : SSet.{u})).map F) := by
  rw [isCartesianEdge_arrowTarget_iff_isLimitDiagram, isCartesianEdge_arrowTarget_iff_isLimitDiagram]
  have hSq : arrowCoherentSquare (sq ≫ (ihom (Δ[1] : SSet.{u})).map F) =
      arrowCoherentSquare sq ≫ F := by
    simp only [arrowCoherentSquare_eq, uncurry_natural_right, Category.assoc]
  rw [hSq]
  exact isLimitDiagram_iff_comp_horn22_of_isRightFibration hF (arrowCoherentSquare sq)

/-- Construct a `KernelSquare β` from any limit cone `q : Δ⁰ ★ Λ[2, 2] ⟶ E` extending
`cospanEdges β.edge C'.point`. -/
private def kernelSquareOfLimitCone {E : SSet.{u}} [E.Quasicategory] {t : E _⦋0⦌}
    {B C' : PointedVertex E t} (β : PointedMorphism B C')
    (q : simplicialLeftCone (Λ[2, 2] : SSet.{u}) ⟶ E) (hqLim : IsLimitDiagram q)
    (hqBase : simplicialJoinInr (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫ q =
      cospanEdges β.edge C'.point) : KernelSquare β := by
  let sq : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj E :=
    curry (horn22LeftConeIsoSquare.inv ≫ q)
  have hArrow : arrowCoherentSquare sq = q := by
    rw [arrowCoherentSquare_eq_horn22LeftConeIsoSquare]
    change horn22LeftConeIsoSquare.hom ≫ uncurry (curry (horn22LeftConeIsoSquare.inv ≫ q)) = q
    rw [uncurry_curry, Iso.hom_inv_id_assoc]
  have hCart : IsCartesianEdge (arrowEndpoint E 1) sq :=
    (isCartesianEdge_arrowTarget_iff_isLimitDiagram sq).2 (hArrow.symm ▸ hqLim)
  have hBot : sq ≫ arrowEndpoint E 1 = SSet.yonedaEquiv.symm β.edge.edge := by
    rw [← (arrowCoherentSquare_cospan_legs sq).1, hArrow, hqBase, cospanEdges,
      SSet.horn₂₂.isPushout.inl_desc]
  have hRgt : arrowVertexEquiv E (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ sq)) =
      SSet.yonedaEquiv.symm C'.point.edge := by
    rw [← (arrowCoherentSquare_cospan_legs sq).2, hArrow, hqBase, cospanEdges,
      SSet.horn₂₂.isPushout.inr_desc]
  let leftMap : (Δ[1] : SSet.{u}) ⟶ E :=
    arrowVertexEquiv E (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ sq))
  let topMap : (Δ[1] : SSet.{u}) ⟶ E := sq ≫ arrowEndpoint E 0
  let kObj : E _⦋0⦌ := E.δ 1 (SSet.yonedaEquiv leftMap)
  have hLeftTgt : E.δ 0 (SSet.yonedaEquiv leftMap) = B.obj := by
    rw [← stdSimplex.yonedaEquiv_δ_comp leftMap (0 : Fin 2)]
    dsimp only [leftMap]
    rw [arrowVertexEquiv_δ_comp sq 1, ← Category.assoc]
    have hCorner : (stdSimplex.δ (0 : Fin 2) ≫
        lift (𝟙 (Δ[1] : SSet.{u}))
          (stdSimplex.isTerminalObj₀.from Δ[1] ≫ stdSimplex.δ (1 : Fin 2)) :
        (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1]) =
        stdSimplex.δ (1 : Fin 2) ≫
          lift (SSet.const (MonomorphismCriteria.iv (1 : Fin 2))) (𝟙 (Δ[1] : SSet.{u})) := by
      apply CartesianMonoidalCategory.hom_ext <;>
        (apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl)
    rw [hCorner, Category.assoc, stdSimplex.yonedaEquiv_δ_comp,
      ← MonomorphismCriteria.curry_arrowEndpoint_eq sq 1, hBot, Equiv.apply_symm_apply]
    exact β.edge.src_eq
  have hTopSrc : E.δ 1 (SSet.yonedaEquiv topMap) = kObj := by
    dsimp only [kObj, topMap, leftMap]
    rw [← stdSimplex.yonedaEquiv_δ_comp (sq ≫ arrowEndpoint E 0) (1 : Fin 2),
      ← stdSimplex.yonedaEquiv_δ_comp _ (1 : Fin 2)]
    rw [stdSimplex.yonedaEquiv_δ_comp, MonomorphismCriteria.curry_arrowEndpoint_eq sq 0,
      arrowVertexEquiv_δ_comp sq 1, ← stdSimplex.yonedaEquiv_δ_comp _ (1 : Fin 2),
      ← Category.assoc, ← Category.assoc]
    congr 2
    apply CartesianMonoidalCategory.hom_ext <;>
      (apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl)
  have hTopTgt : E.δ 0 (SSet.yonedaEquiv topMap) = t := by
    dsimp only [topMap]
    rw [← stdSimplex.yonedaEquiv_δ_comp (sq ≫ arrowEndpoint E 0) (0 : Fin 2)]
    rw [stdSimplex.yonedaEquiv_δ_comp, MonomorphismCriteria.curry_arrowEndpoint_eq sq 0,
      ← stdSimplex.yonedaEquiv_δ_comp _ (0 : Fin 2), ← Category.assoc]
    have hCorner : (stdSimplex.δ (0 : Fin 2) ≫
        lift (SSet.const (MonomorphismCriteria.iv (0 : Fin 2))) (𝟙 (Δ[1] : SSet.{u})) :
        (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1]) =
        stdSimplex.δ (1 : Fin 2) ≫
          lift (𝟙 (Δ[1] : SSet.{u}))
            (stdSimplex.isTerminalObj₀.from Δ[1] ≫ stdSimplex.δ (0 : Fin 2)) := by
      apply CartesianMonoidalCategory.hom_ext <;>
        (apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl)
    rw [hCorner, Category.assoc, stdSimplex.yonedaEquiv_δ_comp,
      ← arrowVertexEquiv_δ_comp sq 0, hRgt, Equiv.apply_symm_apply]
    exact C'.point.src_eq
  exact
    { obj := kObj
      inclusion := ⟨SSet.yonedaEquiv leftMap, rfl, hLeftTgt⟩
      toTerminal := ⟨SSet.yonedaEquiv topMap, hTopSrc, hTopTgt⟩
      square := sq
      isCartesian := hCart
      bottom_eq := hBot
      top_eq := (Equiv.symm_apply_apply _ _).symm
      left_eq := (Equiv.symm_apply_apply _ _).symm
      right_eq := hRgt }

set_option maxHeartbeats 600000 in
/-- Lifting a `KernelSquare` along a right fibration `F : E ⟶ C`. -/
theorem exists_kernelSquare_lift_of_isRightFibration
    {E C : SSet.{u}} [E.Quasicategory] [C.Quasicategory] {F : E ⟶ C} (hF : IsRightFibration F)
    {t : E _⦋0⦌} {B C' : PointedVertex E t} (β : PointedMorphism B C')
    (K' : KernelSquare (β.map F)) :
    ∃ K : KernelSquare β,
      K.square ≫ (ihom (Δ[1] : SSet.{u})).map F = K'.square ∧
      F.app (op ⦋0⦌) K.obj = K'.obj ∧
      (K.inclusion.map F).edge = K'.inclusion.edge := by
  have hInr : simplicialJoinInr (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫
      arrowCoherentSquare K'.square = cospanEdges (β.edge.map F) (C'.point.map F) := by
    apply SSet.horn₂₂.isPushout.hom_ext
    · rw [(arrowCoherentSquare_cospan_legs K'.square).1, K'.bottom_eq,
        cospanEdges, SSet.horn₂₂.isPushout.inl_desc]; rfl
    · rw [(arrowCoherentSquare_cospan_legs K'.square).2, K'.right_eq,
        cospanEdges, SSet.horn₂₂.isPushout.inr_desc]; rfl
  let e : simplicialRightCone (∂Δ[1] : SSet.{u}) ≅ (Λ[2, 2] : SSet.{u}) :=
    suffixPointJoinBoundaryIso.{u} 0
  let z : simplicialRightCone (∂Δ[1] : SSet.{u}) ⟶ E := e.hom ≫ cospanEdges β.edge C'.point
  have hTriv := IsRightFibration.trivialKanFibrations_simplicialOvercategoryPostcomp_rightCone hF z
  let q' : simplicialLeftCone (simplicialRightCone (∂Δ[1] : SSet.{u})) ⟶ C :=
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ e.hom) ≫ arrowCoherentSquare K'.square
  have hq'Base : simplicialJoinInr (Δ[0] : SSet.{u}) (simplicialRightCone (∂Δ[1] : SSet.{u})) ≫ q' =
      z ≫ F := by
    dsimp only [q', z]
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc, hInr,
      Category.assoc, cospanEdges_postcomp]
  let v' : (simplicialOvercategory (z ≫ F)) _⦋0⦌ :=
    (simplicialOvercategoryVertexEquiv (z ≫ F)).symm ⟨q', hq'Base⟩
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hTriv
  have hLiftBot : HasLiftingProperty (SSet.boundary (0 : ℕ)).ι (simplicialOvercategoryPostcomp z F) :=
    hTriv _ inferInstance
  have h₀ : Limits.IsInitial (∂Δ[0] : SSet.{u}) := by
    rw [SSet.boundary_zero]
    exact SSet.Subcomplex.isInitialBot
  have hSqBot : CommSq (h₀.to (simplicialOvercategory z)) (SSet.boundary (0 : ℕ)).ι
      (simplicialOvercategoryPostcomp z F) (SSet.const v') :=
    ⟨h₀.hom_ext _ _⟩
  let : hSqBot.HasLift := hLiftBot.sq_hasLift hSqBot
  let v : (simplicialOvercategory z) _⦋0⦌ := SSet.yonedaEquiv hSqBot.lift
  have hvMap : (simplicialOvercategoryPostcomp z F).app (op ⦋0⦌) v = v' := by
    dsimp only [v]
    rw [← SSet.yonedaEquiv_comp, hSqBot.fac_right, SSet.yonedaEquiv_const]
  let q₀ : simplicialLeftCone (simplicialRightCone (∂Δ[1] : SSet.{u})) ⟶ E :=
    (simplicialOvercategoryVertexEquiv z v).val
  have hq₀Base : simplicialJoinInr (Δ[0] : SSet.{u}) (simplicialRightCone (∂Δ[1] : SSet.{u})) ≫ q₀ =
      z := (simplicialOvercategoryVertexEquiv z v).property
  have hq₀Proj : q₀ ≫ F = q' := by
    have h1 := simplicialOvercategoryHomEquiv_postcomp z F (SSet.yonedaEquiv.symm v)
    have h2 : (simplicialOvercategoryHomEquiv z (Δ[0] : SSet.{u}) (SSet.yonedaEquiv.symm v)).val = q₀ := by
      rw [← simplicialOvercategoryVertexEquiv_apply_val]
    have h3 : (simplicialOvercategoryHomEquiv (z ≫ F) (Δ[0] : SSet.{u})
        (SSet.yonedaEquiv.symm v ≫ simplicialOvercategoryPostcomp z F)).val = q' := by
      have hv' : SSet.yonedaEquiv.symm v ≫ simplicialOvercategoryPostcomp z F =
          SSet.yonedaEquiv.symm v' := by
        rw [SSet.yonedaEquiv_symm_comp, hvMap]
      rw [hv', ← simplicialOvercategoryVertexEquiv_apply_val]
      dsimp only [v']
      rw [Equiv.apply_symm_apply]
    exact h2.symm ▸ (h1.symm.trans h3)
  let q : simplicialLeftCone (Λ[2, 2] : SSet.{u}) ⟶ E :=
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ e.inv) ≫ q₀
  have hqBase : simplicialJoinInr (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫ q =
      cospanEdges β.edge C'.point := by
    dsimp only [q]
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc, hq₀Base]
    dsimp only [z]
    rw [Iso.inv_hom_id_assoc]
  have hqProj : q ≫ F = arrowCoherentSquare K'.square := by
    dsimp only [q]
    rw [Category.assoc, hq₀Proj]
    dsimp only [q']
    exact (simplicialJoinBifunctor.mapIso ((Iso.refl (Δ[0] : SSet.{u})).prod e)).inv_hom_id_assoc _
  have hqLim : IsLimitDiagram q :=
    (isLimitDiagram_iff_comp_horn22_of_isRightFibration hF q).2
      (hqProj.symm ▸ (isCartesianEdge_arrowTarget_iff_isLimitDiagram K'.square).1 K'.isCartesian)
  let K := kernelSquareOfLimitCone β q hqLim hqBase
  have hSqProj : K.square ≫ (ihom (Δ[1] : SSet.{u})).map F = K'.square := by
    apply uncurry_injective
    apply (cancel_epi horn22LeftConeIsoSquare.hom).1
    rw [← arrowCoherentSquare_eq_horn22LeftConeIsoSquare,
      ← arrowCoherentSquare_eq_horn22LeftConeIsoSquare]
    have h1 : arrowCoherentSquare (K.square ≫ (ihom (Δ[1] : SSet.{u})).map F) =
        arrowCoherentSquare K.square ≫ F := by
      simp only [arrowCoherentSquare_eq, uncurry_natural_right, Category.assoc]
    have hArrow : arrowCoherentSquare K.square = q := by
      rw [arrowCoherentSquare_eq_horn22LeftConeIsoSquare]
      change horn22LeftConeIsoSquare.hom ≫ uncurry (curry (horn22LeftConeIsoSquare.inv ≫ q)) = q
      rw [uncurry_curry, Iso.hom_inv_id_assoc]
    rw [h1, hArrow]
    exact hqProj
  have hInclProj : (K.inclusion.map F).edge = K'.inclusion.edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, ← K.left_eq, ← K'.left_eq, ← hSqProj,
      arrowVertexEquiv_postcomp_any]
  have hObjProj : F.app (op ⦋0⦌) K.obj = K'.obj := by
    rw [← (K.inclusion.map F).src_eq, hInclProj, K'.inclusion.src_eq]
  exact ⟨K, hSqProj, hObjProj, hInclProj⟩

set_option maxHeartbeats 600000 in
/-- **Point-slice invariance of `IsExactPointedPair`**: in any quasicategory `C`
admitting geometric realizations, a pointed pair `A --α--> B --β--> C'` in a point
slice `pointSlice C x` is exact if and only if its projection to `C` along
`simplicialOvercategoryProjection (pointClass x)` is exact. -/
theorem isExactPointedPair_pointSlice_iff_map_projection
    {C : SSet.{u}} [C.Quasicategory] (x : C _⦋0⦌)
    (hColim : ∀ p : (simplexCategoryNerve.{u}).op ⟶ C, ∃ c, IsInfinityColimit p c)
    {t : (pointSlice C x) _⦋0⦌} {A B C' : PointedVertex (pointSlice C x) t}
    (α : PointedMorphism A B) (β : PointedMorphism B C') :
    IsExactPointedPair α β ↔
      IsExactPointedPair
        (α.map (simplicialOvercategoryProjection (pointClass x)))
        (β.map (simplicialOvercategoryProjection (pointClass x))) := by
  let π := simplicialOvercategoryProjection (pointClass x)
  let : (pointSlice C x).Quasicategory := quasicategory_simplicialOvercategory (pointClass x)
  have hπ : IsRightFibration π := isRightFibration_simplicialOvercategoryProjection (pointClass x)
  constructor
  · rintro ⟨K, αBar, hFac, hEpi⟩
    let K' : KernelSquare (β.map π) :=
      { obj := π.app (op ⦋0⦌) K.obj
        inclusion := K.inclusion.map π
        toTerminal := K.toTerminal.map π
        square := K.square ≫ (ihom (Δ[1] : SSet.{u})).map π
        isCartesian := (isCartesianEdge_arrowEndpoint_one_iff_comp_of_isRightFibration hπ K.square).1
          K.isCartesian
        bottom_eq := by
          rw [Category.assoc, arrowEndpoint_postcomp_any, ← Category.assoc, K.bottom_eq,
            SSet.yonedaEquiv_symm_comp]; rfl
        top_eq := by
          rw [Category.assoc, arrowEndpoint_postcomp_any, ← Category.assoc, K.top_eq,
            SSet.yonedaEquiv_symm_comp]; rfl
        left_eq := by
          rw [arrowVertexEquiv_postcomp_any, K.left_eq, SSet.yonedaEquiv_symm_comp]; rfl
        right_eq := by
          rw [arrowVertexEquiv_postcomp_any, K.right_eq, SSet.yonedaEquiv_symm_comp]; rfl }
    refine ⟨K', αBar.map π, ?_, (isEffectiveEpimorphism_iff_map_sliceProjection (pointClass x)
      hColim αBar).1 hEpi⟩
    have h1 := congrArg (mapHomotopyCategory π).map hFac
    rw [Functor.map_comp, mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk,
      mapHomotopyCategory_map_homMk] at h1
    exact h1
  · rintro ⟨K', αBar', hFac', hEpi'⟩
    obtain ⟨K, _, _, hIncl⟩ := exists_kernelSquare_lift_of_isRightFibration hπ β K'
    obtain ⟨σ'⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hFac'
    let hornMap : (Λ[2, 2] : SSet.{u}) ⟶ pointSlice C x :=
      cospanEdges α.edge K.inclusion
    have hHornSq : CommSq hornMap (SSet.horn 2 2).ι π (SSet.yonedaEquiv.symm σ'.simplex) := by
      constructor
      apply SSet.horn₂₂.isPushout.hom_ext
      · dsimp only [hornMap]
        rw [← Category.assoc, cospanEdges, SSet.horn₂₂.isPushout.inl_desc,
          SSet.yonedaEquiv_symm_comp, ← Category.assoc]
        have hι : SSet.horn₂₂.ι₀₂ ≫ (SSet.horn 2 2).ι = stdSimplex.δ (1 : Fin 3) := by
          apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
        rw [hι, stdSimplex.δ_comp_yonedaEquiv_symm, σ'.d₁]; rfl
      · dsimp only [hornMap]
        rw [← Category.assoc, cospanEdges, SSet.horn₂₂.isPushout.inr_desc,
          SSet.yonedaEquiv_symm_comp, ← Category.assoc]
        have hι : SSet.horn₂₂.ι₁₂ ≫ (SSet.horn 2 2).ι = stdSimplex.δ (0 : Fin 3) := by
          apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
        rw [hι, stdSimplex.δ_comp_yonedaEquiv_symm, σ'.d₀, ← hIncl]; rfl
    have hRightAnod : rightAnodyneExtensions (SSet.horn 2 (2 : Fin 3)).ι :=
      fun _ _ q hq ↦ hq _ (rightHornInclusions.intro (2 : Fin 3) (by decide))
    let : hHornSq.HasLift :=
      (hRightAnod π ((isRightFibration_iff_rightFibrations π).1 hπ)).sq_hasLift hHornSq
    obtain ⟨τ, hτL, hτR⟩ : ∃ τ : (Δ[2] : SSet.{u}) ⟶ pointSlice C x,
        (SSet.horn 2 2).ι ≫ τ = hornMap ∧ τ ≫ π = SSet.yonedaEquiv.symm σ'.simplex :=
      ⟨hHornSq.lift, hHornSq.fac_left, hHornSq.fac_right⟩
    have hd₁ : stdSimplex.δ (1 : Fin 3) ≫ τ = SSet.yonedaEquiv.symm α.edge.edge := by
      have hι : SSet.horn₂₂.ι₀₂ ≫ (SSet.horn 2 2).ι = stdSimplex.δ (1 : Fin 3) := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
      rw [← hι, Category.assoc, hτL]
      dsimp only [hornMap]
      rw [cospanEdges, SSet.horn₂₂.isPushout.inl_desc]
    have hd₀ : stdSimplex.δ (0 : Fin 3) ≫ τ = SSet.yonedaEquiv.symm K.inclusion.edge := by
      have hι : SSet.horn₂₂.ι₁₂ ≫ (SSet.horn 2 2).ι = stdSimplex.δ (0 : Fin 3) := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
      rw [← hι, Category.assoc, hτL]
      dsimp only [hornMap]
      rw [cospanEdges, SSet.horn₂₂.isPushout.inr_desc]
    let αBarMap : (Δ[1] : SSet.{u}) ⟶ pointSlice C x := stdSimplex.δ (2 : Fin 3) ≫ τ
    have hSrc : (pointSlice C x).δ 1 (SSet.yonedaEquiv αBarMap) = A.obj := by
      rw [← stdSimplex.yonedaEquiv_δ_comp αBarMap (1 : Fin 2)]
      dsimp only [αBarMap]
      rw [← Category.assoc]
      have hδ : (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) =
          stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
      rw [hδ, Category.assoc, hd₁, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
      exact α.edge.src_eq
    have hTgt : (pointSlice C x).δ 0 (SSet.yonedaEquiv αBarMap) = K.obj := by
      rw [← stdSimplex.yonedaEquiv_δ_comp αBarMap (0 : Fin 2)]
      dsimp only [αBarMap]
      rw [← Category.assoc]
      have hδ : (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) =
          stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
      rw [hδ, Category.assoc, hd₀, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
      exact K.inclusion.src_eq
    let αBar : Edge A.obj K.obj := ⟨SSet.yonedaEquiv αBarMap, hSrc, hTgt⟩
    let σ : Edge.CompStruct αBar K.inclusion α.edge :=
      { simplex := SSet.yonedaEquiv τ
        d₂ := by
          change (pointSlice C x).δ 2 (SSet.yonedaEquiv τ) = SSet.yonedaEquiv αBarMap
          rw [← stdSimplex.yonedaEquiv_δ_comp τ (2 : Fin 3)]
        d₀ := by
          change (pointSlice C x).δ 0 (SSet.yonedaEquiv τ) = K.inclusion.edge
          rw [← stdSimplex.yonedaEquiv_δ_comp τ (0 : Fin 3), hd₀, Equiv.apply_symm_apply]
        d₁ := by
          change (pointSlice C x).δ 1 (SSet.yonedaEquiv τ) = α.edge.edge
          rw [← stdSimplex.yonedaEquiv_δ_comp τ (1 : Fin 3), hd₁, Equiv.apply_symm_apply] }
    have hProjEdge : (αBar.map π).edge = αBar'.edge := by
      apply SSet.yonedaEquiv.symm.injective
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
      have hαBarEdge : αBar.edge = SSet.yonedaEquiv αBarMap := rfl
      rw [hαBarEdge, Equiv.symm_apply_apply]
      dsimp only [αBarMap]
      rw [Category.assoc, hτR, stdSimplex.δ_comp_yonedaEquiv_symm, σ'.d₂]
    have hEpiMap : IsEffectiveEpimorphism (αBar.map π) := by
      obtain ⟨W, hW, hResW⟩ := hEpi'
      exact ⟨W, ⟨hW.1, hW.2.trans hProjEdge.symm⟩, hResW⟩
    exact ⟨K, αBar, HomotopyCategory.homMk_comp_homMk σ,
      (isEffectiveEpimorphism_iff_map_sliceProjection (pointClass x) hColim αBar).2 hEpiMap⟩

/-- Component edge of a cylinder `H : Y ⊗ Δ[1] ⟶ X` at a vertex `v : Y₀`. -/
private def cylinderCompEdge {Y X : SSet.{u}} {F₀ F₁ : Y ⟶ X}
    (H : Y ⊗ (Δ[1] : SSet.{u}) ⟶ X) (h₀ : SSet.ι₀ ≫ H = F₀) (h₁ : SSet.ι₁ ≫ H = F₁)
    (v : Y _⦋0⦌) : Edge (F₀.app (op ⦋0⦌) v) (F₁.app (op ⦋0⦌) v) :=
  ⟨cylinderEdge H v, by
    change X.δ 1 (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u})) ≫ H)) =
      F₀.app (op ⦋0⦌) v
    rw [← stdSimplex.yonedaEquiv_δ_comp _ (1 : Fin 2), ← Category.assoc]
    have h : stdSimplex.δ (1 : Fin 2) ≫ lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u})) =
        SSet.const v ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.ι₀]
      · simp [SSet.ι₀, stdSimplex.δ_one_eq_const, SSet.comp_const]
    rw [h, Category.assoc, h₀, SSet.const_comp, SSet.yonedaEquiv_const],
  by
    change X.δ 0 (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u})) ≫ H)) =
      F₁.app (op ⦋0⦌) v
    rw [← stdSimplex.yonedaEquiv_δ_comp _ (0 : Fin 2), ← Category.assoc]
    have h : stdSimplex.δ (0 : Fin 2) ≫ lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u})) =
        SSet.const v ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.ι₁]
      · simp [SSet.ι₁, stdSimplex.δ_zero_eq_const, SSet.comp_const]
    rw [h, Category.assoc, h₁, SSet.const_comp, SSet.yonedaEquiv_const]⟩

set_option maxHeartbeats 600000 in
/-- Naturality square in `X.HomotopyCategory` extracted from any cylinder `H : Y ⊗ Δ[1] ⟶ X`
along an edge `e : Edge a b` in `Y`. -/
private theorem cylinder_naturality_square {Y X : SSet.{u}} [X.Quasicategory]
    {F₀ F₁ : Y ⟶ X} (H : Y ⊗ (Δ[1] : SSet.{u}) ⟶ X)
    (h₀ : SSet.ι₀ ≫ H = F₀) (h₁ : SSet.ι₁ ≫ H = F₁)
    {a b : Y _⦋0⦌} (e : Edge a b) :
    HomotopyCategory.homMk (e.map F₀) ≫ HomotopyCategory.homMk (cylinderCompEdge H h₀ h₁ b) =
      HomotopyCategory.homMk (cylinderCompEdge H h₀ h₁ a) ≫ HomotopyCategory.homMk (e.map F₁) := by
  let e' : (Δ[1] : SSet.{u}) ⟶ Y := SSet.yonedaEquiv.symm e.edge
  let sq : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X := (e' ▷ (Δ[1] : SSet.{u})) ≫ H
  let loMap : (Δ[2] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
    lift (SSet.stdSimplex.map (SimplexCategory.σ (1 : Fin 2)))
      (SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 2)))
  let hiMap : (Δ[2] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
    lift (SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 2)))
      (SSet.stdSimplex.map (SimplexCategory.σ (1 : Fin 2)))
  have ha : e'.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = a := by
    have h1 : e'.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
        SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e') := by
      rw [stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_const]
    rw [h1, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    exact e.src_eq
  have hb : e'.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = b := by
    have h1 : e'.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
        SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ e') := by
      rw [stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_const]
    rw [h1, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    exact e.tgt_eq
  let diagMap : (Δ[1] : SSet.{u}) ⟶ X := lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 (Δ[1] : SSet.{u})) ≫ sq
  let diag : Edge (F₀.app (op ⦋0⦌) a) (F₁.app (op ⦋0⦌) b) :=
    ⟨SSet.yonedaEquiv diagMap, by
      change X.δ 1 (SSet.yonedaEquiv diagMap) = F₀.app (op ⦋0⦌) a
      rw [← stdSimplex.yonedaEquiv_δ_comp diagMap (1 : Fin 2)]
      dsimp only [diagMap, sq]
      have h : (stdSimplex.δ (1 : Fin 2) ≫ lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 (Δ[1] : SSet.{u}))) ≫
          (e' ▷ (Δ[1] : SSet.{u})) = SSet.const a ≫ SSet.ι₀ := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, whiskerRight_fst, Category.assoc, lift_fst_assoc, Category.id_comp,
            stdSimplex.δ_one_eq_const, SSet.const_comp, ha]
          simp [SSet.ι₀]
        · simp [SSet.ι₀, stdSimplex.δ_one_eq_const, SSet.comp_const]
      rw [← Category.assoc, ← Category.assoc, h, Category.assoc, h₀, SSet.const_comp,
        SSet.yonedaEquiv_const],
    by
      change X.δ 0 (SSet.yonedaEquiv diagMap) = F₁.app (op ⦋0⦌) b
      rw [← stdSimplex.yonedaEquiv_δ_comp diagMap (0 : Fin 2)]
      dsimp only [diagMap, sq]
      have h : (stdSimplex.δ (0 : Fin 2) ≫ lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 (Δ[1] : SSet.{u}))) ≫
          (e' ▷ (Δ[1] : SSet.{u})) = SSet.const b ≫ SSet.ι₁ := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, whiskerRight_fst, Category.assoc, lift_fst_assoc, Category.id_comp,
            stdSimplex.δ_zero_eq_const, SSet.const_comp, hb]
          simp [SSet.ι₁]
        · simp [SSet.ι₁, stdSimplex.δ_zero_eq_const, SSet.comp_const]
      rw [← Category.assoc, ← Category.assoc, h, Category.assoc, h₁, SSet.const_comp,
        SSet.yonedaEquiv_const]⟩
  have hCompA : SSet.yonedaEquiv.symm (cylinderCompEdge H h₀ h₁ a).edge =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u})) ≫ sq := by
    have hEdge : (cylinderCompEdge H h₀ h₁ a).edge =
        SSet.yonedaEquiv (lift (SSet.const a) (𝟙 (Δ[1] : SSet.{u})) ≫ H) := rfl
    rw [hEdge, Equiv.symm_apply_apply]
    dsimp only [sq]
    rw [← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp only [lift_fst, Category.assoc, whiskerRight_fst, lift_fst_assoc, SSet.const_comp, ha]
    · simp
  have hCompB : SSet.yonedaEquiv.symm (cylinderCompEdge H h₀ h₁ b).edge =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) ≫ sq := by
    have hEdge : (cylinderCompEdge H h₀ h₁ b).edge =
        SSet.yonedaEquiv (lift (SSet.const b) (𝟙 (Δ[1] : SSet.{u})) ≫ H) := rfl
    rw [hEdge, Equiv.symm_apply_apply]
    dsimp only [sq]
    rw [← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp only [lift_fst, Category.assoc, whiskerRight_fst, lift_fst_assoc, SSet.const_comp, hb]
    · simp
  have hTop : SSet.yonedaEquiv.symm (e.map F₀).edge = SSet.ι₀ ≫ sq := by
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
    dsimp only [sq, e']
    rw [← Category.assoc, SSet.ι₀_comp, Category.assoc, h₀]
  have hBot : SSet.yonedaEquiv.symm (e.map F₁).edge = SSet.ι₁ ≫ sq := by
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
    dsimp only [sq, e']
    rw [← Category.assoc, SSet.ι₁_comp, Category.assoc, h₁]
  have hLo2 : stdSimplex.δ (2 : Fin 3) ≫ loMap = SSet.ι₀ := by
    apply CartesianMonoidalCategory.hom_ext <;>
      (apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl)
  have hLo0 : stdSimplex.δ (0 : Fin 3) ≫ loMap =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) := by
    apply CartesianMonoidalCategory.hom_ext <;>
      (apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl)
  have hLo1 : stdSimplex.δ (1 : Fin 3) ≫ loMap =
      lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 (Δ[1] : SSet.{u})) := by
    apply CartesianMonoidalCategory.hom_ext <;>
      (apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl)
  have hHi2 : stdSimplex.δ (2 : Fin 3) ≫ hiMap =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u})) := by
    apply CartesianMonoidalCategory.hom_ext <;>
      (apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl)
  have hHi0 : stdSimplex.δ (0 : Fin 3) ≫ hiMap = SSet.ι₁ := by
    apply CartesianMonoidalCategory.hom_ext <;>
      (apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl)
  have hHi1 : stdSimplex.δ (1 : Fin 3) ≫ hiMap =
      lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 (Δ[1] : SSet.{u})) := by
    apply CartesianMonoidalCategory.hom_ext <;>
      (apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl)
  let σLo : Edge.CompStruct (e.map F₀) (cylinderCompEdge H h₀ h₁ b) diag :=
    { simplex := SSet.yonedaEquiv (loMap ≫ sq)
      d₂ := by
        change X.δ 2 (SSet.yonedaEquiv (loMap ≫ sq)) = (e.map F₀).edge
        rw [← stdSimplex.yonedaEquiv_δ_comp (loMap ≫ sq) (2 : Fin 3), ← Category.assoc, hLo2,
          ← hTop, Equiv.apply_symm_apply]
      d₀ := by
        change X.δ 0 (SSet.yonedaEquiv (loMap ≫ sq)) = (cylinderCompEdge H h₀ h₁ b).edge
        rw [← stdSimplex.yonedaEquiv_δ_comp (loMap ≫ sq) (0 : Fin 3), ← Category.assoc, hLo0,
          ← hCompB, Equiv.apply_symm_apply]
      d₁ := by
        change X.δ 1 (SSet.yonedaEquiv (loMap ≫ sq)) = SSet.yonedaEquiv diagMap
        rw [← stdSimplex.yonedaEquiv_δ_comp (loMap ≫ sq) (1 : Fin 3), ← Category.assoc, hLo1] }
  let σHi : Edge.CompStruct (cylinderCompEdge H h₀ h₁ a) (e.map F₁) diag :=
    { simplex := SSet.yonedaEquiv (hiMap ≫ sq)
      d₂ := by
        change X.δ 2 (SSet.yonedaEquiv (hiMap ≫ sq)) = (cylinderCompEdge H h₀ h₁ a).edge
        rw [← stdSimplex.yonedaEquiv_δ_comp (hiMap ≫ sq) (2 : Fin 3), ← Category.assoc, hHi2,
          ← hCompA, Equiv.apply_symm_apply]
      d₀ := by
        change X.δ 0 (SSet.yonedaEquiv (hiMap ≫ sq)) = (e.map F₁).edge
        rw [← stdSimplex.yonedaEquiv_δ_comp (hiMap ≫ sq) (0 : Fin 3), ← Category.assoc, hHi0,
          ← hBot, Equiv.apply_symm_apply]
      d₁ := by
        change X.δ 1 (SSet.yonedaEquiv (hiMap ≫ sq)) = SSet.yonedaEquiv diagMap
        rw [← stdSimplex.yonedaEquiv_δ_comp (hiMap ≫ sq) (1 : Fin 3), ← Category.assoc, hHi1] }
  exact (HomotopyCategory.homMk_comp_homMk σLo).trans (HomotopyCategory.homMk_comp_homMk σHi).symm

set_option maxHeartbeats 600000 in
/-- Transport `IsExactPointedPair` backward along an equivalence cylinder
`H : X ⊗ Δ[1] ⟶ X` from `F` (`ι₀ ≫ H = F`) to `𝟙 X` (`ι₁ ≫ H = 𝟙 X`). -/
theorem IsExactPointedPair.of_equivalenceCylinder {X : SSet.{u}} [X.Quasicategory]
    {F : X ⟶ X} (H : X ⊗ (Δ[1] : SSet.{u}) ⟶ X)
    (hH : IsEquivalenceCylinder H) (h₀ : SSet.ι₀ ≫ H = F) (h₁ : SSet.ι₁ ≫ H = 𝟙 X)
    {t : X _⦋0⦌} {A B C : PointedVertex X t}
    (α : PointedMorphism A B) (β : PointedMorphism B C)
    (hExact : IsExactPointedPair (α.map F) (β.map F)) :
    IsExactPointedPair α β := by
  obtain ⟨K₀, αBar₀, hFac₀, hEpi₀⟩ := hExact
  -- Transport `arrowCoherentSquare K₀.square` along the base equivalence cylinder
  -- `(cospanEdges β.edge C.point ▷ Δ[1]) ≫ H`.
  let i : (Λ[2, 2] : SSet.{u}) ⟶ simplicialLeftCone (Λ[2, 2] : SSet.{u}) :=
    simplicialJoinInr (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u})
  let : Mono i := LeanFormalizations.Quasicategories.mono_inr _ _
  let ε : (Λ[2, 2] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ X :=
    (cospanEdges β.edge C.point ▷ (Δ[1] : SSet.{u})) ≫ H
  have hInrK₀ : i ≫ arrowCoherentSquare K₀.square = cospanEdges (β.edge.map F) (C.point.map F) := by
    apply SSet.horn₂₂.isPushout.hom_ext
    · rw [(arrowCoherentSquare_cospan_legs K₀.square).1, K₀.bottom_eq,
        cospanEdges, SSet.horn₂₂.isPushout.inl_desc]; rfl
    · rw [(arrowCoherentSquare_cospan_legs K₀.square).2, K₀.right_eq,
        cospanEdges, SSet.horn₂₂.isPushout.inr_desc]; rfl
  have hEnd₀ : SSet.ι₀ ≫ ε = i ≫ arrowCoherentSquare K₀.square := by
    dsimp only [ε]
    rw [SSet.ι₀_comp_assoc, h₀, cospanEdges_postcomp, hInrK₀]
  have hε : IsEquivalenceCylinder ε := by
    apply (isEquivalenceCylinder_iff ε).2
    intro v
    have hEq := (isEquivalenceCylinder_iff H).1 hH ((cospanEdges β.edge C.point).app (op ⦋0⦌) v)
    have hEdge : cylinderEdge ε v = cylinderEdge H ((cospanEdges β.edge C.point).app (op ⦋0⦌) v) := by
      dsimp only [ε, cylinderEdge]
      rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
    exact isIso_homMk_of_edge_eq _ _ (by rw [Edge.mk'_edge, Edge.mk'_edge, hEdge]) hEq
  obtain ⟨E, hE₀, hEbase, hEinv⟩ :=
    LeanFormalizations.Quasicategories.exists_equivalenceCylinder_extension_of_mono
      i (arrowCoherentSquare K₀.square) ε hEnd₀ ((isIso_homMk_iff_nonempty_invStruct _).1 hε)
  have hE : IsEquivalenceCylinder E := (isIso_homMk_iff_nonempty_invStruct _).2 hEinv
  let q : simplicialLeftCone (Λ[2, 2] : SSet.{u}) ⟶ X := SSet.ι₁ ≫ E
  have hqLim : IsLimitDiagram q :=
    (limitDiagram_iff_of_equivalenceCylinder E hE).1 (hE₀.symm ▸
      (isCartesianEdge_arrowTarget_iff_isLimitDiagram K₀.square).1 K₀.isCartesian)
  have hqBase : i ≫ q = cospanEdges β.edge C.point := by
    dsimp only [q]
    rw [← SSet.ι₁_comp_assoc, hEbase]
    dsimp only [ε]
    rw [SSet.ι₁_comp_assoc, h₁, Category.comp_id]
  let K : KernelSquare β := kernelSquareOfLimitCone β q hqLim hqBase
  -- Extract the naturality square on the left edge `K₀.inclusion` vs `K.inclusion` from `E`.
  let leftLeg : (Δ[1] : SSet.{u}) ⟶ simplicialLeftCone (Λ[2, 2] : SSet.{u}) :=
    lift (𝟙 (Δ[1] : SSet.{u}))
      (stdSimplex.isTerminalObj₀.from Δ[1] ≫ stdSimplex.δ (1 : Fin 2)) ≫
      horn22LeftConeIsoSquare.inv
  let Eleft : (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ X := (leftLeg ▷ (Δ[1] : SSet.{u})) ≫ E
  have hEleft₀ : SSet.ι₀ ≫ Eleft = SSet.yonedaEquiv.symm K₀.inclusion.edge := by
    dsimp only [Eleft, leftLeg]
    rw [SSet.ι₀_comp_assoc, hE₀, arrowCoherentSquare_eq_horn22LeftConeIsoSquare,
      Category.assoc, Iso.inv_hom_id_assoc, ← arrowVertexEquiv_δ_comp K₀.square 1, K₀.left_eq]
  have hEleft₁ : SSet.ι₁ ≫ Eleft = SSet.yonedaEquiv.symm K.inclusion.edge := by
    dsimp only [Eleft, leftLeg]
    rw [SSet.ι₁_comp_assoc]
    have hArrow : arrowCoherentSquare K.square = q := by
      rw [arrowCoherentSquare_eq_horn22LeftConeIsoSquare]
      change horn22LeftConeIsoSquare.hom ≫ uncurry (curry (horn22LeftConeIsoSquare.inv ≫ q)) = q
      rw [uncurry_curry, Iso.hom_inv_id_assoc]
    change (lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from Δ[1] ≫ stdSimplex.δ (1 : Fin 2)) ≫
      horn22LeftConeIsoSquare.inv) ≫ q = SSet.yonedaEquiv.symm K.inclusion.edge
    rw [← hArrow, arrowCoherentSquare_eq_horn22LeftConeIsoSquare, Category.assoc,
      Iso.inv_hom_id_assoc, ← arrowVertexEquiv_δ_comp K.square 1, K.left_eq]
  let v0 : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let v1 : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
  let eKraw := cylinderCompEdge Eleft hEleft₀ hEleft₁ v0
  let eBraw := cylinderCompEdge Eleft hEleft₀ hEleft₁ v1
  have hEdgeApp0 {u₁ u₂ : X _⦋0⦌} (p : Edge u₁ u₂) :
      (SSet.yonedaEquiv.symm p.edge : (Δ[1] : SSet.{u}) ⟶ X).app (op ⦋0⦌) v0 = u₁ := by
    have h1 : (SSet.yonedaEquiv.symm p.edge : (Δ[1] : SSet.{u}) ⟶ X).app (op ⦋0⦌) v0 =
        SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm p.edge) := by
      rw [stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_const]
    rw [h1, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]; exact p.src_eq
  have hEdgeApp1 {u₁ u₂ : X _⦋0⦌} (p : Edge u₁ u₂) :
      (SSet.yonedaEquiv.symm p.edge : (Δ[1] : SSet.{u}) ⟶ X).app (op ⦋0⦌) v1 = u₂ := by
    have h1 : (SSet.yonedaEquiv.symm p.edge : (Δ[1] : SSet.{u}) ⟶ X).app (op ⦋0⦌) v1 =
        SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm p.edge) := by
      rw [stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_const]
    rw [h1, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]; exact p.tgt_eq
  have hSrc0 : (SSet.yonedaEquiv.symm K₀.inclusion.edge : (Δ[1] : SSet.{u}) ⟶ X).app (op ⦋0⦌) v0 =
      K₀.obj := hEdgeApp0 K₀.inclusion
  have hSrc1 : (SSet.yonedaEquiv.symm K.inclusion.edge : (Δ[1] : SSet.{u}) ⟶ X).app (op ⦋0⦌) v0 =
      K.obj := hEdgeApp0 K.inclusion
  have hTgt0 : (SSet.yonedaEquiv.symm K₀.inclusion.edge : (Δ[1] : SSet.{u}) ⟶ X).app (op ⦋0⦌) v1 =
      F.app (op ⦋0⦌) B.obj := hEdgeApp1 K₀.inclusion
  have hTgt1 : (SSet.yonedaEquiv.symm K.inclusion.edge : (Δ[1] : SSet.{u}) ⟶ X).app (op ⦋0⦌) v1 =
      B.obj := hEdgeApp1 K.inclusion
  let eK : Edge K₀.obj K.obj := ⟨eKraw.edge, eKraw.src_eq.trans hSrc0, eKraw.tgt_eq.trans hSrc1⟩
  let eB : Edge (F.app (op ⦋0⦌) B.obj) B.obj :=
    ⟨eBraw.edge, eBraw.src_eq.trans hTgt0, eBraw.tgt_eq.trans hTgt1⟩
  have heKIso : IsIso (HomotopyCategory.homMk eK) := by
    have hEq := (isEquivalenceCylinder_iff E).1 hE (leftLeg.app (op ⦋0⦌) v0)
    have hEd : eK.edge = cylinderEdge E (leftLeg.app (op ⦋0⦌) v0) := by
      change cylinderEdge Eleft v0 = _
      dsimp only [Eleft, cylinderEdge]
      rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
    exact isIso_homMk_of_edge_eq _ _ (by rw [Edge.mk'_edge, hEd]) hEq
  -- Compare `eB` with `comp B.obj` from `H`: on `v1`, `leftLeg` lands in `Λ[2, 2]` where `E` agrees with `ε`.
  have heBEq : eB.edge = (cylinderCompEdge H h₀ h₁ B.obj).edge := by
    change cylinderEdge Eleft v1 = cylinderEdge H B.obj
    have hV1 : leftLeg.app (op ⦋0⦌) v1 =
        i.app (op ⦋0⦌) (SSet.horn₂₂.ι₀₂.app (op ⦋0⦌) v0) := by
      apply (horn22LeftConeIsoSquare.app (op ⦋0⦌)).toEquiv.injective
      change ((leftLeg ≫ horn22LeftConeIsoSquare.hom).app (op ⦋0⦌) v1) =
        ((SSet.horn₂₂.ι₀₂ ≫ i ≫ horn22LeftConeIsoSquare.hom).app (op ⦋0⦌) v0)
      dsimp only [leftLeg]
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      have hSqI : SSet.horn₂₂.ι₀₂ ≫ i ≫ horn22LeftConeIsoSquare.hom =
          lift (SSet.const (MonomorphismCriteria.iv (1 : Fin 2))) (𝟙 (Δ[1] : SSet.{u})) := by
        have h1 := (arrowCoherentSquare_cospan_legs (curry (𝟙 ((Δ[1] : SSet.{u}) ⊗ Δ[1])))).1
        rw [arrowCoherentSquare_eq_horn22LeftConeIsoSquare, uncurry_curry, Category.comp_id] at h1
        rw [MonomorphismCriteria.curry_arrowEndpoint_eq _ 1, uncurry_curry, Category.comp_id] at h1
        exact h1
      rw [hSqI]
      apply Prod.ext <;> (apply stdSimplex.obj₀Equiv.injective; decide)
    have hValB : (cospanEdges β.edge C.point).app (op ⦋0⦌) (SSet.horn₂₂.ι₀₂.app (op ⦋0⦌) v0) =
        B.obj := by
      change ((SSet.horn₂₂.ι₀₂ ≫ cospanEdges β.edge C.point).app (op ⦋0⦌) v0) = B.obj
      rw [cospanEdges, SSet.horn₂₂.isPushout.inl_desc]
      exact hEdgeApp0 β.edge
    dsimp only [Eleft, cylinderEdge]
    rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp, hV1,
      ← SSet.const_comp, ← CartesianMonoidalCategory.lift_whiskerRight, Category.assoc, hEbase]
    dsimp only [ε]
    rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp, hValB]
  -- Naturality square `K₀.inclusion ≫ comp B = eK ≫ K.inclusion` from `cylinder_naturality_square Eleft`.
  have hSqK : HomotopyCategory.homMk K₀.inclusion ≫ HomotopyCategory.homMk (cylinderCompEdge H h₀ h₁ B.obj) =
      HomotopyCategory.homMk eK ≫ HomotopyCategory.homMk K.inclusion := by
    let hId : Edge (X := (Δ[1] : SSet.{u})) v0 v1 :=
      ⟨SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})),
        by change (Δ[1] : SSet.{u}).δ 1 (SSet.yonedaEquiv (𝟙 _)) = v0
           rw [← stdSimplex.yonedaEquiv_δ_comp _ (1 : Fin 2), Category.comp_id,
             stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_const],
        by change (Δ[1] : SSet.{u}).δ 0 (SSet.yonedaEquiv (𝟙 _)) = v1
           rw [← stdSimplex.yonedaEquiv_δ_comp _ (0 : Fin 2), Category.comp_id,
             stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_const]⟩
    have hNat := cylinder_naturality_square Eleft hEleft₀ hEleft₁ hId
    have h0Eq : (hId.map (SSet.yonedaEquiv.symm K₀.inclusion.edge)).edge = K₀.inclusion.edge := by
      rw [Edge.map_edge]
      show (SSet.yonedaEquiv.symm K₀.inclusion.edge).app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) = _
      rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
    have h1Eq : (hId.map (SSet.yonedaEquiv.symm K.inclusion.edge)).edge = K.inclusion.edge := by
      rw [Edge.map_edge]
      show (SSet.yonedaEquiv.symm K.inclusion.edge).app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) = _
      rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
    have heB' : eB = cylinderCompEdge H h₀ h₁ B.obj := Edge.ext heBEq
    have hStep : HomotopyCategory.homMk K₀.inclusion ≫ HomotopyCategory.homMk eB =
        HomotopyCategory.homMk eK ≫ HomotopyCategory.homMk K.inclusion := by
      have hRel : ∀ {u₁ u₂ v₁ v₂ : X _⦋0⦌} (hu : u₁ = u₂) (hv : v₁ = v₂)
          (p : Edge u₁ v₁) (q : Edge u₂ v₂), p.edge = q.edge →
          HomotopyCategory.homMk q = eqToHom (congrArg HomotopyCategory.mk hu.symm) ≫
            HomotopyCategory.homMk p ≫ eqToHom (congrArg HomotopyCategory.mk hv) := by
        rintro _ _ _ _ rfl rfl p q hpq
        have : p = q := Edge.ext hpq
        subst this; simp
      have hA0 := hRel hSrc0 hTgt0 (hId.map (SSet.yonedaEquiv.symm K₀.inclusion.edge)) K₀.inclusion h0Eq
      have hA1 := hRel hSrc1 hTgt1 (hId.map (SSet.yonedaEquiv.symm K.inclusion.edge)) K.inclusion h1Eq
      have hE0 := hRel hSrc0 hSrc1 eKraw eK rfl
      have hE1 := hRel hTgt0 hTgt1 eBraw eB rfl
      rw [hA0, hE1, hE0, hA1]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [← Category.assoc (HomotopyCategory.homMk _), hNat, Category.assoc]
    rwa [heB'] at hStep
  -- Naturality square for `α.edge` from `H`.
  let compA : Edge (A.map F).obj A.obj := cylinderCompEdge H h₀ h₁ A.obj
  let compB : Edge (B.map F).obj B.obj := cylinderCompEdge H h₀ h₁ B.obj
  have hcompAIso : IsIso (HomotopyCategory.homMk compA) :=
    isIso_homMk_of_edge_eq (Edge.mk' (cylinderEdge H A.obj)) compA rfl
      ((isEquivalenceCylinder_iff H).1 hH A.obj)
  have hcompBIso : IsIso (HomotopyCategory.homMk compB) :=
    isIso_homMk_of_edge_eq (Edge.mk' (cylinderEdge H B.obj)) compB rfl
      ((isEquivalenceCylinder_iff H).1 hH B.obj)
  have hSqα : HomotopyCategory.homMk (α.edge.map F) ≫ HomotopyCategory.homMk compB =
      HomotopyCategory.homMk compA ≫ HomotopyCategory.homMk α.edge := by
    have h := cylinder_naturality_square H h₀ h₁ α.edge
    have hIdMap : α.edge.map (𝟙 X) = α.edge := Edge.ext rfl
    rwa [hIdMap] at h
  let : IsIso (HomotopyCategory.homMk compA) := hcompAIso
  let : IsIso (HomotopyCategory.homMk compB) := hcompBIso
  let : IsIso (HomotopyCategory.homMk eK) := heKIso
  obtain ⟨αBarRaw, hαBar⟩ := exists_edge_of_homotopyCategory_hom
    (inv (HomotopyCategory.homMk compA) ≫ HomotopyCategory.homMk αBar₀ ≫ HomotopyCategory.homMk eK)
  let αBar : Edge A.obj K.obj := αBarRaw
  have hαBar' : HomotopyCategory.homMk αBar =
      inv (HomotopyCategory.homMk compA) ≫ HomotopyCategory.homMk αBar₀ ≫ HomotopyCategory.homMk eK :=
    hαBar
  have hComm : HomotopyCategory.homMk αBar₀ ≫ HomotopyCategory.homMk eK =
      HomotopyCategory.homMk compA ≫ HomotopyCategory.homMk αBar := by
    rw [hαBar', IsIso.hom_inv_id_assoc]
  have hFac : HomotopyCategory.homMk αBar ≫ HomotopyCategory.homMk K.inclusion =
      HomotopyCategory.homMk α.edge := by
    apply (cancel_epi (HomotopyCategory.homMk compA)).1
    calc HomotopyCategory.homMk compA ≫ HomotopyCategory.homMk αBar ≫ HomotopyCategory.homMk K.inclusion
        = (HomotopyCategory.homMk compA ≫ HomotopyCategory.homMk αBar) ≫
            HomotopyCategory.homMk K.inclusion := (Category.assoc _ _ _).symm
      _ = (HomotopyCategory.homMk αBar₀ ≫ HomotopyCategory.homMk eK) ≫
            HomotopyCategory.homMk K.inclusion := by rw [← hComm]
      _ = HomotopyCategory.homMk αBar₀ ≫ (HomotopyCategory.homMk eK ≫
            HomotopyCategory.homMk K.inclusion) := Category.assoc _ _ _
      _ = HomotopyCategory.homMk αBar₀ ≫ (HomotopyCategory.homMk K₀.inclusion ≫
            HomotopyCategory.homMk compB) := by rw [← hSqK]
      _ = (HomotopyCategory.homMk αBar₀ ≫ HomotopyCategory.homMk K₀.inclusion) ≫
            HomotopyCategory.homMk compB := (Category.assoc _ _ _).symm
      _ = HomotopyCategory.homMk (α.edge.map F) ≫ HomotopyCategory.homMk compB := by
            exact congrArg (· ≫ HomotopyCategory.homMk compB) hFac₀
      _ = HomotopyCategory.homMk compA ≫ HomotopyCategory.homMk α.edge := hSqα
  have hEpi : IsEffectiveEpimorphism αBar :=
    (isEffectiveEpimorphism_iff_of_iso_square αBar₀ αBar (asIso (HomotopyCategory.homMk compA))
      (asIso (HomotopyCategory.homMk eK)) hComm).1 hEpi₀
  exact ⟨K, αBar, hFac, hEpi⟩

/-- **HTT Remark 6.5.1.4 / 6.5.1.5 localization reduction**: let `L : P ⟶ X` be a
left-exact localization with fully faithful right adjoint `G : X ⟶ P` (for example,
an ∞-topos presentation `P = PresheafAmbient.presheaves.{u, w} A`). If a pointed
pair `A --α--> B --β--> C` in `X` becomes exact after applying `G`, then it is
exact in `X`. -/
theorem isExactPointedPair_of_leftExactLocalization
    {P X : SSet.{v}} [P.Quasicategory] [X.Quasicategory]
    {L : P ⟶ X} {G : X ⟶ P}
    (hAdj : IsQuasicategoryLeftAdjoint L G)
    (hG : SimplicialMap.IsFullyFaithful G)
    (hL : IsLeftExact L)
    (hPLim : AdmitsFiniteColimits P.op)
    {t : X _⦋0⦌} {A B C : PointedVertex X t}
    (α : PointedMorphism A B) (β : PointedMorphism B C)
    (hExact : IsExactPointedPair (α.map G) (β.map G)) :
    IsExactPointedPair α β := by
  let : P.op.Quasicategory := quasicategory_op
  let : X.op.Quasicategory := quasicategory_op
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hAdj.op
  have hPush : IsExactPointedPair (α.map (G ≫ L)) (β.map (G ≫ L)) :=
    hExact.map
      (fun q hq ↦ (isLeftExact_iff_preservesFiniteLimitDiagrams hPLim L).1 hL
        (Λ[2, 2] : SSet.{v}) q hq)
      (fun _ ↦ hL.isLeftExactAt _)
      (fun q hq ↦ hAdj.isColimitDiagram_comp q hq)
  have hCyl : IsEquivalenceCylinder η.opCounit.h := by
    have h := η.isEquivalenceCylinder_whisker_opCounit hη hG (𝟙 X)
    simpa only [MonoidalCategory.id_whiskerRight, Category.id_comp] using h
  exact IsExactPointedPair.of_equivalenceCylinder η.opCounit.h hCyl
    η.opCounit.h₀ η.opCounit.h₁ α β hPush

/-- **Point-slice ∞-topos reduction (HTT Remark 6.5.1.5)**: for any left-exact
localization `L : P ⟶ X` with fully faithful right adjoint `G : X ⟶ P` and any
base vertex `x : X₀` (with geometric realizations in `X` and `P`), a pointed pair
in `pointSlice X x` is exact whenever its image under
`pointSliceMap G x : pointSlice X x ⟶ pointSlice P (G x)` is exact in
`pointSlice P (G x)`. -/
theorem isExactPointedPair_pointSlice_of_leftExactLocalization
    {P X : SSet.{v}} [P.Quasicategory] [X.Quasicategory]
    {L : P ⟶ X} {G : X ⟶ P}
    (hAdj : IsQuasicategoryLeftAdjoint L G)
    (hG : SimplicialMap.IsFullyFaithful G)
    (hL : IsLeftExact L)
    (hPLim : AdmitsFiniteColimits P.op)
    (hPColim : ∀ p : (simplexCategoryNerve.{v}).op ⟶ P, ∃ c, IsInfinityColimit p c)
    (hXColim : ∀ p : (simplexCategoryNerve.{v}).op ⟶ X, ∃ c, IsInfinityColimit p c)
    (x : X _⦋0⦌)
    {t : (pointSlice X x) _⦋0⦌} {A B C : PointedVertex (pointSlice X x) t}
    (α : PointedMorphism A B) (β : PointedMorphism B C)
    (hExact : IsExactPointedPair (α.map (pointSliceMap G x)) (β.map (pointSliceMap G x))) :
    IsExactPointedPair α β := by
  let : (pointSlice X x).Quasicategory := quasicategory_simplicialOvercategory (pointClass x)
  let : (pointSlice P (G.app (op ⦋0⦌) x)).Quasicategory :=
    quasicategory_simplicialOvercategory (pointClass (G.app (op ⦋0⦌) x))
  rw [isExactPointedPair_pointSlice_iff_map_projection x hXColim]
  apply isExactPointedPair_of_leftExactLocalization hAdj hG hL hPLim
  have hProj := (isExactPointedPair_pointSlice_iff_map_projection (G.app (op ⦋0⦌) x) hPColim
    (α.map (pointSliceMap G x)) (β.map (pointSliceMap G x))).1 hExact
  have hComm : pointSliceMap G x ≫
      simplicialOvercategoryProjection (pointClass (G.app (op ⦋0⦌) x)) =
      simplicialOvercategoryProjection (pointClass x) ≫ G := by
    have h := pointSliceMapTo_projection G (x := x) (y := G.app (op ⦋0⦌) x) rfl
    simpa [pointSliceMapTo] using h
  have hMapEq {U V : SSet.{v}} [U.Quasicategory] [V.Quasicategory] {F₁ F₂ : U ⟶ V}
      (hF : F₁ = F₂) {t₀ : U _⦋0⦌} {A₀ B₀ C₀ : PointedVertex U t₀}
      (α₀ : PointedMorphism A₀ B₀) (β₀ : PointedMorphism B₀ C₀) :
      IsExactPointedPair (α₀.map F₁) (β₀.map F₁) ↔ IsExactPointedPair (α₀.map F₂) (β₀.map F₂) := by
    subst hF; rfl
  exact (hMapEq hComm α β).1 hProj

/-- **Full ∞-topos-to-`spaces.{u}` reduction**: for an accessible left-exact
presheaf localization `L : PresheafAmbient.presheaves.{u, w} A ⟶ X` (`G : X ⟶ P(A)`
fully faithful right adjoint), a pointed pair in `X` is exact whenever the
descended kernel factorization of `(α.map G, β.map G)` in `printedPresheaves A`
is pointwise point-surjective in `spaces.{u}`. -/
theorem isExactPointedPair_of_presheafLocalization_pointwise
    {A : SSet.{u}} {X : SSet.{max (u + 1) w}} [X.Quasicategory]
    {L : PresheafAmbient.presheaves.{u, w} A ⟶ X}
    {G : X ⟶ PresheafAmbient.presheaves.{u, w} A}
    (hAdj : IsQuasicategoryLeftAdjoint L G)
    (hG : SimplicialMap.IsFullyFaithful G)
    (hL : IsLeftExact L)
    {t : X _⦋0⦌} {U V W : PointedVertex X t}
    (α : PointedMorphism U V) (β : PointedMorphism V W)
    (K : KernelSquare (descendPointedMorphism (β.map G)))
    (αBar : Edge (descendPointedVertex (U.map G)).obj K.obj)
    (hFac : HomotopyCategory.homMk αBar ≫ HomotopyCategory.homMk K.inclusion =
      HomotopyCategory.homMk (descendPointedMorphism (α.map G)).edge)
    (hSurj : ∀ a : A _⦋0⦌,
      PointSurjective (αBar.map (evalAtVertex (ULift.up (opObjEquiv.symm a)) spaces.{u}))) :
    IsExactPointedPair α β := by
  have hPLim : AdmitsFiniteColimits (PresheafAmbient.presheaves.{u, w} A).op := by
    apply admitsFiniteColimits_op_iff_exists_isInfinityLimit.2
    intro J hJ p
    let : J.Finite := hJ
    let : FunctorToTypes.Small.{u} J := fun _ ↦ inferInstance
    obtain ⟨q, hq, hlim⟩ := PresheafAmbient.exists_limitDiagram A p
    refine ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨q, hq⟩,
      (isInfinityLimit_iff_isLimitDiagram p _).2 ?_⟩
    simpa only [Equiv.apply_symm_apply] using hlim
  exact isExactPointedPair_of_leftExactLocalization hAdj hG hL hPLim α β
    (isExactPointedPair_presheafAmbient_of_pointwise_pointSurjective A
      (α.map G) (β.map G) K αBar hFac hSurj)

/-!
## Auxiliary vanishing lemmas
-/

/-- **Auxiliary vanishing lemma in an ∞-topos** (not HTT Proposition 6.5.1.16(5)):
in a reflective left-exact localization `L : P ⟶ X` (`G : X ⟶ P` fully faithful),
if `A --α--> B --β--> C` is a pointed pair in `X` whose `G`-image is exact in `P`,
`t, A.obj, C.obj` are `(-2)`-truncated, and `B.obj` is `0`-truncated, then `B.obj`
is `(-2)`-truncated. -/
theorem isTruncatedObject_neg_two_of_leftExactLocalization
    {P X : SSet.{v}} [P.Quasicategory] [X.Quasicategory]
    {L : P ⟶ X} {G : X ⟶ P}
    (hAdj : IsQuasicategoryLeftAdjoint L G)
    (hG : SimplicialMap.IsFullyFaithful G)
    (hL : IsLeftExact L)
    (hPLim : AdmitsFiniteColimits P.op)
    {t : X _⦋0⦌} {A B C : PointedVertex X t}
    (α : PointedMorphism A B) (β : PointedMorphism B C)
    (hExact : IsExactPointedPair (α.map G) (β.map G))
    (ht : IsTruncatedObject (-2) t)
    (hA : IsTruncatedObject (-2) A.obj)
    (hB : IsTruncatedObject 0 B.obj)
    (hC : IsTruncatedObject (-2) C.obj) :
    IsTruncatedObject (-2) B.obj :=
  (isExactPointedPair_of_leftExactLocalization hAdj hG hL hPLim α β hExact).isTruncatedObject_neg_two_of_ends
    ht hA hB hC

/-- **Auxiliary vanishing lemma for `SphereTruncation`** (not HTT Proposition 6.5.1.16(5)):
if a `SphereTruncation` object `τ.object` in `pointSlice X x` sits in the middle of an exact
pointed pair (relative to a `(-2)`-truncated basepoint `t`) whose ends are `(-2)`-truncated,
then `HasTrivialHomotopyGroup x n`. -/
theorem SphereTruncation.hasTrivialHomotopyGroup_of_exact_ends
    {X : SSet.{v}} [X.Quasicategory] {x : X _⦋0⦌} {n : ℕ}
    (τ : SphereTruncation x n)
    {t : (pointSlice X x) _⦋0⦌}
    {A B C : PointedVertex (pointSlice X x) t}
    (hBobj : B.obj = τ.object)
    (α : PointedMorphism A B) (β : PointedMorphism B C)
    (hExact : IsExactPointedPair α β)
    (ht : IsTruncatedObject (-2) t)
    (hA : IsTruncatedObject (-2) A.obj)
    (hC : IsTruncatedObject (-2) C.obj) :
    HasTrivialHomotopyGroup x n := by
  let : (pointSlice X x).Quasicategory := quasicategory_simplicialOvercategory (pointClass x)
  exact τ.hasTrivialHomotopyGroup
    (hBobj ▸ hExact.isTruncatedObject_neg_two_of_ends ht hA (hBobj.symm ▸ τ.isDiscrete) hC)

end PointSliceAndLocalization

end

end HigherToposTheory.RelativeHomotopyBoundary
