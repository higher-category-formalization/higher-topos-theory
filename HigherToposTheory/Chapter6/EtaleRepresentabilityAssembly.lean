module

public import HigherToposTheory.Chapter6.EtaleRepresentabilityClassifier
public import HigherToposTheory.Chapter6.EtaleRepresentabilityTransport

/-!
# Assembled étale representability transport and mate cancellation (toward HTT Lemma 6.3.5.25)

This module assembles the two halves of the proof architecture toward
[HTT Lemma 6.3.5.25](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=648)
(April 9, 2017, printed pp. 630–631) on the mounted `LTop` / `lTopSheaves` / `largeSheaves` API:

- **Unit A (`EtaleRepresentabilityTransport`)**: local representability of the homotopy fiber
  `W = F_X ×_{G_X} 1` by an object `U : X`, pullback-pasting transport along every geometric
  morphism `f : Y ⟶ X` (`L W ≃ f^* U`), common-cospan and coherent pullback comparisons, objectwise
  fiber identification with `Map_Y(V, f^* U)`, and the generator test
  `E_{f^* U}(θ_F ∘ Lv)(r) = E_U(D_{f, F})(E_U(v) q)`.
- **Unit B (`EtaleRepresentabilityClassifier`)**: the coherent étale slice classifier interface
  `CoherentSliceClassifier` (taking the fiberwise comparison equivalences `fiber_comparison_equiv`
  and coCartesian edge preservation `preserves_cocartesian` as hypotheses) and its equivalence
  `T : A ≃ Fun^{ét}(Δ¹, LTop)` over `LTop` (modulo `#4991`'s full faithfulness of
  `EtaleSliceFunctor.etaleSliceFunctor` and `IsCocartesianFibration lTopEtaleArrowsSource`),
  marked Yoneda lifts `MarkedArrowOver α gρ`, `L ⊣ R` mate cancellation
  (`isIso_fiberComparison_of_mateSquare`), fiberwise equivalence detection
  (`isIso_markedYoneda_at_topos`), global equivalence `isEquivalenceEdge_markedYoneda_of_mateTransport`,
  and automatic sheafhood `isLTopSheaf_of_markedYoneda_equivalence`.

## What this assembly discharges

1. **`EtaleFiberData` (`exists_etaleFiberData`, `exists_etaleFiberData_of_point`)**:
   unconditionally packages the fiber pullback square `W = F_X ×_{G_X} tX`, representing object
   `U : X`, invertible comparison edge `δX : j_X(U) ≃ W`, and universal generator `q ∈ E_U(W)` from
   `HasEssentiallySmallFibersOnLTop.{u} α`.
2. **`EtaleTransportData` (`EtaleFiberData.transport`, `baseChangeRepEdge`,
   `isIso_baseChangeRepEdge`)**:
   unconditionally discharges, for every geometric morphism `f : Y ⟶ X` and every universal
   morphism `α` (`IsUniversalLTopSheafMorphism.{u} α`), the transported pullback square `sqY`, the
   invertible base-change comparison `γS = baseChangeRepEdge f U : L(j_X U) ≃ j_Y(f^* U)`, the
   objectwise fiber identification `evalLargeSheaf Y V (L W) ≅ Map_Y(V, f^* U)` for every `V : Y`,
   the transported generator `r ∈ E_{f^* U}(L W)` satisfying the tautological generator test and
   direct-image slice comparison identity, and invertible common-cospan fiber comparisons `γW`.
3. **Direct discharge of Unit B's `MarkedMateTransportData` (chosen-lift conditional endpoints)**:
   - `markedMateTransportData_of_etaleMarkedPrismData` and
     `markedMateTransportData_of_etaleMarkedCoherentPrismData` discharge all `δX`, `γS`, and `γW`
     invertibility obligations of `MarkedMateTransportData` directly from Unit A (via
     `exists_representingObject_of_fiberPullbackSquare`,
     `areHomotopic_smallToLargeSheaves_largeGeometricMorphism`, `exists_transportedPullbackSquare`,
     and `isIso_of_coherentPullbackComparison`).
   - **Primary conditional endpoints**:
     `isEquivalenceEdge_and_isLTopSheaf_of_etaleMarkedPrismData`,
     `isEquivalenceEdge_and_isLTopSheaf_of_etaleMarkedCoherentPrismData`, and the post-`U`
     chosen-lift existential corollary `exists_etaleRepresentability_of_chosenLift`. Given the
     chosen representing datum `d : EtaleFiberData α hX tX η` (producing `U = d.repObj` and its
     tautological generator) together with the specific generator-induced marked lift
     `m : MarkedArrowOver (lTopEdgeUnderlying α) gρ` and its terminal-stage pasting prism `P`,
     these deliver global equivalence `IsEquivalenceEdge β`, pointwise equivalence at every
     ∞-topos `v ∈ LTop`, automatic sheafhood `IsLTopSheaf H ∧ AreHomotopic H F`, and transported
     objectwise fiber identifications `Map_Y(V, f^* U)` along every geometric morphism `f : Y ⟶ X`.
   - **Stronger universal helper (explicitly qualified)**:
     `exists_etaleRepresentability_of_universal_and_markedPrism` is retained as a convenience
     helper fixing `(H, gρ)` before choosing `U` and requiring a prism for *every* `d` and *every*
     marked lift `m`; this is strictly stronger than HTT pp. 630–631 because a noninvertible
     endomorphism over `G` (e.g., a constant endomorphism of a two-point `U` in spaces) yields
     another marked lift that is not an equivalence.
   - **Combined conditional summary**:
     `etaleRepresentability_classifier_and_transport_summary` packages the separate conditional
     conclusions of `#4991`'s slice equivalence, `CoherentSliceClassifier.categoricalEquivalences_comparison`
     (which assumes `fiber_comparison_equiv`, `preserves_cocartesian`, and
     `IsCocartesianFibration lTopEtaleArrowsSource`), and the chosen-lift equivalence, pointwise
     equivalence, automatic sheafhood, and objectwise `Map_Y(V, f^* U)` fiber transport.

## Remaining open obligations for full HTT Lemma 6.3.5.25

- `#4991` full faithfulness of `EtaleSliceFunctor.etaleSliceFunctor` and construction of the
  global coCartesian fibration / `CoherentSliceClassifier` on `lTopEtaleArrowsSource` (discharging
  `fiber_comparison_equiv` and `preserves_cocartesian`).
- Mounting global representable sheaves `e_X, e_{X/U}` on `LTop` and constructing, for each
  chosen representing object `U` from `EtaleFiberData`, the specific tautological generator lift
  `m : e_{X/U} ⟶ F` over `G` together with its terminal-stage pasting prism
  `EtaleMarkedPrismData` (or `EtaleMarkedCoherentPrismData`).

## Attribution

- **u9lyfish**: native pullback-pasting transport, coherent pullback comparison, objectwise fiber
  identification, and generator test (`#3650#issuecomment-8131242486`).
- **Yonoha**: coherent slice classifier `T = (p, π, χ)`, marked Yoneda lift `β : e_{X/U} ⟶ F`
  over `G`, `L ⊣ R` mate cancellation, automatic sheafhood of `e_{X/U}`, and native-normalization
  mate transfer (`#3650#issuecomment-8031619232`, `#3650#issuecomment-8131642964`).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
  (IsFinal arrowEndpoint exists_edge_of_homotopyCategory_hom rightMappingSpace
   rightMappingSpace_kanComplex)
open HigherToposTheory.LargeUniverseToposSheaves
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.EtaleRepresentabilityTransport
open HigherToposTheory.EtaleRepresentabilityClassifier
open HigherToposTheory.SliceClassification
  (IsCartesianHom sourceMap homEdge)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory.EtaleRepresentabilityAssembly

noncomputable section

/-! ### Section 1: Underlying edge in `Fun(LTop, spaces)` and unconditional local fiber package -/

/-- The underlying morphism edge in `Fun(LTop.{u}, spaces.{u + 1})` of a 1-simplex
`α : Δ[1] ⟶ lTopSheaves.{u}`. -/
@[expose] def lTopEdgeUnderlying
    (α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})) :
    ((ihom (LTop.{u} : SSet.{u + 2})).obj spaces.{u + 1}).Edge
      (edgeSrc α).val (edgeTgt α).val :=
  (SSet.Edge.mk' (SSet.yonedaEquiv α)).map (lTopSheaves.{u}).ι

/-- The source of any morphism `α : Δ[1] ⟶ lTopSheaves.{u}` satisfies `IsLTopSheaf.{u}`. -/
theorem isLTopSheaf_edgeSrc
    (α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})) :
    IsLTopSheaf.{u}
      ((SSet.functionSpaceVertexEquiv (LTop.{u} : SSet.{u + 2}) spaces.{u + 1}).symm
        (edgeSrc α).val) :=
  (mem_lTopSheaves_obj_zero (edgeSrc α).val).1 (edgeSrc α).property

/-- Canonical base-change comparison edge `γ_S : L(j_X(U)) ⟶ j_Y(f^*(U))` in `largeSheaves.{u} Y`
extracted from Remark 6.3.5.18 (`areHomotopic_smallToLargeSheaves_largeGeometricMorphism`). -/
def baseChangeRepEdge {X Y : SSet.{u + 1}} (f : GeometricMorphism.{u, u + 1} Y X)
    (U : X _⦋0⦌) :
    let : X.Quasicategory := f.targetTopos.quasicategory
    let : Y.Quasicategory := f.sourceTopos.quasicategory
    (largeSheaves.{u} Y : SSet.{u + 2}).Edge
      (((largeGeometricMorphism.{u} f).inverseImage).app (op ⦋0⦌)
        (smallToLargeSheavesObj.{u} X U))
      (smallToLargeSheavesObj.{u} Y (f.inverseImage.app (op ⦋0⦌) U)) := by
  let : X.Quasicategory := f.targetTopos.quasicategory
  let : Y.Quasicategory := f.sourceTopos.quasicategory
  have hEx : ∃ e : (largeSheaves.{u} Y : SSet.{u + 2}).Edge
      (((largeGeometricMorphism.{u} f).inverseImage).app (op ⦋0⦌)
        (smallToLargeSheavesObj.{u} X U))
      (smallToLargeSheavesObj.{u} Y (f.inverseImage.app (op ⦋0⦌) U)),
      IsIso (homMk e) := by
    obtain ⟨eSq⟩ :=
      (areHomotopic_smallToLargeSheaves_largeGeometricMorphism.{u} f).nonempty_iso_app (ULift.up U)
    obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom eSq.hom
    exact ⟨e, he ▸ Iso.isIso_hom eSq⟩
  exact Classical.choose hEx

/-- The canonical base-change comparison edge `baseChangeRepEdge f U : L(j_X(U)) ⟶ j_Y(f^*(U))`
is unconditionally an equivalence in `largeSheaves.{u} Y`. -/
theorem isIso_baseChangeRepEdge {X Y : SSet.{u + 1}} (f : GeometricMorphism.{u, u + 1} Y X)
    (U : X _⦋0⦌) :
    let : X.Quasicategory := f.targetTopos.quasicategory
    let : Y.Quasicategory := f.sourceTopos.quasicategory
    IsIso (homMk (baseChangeRepEdge.{u} f U)) := by
  let : X.Quasicategory := f.targetTopos.quasicategory
  let : Y.Quasicategory := f.sourceTopos.quasicategory
  have hEx : ∃ e : (largeSheaves.{u} Y : SSet.{u + 2}).Edge
      (((largeGeometricMorphism.{u} f).inverseImage).app (op ⦋0⦌)
        (smallToLargeSheavesObj.{u} X U))
      (smallToLargeSheavesObj.{u} Y (f.inverseImage.app (op ⦋0⦌) U)),
      IsIso (homMk e) := by
    obtain ⟨eSq⟩ :=
      (areHomotopic_smallToLargeSheaves_largeGeometricMorphism.{u} f).nonempty_iso_app (ULift.up U)
    obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom eSq.hom
    exact ⟨e, he ▸ Iso.isIso_hom eSq⟩
  exact Classical.choose_spec hEx

/-- **Local fiber representability package (Unit A).**
Bundles the homotopy fiber `W = F_X ×_{G_X} tX` in `largeSheaves.{u} X`, its representing object
`U : X _⦋0⦌`, an explicit equivalence edge `δX : j_X(U) ≃ W`, and a universal generator
`q ∈ E_U(W)` corepresenting `evalLargeSheafπ₀.{u} X U`. -/
structure EtaleFiberData
    (α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2}))
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (tX : (largeSheaves.{u} X : SSet.{u + 2}) _⦋0⦌)
    (η : (largeSheaves.{u} X : SSet.{u + 2}).Edge tX
      ((lTopSheafRestriction.{u} hX).app (op ⦋0⦌) (edgeTgt α))) where
  /-- Fiber sheaf `W = F_X ×_{G_X} tX` in `largeSheaves.{u} X`. -/
  fiber : (largeSheaves.{u} X : SSet.{u + 2}) _⦋0⦌
  /-- Pullback square computing `fiber`. -/
  square : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ (largeSheaves.{u} X : SSet.{u + 2})
  /-- Projection `W ⟶ tX`. -/
  proj : (largeSheaves.{u} X : SSet.{u + 2}).Edge fiber tX
  /-- Top edge `v : W ⟶ F_X`. -/
  topEdge : (largeSheaves.{u} X : SSet.{u + 2}).Edge fiber
    ((lTopSheafRestriction.{u} hX).app (op ⦋0⦌) (edgeSrc α))
  /-- `square` is a pullback square in `largeSheaves.{u} X`. -/
  isPullback : IsPullbackSquare square
  /-- Explicit boundary edges of `square`. -/
  sides : IsSquareWithSides square proj topEdge η (lTopEdgeRestricted.{u} α hX)
  /-- Representing object `U : X _⦋0⦌` with `j_X(U) ≃ W`. -/
  repObj : X _⦋0⦌
  /-- Explicit equivalence edge `δ_X : j_X(U) ⟶ W` in `largeSheaves.{u} X`. -/
  δX : (largeSheaves.{u} X : SSet.{u + 2}).Edge
    (let : X.Quasicategory := hX.quasicategory; smallToLargeSheavesObj.{u} X repObj) fiber
  /-- `δ_X` is an equivalence in `largeSheaves.{u} X`. -/
  isIso_δX : IsIso (homMk δX)
  /-- Universal generator `q ∈ E_U(W)` corepresenting `evalLargeSheafπ₀.{u} X U`. -/
  gen : (evalLargeSheafπ₀.{u} X repObj).obj (SSet.HomotopyCategory.mk fiber)
  /-- Corepresentability of `evalLargeSheafπ₀.{u} X U` by `(fiber, gen)`. -/
  corep_gen : ∀ B : (largeSheaves.{u} X : SSet.{u + 2}) _⦋0⦌,
    Function.Bijective
      (fun h : SSet.HomotopyCategory.mk fiber ⟶ SSet.HomotopyCategory.mk B ↦
        (evalLargeSheafπ₀.{u} X repObj).map h gen)

/-- Unconditional construction of `EtaleFiberData` for any morphism `α : Δ[1] ⟶ lTopSheaves.{u}`
with essentially `u`-small homotopy fibers (`HasEssentiallySmallFibersOnLTop.{u} α`), any ∞-topos
`X`, final object `tX` in `largeSheaves.{u} X`, and section `η : tX ⟶ G_X`. -/
theorem exists_etaleFiberData
    {α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})}
    (hSmall : HasEssentiallySmallFibersOnLTop.{u} α)
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    {tX : (largeSheaves.{u} X : SSet.{u + 2}) _⦋0⦌}
    (htX : IsFinal (largeSheaves.{u} X : SSet.{u + 2}) tX)
    (η : (largeSheaves.{u} X : SSet.{u + 2}).Edge tX
      ((lTopSheafRestriction.{u} hX).app (op ⦋0⦌) (edgeTgt α))) :
    Nonempty (EtaleFiberData.{u} α hX tX η) := by
  let : X.Quasicategory := hX.quasicategory
  obtain ⟨W, sq, p, v, hPb, hSides⟩ := exists_fiberPullbackSquare.{u} α hX η
  obtain ⟨U, ⟨eW⟩⟩ :=
    exists_representingObject_of_fiberPullbackSquare.{u} hSmall hX htX hPb hSides
  obtain ⟨δX, hδX_eq⟩ := exists_edge_of_homotopyCategory_hom eW.inv
  have hδX_iso : IsIso (homMk δX) := hδX_eq ▸ Iso.isIso_inv eW
  obtain ⟨rep⟩ := nonempty_corepresentableBy_of_iso_smallToLargeSheaves.{u} eW
  refine ⟨⟨W, sq, p, v, hPb, hSides, U, δX, hδX_iso, rep.homEquiv (𝟙 _), fun B ↦ ?_⟩⟩
  have hFun : (fun h : SSet.HomotopyCategory.mk W ⟶ SSet.HomotopyCategory.mk B ↦
      (evalLargeSheafπ₀.{u} X U).map h (rep.homEquiv (𝟙 _))) = rep.homEquiv := by
    funext h
    rw [← rep.homEquiv_comp, Category.id_comp]
  rw [hFun]
  exact rep.homEquiv.bijective

/-- Unconditional construction of `EtaleFiberData` starting directly from any point `x` in
`G_X(t_X)` at a final object `t_X` of `X` (realizing `x` as a section `η : j_X(t_X) ⟶ G_X`). -/
theorem exists_etaleFiberData_of_point
    {α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})}
    (hSmall : HasEssentiallySmallFibersOnLTop.{u} α)
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    {t_X : X _⦋0⦌} (ht_X : IsFinal X t_X)
    (x : (spaces.vertexEquiv ((evalLargeSheaf.{u} X t_X).app (op ⦋0⦌)
      ((lTopSheafRestriction.{u} hX).app (op ⦋0⦌) (edgeTgt α)))).obj _⦋0⦌) :
    let : X.Quasicategory := hX.quasicategory
    ∃ η : (largeSheaves.{u} X : SSet.{u + 2}).Edge
        (smallToLargeSheavesObj.{u} X t_X)
        ((lTopSheafRestriction.{u} hX).app (op ⦋0⦌) (edgeTgt α)),
      IsFinal (largeSheaves.{u} X : SSet.{u + 2}) (smallToLargeSheavesObj.{u} X t_X) ∧
        Nonempty (EtaleFiberData.{u} α hX (smallToLargeSheavesObj.{u} X t_X) η) := by
  let : X.Quasicategory := hX.quasicategory
  obtain ⟨hFin, _, hSurj⟩ := exists_section_of_component.{u} hX ht_X
    ((lTopSheafRestriction.{u} hX).app (op ⦋0⦌) (edgeTgt α))
  obtain ⟨η, -⟩ := hSurj (π₀.mk x)
  exact ⟨η, hFin, exists_etaleFiberData.{u} hSmall hX hFin η⟩

/-! ### Section 2: Unconditional universal transport package along any `f : Y ⟶ X` -/

/-- **Universal transport package along `f : Y ⟶ X` (Unit A).**
Given `d : EtaleFiberData α hX tX η` and a universal morphism `α`, bundles:
1. the transported pullback square `squareY` in `largeSheaves.{u} Y` exhibiting `L d.fiber` as the
   fiber of `α_Y` over `botComp : L tX ⟶ G_Y` (`L tX` final),
2. the invertible base-change edge `baseChangeRepEdge f d.repObj : L(j_X U) ≃ j_Y(f^* U)`, and
3. the transported universal generator `r ∈ E_{f^* U}(L d.fiber)` with corepresentability,
   unique invertible Yoneda map `j_Y(f^* U) ≃ L d.fiber`, and the tautological generator identity
   `E_{f^* U}(θ_F ∘ Lv)(r) = E_U(D_{f, F})(E_U(v) q)`. -/
structure EtaleTransportData
    (α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2}))
    {X Y : SSet.{u + 1}} (f : GeometricMorphism.{u, u + 1} Y X)
    {tX : (largeSheaves.{u} X : SSet.{u + 2}) _⦋0⦌}
    {η : (largeSheaves.{u} X : SSet.{u + 2}).Edge tX
      ((lTopSheafRestriction.{u} f.targetTopos).app (op ⦋0⦌) (edgeTgt α))}
    (d : EtaleFiberData.{u} α f.targetTopos tX η) where
  /-- Transported pullback square in `largeSheaves.{u} Y`. -/
  squareY : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ (largeSheaves.{u} Y : SSet.{u + 2})
  /-- Top edge `L(W) ⟶ F_Y`. -/
  topComp : (largeSheaves.{u} Y : SSet.{u + 2}).Edge
    (((largeGeometricMorphism.{u} f).inverseImage).app (op ⦋0⦌) d.fiber)
    ((lTopSheafRestriction.{u} f.sourceTopos).app (op ⦋0⦌) (edgeSrc α))
  /-- Bottom edge `L(tX) ⟶ G_Y`. -/
  botComp : (largeSheaves.{u} Y : SSet.{u + 2}).Edge
    (((largeGeometricMorphism.{u} f).inverseImage).app (op ⦋0⦌) tX)
    ((lTopSheafRestriction.{u} f.sourceTopos).app (op ⦋0⦌) (edgeTgt α))
  /-- `squareY` is a pullback square in `largeSheaves.{u} Y`. -/
  isPullbackY : IsPullbackSquare squareY
  /-- Boundary edges of `squareY`. -/
  sidesY : IsSquareWithSides squareY
    (d.proj.map (largeGeometricMorphism.{u} f).inverseImage)
    topComp botComp (lTopEdgeRestricted.{u} α f.sourceTopos)
  /-- `L(tX)` is final in `largeSheaves.{u} Y`. -/
  isFinal_LtX : IsFinal (largeSheaves.{u} Y : SSet.{u + 2})
    (((largeGeometricMorphism.{u} f).inverseImage).app (op ⦋0⦌) tX)
  /-- Top edge factors as `L(v) ≫ θ_F`. -/
  homMk_topComp : homMk topComp =
    homMk (d.topEdge.map (largeGeometricMorphism.{u} f).inverseImage) ≫
      homMk (homEdge (lTopBaseChangeComparisonHomotopy.{u} f) (edgeSrc α))
  /-- Bottom edge factors as `L(η) ≫ θ_G`. -/
  homMk_botComp : homMk botComp =
    homMk (η.map (largeGeometricMorphism.{u} f).inverseImage) ≫
      homMk (homEdge (lTopBaseChangeComparisonHomotopy.{u} f) (edgeTgt α))
  /-- Transported generator `r ∈ E_{f^* U}(L W)`. -/
  transportedGen :
    (evalLargeSheafπ₀.{u} Y (f.inverseImage.app (op ⦋0⦌) d.repObj)).obj
      (SSet.HomotopyCategory.mk
        (((largeGeometricMorphism.{u} f).inverseImage).app (op ⦋0⦌) d.fiber))
  /-- `r` corepresents `evalLargeSheafπ₀.{u} Y (f^* U)` on `ho(largeSheaves Y)`. -/
  corep_transportedGen : ∀ B : (largeSheaves.{u} Y : SSet.{u + 2}) _⦋0⦌,
    Function.Bijective
      (fun k : SSet.HomotopyCategory.mk
          (((largeGeometricMorphism.{u} f).inverseImage).app (op ⦋0⦌) d.fiber) ⟶
          SSet.HomotopyCategory.mk B ↦
        (evalLargeSheafπ₀.{u} Y (f.inverseImage.app (op ⦋0⦌) d.repObj)).map k transportedGen)
  /-- Unique invertible Yoneda comparison `j_Y(f^* U) ≃ L W` sending the Yoneda generator to `r`. -/
  unique_yonedaIso_transportedGen :
    let : Y.Quasicategory := f.sourceTopos.quasicategory
    ∀ Y_rep : (evalLargeSheafπ₀.{u} Y (f.inverseImage.app (op ⦋0⦌) d.repObj)).CorepresentableBy
        (SSet.HomotopyCategory.mk
          (smallToLargeSheavesObj.{u} Y (f.inverseImage.app (op ⦋0⦌) d.repObj))),
      ∃! φ : SSet.HomotopyCategory.mk
            (smallToLargeSheavesObj.{u} Y (f.inverseImage.app (op ⦋0⦌) d.repObj)) ⟶
          SSet.HomotopyCategory.mk
            (((largeGeometricMorphism.{u} f).inverseImage).app (op ⦋0⦌) d.fiber),
        (evalLargeSheafπ₀.{u} Y (f.inverseImage.app (op ⦋0⦌) d.repObj)).map φ
          (Y_rep.homEquiv (𝟙 _)) = transportedGen ∧ IsIso φ
  /-- Tautological generator test `E_{f^* U}(θ_F ∘ L v)(r) = E_U(D_{f, F})(E_U(v) q)`. -/
  tautological_generatorTest :
    ∀ (F : (lTopSheaves.{u} : SSet.{u + 2}) _⦋0⦌)
      (v : SSet.HomotopyCategory.mk d.fiber ⟶
        SSet.HomotopyCategory.mk ((lTopSheafRestriction.{u} f.targetTopos).app (op ⦋0⦌) F)),
      (evalLargeSheafπ₀.{u} Y (f.inverseImage.app (op ⦋0⦌) d.repObj)).map
        ((SSet.mapHomotopyCategory (largeGeometricMorphism.{u} f).inverseImage).map v ≫
          homMk (homEdge (lTopBaseChangeComparisonHomotopy.{u} f) F)) transportedGen =
        cast (congrArg (fun E ↦ E.obj (SSet.HomotopyCategory.mk
            ((lTopSheafRestriction.{u} f.sourceTopos).app (op ⦋0⦌) F)))
            (largeDirectImage_comp_evalLargeSheafπ₀.{u} f d.repObj))
          ((evalLargeSheafπ₀.{u} X d.repObj).map
            (homMk (homEdge (lTopDirectImageComparison.{u} f) F))
            ((evalLargeSheafπ₀.{u} X d.repObj).map v d.gen))

/-- Unconditional transport of `EtaleFiberData` along any geometric morphism `f : Y ⟶ X`
whenever `α` is universal (`IsUniversalLTopSheafMorphism.{u} α`). -/
theorem EtaleFiberData.transport
    {α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})}
    (hUniv : IsUniversalLTopSheafMorphism.{u} α)
    {X Y : SSet.{u + 1}} (f : GeometricMorphism.{u, u + 1} Y X)
    {tX : (largeSheaves.{u} X : SSet.{u + 2}) _⦋0⦌}
    (htX : IsFinal (largeSheaves.{u} X : SSet.{u + 2}) tX)
    {η : (largeSheaves.{u} X : SSet.{u + 2}).Edge tX
      ((lTopSheafRestriction.{u} f.targetTopos).app (op ⦋0⦌) (edgeTgt α))}
    (d : EtaleFiberData.{u} α f.targetTopos tX η) :
    Nonempty (EtaleTransportData.{u} α f d) := by
  obtain ⟨sqY, topComp, botComp, hPbY, hSidesY, hFinY, hTop, hBot⟩ :=
    exists_transportedPullbackSquare.{u} hUniv f htX d.isPullback d.sides
  obtain ⟨r, hCorep, hYon, hTaut⟩ :=
    exists_transportedGenerator_corepresentable_and_tautological.{u} f d.gen d.corep_gen
  exact ⟨⟨sqY, topComp, botComp, hPbY, hSidesY, hFinY, hTop, hBot, r, hCorep, hYon, hTaut⟩⟩

/-- **Objectwise fiber identification (`at_original_arrow`)** packaged on `EtaleTransportData`:
evaluating `tr.squareY` at any object `V : Y _⦋0⦌` yields a pullback square in `spaces.{u + 1}`
over a final object together with an isomorphism `(evalLargeSheaf Y V) (L d.fiber) ≅ Map_Y(V, f^* U)`
in `spaces.{u + 1}.HomotopyCategory`. -/
theorem EtaleTransportData.objectwiseFiberIso
    {α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})}
    {X Y : SSet.{u + 1}} {f : GeometricMorphism.{u, u + 1} Y X}
    {tX : (largeSheaves.{u} X : SSet.{u + 2}) _⦋0⦌}
    {η : (largeSheaves.{u} X : SSet.{u + 2}).Edge tX
      ((lTopSheafRestriction.{u} f.targetTopos).app (op ⦋0⦌) (edgeTgt α))}
    {d : EtaleFiberData.{u} α f.targetTopos tX η}
    (tr : EtaleTransportData.{u} α f d) (V : Y _⦋0⦌) :
    let : Y.Quasicategory := f.sourceTopos.quasicategory
    let : (rightMappingSpace V (f.inverseImage.app (op ⦋0⦌) d.repObj)).KanComplex :=
      rightMappingSpace_kanComplex V (f.inverseImage.app (op ⦋0⦌) d.repObj)
    let L := (largeGeometricMorphism.{u} f).inverseImage
    let evV := evalLargeSheaf.{u} Y V
    IsPullbackSquare (tr.squareY ≫ evV) ∧
      IsFinal spaces.{u + 1} (evV.app (op ⦋0⦌) (L.app (op ⦋0⦌) tX)) ∧
      Nonempty (SSet.HomotopyCategory.mk (evV.app (op ⦋0⦌) (L.app (op ⦋0⦌) d.fiber)) ≅
        SSet.HomotopyCategory.mk
          (spaces.ofKan
            (KanCat.of (rightMappingSpace V (f.inverseImage.app (op ⦋0⦌) d.repObj))))) := by
  let : X.Quasicategory := f.targetTopos.quasicategory
  have : IsIso (homMk d.δX) := d.isIso_δX
  exact exists_objectwiseFiberIso_rightMappingSpace.{u} f (asIso (homMk d.δX)).symm
    tr.isPullbackY tr.isFinal_LtX V

/-- Direct-image evaluation on the `etaleSliceComparison f` edge at `d.repObj` (`direct_at`). -/
theorem EtaleTransportData.directImageEval_edge
    {α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})}
    {X Y : SSet.{u + 1}} {f : GeometricMorphism.{u, u + 1} Y X}
    {tX : (largeSheaves.{u} X : SSet.{u + 2}) _⦋0⦌}
    {η : (largeSheaves.{u} X : SSet.{u + 2}).Edge tX
      ((lTopSheafRestriction.{u} f.targetTopos).app (op ⦋0⦌) (edgeTgt α))}
    {d : EtaleFiberData.{u} α f.targetTopos tX η}
    (_tr : EtaleTransportData.{u} α f d)
    (F : (lTopSheaves.{u} : SSet.{u + 2}) _⦋0⦌) :
    ((homEdge (lTopDirectImageComparison.{u} f) F).map (evalLargeSheaf.{u} X d.repObj)).edge =
      ((homEdge (etaleSliceComparison.{u} f) (etaleSliceVertex d.repObj)).map
        ((SSet.functionSpaceVertexEquiv (LTop.{u} : SSet.{u + 2}) spaces.{u + 1}).symm F.val)).edge :=
  directImageComparison_evalLargeSheaf_edge.{u} f F d.repObj

/-- Common-cospan pullback comparison (`compare_sides`) between `tr.squareY` and any second
pullback square `sqY'` in `largeSheaves.{u} Y` over the same cospan `(tr.botComp, α_Y)`. -/
theorem EtaleTransportData.exists_commonCospanComparison
    {α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})}
    {X Y : SSet.{u + 1}} {f : GeometricMorphism.{u, u + 1} Y X}
    {tX : (largeSheaves.{u} X : SSet.{u + 2}) _⦋0⦌}
    {η : (largeSheaves.{u} X : SSet.{u + 2}).Edge tX
      ((lTopSheafRestriction.{u} f.targetTopos).app (op ⦋0⦌) (edgeTgt α))}
    {d : EtaleFiberData.{u} α f.targetTopos tX η}
    (tr : EtaleTransportData.{u} α f d)
    {wY : (largeSheaves.{u} Y : SSet.{u + 2}) _⦋0⦌}
    {sqY' : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ (largeSheaves.{u} Y : SSet.{u + 2})}
    (hsqY' : IsPullbackSquare sqY')
    {p' : (largeSheaves.{u} Y : SSet.{u + 2}).Edge wY
      (((largeGeometricMorphism.{u} f).inverseImage).app (op ⦋0⦌) tX)}
    {v' : (largeSheaves.{u} Y : SSet.{u + 2}).Edge wY
      ((lTopSheafRestriction.{u} f.sourceTopos).app (op ⦋0⦌) (edgeSrc α))}
    (hSides' : IsSquareWithSides sqY' p' v' tr.botComp (lTopEdgeRestricted.{u} α f.sourceTopos)) :
    ∃ γW : (largeSheaves.{u} Y : SSet.{u + 2}).Edge
        (((largeGeometricMorphism.{u} f).inverseImage).app (op ⦋0⦌) d.fiber) wY,
      IsIso (homMk γW) ∧
        homMk γW ≫ homMk v' = homMk tr.topComp ∧
        homMk γW ≫ homMk p' = homMk (d.proj.map (largeGeometricMorphism.{u} f).inverseImage) :=
  exists_comparison_of_commonCospan tr.isPullbackY hsqY' tr.sidesY hSides'

/-! ### Section 3: Wiring Unit A into Unit B's `MarkedMateTransportData` (toward HTT Lemma 6.3.5.25) -/

/-- **Direct terminal-stage prism input over Unit A's transported fiber `L(W)`.**
All `δ_X`, `γ_S`, and `γ_W` invertibility obligations of `MarkedMateTransportData` are discharged
unconditionally by Unit A (`d.isIso_δX`, `isIso_baseChangeRepEdge`, and `wY = L d.fiber` with
`γ_W = id`). The remaining global-representability datum supplied here is, at each ∞-topos
`v : LTop.{u} _⦋0⦌` and point `y` of `G(v)`:
1. a geometric morphism `f : Y ⟶ X` realizing `y` under `g : e_X ≃ G`;
2. the slice-comparison edge `δ_Y : j_Y(f^* U) ⟶ L(W)` satisfying the mate identity
   `homMk (baseChangeRepEdge f U) ≫ homMk δ_Y = homMk (d.δX.map L)`; and
3. the terminal-stage pasting prism `σ : Δ[2] ⊗ Δ[1] ⟶ spaces.{u + 1}` whose right and outer
   squares compute the fibers of `α(v)` and `gρ(v)` over `y` and whose left square has left edge
   `δ_Y` evaluated at `V₁` and right edge `m.hom` evaluated at `v`. -/
structure EtaleMarkedPrismData
    (α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2}))
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    {tX : (largeSheaves.{u} X : SSet.{u + 2}) _⦋0⦌}
    {η : (largeSheaves.{u} X : SSet.{u + 2}).Edge tX
      ((lTopSheafRestriction.{u} hX).app (op ⦋0⦌) (edgeTgt α))}
    (d : EtaleFiberData.{u} α hX tX η)
    {H : ((ihom (LTop.{u} : SSet.{u + 2})).obj spaces.{u + 1}) _⦋0⦌}
    (gρ : ((ihom (LTop.{u} : SSet.{u + 2})).obj spaces.{u + 1}).Edge H (edgeTgt α).val)
    (m : MarkedArrowOver (lTopEdgeUnderlying.{u} α) gρ) where
  atPoint :
    ∀ (v : (LTop.{u} : SSet.{u + 2}) _⦋0⦌)
      (y : (spaces.vertexEquiv
        ((evalAtVertex v spaces.{u + 1}).app (op ⦋0⦌) (edgeTgt α).val)).obj _⦋0⦌),
      let Y := (catInfinity.vertexEquiv v.val).1
      let : X.Quasicategory := hX.quasicategory
      let : Y.Quasicategory := (catInfinity.vertexEquiv v.val).2
      ∃ (f : GeometricMorphism.{u, u + 1} Y X)
        (δY : (largeSheaves.{u} Y : SSet.{u + 2}).Edge
          (smallToLargeSheavesObj.{u} Y (f.inverseImage.app (op ⦋0⦌) d.repObj))
          (((largeGeometricMorphism.{u} f).inverseImage).app (op ⦋0⦌) d.fiber))
        (V₁ : ((SSet.uliftFunctor.{u + 2, u + 1}).obj Y.op) _⦋0⦌)
        (t : spaces.{u + 1} _⦋0⦌) (_ : IsFinal spaces.{u + 1} t)
        (σ : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ spaces.{u + 1})
        (fBt : spaces.{u + 1}.Edge ((evalAtVertex V₁ spaces.{u + 1}).app (op ⦋0⦌)
          ((largeSheaves.{u} Y).ι.app (op ⦋0⦌)
            (((largeGeometricMorphism.{u} f).inverseImage).app (op ⦋0⦌) d.fiber))) t)
        (fAa : spaces.{u + 1}.Edge ((evalAtVertex V₁ spaces.{u + 1}).app (op ⦋0⦌)
          ((largeSheaves.{u} Y).ι.app (op ⦋0⦌)
            (smallToLargeSheavesObj.{u} Y (f.inverseImage.app (op ⦋0⦌) d.repObj))))
          ((evalAtVertex v spaces.{u + 1}).app (op ⦋0⦌) H))
        (fBb : spaces.{u + 1}.Edge ((evalAtVertex V₁ spaces.{u + 1}).app (op ⦋0⦌)
          ((largeSheaves.{u} Y).ι.app (op ⦋0⦌)
            (((largeGeometricMorphism.{u} f).inverseImage).app (op ⦋0⦌) d.fiber)))
          ((evalAtVertex v spaces.{u + 1}).app (op ⦋0⦌) (edgeSrc α).val))
        (tc : spaces.{u + 1}.Edge t
          ((evalAtVertex v spaces.{u + 1}).app (op ⦋0⦌) (edgeTgt α).val)),
        homMk (baseChangeRepEdge.{u} f d.repObj) ≫ homMk δY =
          homMk (d.δX.map (largeGeometricMorphism.{u} f).inverseImage) ∧
        IsPullbackSquare (rightSquareInclusion ≫ σ) ∧
        IsPullbackSquare (outerSquareInclusion ≫ σ) ∧
        IsSquareWithSides (leftSquareInclusion ≫ σ)
          ((δY.map (largeSheaves.{u} Y).ι).map (evalAtVertex V₁ spaces.{u + 1}))
          fAa fBb (m.hom.map (evalAtVertex v spaces.{u + 1})) ∧
        IsSquareWithSides (rightSquareInclusion ≫ σ)
          fBt fBb tc ((lTopEdgeUnderlying.{u} α).map (evalAtVertex v spaces.{u + 1})) ∧
        ∀ pt, mapπ₀ (spacesHom tc).hom pt = π₀.mk y

/-- **General coherent-cospan terminal-stage prism input over any fiber pullback `wY`.**
Generalizes `EtaleMarkedPrismData` to an arbitrary fiber pullback apex `wY` in `largeSheaves.{u} Y`
connected to Unit A's transported pullback square via a coherent comparison square
`F₁ ≫ E = D ≫ F₂` in `ho(Fun(Δ¹, largeSheaves.{u} Y))`: Unit A's
`isIso_of_coherentPullbackComparison` automatically discharges `IsIso (homMk γW)` alongside
`d.isIso_δX` and `isIso_baseChangeRepEdge`. -/
structure EtaleMarkedCoherentPrismData
    (α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2}))
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    {tX : (largeSheaves.{u} X : SSet.{u + 2}) _⦋0⦌}
    {η : (largeSheaves.{u} X : SSet.{u + 2}).Edge tX
      ((lTopSheafRestriction.{u} hX).app (op ⦋0⦌) (edgeTgt α))}
    (d : EtaleFiberData.{u} α hX tX η)
    {H : ((ihom (LTop.{u} : SSet.{u + 2})).obj spaces.{u + 1}) _⦋0⦌}
    (gρ : ((ihom (LTop.{u} : SSet.{u + 2})).obj spaces.{u + 1}).Edge H (edgeTgt α).val)
    (m : MarkedArrowOver (lTopEdgeUnderlying.{u} α) gρ) where
  atPoint :
    ∀ (v : (LTop.{u} : SSet.{u + 2}) _⦋0⦌)
      (y : (spaces.vertexEquiv
        ((evalAtVertex v spaces.{u + 1}).app (op ⦋0⦌) (edgeTgt α).val)).obj _⦋0⦌),
      let Y := (catInfinity.vertexEquiv v.val).1
      let : X.Quasicategory := hX.quasicategory
      let : Y.Quasicategory := (catInfinity.vertexEquiv v.val).2
      let C : SSet.{u + 2} := largeSheaves.{u} Y
      let : ((ihom (Δ[1] : SSet.{u + 2})).obj C).Quasicategory :=
        functorSimplicialSet_quasicategory Δ[1] C
      ∃ (f : GeometricMorphism.{u, u + 1} Y X)
        (wY : C _⦋0⦌)
        (γW : C.Edge (((largeGeometricMorphism.{u} f).inverseImage).app (op ⦋0⦌) d.fiber) wY)
        (δY : C.Edge
          (smallToLargeSheavesObj.{u} Y (f.inverseImage.app (op ⦋0⦌) d.repObj)) wY)
        (v₁ w₁ v₂ w₂ : ((ihom (Δ[1] : SSet.{u + 2})).obj C) _⦋0⦌)
        (F₁ : SSet.HomotopyCategory.mk v₁ ⟶ SSet.HomotopyCategory.mk w₁)
        (F₂ : SSet.HomotopyCategory.mk v₂ ⟶ SSet.HomotopyCategory.mk w₂)
        (D : SSet.HomotopyCategory.mk v₁ ⟶ SSet.HomotopyCategory.mk v₂)
        (E : SSet.HomotopyCategory.mk w₁ ⟶ SSet.HomotopyCategory.mk w₂)
        (hSrc1 : (arrowEndpoint C 0).app (op ⦋0⦌) v₁ =
          ((largeGeometricMorphism.{u} f).inverseImage).app (op ⦋0⦌) d.fiber)
        (hSrc2 : (arrowEndpoint C 0).app (op ⦋0⦌) v₂ = wY)
        (V₁ : ((SSet.uliftFunctor.{u + 2, u + 1}).obj Y.op) _⦋0⦌)
        (t : spaces.{u + 1} _⦋0⦌) (_ : IsFinal spaces.{u + 1} t)
        (σ : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ spaces.{u + 1})
        (fBt : spaces.{u + 1}.Edge ((evalAtVertex V₁ spaces.{u + 1}).app (op ⦋0⦌)
          ((largeSheaves.{u} Y).ι.app (op ⦋0⦌) wY)) t)
        (fAa : spaces.{u + 1}.Edge ((evalAtVertex V₁ spaces.{u + 1}).app (op ⦋0⦌)
          ((largeSheaves.{u} Y).ι.app (op ⦋0⦌)
            (smallToLargeSheavesObj.{u} Y (f.inverseImage.app (op ⦋0⦌) d.repObj))))
          ((evalAtVertex v spaces.{u + 1}).app (op ⦋0⦌) H))
        (fBb : spaces.{u + 1}.Edge ((evalAtVertex V₁ spaces.{u + 1}).app (op ⦋0⦌)
          ((largeSheaves.{u} Y).ι.app (op ⦋0⦌) wY))
          ((evalAtVertex v spaces.{u + 1}).app (op ⦋0⦌) (edgeSrc α).val))
        (tc : spaces.{u + 1}.Edge t
          ((evalAtVertex v spaces.{u + 1}).app (op ⦋0⦌) (edgeTgt α).val)),
        IsCartesianHom (arrowEndpoint C 1) F₁ ∧
        IsCartesianHom (arrowEndpoint C 1) F₂ ∧
        F₁ ≫ E = D ≫ F₂ ∧
        IsIso E ∧
        IsIso ((SSet.mapHomotopyCategory (arrowEndpoint C 1)).map D) ∧
        sourceMap D = eqToHom (congrArg SSet.HomotopyCategory.mk hSrc1) ≫
          homMk γW ≫ eqToHom (congrArg SSet.HomotopyCategory.mk hSrc2.symm) ∧
        homMk (baseChangeRepEdge.{u} f d.repObj) ≫ homMk δY =
          homMk (d.δX.map (largeGeometricMorphism.{u} f).inverseImage) ≫ homMk γW ∧
        IsPullbackSquare (rightSquareInclusion ≫ σ) ∧
        IsPullbackSquare (outerSquareInclusion ≫ σ) ∧
        IsSquareWithSides (leftSquareInclusion ≫ σ)
          ((δY.map (largeSheaves.{u} Y).ι).map (evalAtVertex V₁ spaces.{u + 1}))
          fAa fBb (m.hom.map (evalAtVertex v spaces.{u + 1})) ∧
        IsSquareWithSides (rightSquareInclusion ≫ σ)
          fBt fBb tc ((lTopEdgeUnderlying.{u} α).map (evalAtVertex v spaces.{u + 1})) ∧
        ∀ pt, mapπ₀ (spacesHom tc).hom pt = π₀.mk y

/-- **Unit A → Unit B bridge (direct transported fiber).**
Discharges `MarkedMateTransportData` from `EtaleFiberData` and `EtaleMarkedPrismData`, supplying
`δ_X`, `γ_S`, and `γ_W` (together with all three invertibility proofs) unconditionally. -/
theorem markedMateTransportData_of_etaleMarkedPrismData
    {α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})}
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    {tX : (largeSheaves.{u} X : SSet.{u + 2}) _⦋0⦌}
    {η : (largeSheaves.{u} X : SSet.{u + 2}).Edge tX
      ((lTopSheafRestriction.{u} hX).app (op ⦋0⦌) (edgeTgt α))}
    (d : EtaleFiberData.{u} α hX tX η)
    {H : ((ihom (LTop.{u} : SSet.{u + 2})).obj spaces.{u + 1}) _⦋0⦌}
    {gρ : ((ihom (LTop.{u} : SSet.{u + 2})).obj spaces.{u + 1}).Edge H (edgeTgt α).val}
    {m : MarkedArrowOver (lTopEdgeUnderlying.{u} α) gρ}
    (P : EtaleMarkedPrismData.{u} α hX d gρ m) :
    MarkedMateTransportData.{u} hX (lTopEdgeUnderlying.{u} α) gρ m where
  atPoint v y := by
    let Y := (catInfinity.vertexEquiv v.val).1
    let : X.Quasicategory := hX.quasicategory
    let : Y.Quasicategory := (catInfinity.vertexEquiv v.val).2
    obtain ⟨f, δY, V₁, t, ht, σ, fBt, fAa, fBb, tc,
      hMate, hRpb, hOpb, hLsides, hRsides, hy⟩ := P.atPoint v y
    let L := (largeGeometricMorphism.{u} f).inverseImage
    refine ⟨f, smallToLargeSheavesObj.{u} X d.repObj, d.fiber,
      smallToLargeSheavesObj.{u} Y (f.inverseImage.app (op ⦋0⦌) d.repObj),
      L.app (op ⦋0⦌) d.fiber,
      d.δX, baseChangeRepEdge.{u} f d.repObj, SSet.Edge.id (L.app (op ⦋0⦌) d.fiber), δY,
      V₁, t, ht, σ, fBt, fAa, fBb, tc,
      d.isIso_δX, isIso_baseChangeRepEdge.{u} f d.repObj,
      by rw [SSet.HomotopyCategory.homMk_id]; infer_instance,
      by rw [SSet.HomotopyCategory.homMk_id, Category.comp_id]; exact hMate,
      hRpb, hOpb, hLsides, hRsides, hy⟩

/-- **Unit A → Unit B bridge (general coherent-cospan fiber).**
Discharges `MarkedMateTransportData` from `EtaleFiberData` and `EtaleMarkedCoherentPrismData`,
proving `IsIso (homMk γW)` via Unit A's `isIso_of_coherentPullbackComparison`. -/
theorem markedMateTransportData_of_etaleMarkedCoherentPrismData
    {α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})}
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    {tX : (largeSheaves.{u} X : SSet.{u + 2}) _⦋0⦌}
    {η : (largeSheaves.{u} X : SSet.{u + 2}).Edge tX
      ((lTopSheafRestriction.{u} hX).app (op ⦋0⦌) (edgeTgt α))}
    (d : EtaleFiberData.{u} α hX tX η)
    {H : ((ihom (LTop.{u} : SSet.{u + 2})).obj spaces.{u + 1}) _⦋0⦌}
    {gρ : ((ihom (LTop.{u} : SSet.{u + 2})).obj spaces.{u + 1}).Edge H (edgeTgt α).val}
    {m : MarkedArrowOver (lTopEdgeUnderlying.{u} α) gρ}
    (P : EtaleMarkedCoherentPrismData.{u} α hX d gρ m) :
    MarkedMateTransportData.{u} hX (lTopEdgeUnderlying.{u} α) gρ m where
  atPoint v y := by
    let Y := (catInfinity.vertexEquiv v.val).1
    let : X.Quasicategory := hX.quasicategory
    let : Y.Quasicategory := (catInfinity.vertexEquiv v.val).2
    obtain ⟨f, wY, γW, δY, v₁, w₁, v₂, w₂, F₁, F₂, D, E, hSrc1, hSrc2,
      V₁, t, ht, σ, fBt, fAa, fBb, tc,
      hF₁, hF₂, hSq, hE, hBot, hSrcD, hMate, hRpb, hOpb, hLsides, hRsides, hy⟩ := P.atPoint v y
    have hSrcIso : IsIso (sourceMap D) :=
      (isIso_of_coherentPullbackComparison hF₁ hF₂ hSq hE hBot).2
    have hγW_iso : IsIso (homMk γW) := by
      have hEq : homMk γW =
          eqToHom (congrArg SSet.HomotopyCategory.mk hSrc1.symm) ≫
            sourceMap D ≫ eqToHom (congrArg SSet.HomotopyCategory.mk hSrc2) := by
        rw [hSrcD]
        simp only [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
        rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      rw [hEq]
      infer_instance
    refine ⟨f, smallToLargeSheavesObj.{u} X d.repObj, d.fiber,
      smallToLargeSheavesObj.{u} Y (f.inverseImage.app (op ⦋0⦌) d.repObj), wY,
      d.δX, baseChangeRepEdge.{u} f d.repObj, γW, δY,
      V₁, t, ht, σ, fBt, fAa, fBb, tc,
      d.isIso_δX, isIso_baseChangeRepEdge.{u} f d.repObj, hγW_iso,
      hMate, hRpb, hOpb, hLsides, hRsides, hy⟩

/-! ### Section 4: Assembled theorems (partial HTT Lemma 6.3.5.25) -/

/-- **Primary conditional endpoint (partial HTT Lemma 6.3.5.25, chosen-lift direct prism form).**
For a chosen local fiber representation `d : EtaleFiberData α hX tX η` (providing `U = d.repObj`
and its universal generator), a chosen marked lift `m : MarkedArrowOver (lTopEdgeUnderlying α) gρ`
(in HTT pp. 630–631, the particular map `e_{X/U} ⟶ F` determined by the tautological point in
`F₀(U)`), and its terminal-stage pasting prism `P`, combines Unit A's pullback-pasting transport
and objectwise `Map_Y(V, f^* U)` identification with Unit B's mate cancellation, pointwise
equivalence detection, global equivalence, and automatic sheafhood. -/
theorem isEquivalenceEdge_and_isLTopSheaf_of_etaleMarkedPrismData
    {α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})}
    (hUniv : IsUniversalLTopSheafMorphism.{u} α)
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    {tX : (largeSheaves.{u} X : SSet.{u + 2}) _⦋0⦌}
    (htX : IsFinal (largeSheaves.{u} X : SSet.{u + 2}) tX)
    {η : (largeSheaves.{u} X : SSet.{u + 2}).Edge tX
      ((lTopSheafRestriction.{u} hX).app (op ⦋0⦌) (edgeTgt α))}
    (d : EtaleFiberData.{u} α hX tX η)
    {H : ((ihom (LTop.{u} : SSet.{u + 2})).obj spaces.{u + 1}) _⦋0⦌}
    {gρ : ((ihom (LTop.{u} : SSet.{u + 2})).obj spaces.{u + 1}).Edge H (edgeTgt α).val}
    {m : MarkedArrowOver (lTopEdgeUnderlying.{u} α) gρ}
    (P : EtaleMarkedPrismData.{u} α hX d gρ m) :
    IsEquivalenceEdge (SSet.yonedaEquiv.symm m.hom.edge) ∧
      (∀ v : (LTop.{u} : SSet.{u + 2}) _⦋0⦌,
        IsIso (homMk (m.hom.map (evalAtVertex v spaces.{u + 1})))) ∧
      IsLTopSheaf.{u}
        ((SSet.functionSpaceVertexEquiv (LTop.{u} : SSet.{u + 2}) spaces.{u + 1}).symm H) ∧
      AreHomotopic
        ((SSet.functionSpaceVertexEquiv (LTop.{u} : SSet.{u + 2}) spaces.{u + 1}).symm H)
        ((SSet.functionSpaceVertexEquiv (LTop.{u} : SSet.{u + 2}) spaces.{u + 1}).symm
          (edgeSrc α).val) ∧
      (∀ {Y : SSet.{u + 1}} (f : GeometricMorphism.{u, u + 1} Y X) (V : Y _⦋0⦌),
        let : Y.Quasicategory := f.sourceTopos.quasicategory
        let : (rightMappingSpace V (f.inverseImage.app (op ⦋0⦌) d.repObj)).KanComplex :=
          rightMappingSpace_kanComplex V (f.inverseImage.app (op ⦋0⦌) d.repObj)
        let L := (largeGeometricMorphism.{u} f).inverseImage
        let evV := evalLargeSheaf.{u} Y V
        ∃ tr : EtaleTransportData.{u} α f d,
          IsPullbackSquare (tr.squareY ≫ evV) ∧
          IsFinal spaces.{u + 1} (evV.app (op ⦋0⦌) (L.app (op ⦋0⦌) tX)) ∧
          Nonempty (SSet.HomotopyCategory.mk (evV.app (op ⦋0⦌) (L.app (op ⦋0⦌) d.fiber)) ≅
            SSet.HomotopyCategory.mk
              (spaces.ofKan
                (KanCat.of (rightMappingSpace V (f.inverseImage.app (op ⦋0⦌) d.repObj)))))) := by
  let D := markedMateTransportData_of_etaleMarkedPrismData hX d P
  have hSheaf := isLTopSheaf_of_markedYoneda_equivalence hX D (isLTopSheaf_edgeSrc α)
  refine ⟨isEquivalenceEdge_markedYoneda_of_mateTransport hX D,
    fun v ↦ isIso_markedYoneda_at_topos hX D v,
    hSheaf.1, hSheaf.2, ?_⟩
  intro Y f V
  obtain ⟨tr⟩ := d.transport hUniv f htX
  exact ⟨tr, tr.objectwiseFiberIso V⟩

/-- **Primary conditional endpoint (partial HTT Lemma 6.3.5.25, chosen-lift coherent-cospan form).**
Same combined conclusion as `isEquivalenceEdge_and_isLTopSheaf_of_etaleMarkedPrismData` for a
chosen `(d, m, P)`, with `γ_W` invertibility discharged via Unit A's
`isIso_of_coherentPullbackComparison`. -/
theorem isEquivalenceEdge_and_isLTopSheaf_of_etaleMarkedCoherentPrismData
    {α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})}
    (hUniv : IsUniversalLTopSheafMorphism.{u} α)
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    {tX : (largeSheaves.{u} X : SSet.{u + 2}) _⦋0⦌}
    (htX : IsFinal (largeSheaves.{u} X : SSet.{u + 2}) tX)
    {η : (largeSheaves.{u} X : SSet.{u + 2}).Edge tX
      ((lTopSheafRestriction.{u} hX).app (op ⦋0⦌) (edgeTgt α))}
    (d : EtaleFiberData.{u} α hX tX η)
    {H : ((ihom (LTop.{u} : SSet.{u + 2})).obj spaces.{u + 1}) _⦋0⦌}
    {gρ : ((ihom (LTop.{u} : SSet.{u + 2})).obj spaces.{u + 1}).Edge H (edgeTgt α).val}
    {m : MarkedArrowOver (lTopEdgeUnderlying.{u} α) gρ}
    (P : EtaleMarkedCoherentPrismData.{u} α hX d gρ m) :
    IsEquivalenceEdge (SSet.yonedaEquiv.symm m.hom.edge) ∧
      (∀ v : (LTop.{u} : SSet.{u + 2}) _⦋0⦌,
        IsIso (homMk (m.hom.map (evalAtVertex v spaces.{u + 1})))) ∧
      IsLTopSheaf.{u}
        ((SSet.functionSpaceVertexEquiv (LTop.{u} : SSet.{u + 2}) spaces.{u + 1}).symm H) ∧
      AreHomotopic
        ((SSet.functionSpaceVertexEquiv (LTop.{u} : SSet.{u + 2}) spaces.{u + 1}).symm H)
        ((SSet.functionSpaceVertexEquiv (LTop.{u} : SSet.{u + 2}) spaces.{u + 1}).symm
          (edgeSrc α).val) ∧
      (∀ {Y : SSet.{u + 1}} (f : GeometricMorphism.{u, u + 1} Y X) (V : Y _⦋0⦌),
        let : Y.Quasicategory := f.sourceTopos.quasicategory
        let : (rightMappingSpace V (f.inverseImage.app (op ⦋0⦌) d.repObj)).KanComplex :=
          rightMappingSpace_kanComplex V (f.inverseImage.app (op ⦋0⦌) d.repObj)
        let L := (largeGeometricMorphism.{u} f).inverseImage
        let evV := evalLargeSheaf.{u} Y V
        ∃ tr : EtaleTransportData.{u} α f d,
          IsPullbackSquare (tr.squareY ≫ evV) ∧
          IsFinal spaces.{u + 1} (evV.app (op ⦋0⦌) (L.app (op ⦋0⦌) tX)) ∧
          Nonempty (SSet.HomotopyCategory.mk (evV.app (op ⦋0⦌) (L.app (op ⦋0⦌) d.fiber)) ≅
            SSet.HomotopyCategory.mk
              (spaces.ofKan
                (KanCat.of (rightMappingSpace V (f.inverseImage.app (op ⦋0⦌) d.repObj)))))) := by
  let D := markedMateTransportData_of_etaleMarkedCoherentPrismData hX d P
  have hSheaf := isLTopSheaf_of_markedYoneda_equivalence hX D (isLTopSheaf_edgeSrc α)
  refine ⟨isEquivalenceEdge_markedYoneda_of_mateTransport hX D,
    fun v ↦ isIso_markedYoneda_at_topos hX D v,
    hSheaf.1, hSheaf.2, ?_⟩
  intro Y f V
  obtain ⟨tr⟩ := d.transport hUniv f htX
  exact ⟨tr, tr.objectwiseFiberIso V⟩

/-- **Post-`U` chosen-lift existential endpoint (partial HTT Lemma 6.3.5.25).**
Matches the quantifier order of HTT printed pp. 630–631: first produces a local fiber
representation `d : EtaleFiberData α hX tX η` (with representing object `U = d.repObj` and
universal generator `q`) from `HasEssentiallySmallFibersOnLTop.{u} α`, then consumes the
representing presheaf `H` (`e_{X/U}`), base map `gρ` (`e_{X/U} ⟶ e_X ⟶ G`), the **specific**
generator-induced marked lift `m : MarkedArrowOver (lTopEdgeUnderlying α) gρ`, and its
terminal-stage pasting prism `P` bound to that chosen `(d, m)` (rather than quantifying over all
arbitrary marked lifts over `G`). Constructing `(H, gρ, m, P)` globally from `d` remains open
and is tracked in `docs/ledger.csv` row `6.3.5.25`. -/
theorem exists_etaleRepresentability_of_chosenLift
    {α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})}
    (hUniv : IsUniversalLTopSheafMorphism.{u} α)
    (hSmall : HasEssentiallySmallFibersOnLTop.{u} α)
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    {tX : (largeSheaves.{u} X : SSet.{u + 2}) _⦋0⦌}
    (htX : IsFinal (largeSheaves.{u} X : SSet.{u + 2}) tX)
    (η : (largeSheaves.{u} X : SSet.{u + 2}).Edge tX
      ((lTopSheafRestriction.{u} hX).app (op ⦋0⦌) (edgeTgt α)))
    (hChosen : ∀ d : EtaleFiberData.{u} α hX tX η,
      ∃ (H : ((ihom (LTop.{u} : SSet.{u + 2})).obj spaces.{u + 1}) _⦋0⦌)
        (gρ : ((ihom (LTop.{u} : SSet.{u + 2})).obj spaces.{u + 1}).Edge H (edgeTgt α).val)
        (m : MarkedArrowOver (lTopEdgeUnderlying.{u} α) gρ),
        Nonempty (EtaleMarkedPrismData.{u} α hX d gρ m)) :
    ∃ (d : EtaleFiberData.{u} α hX tX η)
      (H : ((ihom (LTop.{u} : SSet.{u + 2})).obj spaces.{u + 1}) _⦋0⦌)
      (gρ : ((ihom (LTop.{u} : SSet.{u + 2})).obj spaces.{u + 1}).Edge H (edgeTgt α).val)
      (m : MarkedArrowOver (lTopEdgeUnderlying.{u} α) gρ),
      IsEquivalenceEdge (SSet.yonedaEquiv.symm m.hom.edge) ∧
      (∀ v : (LTop.{u} : SSet.{u + 2}) _⦋0⦌,
        IsIso (homMk (m.hom.map (evalAtVertex v spaces.{u + 1})))) ∧
      IsLTopSheaf.{u}
        ((SSet.functionSpaceVertexEquiv (LTop.{u} : SSet.{u + 2}) spaces.{u + 1}).symm H) ∧
      AreHomotopic
        ((SSet.functionSpaceVertexEquiv (LTop.{u} : SSet.{u + 2}) spaces.{u + 1}).symm H)
        ((SSet.functionSpaceVertexEquiv (LTop.{u} : SSet.{u + 2}) spaces.{u + 1}).symm
          (edgeSrc α).val) ∧
      (∀ {Y : SSet.{u + 1}} (f : GeometricMorphism.{u, u + 1} Y X) (V : Y _⦋0⦌),
        let : Y.Quasicategory := f.sourceTopos.quasicategory
        let : (rightMappingSpace V (f.inverseImage.app (op ⦋0⦌) d.repObj)).KanComplex :=
          rightMappingSpace_kanComplex V (f.inverseImage.app (op ⦋0⦌) d.repObj)
        let L := (largeGeometricMorphism.{u} f).inverseImage
        let evV := evalLargeSheaf.{u} Y V
        ∃ tr : EtaleTransportData.{u} α f d,
          IsPullbackSquare (tr.squareY ≫ evV) ∧
          IsFinal spaces.{u + 1} (evV.app (op ⦋0⦌) (L.app (op ⦋0⦌) tX)) ∧
          Nonempty (SSet.HomotopyCategory.mk (evV.app (op ⦋0⦌) (L.app (op ⦋0⦌) d.fiber)) ≅
            SSet.HomotopyCategory.mk
              (spaces.ofKan
                (KanCat.of (rightMappingSpace V (f.inverseImage.app (op ⦋0⦌) d.repObj)))))) := by
  obtain ⟨d⟩ := exists_etaleFiberData.{u} hSmall hX htX η
  obtain ⟨H, gρ, m, ⟨P⟩⟩ := hChosen d
  exact ⟨d, H, gρ, m, isEquivalenceEdge_and_isLTopSheaf_of_etaleMarkedPrismData hUniv hX htX d P⟩

/-- **Stronger universal helper (explicitly qualified; NOT the HTT pp. 630–631 quantifier order).**
This convenience wrapper fixes `H` and `gρ` before choosing `U`, assumes an arbitrary lift `hLift`,
and requires a prism `hPrism` for **every** fiber datum `d` and **every** marked lift `m`. That
universal hypothesis is strictly stronger than HTT Lemma 6.3.5.25: a `MarkedArrowOver` supplies
only a commutative triangle over `G`, and even when `H = F = e_{X/U}`, a noninvertible
endomorphism over `X` (e.g., a constant endomorphism of a two-point object `U` in spaces) yields
another marked lift that is not an equivalence and therefore cannot carry a prism. For the
source-faithful conditional interface matching HTT pp. 630–631, use the chosen-lift endpoints
`isEquivalenceEdge_and_isLTopSheaf_of_etaleMarkedPrismData`,
`isEquivalenceEdge_and_isLTopSheaf_of_etaleMarkedCoherentPrismData`, or
`exists_etaleRepresentability_of_chosenLift`. -/
theorem exists_etaleRepresentability_of_universal_and_markedPrism
    {α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})}
    (hUniv : IsUniversalLTopSheafMorphism.{u} α)
    (hSmall : HasEssentiallySmallFibersOnLTop.{u} α)
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    {tX : (largeSheaves.{u} X : SSet.{u + 2}) _⦋0⦌}
    (htX : IsFinal (largeSheaves.{u} X : SSet.{u + 2}) tX)
    (η : (largeSheaves.{u} X : SSet.{u + 2}).Edge tX
      ((lTopSheafRestriction.{u} hX).app (op ⦋0⦌) (edgeTgt α)))
    {H : ((ihom (LTop.{u} : SSet.{u + 2})).obj spaces.{u + 1}) _⦋0⦌}
    (gρ : ((ihom (LTop.{u} : SSet.{u + 2})).obj spaces.{u + 1}).Edge H (edgeTgt α).val)
    (hLift : ∃ β : ((ihom (LTop.{u} : SSet.{u + 2})).obj spaces.{u + 1}).Edge H (edgeSrc α).val,
      homMk β ≫ homMk (lTopEdgeUnderlying.{u} α) = homMk gρ)
    (hPrism : ∀ (d : EtaleFiberData.{u} α hX tX η)
      (m : MarkedArrowOver (lTopEdgeUnderlying.{u} α) gρ),
      Nonempty (EtaleMarkedPrismData.{u} α hX d gρ m)) :
    ∃ (d : EtaleFiberData.{u} α hX tX η)
      (m : MarkedArrowOver (lTopEdgeUnderlying.{u} α) gρ),
      IsEquivalenceEdge (SSet.yonedaEquiv.symm m.hom.edge) ∧
      IsLTopSheaf.{u}
        ((SSet.functionSpaceVertexEquiv (LTop.{u} : SSet.{u + 2}) spaces.{u + 1}).symm H) ∧
      AreHomotopic
        ((SSet.functionSpaceVertexEquiv (LTop.{u} : SSet.{u + 2}) spaces.{u + 1}).symm H)
        ((SSet.functionSpaceVertexEquiv (LTop.{u} : SSet.{u + 2}) spaces.{u + 1}).symm
          (edgeSrc α).val) ∧
      (∀ {Y : SSet.{u + 1}} (f : GeometricMorphism.{u, u + 1} Y X) (V : Y _⦋0⦌),
        let : Y.Quasicategory := f.sourceTopos.quasicategory
        let : (rightMappingSpace V (f.inverseImage.app (op ⦋0⦌) d.repObj)).KanComplex :=
          rightMappingSpace_kanComplex V (f.inverseImage.app (op ⦋0⦌) d.repObj)
        let L := (largeGeometricMorphism.{u} f).inverseImage
        let evV := evalLargeSheaf.{u} Y V
        ∃ tr : EtaleTransportData.{u} α f d,
          IsPullbackSquare (tr.squareY ≫ evV) ∧
          IsFinal spaces.{u + 1} (evV.app (op ⦋0⦌) (L.app (op ⦋0⦌) tX)) ∧
          Nonempty (SSet.HomotopyCategory.mk (evV.app (op ⦋0⦌) (L.app (op ⦋0⦌) d.fiber)) ≅
            SSet.HomotopyCategory.mk
              (spaces.ofKan
                (KanCat.of (rightMappingSpace V (f.inverseImage.app (op ⦋0⦌) d.repObj)))))) := by
  have : ((ihom (LTop.{u} : SSet.{u + 2})).obj spaces.{u + 1}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  obtain ⟨d⟩ := exists_etaleFiberData.{u} hSmall hX htX η
  obtain ⟨m⟩ := exists_markedYoneda_lift (lTopEdgeUnderlying.{u} α) gρ hLift
  obtain ⟨P⟩ := hPrism d m
  obtain ⟨hEq, -, hSheaf, hHom, hTrans⟩ :=
    isEquivalenceEdge_and_isLTopSheaf_of_etaleMarkedPrismData hUniv hX htX d P
  exact ⟨d, m, hEq, hSheaf, hHom, hTrans⟩

/-- **Combined conditional classifier + chosen-lift transport summary (partial HTT Lemma 6.3.5.25).**
Bundles three separate conditional conclusions under their explicit hypotheses:
1. the `#4991` étale slice functor equivalence `Xᵒᵖ ≃ (LTop^{ét})_{X/}`
   (`categoricalEquivalences_etaleSliceFunctor_of_isFullyFaithful`), assuming
   `hFF : SimplicialMap.IsFullyFaithful (EtaleSliceFunctor.etaleSliceFunctor hX)`,
2. the coherent slice classifier equivalence `C.comparison : A ≃ Fun^{ét}(Δ¹, LTop)` over `LTop`
   (`CoherentSliceClassifier.categoricalEquivalences_comparison`), assuming
   `hE : IsCocartesianFibration lTopEtaleArrowsSource.{u}` together with the fiberwise comparisons
   (`C.fiber_comparison_equiv`) and coCartesian edge preservation (`C.preserves_cocartesian`)
   packaged in `C : CoherentSliceClassifier.{u}`, and
3. the Unit A + Unit B chosen-lift conclusions from
   `isEquivalenceEdge_and_isLTopSheaf_of_etaleMarkedPrismData` (assuming `hUniv`, `htX`, `d`, `P`):
   global equivalence `IsEquivalenceEdge β`, pointwise equivalence at every `v ∈ LTop`, automatic
   sheafhood `IsLTopSheaf H ∧ AreHomotopic H F`, and objectwise `Map_Y(V, f^* U)` fiber transport
   along every geometric morphism `f : Y ⟶ X`. -/
theorem etaleRepresentability_classifier_and_transport_summary
    (C : CoherentSliceClassifier.{u})
    (hE : IsCocartesianFibration lTopEtaleArrowsSource.{u})
    {α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})}
    (hUniv : IsUniversalLTopSheafMorphism.{u} α)
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (hFF : SimplicialMap.IsFullyFaithful (EtaleSliceFunctor.etaleSliceFunctor hX))
    {tX : (largeSheaves.{u} X : SSet.{u + 2}) _⦋0⦌}
    (htX : IsFinal (largeSheaves.{u} X : SSet.{u + 2}) tX)
    {η : (largeSheaves.{u} X : SSet.{u + 2}).Edge tX
      ((lTopSheafRestriction.{u} hX).app (op ⦋0⦌) (edgeTgt α))}
    (d : EtaleFiberData.{u} α hX tX η)
    {H : ((ihom (LTop.{u} : SSet.{u + 2})).obj spaces.{u + 1}) _⦋0⦌}
    {gρ : ((ihom (LTop.{u} : SSet.{u + 2})).obj spaces.{u + 1}).Edge H (edgeTgt α).val}
    {m : MarkedArrowOver (lTopEdgeUnderlying.{u} α) gρ}
    (P : EtaleMarkedPrismData.{u} α hX d gρ m) :
    SSet.categoricalEquivalences (EtaleSliceFunctor.etaleSliceFunctor hX) ∧
      SSet.categoricalEquivalences C.comparison ∧
      IsEquivalenceEdge (SSet.yonedaEquiv.symm m.hom.edge) ∧
      (∀ v : (LTop.{u} : SSet.{u + 2}) _⦋0⦌,
        IsIso (homMk (m.hom.map (evalAtVertex v spaces.{u + 1})))) ∧
      IsLTopSheaf.{u}
        ((SSet.functionSpaceVertexEquiv (LTop.{u} : SSet.{u + 2}) spaces.{u + 1}).symm H) ∧
      AreHomotopic
        ((SSet.functionSpaceVertexEquiv (LTop.{u} : SSet.{u + 2}) spaces.{u + 1}).symm H)
        ((SSet.functionSpaceVertexEquiv (LTop.{u} : SSet.{u + 2}) spaces.{u + 1}).symm
          (edgeSrc α).val) ∧
      (∀ {Y : SSet.{u + 1}} (f : GeometricMorphism.{u, u + 1} Y X) (V : Y _⦋0⦌),
        let : Y.Quasicategory := f.sourceTopos.quasicategory
        let : (rightMappingSpace V (f.inverseImage.app (op ⦋0⦌) d.repObj)).KanComplex :=
          rightMappingSpace_kanComplex V (f.inverseImage.app (op ⦋0⦌) d.repObj)
        let L := (largeGeometricMorphism.{u} f).inverseImage
        let evV := evalLargeSheaf.{u} Y V
        ∃ tr : EtaleTransportData.{u} α f d,
          IsPullbackSquare (tr.squareY ≫ evV) ∧
          IsFinal spaces.{u + 1} (evV.app (op ⦋0⦌) (L.app (op ⦋0⦌) tX)) ∧
          Nonempty (SSet.HomotopyCategory.mk (evV.app (op ⦋0⦌) (L.app (op ⦋0⦌) d.fiber)) ≅
            SSet.HomotopyCategory.mk
              (spaces.ofKan
                (KanCat.of (rightMappingSpace V (f.inverseImage.app (op ⦋0⦌) d.repObj)))))) := by
  obtain ⟨hEq, hPt, hSheaf, hHom, hTrans⟩ :=
    isEquivalenceEdge_and_isLTopSheaf_of_etaleMarkedPrismData hUniv hX htX d P
  exact ⟨categoricalEquivalences_etaleSliceFunctor_of_isFullyFaithful hX hFF,
    C.categoricalEquivalences_comparison hE, hEq, hPt, hSheaf, hHom, hTrans⟩

end

end HigherToposTheory.EtaleRepresentabilityAssembly
