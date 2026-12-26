module

public import HigherToposTheory.Chapter6.CartesianSectionsTransport
public import HigherToposTheory.Chapter6.ClassifiedToposFibrations
public import HigherToposTheory.Chapter6.CartesianSectionsGeometricDetection
public import HigherToposTheory.Chapter6.RTopLimitTransfer
public import HigherToposTheory.Chapter6.LTopRTopDuality
public import HigherToposTheory.Chapter5.LimitConeLegEvaluations
public import HigherToposTheory.Chapter5.Filtered
import HigherToposTheory.Chapter3.CatInfinityColimitTotalSpace
import HigherToposTheory.Chapter3.SmallUniversalCartesianPullback
import HigherToposTheory.Chapter5.IndAmbientCones
import HigherToposTheory.Chapter6.ContinuousOrdinalDiagrams
import HigherToposTheory.Chapter7.CoherentSpaceSheaves
import HigherToposTheory.Chapter4.SmallDiagramNerveReduction
import HigherToposTheory.Chapter4.CofinalityColimitCharacterization
import HigherToposTheory.Chapter4.CofinalCategoricalEquivalences
import HigherToposTheory.Chapter4.CofinalComposition
import HigherToposTheory.Chapter5.FilteredSpaceColimits
import HigherToposTheory.Chapter5.PresentableRightLimits
import HigherToposTheory.Chapter1.SimplicialJoinEdges
import HigherToposTheory.Chapter4.Idempotents
import HigherToposTheory.Chapter6.UniversalColimits
import LeanFormalizations.Quasicategories.SimplicialJoinOpposite
import LeanFormalizations.CompleteSegalSpaces.OrdinalGroupoidHorns
import LeanFormalizations.Quasicategories.TerminalSimplexEvaluation

/-!
# Filtered limits of ∞-topoi (HTT Theorem 6.3.3.1)

[HTT Theorem 6.3.3.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=622)
(April 9, 2017, printed p. 604):

> The ∞-category `RTop` admits small filtered limits (that is, limits indexed by diagrams
> `Cᵒᵖ → RTop` where `C` is a small filtered ∞-category). Moreover, the inclusion
> `RTop ⊆ Ĉat∞` preserves small filtered limits.

The printed proof (printed pp. 609–610) reduces to `C = N(A)` for a filtered poset `A`, takes the
topos fibration `p` classified by the diagram (Proposition 6.3.1.7), identifies the limit in
`Ĉat∞` with the ∞-category of Cartesian sections of `p` (Corollary 3.3.3.2), and concludes with
Propositions 6.3.3.3, 6.3.3.5 and 6.3.3.8. As observed by Yonoha in the audit on Hub #3638, the
printed `p : X → N(A)ᵒᵖ` has the wrong variance: by Proposition 6.3.1.7(1) a diagram
`N(A)ᵒᵖ → RTop` classifies a Cartesian fibration over `N(A)`. We follow the corrected route, and
use the corrected Proposition 6.3.3.8 (for topos fibrations).

* `isClosedUnderLimitDiagramsOfShape_rTop`: `RTop` is closed in `Ĉat∞` under limit diagrams of
  shape `N(A)ᵒᵖ`, `A` a small filtered poset; hence
  `rTop_admitsLimit_and_preservesLimit_filteredPoset`.
* `rTop_admitsFilteredLimits_and_preservesFilteredLimits`: HTT Theorem 6.3.3.1 for every small
  filtered ∞-category `C`, by reduction to a small cofinal filtered poset (HTT Proposition
  5.3.1.18, `exists_filteredPoset_op_cofinal`) and cofinality in `RTop` and in `Ĉat∞` (HTT
  Proposition 4.1.1.8, `rTop_admitsLimit_and_preservesLimit_of_op_cofinal`).

## Universes

Propositions 6.3.3.3, 6.3.3.5 and 6.3.3.8 are proved for topos fibrations in `SSet.{u + 1}`,
while the limit cone in `Ĉat∞ = largeCatInfinity.{u}` and the Cartesian fibrations produced from
it by Corollary 3.3.3.2 live in `SSet.{u + 2}`. The topos fibration `p : X → N(A)` is constructed
so that its universe lift is *isomorphic* to the restriction of the classifier pullback
(`exists_toposFibration_iso_rTop`); then `CartesianSectionsTransport` identifies Cartesian
sections and evaluations on both sides (`exists_cartesianSections_comparison`).
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories hiding rightMappingSpace rightMappingSpaceMap
open scoped Simplicial CategoryTheory.Prod
open CartesianMonoidalCategory

universe u

namespace HigherToposTheory

noncomputable section

namespace FilteredRTopLimits

open ProperGeometricMorphisms CartesianSectionsTransport

/-! ### The topos fibration classified by a diagram, up to isomorphism of the lift -/

/-- **The topos fibration classified by a diagram of ∞-topoi, with a strict comparison.** For a
map `f : Sᵒᵖ ⟶ RTop` on the universe lift of `S : SSet.{u + 1}` there is a topos fibration
`p : X ⟶ S` whose universe lift is isomorphic over the lifted base to the strict pullback of the
universal Cartesian fibration along the label of `f` (HTT Proposition 6.3.1.7(1)). -/
theorem exists_toposFibration_iso_rTop {S : SSet.{u + 1}}
    (f : (largeClassifierBase S).op ⟶ (rTop.{u} : SSet.{u + 2})) :
    ∃ (X : SSet.{u + 1}) (p : X ⟶ S)
      (e : (SSet.uliftFunctor.{u + 2, u + 1}).obj X ≅
        pullback ambientUniversalProjection.{u + 1}.hom
          (ambientLabelOfCartesianClassifier (f ≫ rTop.{u}.ι))),
      e.hom ≫ pullback.snd _ _ = (SSet.uliftFunctor.{u + 2, u + 1}).map p ∧
        IsToposFibration.{u, u + 1} p := by
  let L := SSet.uliftFunctor.{u + 2, u + 1}
  let q := ambientUniversalProjection.{u + 1}.hom
  let χ := ambientLabelOfCartesianClassifier (f ≫ rTop.{u}.ι)
  have hS : FunctorToTypes.Small.{u + 1} (L.obj S) := IndAmbient.small_lift.{u + 1, u + 2, u + 1} S
  let : FunctorToTypes.Small.{u + 1} (pullback q χ) := small_ambientUniversalPullback χ hS
  let E : SSet.{u + 1} := FunctorToTypes.shrink.{u + 1} (pullback q χ)
  let eE : L.obj E ≅ pullback q χ := IndAmbient.shrinkLiftIso.{u + 1, u + 2} (pullback q χ)
  let p : E ⟶ S := fullyFaithfulSSetULift.preimage (eE.hom ≫ pullback.snd q χ)
  have hpL : L.map p = eE.hom ≫ pullback.snd q χ := fullyFaithfulSSetULift.map_preimage _
  have hsnd : IsCartesianFibration (pullback.snd q χ) :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback q χ)
      isCartesianFibration_ambientUniversalProjection
  have hpb : IsPullback eE.hom (L.map p) (pullback.snd q χ) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by rw [hpL, Category.comp_id]⟩
  have hpb' : IsPullback eE.inv (pullback.snd q χ) (L.map p) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by rw [hpL, Iso.inv_hom_id_assoc, Category.comp_id]⟩
  have hcl : ClassifiesCartesianFibration p χ :=
    ⟨isCartesianFibration_of_uliftFunctor_map (isCartesianFibration_of_isPullback hpb hsnd),
      eE.hom, hpL.symm, fun e he ↦ isCartesianEdge_of_isPullback hpb' _ (by
        rwa [Category.assoc, Iso.hom_inv_id, Category.comp_id]), .of_isIso _⟩
  obtain ⟨hp, hcl'⟩ :=
    BicartesianDualClassification.classifiesCartesianFibration_iff_isCartesianClassifiedBy.1 hcl
  exact ⟨E, p, eE, hpL.symm,
    (isToposFibration_iff_cartesianClassifier_factorsThrough_rTop hp _ hcl').2 ⟨f, rfl⟩⟩

/-! ### Comparison of Cartesian sections -/

/-- Restricting along an isomorphism of bases is a categorical equivalence of Cartesian
sections. -/
theorem categoricalEquivalences_cartesianSectionsRestriction_of_isIso {X S S' : SSet.{u + 2}}
    {P : X ⟶ S} (hP : IsCartesianFibration P) (j : S' ⟶ S) [IsIso j] :
    SSet.categoricalEquivalences (cartesianSectionsRestriction P hP j) :=
  categoricalEquivalences_of_trivialKanFibrations'
    (trivialKanFibrations_cartesianSectionsRestriction_of_rightAnodyne P hP
      (fun _ _ _ _ ↦ inferInstance))

/-- **The comparison of Cartesian sections across universes.** Let `P : E ⟶ B` be a Cartesian
fibration in `SSet.{u + 2}`, let `j : S↑ ⟶ B` be an isomorphism from the universe lift of
`S : SSet.{u + 1}`, and let `p : X ⟶ S` be a map whose universe lift is isomorphic over `S↑` to
the restriction of `P` along `j`. Then there is a categorical equivalence from the Cartesian
sections of `P` to the universe lift of the Cartesian sections of `p` which, at every vertex `s`,
is compatible with the evaluations at `j(s)` and at `s`, up to an isomorphism of strict fibers. -/
theorem exists_cartesianSections_comparison {E B : SSet.{u + 2}} {P : E ⟶ B}
    (hP : IsCartesianFibration P) {S X : SSet.{u + 1}} (p : X ⟶ S)
    (j : (SSet.uliftFunctor.{u + 2, u + 1}).obj S ⟶ B) [IsIso j]
    (e : pullback P j ≅ (SSet.uliftFunctor.{u + 2, u + 1}).obj X)
    (he : e.hom ≫ (SSet.uliftFunctor.{u + 2, u + 1}).map p = pullback.snd P j) :
    ∃ Φ : (cartesianSections P : SSet.{u + 2}) ⟶
        (SSet.uliftFunctor.{u + 2, u + 1}).obj (cartesianSections p : SSet.{u + 1}),
      SSet.categoricalEquivalences Φ ∧
        ∀ s : ((SSet.uliftFunctor.{u + 2, u + 1}).obj S) _⦋0⦌,
          ∃ φ : pullback P (SSet.const (X := (Δ[0] : SSet.{u + 2})) (j.app _ s)) ≅
              (SSet.uliftFunctor.{u + 2, u + 1}).obj
                (pullback p (SSet.const (X := (Δ[0] : SSet.{u + 1})) s.down)),
            Φ ≫ (SSet.uliftFunctor.{u + 2, u + 1}).map (cartesianSectionsEvaluation p s.down) =
              cartesianSectionsEvaluation P (j.app _ s) ≫ φ.hom := by
  let L := SSet.uliftFunctor.{u + 2, u + 1}
  let R := cartesianSectionsRestriction P hP j
  let I₁ := cartesianSectionsIsoOfIso (pullback.snd P j) (L.map p) e he
  let I₂ := cartesianSectionsULiftIso p
  refine ⟨R ≫ I₁.hom ≫ I₂.inv, SSet.categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences_cartesianSectionsRestriction_of_isIso hP j)
    (SSet.categoricalEquivalences.of_isIso _), fun s ↦ ?_⟩
  refine ⟨(strictFiberPullbackIso P j s).symm ≪≫ strictFiberIsoOfIso _ _ e he s ≪≫
    (strictFiberULiftIso p s).symm, ?_⟩
  have h₂ : I₂.inv ≫ L.map (cartesianSectionsEvaluation p s.down) =
      cartesianSectionsEvaluation (L.map p) s ≫ (strictFiberULiftIso p s).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, cartesianSectionsULiftIso_hom_comp_evaluation,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have h₁ := cartesianSectionsIsoOfIso_hom_comp_evaluation (pullback.snd P j) (L.map p) e he s
  have h₀ := cartesianSectionsRestriction_comp_evaluation P hP j s
  simp only [Category.assoc, Iso.trans_hom, Iso.symm_hom]
  rw [h₂, ← Category.assoc I₁.hom, h₁, ← h₀]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rfl

/-! ### Pullbacks of the universal Cartesian fibration -/

/-- Base change of a pullback square of the universal Cartesian fibration. -/
theorem isPullback_snd_of_isPullback {E B B' : SSet.{u + 2}} {P : E ⟶ B}
    {t : E ⟶ ambientUniversalProjection.{u + 1}.left}
    {ψ : B ⟶ ambientOppositeCatInfinity.{u + 1}}
    (h : IsPullback t P ambientUniversalProjection.{u + 1}.hom ψ) (g : B' ⟶ B) :
    IsPullback (pullback.fst P g ≫ t) (pullback.snd P g) ambientUniversalProjection.{u + 1}.hom
      (g ≫ ψ) :=
  (IsPullback.of_hasPullback P g).paste_horiz h

/-- The classifier pullback of `ψ` is a pullback of the universal Cartesian fibration along
`ψ` followed by the identification `(Cat∞)ᵒᵖ ≅ Cat∞ᵒᵖ`. -/
theorem isPullback_cartesianClassifierPullback {B : SSet.{u + 2}}
    (ψ : B ⟶ catInfinity.{u + 1}.op) :
    IsPullback (MarkedSSet.forget.map (pullback.fst ambientMarkedUniversalProjection.hom
        (MarkedSSet.sharp.map (ψ ≫ catInfinity.oppositeIso.hom))))
      (cartesianClassifierPullback ψ).hom.hom ambientUniversalProjection.{u + 1}.hom
      (ψ ≫ catInfinity.oppositeIso.hom) :=
  (IsPullback.of_hasPullback ambientMarkedUniversalProjection.hom
    (MarkedSSet.sharp.map (ψ ≫ catInfinity.oppositeIso.hom))).map MarkedSSet.forget

/-- The isomorphism from a pullback square to the chosen pullback, over the base. -/
theorem exists_iso_of_isPullback {E E' B : SSet.{u + 2}} {P : E ⟶ B}
    {t : E ⟶ ambientUniversalProjection.{u + 1}.left}
    {ψ : B ⟶ ambientOppositeCatInfinity.{u + 1}}
    (h : IsPullback t P ambientUniversalProjection.{u + 1}.hom ψ) {Q : E' ⟶ B}
    (e : E' ≅ pullback ambientUniversalProjection.{u + 1}.hom ψ)
    (he : e.hom ≫ pullback.snd _ _ = Q) :
    ∃ e' : E ≅ E', e'.hom ≫ Q = P :=
  ⟨h.isoPullback ≪≫ e.symm, by
    rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, ← he, Iso.inv_hom_id_assoc,
      IsPullback.isoPullback_hom_snd]⟩


/-! ### Simplicial bookkeeping -/

section Bookkeeping

universe w

private theorem app_edge_eq_yonedaEquiv {X : SSet.{w}} (a : (Δ[1] : SSet.{w}) ⟶ X) (i : Fin 2) :
    a.app _ (stdSimplex.obj₀Equiv.symm i) = SSet.yonedaEquiv (edgeEndpointPoint a i) :=
  (SSet.yonedaEquiv_const _).symm

set_option backward.isDefEq.respectTransparency false in
private theorem δ_zero_comp_opIso_inv {X : SSet.{w}} (g : (Δ[1] : SSet.{w}) ⟶ X) :
    stdSimplex.δ (0 : Fin 2) ≫ (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map g =
      (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (stdSimplex.δ (1 : Fin 2) ≫ g) := by
  have hNat := stdSimplex_opIso_inv_naturality.{w} (SimplexCategory.δ (0 : Fin 2))
  have hRev : SimplexCategory.rev.map (SimplexCategory.δ (0 : Fin 2)) =
      SimplexCategory.δ (1 : Fin 2) := by
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j; fin_cases j; rfl
  rw [hRev] at hNat
  rw [← Category.assoc]
  change (stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ (stdSimplex.opIso ⦋1⦌).inv) ≫ _ = _
  rw [hNat, Category.assoc, ← Functor.map_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem δ_one_comp_opIso_inv {X : SSet.{w}} (g : (Δ[1] : SSet.{w}) ⟶ X) :
    stdSimplex.δ (1 : Fin 2) ≫ (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map g =
      (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (stdSimplex.δ (0 : Fin 2) ≫ g) := by
  have hNat := stdSimplex_opIso_inv_naturality.{w} (SimplexCategory.δ (1 : Fin 2))
  have hRev : SimplexCategory.rev.map (SimplexCategory.δ (1 : Fin 2)) =
      SimplexCategory.δ (0 : Fin 2) := by
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j; fin_cases j; rfl
  rw [hRev] at hNat
  rw [← Category.assoc]
  change (stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ (stdSimplex.opIso ⦋1⦌).inv) ≫ _ = _
  rw [hNat, Category.assoc, ← Functor.map_comp]
  rfl

private theorem opIso_inv_comp_const {X : SSet.{w}} (k : X _⦋0⦌) :
    (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (SSet.const k : (Δ[0] : SSet.{w}) ⟶ X) =
      SSet.const (opObjEquiv.symm k) := by
  apply SSet.yonedaEquiv.injective
  rw [yonedaEquiv_map_op, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const]

set_option backward.isDefEq.respectTransparency false in
private theorem simplicialRightConePoint_comp_simplicialLeftConeOpIso_inv (K : SSet.{w}) :
    simplicialRightConePoint.app K.op ≫ (simplicialLeftConeOpIso K).inv =
      (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (simplicialLeftConePoint.app K) := by
  rw [Iso.comp_inv_eq]
  change simplicialJoinInr K.op Δ[0] = ((stdSimplex.opIso ⦋0⦌).inv ≫
    opFunctor.map (simplicialJoinInl Δ[0] K)) ≫ (simplicialJoinOpIso Δ[0] K).hom ≫
      simplicialJoinBifunctor.map (𝟙 K.op ×ₘ (stdSimplex.opIso ⦋0⦌).hom)
  rw [Category.assoc, ← Category.assoc (opFunctor.map _)]
  change _ = _ ≫ (opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinInl Δ[0] K) ≫
    (simplicialJoinOpIso Δ[0] K).hom) ≫ _
  rw [simplicialJoinOpIso_inl]
  have hn := simplicialJoinInr_naturality (𝟙 K.op) (stdSimplex.opIso.{w} ⦋0⦌).hom
  erw [hn, Iso.inv_hom_id_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The final vertex of `(Δ[1] ⋆ K)ᵒᵖ`, the opposite of the vertex `0` of `Δ[1]`, is right
anodyne. -/
private theorem rightAnodyneExtensions_opJoin_vertex {K : SSet.{w}} :
    rightAnodyneExtensions (edgeEndpointPoint ((stdSimplex.opIso ⦋1⦌).inv ≫
      opFunctor.map (simplicialJoinInl (Δ[1] : SSet.{w}) K)) 1) := by
  let E : (simplicialJoin (Δ[1] : SSet.{w}) K).op ≅ simplicialJoin K.op (Δ[1] : SSet.{w}) :=
    simplicialJoinOpIso Δ[1] K ≪≫
      simplicialJoinBifunctor.mapIso ((Iso.refl K.op).prod (stdSimplex.opIso ⦋1⦌))
  have h0 : stdSimplex.δ (0 : Fin 2) ≫ (stdSimplex.opIso ⦋1⦌).inv =
      (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (stdSimplex.δ (1 : Fin 2)) := by
    have hNat := stdSimplex_opIso_inv_naturality.{w} (SimplexCategory.δ (0 : Fin 2))
    have hRev : SimplexCategory.rev.map (SimplexCategory.δ (0 : Fin 2)) =
        SimplexCategory.δ (1 : Fin 2) := by
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j; fin_cases j; rfl
    rw [hRev] at hNat
    exact hNat
  have hδ : ((stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (stdSimplex.δ (1 : Fin 2))) ≫
      (stdSimplex.opIso ⦋1⦌).hom = stdSimplex.δ (0 : Fin 2) := by
    rw [← h0, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hE : edgeEndpointPoint ((stdSimplex.opIso ⦋1⦌).inv ≫
      opFunctor.map (simplicialJoinInl (Δ[1] : SSet.{w}) K)) 1 ≫ E.hom =
      stdSimplex.δ (0 : Fin 2) ≫ simplicialJoinInr K.op (Δ[1] : SSet.{w}) := by
    rw [edgeEndpointPoint_one, δ_zero_comp_opIso_inv]
    change (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (stdSimplex.δ (1 : Fin 2)) ≫
      (opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[1] : SSet.{w}) K) ≫
        (simplicialJoinOpIso Δ[1] K).hom) ≫
        simplicialJoinBifunctor.map (𝟙 K.op ×ₘ (stdSimplex.opIso ⦋1⦌).hom) = _
    rw [simplicialJoinOpIso_inl]
    have hn := simplicialJoinInr_naturality (𝟙 K.op) (stdSimplex.opIso.{w} ⦋1⦌).hom
    erw [hn]
    rw [← Category.assoc (opFunctor.map _), ← Category.assoc, ← Category.assoc, hδ]
  have hpt : edgeEndpointPoint ((stdSimplex.opIso ⦋1⦌).inv ≫
      opFunctor.map (simplicialJoinInl (Δ[1] : SSet.{w}) K)) 1 =
      stdSimplex.δ (0 : Fin 2) ≫ simplicialJoinInr K.op (Δ[1] : SSet.{w}) ≫ E.inv := by
    rw [← Category.assoc, ← hE, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [hpt]
  have hδ0 : rightAnodyneExtensions (stdSimplex.δ.{w} (0 : Fin 2)) := by
    have h := LeanFormalizations.Quasicategories.rightAnodyneExtensions_stdSimplex_lastVertex.{w} 1
    have he : (SSet.const (X := (Δ[0] : SSet.{w})) (stdSimplex.obj₀Equiv.symm (Fin.last 1)) :
        (Δ[0] : SSet.{w}) ⟶ Δ[1]) = stdSimplex.δ (0 : Fin 2) := by
      rw [← Category.comp_id (stdSimplex.δ (0 : Fin 2)), ← edgeEndpointPoint_one]
      rfl
    rwa [he] at h
  have hinr : rightAnodyneExtensions (simplicialJoinInr K.op (Δ[1] : SSet.{w})) :=
    (isRightAnodyne_iff_rightAnodyneExtensions _).1
      (isRightAnodyne_simplicialJoinInr_of_anodyne_vertex (stdSimplex.δ (1 : Fin 2))
        LeanFormalizations.CompleteSegalSpaces.anodyneExtensions_initialVertexStdSimplexOne)
  have hiso : rightAnodyneExtensions E.inv := fun _ _ _ _ ↦ inferInstance
  exact rightFibrations.llp.comp_mem _ _ hδ0 (rightFibrations.llp.comp_mem _ _ hinr hiso)

private theorem eq_of_stdSimplex_zero {Y : SSet.{w}} (f g : Y ⟶ (Δ[0] : SSet.{w})) : f = g := by
  ext

private theorem app_mem_of_simplex_mem {X : SSet.{w}} (A : X.Subcomplex) {m : ℕ}
    (f : (Δ[m] : SSet.{w}) ⟶ X) (hf : SSet.yonedaEquiv f ∈ A.obj (op ⦋m⦌))
    (n : SimplexCategoryᵒᵖ) (a : (Δ[m] : SSet.{w}).obj n) :
    f.app n a ∈ A.obj n := by
  rw [← Equiv.symm_apply_apply SSet.yonedaEquiv f, SSet.yonedaEquiv_symm_app]
  exact A.map _ hf

end Bookkeeping

/-! ### The legs of a limit cone over a filtered diagram of ∞-topoi -/

section Legs

variable {A : Type (u + 1)} [PartialOrder A] [Small.{u} A] [Nonempty A] [IsDirected A (· ≤ ·)]

/-- The identification `Sᵒᵖᵒᵖ ≅ S` for `S` the universe lift of the nerve. -/
abbrev opOpLift (A : Type (u + 1)) [PartialOrder A] :
    largeClassifierBase (nerve A) ⟶ (largeClassifierBase (nerve A)).op.op :=
  (opFunctorCompOpFunctorIso.app (largeClassifierBase (nerve A))).inv

omit [Small.{u} A] [Nonempty A] [IsDirected A (· ≤ ·)] in
/-- **The Cartesian-section model of a limit cone over a filtered diagram of ∞-topoi.** Let
`c` be a limit cone in `Ĉat∞` over a diagram `N(A)ᵒᵖ → RTop` of ∞-topoi, `A` a small filtered
poset. Let `Y → N(A)ᵒᵖᵒᵖ` be the restriction to the diagram of the classifier pullback of the
opposite cone. Then there is a topos fibration `p : X → N(A)` in `SSet.{u + 1}` and a categorical
equivalence from the Cartesian sections of `Y` to the universe lift of the Cartesian sections of
`p`, compatible with the evaluations at every vertex. -/
theorem exists_toposFibration_comparison
    (c : simplicialLeftCone (largeClassifierBase (nerve A)).op ⟶ largeCatInfinity.{u})
    (d : (largeClassifierBase (nerve A)).op ⟶ (rTop.{u} : SSet.{u + 2}))
    (hd : simplicialLeftConeDiagram.app _ ≫ c = d ≫ rTop.{u}.ι) :
    ∃ (X : SSet.{u + 1}) (p : X ⟶ nerve A), IsToposFibration.{u, u + 1} p ∧
      ∀ {E B : SSet.{u + 2}} {P : E ⟶ B} (_ : IsCartesianFibration P)
        (g : (largeClassifierBase (nerve A)).op.op ⟶ B)
        (t : E ⟶ ambientUniversalProjection.{u + 1}.left) (ψ : B ⟶ catInfinity.{u + 1}.op)
        (_ : IsPullback t P ambientUniversalProjection.{u + 1}.hom
          (ψ ≫ catInfinity.oppositeIso.hom))
        (_ : g ≫ ψ = simplicialRightConeDiagram.app _ ≫ oppositeLimitConeDiagram c) [IsIso g],
        ∃ Φ : (cartesianSections P : SSet.{u + 2}) ⟶
            (SSet.uliftFunctor.{u + 2, u + 1}).obj (cartesianSections p : SSet.{u + 1}),
          SSet.categoricalEquivalences Φ ∧
            ∀ s : (largeClassifierBase (nerve A)) _⦋0⦌,
              ∃ φ : pullback P (SSet.const (X := (Δ[0] : SSet.{u + 2}))
                    ((opOpLift A ≫ g).app _ s)) ≅
                  (SSet.uliftFunctor.{u + 2, u + 1}).obj
                    (pullback p (SSet.const (X := (Δ[0] : SSet.{u + 1})) s.down)),
                Φ ≫ (SSet.uliftFunctor.{u + 2, u + 1}).map
                    (cartesianSectionsEvaluation p s.down) =
                  cartesianSectionsEvaluation P ((opOpLift A ≫ g).app _ s) ≫ φ.hom := by
  obtain ⟨X, p, eX, heX, hp⟩ := exists_toposFibration_iso_rTop d
  refine ⟨X, p, hp, fun {E B P} hP g t ψ hpb hg _ ↦ ?_⟩
  have hχ : simplicialRightConeDiagram.app _ ≫ oppositeLimitConeDiagram c =
      opFunctor.map (d ≫ rTop.{u}.ι) := by
    rw [oppositeLimitConeDiagram, simplicialLeftConeOpIso_inv_diagram_assoc, ← Functor.map_comp,
      hd]
  have h := isPullback_snd_of_isPullback hpb (opOpLift A ≫ g)
  have hlabel : (opOpLift A ≫ g) ≫ ψ ≫ catInfinity.oppositeIso.hom =
      ambientLabelOfCartesianClassifier (d ≫ rTop.{u}.ι) := by
    rw [Category.assoc, ← Category.assoc g, hg, hχ]
  rw [hlabel] at h
  obtain ⟨e, he⟩ := exists_iso_of_isPullback h eX heX
  exact exists_cartesianSections_comparison hP p (opOpLift A ≫ g) e he

/-- A vertex of `Ĉat∞` which factors through `RTop` is an ∞-topos. -/
theorem isInfinityTopos_of_comp_rTop {T : SSet.{u + 2}} (x : (Δ[0] : SSet.{u + 2}) ⟶ T)
    (g : T ⟶ (rTop.{u} : SSet.{u + 2})) :
    IsInfinityTopos.{u, u + 1}
      (catInfinity.vertexEquiv (SSet.yonedaEquiv (x ≫ g ≫ rTop.{u}.ι))).1 := by
  rw [← Category.assoc, SSet.yonedaEquiv_comp]
  exact isInfinityTopos_of_mem_rTop (SSet.yonedaEquiv (x ≫ g))

/-- The evaluation of the Cartesian sections of a topos fibration over a small filtered poset at
any vertex is the pushforward of a geometric morphism (HTT Propositions 6.3.3.3 and 6.3.3.5). -/
theorem exists_geometricMorphism_cartesianSectionsEvaluation_vertex
    {A : Type (u + 1)} [PartialOrder A] [Small.{u} A] [IsDirected A (· ≤ ·)] (v : (nerve A) _⦋0⦌)
    {X : SSet.{u + 1}} {p : X ⟶ nerve A} (hp : IsToposFibration.{u, u + 1} p) :
    ∃ g : GeometricMorphism.{u, u + 1} (cartesianSections p : SSet.{u + 1})
        (pullback p (SSet.const (X := (Δ[0] : SSet.{u + 1})) v)),
      g.pushforward = cartesianSectionsEvaluation p v := by
  have hvert : nerveVertex (nerveEquiv v) = v := nerveEquiv.symm_apply_apply _
  obtain ⟨g, hg⟩ := exists_geometricMorphism_cartesianSectionsEvaluation (nerveEquiv v) hp
  generalize nerveEquiv v = α at g hg hvert
  subst hvert
  exact ⟨g, hg⟩

set_option backward.isDefEq.respectTransparency false in
/-- **The legs of a limit cone over a filtered diagram of ∞-topoi are geometric morphisms**
(the second assertion of the printed proof of HTT Theorem 6.3.3.1, from HTT Propositions 6.3.3.3
and 6.3.3.5). For a limit cone `c` in `Ĉat∞` over a diagram `N(A)ᵒᵖ → RTop`, `A` a small filtered
poset, every leg of `c` is a morphism of `RTop`; in particular the cone point is an ∞-topos. -/
theorem simplicialLeftConeLeg_mem_rTop
    (c : simplicialLeftCone (largeClassifierBase (nerve A)).op ⟶ largeCatInfinity.{u})
    (hc : IsLimitDiagram c)
    (d : (largeClassifierBase (nerve A)).op ⟶ (rTop.{u} : SSet.{u + 2}))
    (hd : simplicialLeftConeDiagram.app _ ≫ c = d ≫ rTop.{u}.ι)
    (k : (largeClassifierBase (nerve A)).op _⦋0⦌) :
    SSet.yonedaEquiv (simplicialLeftConeLeg k ≫ c) ∈ rTop.{u}.obj (op ⦋1⦌) := by
  let L := SSet.uliftFunctor.{u + 2, u + 1}
  obtain ⟨X, p, hp, hcomp⟩ := exists_toposFibration_comparison c d hd
  let pbar := oppositeLimitConeDiagram c
  let ι := simplicialRightConeDiagram.app (largeClassifierBase (nerve A)).op.op
  let Z := cartesianClassifierPullback pbar
  have hZ : MarkedSSet.markedAnodyne.rlp Z.hom := cartesianClassifierPullback_rlp pbar
  have hZp : IsCartesianFibration Z.hom.hom :=
    ((MarkedSSet.rlp_markedAnodyne_toSharp_iff Z.left Z.hom.hom).1 hZ).1
  have hY : IsCartesianFibration (pullback.snd Z.hom.hom ι) :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback Z.hom.hom ι) hZp
  have hpb := isPullback_snd_of_isPullback (isPullback_cartesianClassifierPullback pbar) ι
  rw [← Category.assoc] at hpb
  obtain ⟨Φ, hΦ, hev⟩ := hcomp hY (𝟙 _) _ (ι ≫ pbar) hpb (Category.id_comp _)
  let s : (largeClassifierBase (nerve A)) _⦋0⦌ := opObjEquiv k
  obtain ⟨φ, hφ⟩ := hev s
  obtain ⟨F, hF⟩ := exists_eq_catInfinityEdgeOf (simplicialLeftConeLeg k ≫ c) rfl rfl
  have hleg := areEquivalentFunctors_restrictedCartesianSectionsEvaluation_simplicialLeftConeLeg
    c hc k F hF
  have hpX : IsInfinityTopos.{u, u + 1} (cartesianSections p : SSet.{u + 1}) :=
    isInfinityTopos_cartesianSections hp
  let : (cartesianSections p : SSet.{u + 1}).Quasicategory := hpX.quasicategory
  let : (pullback p (SSet.const (X := (Δ[0] : SSet.{u + 1})) s.down)).Quasicategory :=
    (hp.fiberTopos _).quasicategory
  let : (L.obj (cartesianSections p : SSet.{u + 1})).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  let : (L.obj (pullback p (SSet.const (X := (Δ[0] : SSet.{u + 1})) s.down))).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  let : (cartesianSections (pullback.snd Z.hom.hom ι) : SSet.{u + 2}).Quasicategory :=
    PresentableSectionLocalization.quasicategory_cartesianSections_of_isCartesianFibration hY
  let : (pullback (pullback.snd Z.hom.hom ι)
      (SSet.const (X := (Δ[0] : SSet.{u + 2})) (opObjEquiv.symm k))).Quasicategory :=
    PresentableSectionLocalization.quasicategory_strictFiber_of_isCartesianFibration hY _
  let C := catInfinity.vertexEquiv (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫
    simplicialLeftConeLeg k ≫ c))
  let D := catInfinity.vertexEquiv (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫
    simplicialLeftConeLeg k ≫ c))
  let : C.1.Quasicategory := C.2
  let : D.1.Quasicategory := D.2
  let : (L.obj C.1).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : (L.obj D.1).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  have h₁ : AreEquivalentFunctors
      (cartesianSectionsEvaluation (pullback.snd Z.hom.hom ι) (opObjEquiv.symm k))
      (L.map (cartesianSectionsEvaluation p s.down)) :=
    ⟨Φ, φ.hom, hΦ, SSet.categoricalEquivalences.of_isIso _, by rw [hφ]; exact AreHomotopic.refl _⟩
  have h₃ : AreEquivalentFunctors (cartesianSectionsEvaluation p s.down) F :=
    AreEquivalentFunctors.of_ulift (h₁.symm.trans hleg)
  obtain ⟨a, b, ha, hb, -⟩ := id h₃
  rw [hF]
  refine (mem_rTop_catInfinityEdgeOf_iff F).2 ⟨?_, ?_, ?_⟩
  · exact (isInfinityTopos_iff_of_categoricalEquivalences.{u, u + 1} ha).1 hpX
  · change IsInfinityTopos.{u, u + 1} D.1
    have hD : stdSimplex.δ (0 : Fin 2) ≫ simplicialLeftConeLeg k ≫ c =
        SSet.const k ≫ d ≫ rTop.{u}.ι := by
      rw [← Category.assoc, simplicialLeftConeLeg_target, Category.assoc, hd]
    simp only [D, hD]
    exact isInfinityTopos_of_comp_rTop _ d
  · refine (AreEquivalentFunctors.exists_leftExact_leftAdjoint_iff h₃).1 ?_
    obtain ⟨g, hg⟩ := exists_geometricMorphism_cartesianSectionsEvaluation_vertex s.down hp
    exact ⟨g.inverseImage, hg ▸ g.adjunction, g.leftExact⟩

/-- The cone point of a limit cone in `Ĉat∞` over a diagram `N(A)ᵒᵖ → RTop` of ∞-topoi, `A` a
small filtered poset, is an ∞-topos. -/
theorem isInfinityTopos_conePoint
    (c : simplicialLeftCone (largeClassifierBase (nerve A)).op ⟶ largeCatInfinity.{u})
    (hc : IsLimitDiagram c)
    (d : (largeClassifierBase (nerve A)).op ⟶ (rTop.{u} : SSet.{u + 2}))
    (hd : simplicialLeftConeDiagram.app _ ≫ c = d ≫ rTop.{u}.ι) :
    SSet.yonedaEquiv (simplicialLeftConePoint.app _ ≫ c) ∈ rTop.{u}.obj (op ⦋0⦌) := by
  obtain ⟨a⟩ := ‹Nonempty A›
  let k : (largeClassifierBase (nerve A)).op _⦋0⦌ :=
    opObjEquiv.symm (ULift.up (nerveVertex a))
  obtain ⟨F, hF⟩ := exists_eq_catInfinityEdgeOf (simplicialLeftConeLeg k ≫ c) rfl rfl
  have h := simplicialLeftConeLeg_mem_rTop c hc d hd k
  rw [hF] at h
  have h1 := ((mem_rTop_catInfinityEdgeOf_iff F).1 h).1
  have e : stdSimplex.δ (1 : Fin 2) ≫ simplicialLeftConeLeg k ≫ c =
      simplicialLeftConePoint.app _ ≫ c := by
    rw [← Category.assoc, simplicialLeftConeLeg_source]
  rw [mem_rTop_vertex_iff, ← e]
  exact h1

/-- **A limit cone over a filtered diagram of ∞-topoi lies in `RTop`.** -/
theorem range_le_rTop
    (c : simplicialLeftCone (largeClassifierBase (nerve A)).op ⟶ largeCatInfinity.{u})
    (hc : IsLimitDiagram c)
    (d : (largeClassifierBase (nerve A)).op ⟶ (rTop.{u} : SSet.{u + 2}))
    (hd : simplicialLeftConeDiagram.app _ ≫ c = d ≫ rTop.{u}.ι) :
    Subcomplex.range c ≤ rTop.{u} := by
  refine isEdgeDeterminedSubcomplex_rTop c fun e ↦ ?_
  rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff, SSet.yonedaEquiv_comp]
  generalize SSet.yonedaEquiv e = e
  rcases simplicialJoin_edge_mem_range_cases e with ⟨a, rfl⟩ | ⟨b, rfl⟩ | ⟨x, k, w, rfl⟩
  · exact app_mem_of_simplex_mem rTop.{u} _ (isInfinityTopos_conePoint c hc d hd) _ a
  · have h := ConcreteCategory.congr_hom (congr_app hd (op ⦋1⦌)) b
    change c.app _ ((simplicialJoinInr (Δ[0] : SSet.{u + 2}) _).app _ b) = _ at h
    erw [h]
    exact (d.app _ b).2
  · have hx : (SSet.const x : (Δ[0] : SSet.{u + 2}) ⟶ Δ[0]) = 𝟙 _ := eq_of_stdSimplex_zero _ _
    rw [hx]
    let i := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 2} 0 0
    have hg : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ SSet.const k) ≫ c =
        i.hom ≫ (simplicialLeftConeLeg k ≫ c) := by
      rw [simplicialLeftConeLeg]
      exact (i.hom_inv_id_assoc _).symm.trans (Category.assoc _ _ _).symm
    change (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ SSet.const k) ≫ c).app _ w ∈ _
    rw [hg]
    exact app_mem_of_simplex_mem rTop.{u} _ (simplicialLeftConeLeg_mem_rTop c hc d hd k) _
      (i.hom.app _ w)

/-- A functor between ∞-topoi with a left exact left adjoint is the pushforward of a geometric
morphism. -/
theorem exists_geometricMorphism_of_exists_leftExact_leftAdjoint {C D : SSet.{u + 1}}
    (hC : IsInfinityTopos.{u, u + 1} C) (hD : IsInfinityTopos.{u, u + 1} D) (f : C ⟶ D)
    (h : ∃ L : D ⟶ C, IsQuasicategoryLeftAdjoint L f ∧ IsLeftExact L) :
    ∃ g : GeometricMorphism.{u, u + 1} C D, g.pushforward = f := by
  obtain ⟨L, hL, hlex⟩ := h
  exact ⟨⟨hC, hD, f, L, hL, hlex⟩, rfl⟩

/-- A homotopy inverse of a categorical equivalence of quasicategories is a categorical
equivalence. -/
theorem exists_inverse_categoricalEquivalences {A B : SSet.{u + 2}} [A.Quasicategory]
    [B.Quasicategory] {f : A ⟶ B} (hf : SSet.categoricalEquivalences f) :
    ∃ g : B ⟶ A, SSet.categoricalEquivalences g := by
  obtain ⟨g, h₁, h₂⟩ := (categoricalEquivalences_iff_exists_inverse f).1 hf
  exact ⟨g, (categoricalEquivalences_iff_exists_inverse g).2 ⟨f, h₂, h₁⟩⟩

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
open CartesianSections PresentableSectionLocalization in
/-- **The comparison assertion of the printed proof of HTT Theorem 6.3.3.1** (from HTT
Proposition 6.3.3.8, corrected). Let `c` be a limit cone in `Ĉat∞` over a diagram
`N(A)ᵒᵖ → RTop` of ∞-topoi, `A` a small filtered poset, and let `r` be a natural transformation
from a cone `r₀` in `RTop` over the same diagram to `c`. Then the functor of `r` between the cone
points is a morphism of `RTop`. -/
theorem comparison_mem_rTop
    (c : simplicialLeftCone (largeClassifierBase (nerve A)).op ⟶ largeCatInfinity.{u})
    (hc : IsLimitDiagram c)
    (d : (largeClassifierBase (nerve A)).op ⟶ (rTop.{u} : SSet.{u + 2}))
    (hd : simplicialLeftConeDiagram.app _ ≫ c = d ≫ rTop.{u}.ι)
    (r : simplicialJoin (Δ[1] : SSet.{u + 2}) (largeClassifierBase (nerve A)).op ⟶
      largeCatInfinity.{u})
    (r₀ : simplicialLeftCone (largeClassifierBase (nerve A)).op ⟶ (rTop.{u} : SSet.{u + 2}))
    (h₀ : simplicialJoinBifunctor.map (stdSimplex.δ 0 ×ₘ 𝟙 _) ≫ r = c)
    (h₁ : simplicialJoinBifunctor.map (stdSimplex.δ 1 ×ₘ 𝟙 _) ≫ r = r₀ ≫ rTop.{u}.ι) :
    SSet.yonedaEquiv (simplicialJoinInl (Δ[1] : SSet.{u + 2}) _ ≫ r) ∈ rTop.{u}.obj (op ⦋1⦌) := by
  let K := (largeClassifierBase (nerve A)).op
  let L := SSet.uliftFunctor.{u + 2, u + 1}
  obtain ⟨X, p, hp, hcomp⟩ := exists_toposFibration_comparison c d hd
  let ι := simplicialRightConeDiagram.app K.op
  let pbar := oppositeLimitConeDiagram c
  let T : SSet.{u + 2} := (simplicialJoin (Δ[1] : SSet.{u + 2}) K).op
  let χr : T ⟶ largeCatInfinity.{u}.op := opFunctor.map r
  let Zr := cartesianClassifierPullback χr
  have hZr : MarkedSSet.markedAnodyne.rlp Zr.hom := cartesianClassifierPullback_rlp χr
  have hpr : IsCartesianFibration Zr.hom.hom :=
    ((MarkedSSet.rlp_markedAnodyne_toSharp_iff Zr.left Zr.hom.hom).1 hZr).1
  let pr := Zr.hom.hom
  let jc : simplicialRightCone K.op ⟶ T := (simplicialLeftConeOpIso K).inv ≫
    opFunctor.map (simplicialJoinBifunctor.map (stdSimplex.δ 0 ×ₘ 𝟙 K))
  have hj : jc ≫ χr = pbar := by
    dsimp only [jc, χr, pbar, oppositeLimitConeDiagram]
    rw [Category.assoc, ← Functor.map_comp, h₀]
  let W := pullback.snd pr jc
  have hW : IsCartesianFibration W :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback pr jc) hpr
  have hisoW : Nonempty (naturalOver W hW ≅ cartesianClassifierPullback pbar) := by
    have h := nonempty_naturalOver_pullback_iso Zr hZr χr ⟨Iso.refl _⟩ jc hW
    rwa [hj] at h
  -- The limit property: restriction of Cartesian sections of `W` to `Kᵒᵖ`.
  have hlim : IsLimitDiagram (oppositeCoconeDiagram pbar) :=
    (isColimitDiagram_iff_isLimitDiagram_opposite _).1
      ((isLimitDiagram_iff_isColimitDiagram_opposite c).1 hc)
  have hres : SSet.categoricalEquivalences (cartesianSectionsRestriction W hW ι) :=
    categoricalEquivalences_cartesianSectionsRestriction_of_markedSectionRestriction
      (naturalOver W hW) (rlp_naturalOver W hW) hW ι
      ((isLimitDiagram_opposite_iff_cartesianSectionPullbackRestriction pbar _
        (rlp_naturalOver W hW) (cartesianFibrationClassifiedBy_of_iso hisoW.some)).1 hlim)
  let Y := pullback.snd W ι
  have hY : IsCartesianFibration Y :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback W ι) hW
  -- The comparison with the Cartesian sections of the topos fibration `p`.
  have hpbY := isPullback_snd_of_isPullback
    (isPullback_snd_of_isPullback (isPullback_cartesianClassifierPullback χr) jc) ι
  rw [← Category.assoc, ← Category.assoc] at hpbY
  obtain ⟨Φ, hΦ, hev⟩ := hcomp hY (𝟙 _) _ ((ι ≫ jc) ≫ χr) hpbY
    (by rw [Category.id_comp, Category.assoc, hj])
  let M := cartesianSectionsRestriction pr hpr jc ≫ cartesianSectionsRestriction W hW ι ≫ Φ
  -- Quasicategory structures.
  have hpX : IsInfinityTopos.{u, u + 1} (cartesianSections p : SSet.{u + 1}) :=
    isInfinityTopos_cartesianSections hp
  let : (cartesianSections p : SSet.{u + 1}).Quasicategory := hpX.quasicategory
  let : (L.obj (cartesianSections p : SSet.{u + 1})).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  let : (cartesianSections pr : SSet.{u + 2}).Quasicategory :=
    quasicategory_cartesianSections_of_isCartesianFibration hpr
  let : (cartesianSections W : SSet.{u + 2}).Quasicategory :=
    quasicategory_cartesianSections_of_isCartesianFibration hW
  let : (cartesianSections Y : SSet.{u + 2}).Quasicategory :=
    quasicategory_cartesianSections_of_isCartesianFibration hY
  -- The functor `G` of `r` and its source `C'` and target `C`.
  obtain ⟨G, hG⟩ := exists_eq_catInfinityEdgeOf (simplicialJoinInl (Δ[1] : SSet.{u + 2}) K ≫ r)
    rfl rfl
  let C' := catInfinity.vertexEquiv (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫
    simplicialJoinInl (Δ[1] : SSet.{u + 2}) K ≫ r))
  let C := catInfinity.vertexEquiv (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫
    simplicialJoinInl (Δ[1] : SSet.{u + 2}) K ≫ r))
  let : C'.1.Quasicategory := C'.2
  let : C.1.Quasicategory := C.2
  let : (L.obj C'.1).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : (L.obj C.1).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  have hC' : IsInfinityTopos.{u, u + 1} C'.1 := by
    have h : stdSimplex.δ (1 : Fin 2) ≫ simplicialJoinInl (Δ[1] : SSet.{u + 2}) K ≫ r =
        simplicialLeftConePoint.app K ≫ r₀ ≫ rTop.{u}.ι := by
      rw [← h₁]
      change _ = simplicialJoinInl (Δ[0] : SSet.{u + 2}) K ≫
        simplicialJoinBifunctor.map (stdSimplex.δ 1 ×ₘ 𝟙 K) ≫ r
      rw [← Category.assoc, ← Category.assoc, simplicialJoinInl_naturality]
    change IsInfinityTopos.{u, u + 1} (catInfinity.vertexEquiv (SSet.yonedaEquiv
      (stdSimplex.δ (1 : Fin 2) ≫ simplicialJoinInl (Δ[1] : SSet.{u + 2}) K ≫ r))).1
    rw [h]
    exact isInfinityTopos_of_comp_rTop _ r₀
  have hC : IsInfinityTopos.{u, u + 1} C.1 := by
    have h : stdSimplex.δ (0 : Fin 2) ≫ simplicialJoinInl (Δ[1] : SSet.{u + 2}) K ≫ r =
        simplicialLeftConePoint.app K ≫ c := by
      change _ = simplicialJoinInl (Δ[0] : SSet.{u + 2}) K ≫ c
      rw [← h₀, ← Category.assoc, ← Category.assoc, simplicialJoinInl_naturality]
    change IsInfinityTopos.{u, u + 1} (catInfinity.vertexEquiv (SSet.yonedaEquiv
      (stdSimplex.δ (0 : Fin 2) ≫ simplicialJoinInl (Δ[1] : SSet.{u + 2}) K ≫ r))).1
    rw [h, ← mem_rTop_vertex_iff]
    exact isInfinityTopos_conePoint c hc d hd
  -- The edge `aF` of `(Δ[1] ⋆ K)ᵒᵖ` and evaluation at its endpoints.
  let aF : (Δ[1] : SSet.{u + 2}) ⟶ T :=
    (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (simplicialJoinInl (Δ[1] : SSet.{u + 2}) K)
  have haF : aF ≫ χr = (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (catInfinityEdgeOf G) := by
    dsimp only [aF, χr]
    rw [Category.assoc, ← Functor.map_comp]
    exact congrArg (fun e ↦ _ ≫ opFunctor.map e) hG
  have hevD : SSet.categoricalEquivalences
      (cartesianSectionsEvaluation pr (aF.app _ (stdSimplex.obj₀Equiv.symm 1))) :=
    categoricalEquivalences_of_trivialKanFibrations'
      (trivialKanFibrations_cartesianSectionsEvaluation_of_rightAnodyne pr hpr _
        rightAnodyneExtensions_opJoin_vertex)
  have hFG := areEquivalentFunctors_cartesianSectionsEvaluation_of_catInfinityEdgeOf χr aF G haF
    hevD
  let v := simplicialRightConeVertex K.op
  have haF0 : aF.app _ (stdSimplex.obj₀Equiv.symm 0) = jc.app _ v := by
    rw [app_edge_eq_yonedaEquiv, edgeEndpointPoint_zero, δ_one_comp_opIso_inv]
    have h : simplicialRightConePoint.app K.op ≫ jc = (stdSimplex.opIso ⦋0⦌).inv ≫
        opFunctor.map (stdSimplex.δ (0 : Fin 2) ≫ simplicialJoinInl (Δ[1] : SSet.{u + 2}) K) := by
      dsimp only [jc]
      rw [← Category.assoc, simplicialRightConePoint_comp_simplicialLeftConeOpIso_inv,
        Category.assoc, ← Functor.map_comp]
      congr 2
      change simplicialJoinInl (Δ[0] : SSet.{u + 2}) K ≫ _ = _
      exact simplicialJoinInl_naturality _ _
    rw [← h, SSet.yonedaEquiv_comp]
    rfl
  rw [haF0] at hFG
  let : (pullback pr (SSet.const (X := (Δ[0] : SSet.{u + 2})) (jc.app _ v))).Quasicategory :=
    quasicategory_strictFiber_of_isCartesianFibration hpr _
  let : (pullback W (SSet.const (X := (Δ[0] : SSet.{u + 2})) v)).Quasicategory :=
    quasicategory_strictFiber_of_isCartesianFibration hW _
  -- Evaluation at the cone point of `(Kᵒᵖ)▷` is a categorical equivalence.
  have hevW : SSet.categoricalEquivalences (cartesianSectionsEvaluation W v) := by
    have hb : SSet.const v = simplicialRightConePoint.app K.op :=
      SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _)
    have hv : rightAnodyneExtensions (SSet.const (X := (Δ[0] : SSet.{u + 2})) v) := by
      rw [hb]
      exact (isRightAnodyne_iff_rightAnodyneExtensions _).1
        (isRightAnodyne_simplicialRightConePoint K.op)
    exact categoricalEquivalences_of_trivialKanFibrations'
      (trivialKanFibrations_cartesianSectionsEvaluation_of_rightAnodyne _ hW _ hv)
  -- A homotopy inverse of the equivalence `Map♮(T, Zr) ≃ C'`, and the induced functor `π'`.
  obtain ⟨a, b, ha, hb, -⟩ := id hFG
  obtain ⟨ainv, hainv⟩ := exists_inverse_categoricalEquivalences ha
  let π' : C'.1 ⟶ (cartesianSections p : SSet.{u + 1}) :=
    fullyFaithfulSSetULift.preimage (ainv ≫ M)
  have hπ' : L.map π' = ainv ≫ M := fullyFaithfulSSetULift.map_preimage _
  -- The composites of `π'` with the evaluations are pushforwards of geometric morphisms.
  have hα (s : (largeClassifierBase (nerve A)) _⦋0⦌) :
      ∃ g : GeometricMorphism.{u, u + 1} C'.1
          (pullback p (SSet.const (X := (Δ[0] : SSet.{u + 1})) s.down)),
        g.pushforward = π' ≫ cartesianSectionsEvaluation p s.down := by
    let : (pullback p (SSet.const (X := (Δ[0] : SSet.{u + 1})) s.down)).Quasicategory :=
      (hp.fiberTopos _).quasicategory
    let : (L.obj (pullback p (SSet.const (X := (Δ[0] : SSet.{u + 1})) s.down))).Quasicategory :=
      (quasicategory_ulift_iff _).2 inferInstance
    refine exists_geometricMorphism_of_exists_leftExact_leftAdjoint hC' (hp.fiberTopos _) _ ?_
    refine (exists_leftExact_leftAdjoint_ulift_iff _).1 ?_
    obtain ⟨φ, hφ⟩ := hev s
    let s' := (opOpLift A ≫ 𝟙 _).app _ s
    let : (pullback Y (SSet.const (X := (Δ[0] : SSet.{u + 2})) s')).Quasicategory :=
      quasicategory_strictFiber_of_isCartesianFibration hY _
    let : (pullback W (SSet.const (X := (Δ[0] : SSet.{u + 2})) (ι.app _ s'))).Quasicategory :=
      quasicategory_strictFiber_of_isCartesianFibration hW _
    let : (pullback pr (SSet.const (X := (Δ[0] : SSet.{u + 2}))
        (jc.app _ (ι.app _ s')))).Quasicategory :=
      quasicategory_strictFiber_of_isCartesianFibration hpr _
    have hE5 : AreEquivalentFunctors (L.map (π' ≫ cartesianSectionsEvaluation p s.down))
        (M ≫ L.map (cartesianSectionsEvaluation p s.down)) :=
      ⟨ainv, 𝟙 _, hainv, SSet.categoricalEquivalences.of_isIso _, by
        rw [Functor.map_comp, hπ', Category.comp_id, Category.assoc]
        exact AreHomotopic.refl _⟩
    refine (AreEquivalentFunctors.exists_leftExact_leftAdjoint_iff hE5).2 ?_
    have c1 := cartesianSectionsRestriction_comp_evaluation W hW ι s'
    have c2 := cartesianSectionsRestriction_comp_evaluation pr hpr jc (ι.app _ s')
    have hE6 : AreEquivalentFunctors (cartesianSectionsEvaluation pr (jc.app _ (ι.app _ s')))
        (M ≫ L.map (cartesianSectionsEvaluation p s.down)) :=
      ⟨𝟙 _, (strictFiberPullbackIso pr jc (ι.app _ s')).inv ≫
          (strictFiberPullbackIso W ι s').inv ≫ φ.hom,
        SSet.categoricalEquivalences.of_isIso _, SSet.categoricalEquivalences.of_isIso _, by
        dsimp only [M]
        rw [Category.assoc, Category.assoc, hφ, ← c2, ← c1]
        simp only [Category.assoc, Iso.hom_inv_id_assoc, Category.id_comp]
        exact AreHomotopic.refl _⟩
    refine (AreEquivalentFunctors.exists_leftExact_leftAdjoint_iff hE6).1 ?_
    -- The leg of `r₀` at the vertex `k` of `K` corresponding to `s'`.
    let k : K _⦋0⦌ := opObjEquiv s'
    let ak : (Δ[1] : SSet.{u + 2}) ⟶ T := (stdSimplex.opIso ⦋1⦌).inv ≫
      opFunctor.map (simplicialLeftConeLeg k ≫ simplicialJoinBifunctor.map (stdSimplex.δ 1 ×ₘ 𝟙 K))
    let fk := simplicialLeftConeLeg k ≫ simplicialJoinBifunctor.map (stdSimplex.δ 1 ×ₘ 𝟙 K) ≫ r
    obtain ⟨Fk, hFk⟩ := exists_eq_catInfinityEdgeOf fk rfl rfl
    have hak : ak ≫ χr = (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (catInfinityEdgeOf Fk) := by
      dsimp only [ak, χr]
      rw [Category.assoc, ← Functor.map_comp, Category.assoc]
      exact congrArg (fun e ↦ _ ≫ opFunctor.map e) hFk
    have hak1 : ak.app _ (stdSimplex.obj₀Equiv.symm 1) =
        aF.app _ (stdSimplex.obj₀Equiv.symm 1) := by
      rw [app_edge_eq_yonedaEquiv, app_edge_eq_yonedaEquiv, edgeEndpointPoint_one,
        edgeEndpointPoint_one, δ_zero_comp_opIso_inv, δ_zero_comp_opIso_inv,
        ← Category.assoc (stdSimplex.δ 1), simplicialLeftConeLeg_source]
      congr 3
      change simplicialJoinInl (Δ[0] : SSet.{u + 2}) K ≫ _ = _
      exact simplicialJoinInl_naturality _ _
    have hak0 : ak.app _ (stdSimplex.obj₀Equiv.symm 0) = jc.app _ (ι.app _ s') := by
      rw [app_edge_eq_yonedaEquiv, edgeEndpointPoint_zero, δ_one_comp_opIso_inv,
        ← Category.assoc (stdSimplex.δ 0), simplicialLeftConeLeg_target, Category.assoc,
        Functor.map_comp, ← Category.assoc, opIso_inv_comp_const]
      have h : ι ≫ jc = opFunctor.map (simplicialLeftConeDiagram.app K ≫
          simplicialJoinBifunctor.map (stdSimplex.δ 1 ×ₘ 𝟙 K)) := by
        dsimp only [jc, ι]
        rw [← Category.assoc, simplicialLeftConeOpIso_inv_diagram, ← Functor.map_comp]
        congr 1
        change simplicialJoinInr (Δ[0] : SSet.{u + 2}) K ≫ _ =
          simplicialJoinInr (Δ[0] : SSet.{u + 2}) K ≫ _
        rw [simplicialJoinInr_naturality, simplicialJoinInr_naturality]
      rw [← h, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
      rfl
    have hE7 := areEquivalentFunctors_cartesianSectionsEvaluation_of_catInfinityEdgeOf χr ak Fk hak
      (by rw [hak1]; exact hevD)
    rw [hak0] at hE7
    let Ck := catInfinity.vertexEquiv (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ fk))
    let Dk := catInfinity.vertexEquiv (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ fk))
    let : Ck.1.Quasicategory := Ck.2
    let : Dk.1.Quasicategory := Dk.2
    let : (L.obj Ck.1).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
    let : (L.obj Dk.1).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
    refine (AreEquivalentFunctors.exists_leftExact_leftAdjoint_iff hE7).2 ?_
    refine (exists_leftExact_leftAdjoint_ulift_iff _).2 ?_
    have hmem : SSet.yonedaEquiv fk ∈ rTop.{u}.obj (op ⦋1⦌) := by
      have hfk : fk = simplicialLeftConeLeg k ≫ r₀ ≫ rTop.{u}.ι := by
        dsimp only [fk]
        rw [h₁]
      rw [hfk, ← Category.assoc, SSet.yonedaEquiv_comp]
      exact (SSet.yonedaEquiv (simplicialLeftConeLeg k ≫ r₀)).2
    rw [hFk] at hmem
    exact ((mem_rTop_catInfinityEdgeOf_iff Fk).1 hmem).2.2
  -- By HTT Proposition 6.3.3.8 (corrected), `π'` is the pushforward of a geometric morphism.
  obtain ⟨g, hg⟩ := exists_geometricMorphism_of_cartesianSectionsEvaluation hp hC' π'
    (fun α ↦ hα (ULift.up (nerveVertex α)))
  have hPπ' : ∃ F, IsQuasicategoryLeftAdjoint F π' ∧ IsLeftExact F :=
    ⟨g.inverseImage, hg ▸ g.adjunction, g.leftExact⟩
  -- Transfer back to `G`.
  rw [hG]
  refine (mem_rTop_catInfinityEdgeOf_iff G).2 ⟨hC', hC, ?_⟩
  refine (exists_leftExact_leftAdjoint_ulift_iff G).1 ?_
  refine (AreEquivalentFunctors.exists_leftExact_leftAdjoint_iff hFG).1 ?_
  have hE1 : AreEquivalentFunctors (cartesianSectionsRestriction pr hpr jc)
      (cartesianSectionsEvaluation pr (jc.app _ v)) :=
    ⟨𝟙 _, cartesianSectionsEvaluation W v ≫ (strictFiberPullbackIso pr jc v).hom,
      SSet.categoricalEquivalences.of_isIso _,
      SSet.categoricalEquivalences.comp_mem _ _ hevW (SSet.categoricalEquivalences.of_isIso _), by
      rw [cartesianSectionsRestriction_comp_evaluation pr hpr jc v, Category.id_comp]
      exact AreHomotopic.refl _⟩
  refine (AreEquivalentFunctors.exists_leftExact_leftAdjoint_iff hE1).1 ?_
  have hE2 : AreEquivalentFunctors (cartesianSectionsRestriction pr hpr jc)
      (cartesianSectionsRestriction pr hpr jc ≫ cartesianSectionsRestriction W hW ι) :=
    ⟨𝟙 _, cartesianSectionsRestriction W hW ι, SSet.categoricalEquivalences.of_isIso _, hres, by
      rw [Category.id_comp]
      exact AreHomotopic.refl _⟩
  refine (AreEquivalentFunctors.exists_leftExact_leftAdjoint_iff hE2).2 ?_
  have hE3 : AreEquivalentFunctors
      (cartesianSectionsRestriction pr hpr jc ≫ cartesianSectionsRestriction W hW ι) M :=
    ⟨𝟙 _, Φ, SSet.categoricalEquivalences.of_isIso _, hΦ, by
      rw [Category.id_comp, Category.assoc]
      exact AreHomotopic.refl _⟩
  refine (AreEquivalentFunctors.exists_leftExact_leftAdjoint_iff hE3).2 ?_
  have hE4 : AreEquivalentFunctors (ainv ≫ M) M :=
    ⟨ainv, 𝟙 _, hainv, SSet.categoricalEquivalences.of_isIso _, by
      rw [Category.comp_id]
      exact AreHomotopic.refl _⟩
  refine (AreEquivalentFunctors.exists_leftExact_leftAdjoint_iff hE4).1 ?_
  rw [← hπ']
  exact (exists_leftExact_leftAdjoint_ulift_iff π').2 hPπ'

/-- **`RTop` is closed under limit diagrams indexed by small filtered posets.** Every limit
diagram in `Ĉat∞` over a diagram `N(A)ᵒᵖ → RTop`, `A` a small filtered poset, lies in `RTop`, and
a functor into its cone point whose composites with the legs are morphisms of `RTop` is a
morphism of `RTop` (the printed proof of HTT Theorem 6.3.3.1, corrected per Hub #3638). -/
theorem isClosedUnderLimitDiagramsOfShape_rTop :
    IsClosedUnderLimitDiagramsOfShape rTop.{u} (largeClassifierBase (nerve A)).op := by
  intro c hp hc
  obtain ⟨q, rfl⟩ : ∃ q : simplicialLeftCone (largeClassifierBase (nerve A)).op ⟶
      largeCatInfinity.{u}, q = c := ⟨c, rfl⟩
  let d : (largeClassifierBase (nerve A)).op ⟶ (rTop.{u} : SSet.{u + 2}) := Subcomplex.lift _ hp
  have hd : simplicialLeftConeDiagram.app _ ≫ q = d ≫ rTop.{u}.ι := (Subcomplex.lift_ι _ _).symm
  refine ⟨range_le_rTop q hc d hd, fun r _ h₁ h₀ ↦ ?_⟩
  let r₀ : simplicialLeftCone (largeClassifierBase (nerve A)).op ⟶ (rTop.{u} : SSet.{u + 2}) :=
    Subcomplex.lift _ h₁
  have h₁' : simplicialJoinBifunctor.map (stdSimplex.δ 1 ×ₘ 𝟙 _) ≫ r = r₀ ≫ rTop.{u}.ι :=
    (Subcomplex.lift_ι _ _).symm
  rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff]
  exact comparison_mem_rTop q hc d hd r r₀ h₀ h₁'

/-- The opposite of the universe lift of the nerve of a small poset is small. -/
instance small_largeClassifierBase_nerve_op :
    FunctorToTypes.Small.{u} (largeClassifierBase (nerve A)).op := fun n ↦
  have : FunctorToTypes.Small.{u} (nerve A) := ContinuousOrdinalDiagrams.small_nerve A
  inferInstanceAs (Small.{u} (ULift.{u + 2} ((nerve A).obj (op n.unop))))

/-- **HTT Theorem 6.3.3.1 for diagrams indexed by small filtered posets** (corrected per
Hub #3638). Let `A` be a small filtered poset. Every diagram `N(A)ᵒᵖ → RTop` has a limit in `RTop`
which is also a limit in `Ĉat∞`, and the inclusion `RTop ⊆ Ĉat∞` preserves limits of such
diagrams. -/
theorem rTop_admitsLimit_and_preservesLimit_filteredPoset :
    (∀ d : (largeClassifierBase (nerve A)).op ⟶ (rTop.{u} : SSet.{u + 2}),
      ∃ q₀ : simplicialJoin (Δ[0] : SSet.{u + 2}) (largeClassifierBase (nerve A)).op ⟶
          (rTop.{u} : SSet.{u + 2}),
        simplicialJoinInr _ _ ≫ q₀ = d ∧ IsLimitDiagram q₀ ∧ IsLimitDiagram (q₀ ≫ rTop.{u}.ι)) ∧
      ∀ q' : simplicialJoin (Δ[0] : SSet.{u + 2}) (largeClassifierBase (nerve A)).op ⟶
          (rTop.{u} : SSet.{u + 2}),
        IsLimitDiagram q' → IsLimitDiagram (q' ≫ rTop.{u}.ι) :=
  rTop_admitsLimit_and_preservesLimit_of_isClosedUnderLimitDiagramsOfShape
    isClosedUnderLimitDiagramsOfShape_rTop

end Legs

/-! ### Reduction to filtered posets -/

/-- **Limits of shape `K` from limits of a coinitial shape `K'`.** Let `t : K' ⟶ K` be a map whose
opposite is cofinal. If every diagram of shape `K'` in `RTop` has a limit in `RTop` which is also
a limit in `Ĉat∞`, and the inclusion `RTop ⊆ Ĉat∞` preserves limits of shape `K'`, then the
same holds for `K` (HTT Proposition 4.1.1.8, applied in `RTop` and in `Ĉat∞`). -/
theorem rTop_admitsLimit_and_preservesLimit_of_op_cofinal {K' K : SSet.{u + 2}} {t : K' ⟶ K}
    (ht : IsCofinal (opFunctor.map t))
    (h : (∀ d : K' ⟶ (rTop.{u} : SSet.{u + 2}),
      ∃ q₀ : simplicialJoin (Δ[0] : SSet.{u + 2}) K' ⟶ (rTop.{u} : SSet.{u + 2}),
        simplicialJoinInr _ _ ≫ q₀ = d ∧ IsLimitDiagram q₀ ∧ IsLimitDiagram (q₀ ≫ rTop.{u}.ι)) ∧
      ∀ q' : simplicialJoin (Δ[0] : SSet.{u + 2}) K' ⟶ (rTop.{u} : SSet.{u + 2}),
        IsLimitDiagram q' → IsLimitDiagram (q' ≫ rTop.{u}.ι)) :
    (∀ d : K ⟶ (rTop.{u} : SSet.{u + 2}),
      ∃ q₀ : simplicialJoin (Δ[0] : SSet.{u + 2}) K ⟶ (rTop.{u} : SSet.{u + 2}),
        simplicialJoinInr _ _ ≫ q₀ = d ∧ IsLimitDiagram q₀ ∧ IsLimitDiagram (q₀ ≫ rTop.{u}.ι)) ∧
      ∀ q' : simplicialJoin (Δ[0] : SSet.{u + 2}) K ⟶ (rTop.{u} : SSet.{u + 2}),
        IsLimitDiagram q' → IsLimitDiagram (q' ≫ rTop.{u}.ι) := by
  have hpres : ∀ q' : simplicialJoin (Δ[0] : SSet.{u + 2}) K ⟶ (rTop.{u} : SSet.{u + 2}),
      IsLimitDiagram q' → IsLimitDiagram (q' ≫ rTop.{u}.ι) := by
    intro q' hq'
    have h₁ := h.2 _ ((isLimitDiagram_restrict_iff_of_op_cofinal ht q').1 hq')
    rw [Category.assoc] at h₁
    exact (isLimitDiagram_restrict_iff_of_op_cofinal ht (q' ≫ rTop.{u}.ι)).2 h₁
  refine ⟨fun d ↦ ?_, hpres⟩
  obtain ⟨q₀, hq₀, hlim, -⟩ := h.1 (t ≫ d)
  obtain ⟨r, hr, hrlim⟩ := exists_limitDiagram_of_op_cofinal_restriction ht d (q := q₀) hq₀ hlim
  exact ⟨r, hr, hrlim, hpres r hrlim⟩

/-- **A small filtered ∞-category receives a cofinal map from a small filtered poset** (HTT
Proposition 5.3.1.18), in the form used for limits in `Ĉat∞`: for a small filtered ∞-category `C`
there is a small filtered poset `A` and a map `t : N(A)ᵒᵖ ⟶ Cᵒᵖ` (on universe lifts) whose
opposite is cofinal. -/
theorem exists_filteredPoset_op_cofinal {C : SSet.{u + 2}} [hCs : FunctorToTypes.Small.{u} C]
    (hC : IsFiltered C) :
    ∃ (A : Type (u + 1)) (_ : PartialOrder A) (_ : Small.{u} A) (_ : Nonempty A)
      (_ : IsDirected A (· ≤ ·)) (t : (largeClassifierBase (nerve A)).op ⟶ C.op),
      IsCofinal (opFunctor.map t) := by
  let L := SSet.uliftFunctor.{u + 2, u + 1}
  let : FunctorToTypes.Small.{u + 1} C := fun n ↦ @small_lift.{u + 2, u + 1, u} (C.obj n) (hCs n)
  let Cs : SSet.{u + 1} := FunctorToTypes.shrink.{u + 1} C
  let e : L.obj Cs ≅ C := IndAmbient.shrinkLiftIso.{u + 1, u + 2} C
  let : FunctorToTypes.Small.{u} Cs := fun n ↦ @small_map _ _ (hCs n) (equivShrink (C.obj n)).symm
  have hCs' : IsKappaFiltered Cs Cardinal.aleph0.{u} := by
    have h₁ : IsKappaFiltered (L.obj Cs) Cardinal.aleph0.{u + 2} :=
      (isKappaFiltered_iff_of_iso e _).2 hC
    rw [isKappaFiltered_iff_shared, LeanFormalizations.Quasicategories.isKappaFiltered_ulift_iff,
      ← isKappaFiltered_iff_shared, ← Cardinal.lift_aleph0.{u + 2, u}] at h₁
    exact (isKappaFiltered_lift_iff Cs _).1 h₁
  obtain ⟨A, _, _, i, hA, hi⟩ := exists_small_cofinal_filteredPoset hCs'
  have hbound := (isKappaFiltered_nerve_iff Cardinal.isRegular_aleph0).1 hA
  have hne : Nonempty A := by
    obtain ⟨b, -⟩ := hbound ∅ ((hasCardinalLT_aleph0_iff _).2 inferInstance)
    exact ⟨b⟩
  have hdir : IsDirected A (· ≤ ·) := ⟨fun a b ↦ by
    obtain ⟨c, hc⟩ := hbound {a, b} ((hasCardinalLT_aleph0_iff _).2
      (Set.toFinite ({a, b} : Set A)).to_subtype)
    exact ⟨c, hc a (by simp), hc b (by simp)⟩⟩
  let g : largeClassifierBase (nerve A) ⟶ C := L.map i ≫ e.hom
  have hiso {X Y : SSet.{u + 2}} (φ : X ≅ Y) : IsCofinal φ.hom :=
    isCofinal_of_isCategoricalEquivalence
      ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
        (SSet.categoricalEquivalences.of_isIso φ.hom))
  have hg : IsCofinal g := ((isCofinal_cofinalLift_iff i).2 hi).comp (hiso e)
  refine ⟨A, inferInstance, inferInstance, hne, hdir, opFunctor.map g, ?_⟩
  let α := opFunctorCompOpFunctorIso.{u + 2}
  have hnat : opFunctor.map (opFunctor.map g) =
      α.hom.app _ ≫ g ≫ α.inv.app _ := by
    exact (NatIso.naturality_2 α g).symm
  rw [hnat]
  exact (hiso (α.app _)).comp (hg.comp (hiso (α.app _).symm))

/-- **HTT Theorem 6.3.3.1** (corrected per Hub #3638). The ∞-category `RTop` admits small filtered
limits, and the inclusion `RTop ⊆ Ĉat∞` preserves small filtered limits: for every small filtered
∞-category `C`, every diagram `Cᵒᵖ → RTop` has a limit in `RTop` which is also a limit in `Ĉat∞`,
and every limit diagram `(Cᵒᵖ)◁ → RTop` is carried to a limit diagram in `Ĉat∞`. -/
theorem rTop_admitsFilteredLimits_and_preservesFilteredLimits {C : SSet.{u + 2}}
    [FunctorToTypes.Small.{u} C] (hC : IsFiltered C) :
    (∀ d : C.op ⟶ (rTop.{u} : SSet.{u + 2}),
      ∃ q₀ : simplicialJoin (Δ[0] : SSet.{u + 2}) C.op ⟶ (rTop.{u} : SSet.{u + 2}),
        simplicialJoinInr _ _ ≫ q₀ = d ∧ IsLimitDiagram q₀ ∧ IsLimitDiagram (q₀ ≫ rTop.{u}.ι)) ∧
      ∀ q' : simplicialJoin (Δ[0] : SSet.{u + 2}) C.op ⟶ (rTop.{u} : SSet.{u + 2}),
        IsLimitDiagram q' → IsLimitDiagram (q' ≫ rTop.{u}.ι) := by
  obtain ⟨A, _, _, _, _, t, ht⟩ := exists_filteredPoset_op_cofinal hC
  exact rTop_admitsLimit_and_preservesLimit_of_op_cofinal ht
    rTop_admitsLimit_and_preservesLimit_filteredPoset

end FilteredRTopLimits

end

end HigherToposTheory
