module

public import HigherToposTheory.Chapter3.CartesianClassifierLimitSections
public import HigherToposTheory.Chapter1.SimplicialJoinEdges
public import HigherToposTheory.Chapter5.PrRKappaLimits
public import HigherToposTheory.Chapter5.PresentableSectionLocalization
public import HigherToposTheory.Chapter5.PresentableSubcategories
public import HigherToposTheory.Chapter5.PresentableSubcategoryComparison
public import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexOp
public import HigherToposTheory.Chapter4.OppositeLimitDiagrams
public import HigherToposTheory.Chapter5.SpacesCotensorPoints
public import HigherToposTheory.Chapter5.PresentableRightLimitSections
import HigherToposTheory.Chapter5.PresentableSmallLimits
import HigherToposTheory.Chapter5.AccessibilityOfAdjoints
import HigherToposTheory.Chapter5.AccessibleQuasicategoryComparison
import all HigherToposTheory.Chapter6.ToposFibrations
import all HigherToposTheory.Chapter3.FlatJoyalCartesianModel
import all LeanFormalizations.Quasicategories.JoinTriangleEquivalence
import HigherToposTheory.Chapter3.MarkedAnodyneOvercategories
import HigherToposTheory.Chapter6.SlicePresentability
import all HigherToposTheory.Chapter5.PresentableSectionLocalization
import HigherToposTheory.Chapter4.Idempotents
import HigherToposTheory.Chapter4.FiniteColimits
import HigherToposTheory.Chapter6.UniversalColimits
import LeanFormalizations.Quasicategories.OvercategoryOpposite
import LeanFormalizations.Quasicategories.SimplicialJoinOpposite
import LeanFormalizations.CompleteSegalSpaces.OrdinalGroupoidHorns

/-!
# Limits in `Pr^R` (HTT Theorem 5.5.3.18)

Formalization of [HTT Theorem 5.5.3.18](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=490)
(April 9, 2017, printed p. 472):

> The ∞-category `Pr^R` admits small limits, and the inclusion functor `Pr^R ⊆ Ĉat∞` preserves
> small limits.

Here `Pr^R = prR.{u} ⊆ largeCatInfinity.{u}` is the subcategory of HTT Definition 5.5.3.1, and
"small" means `u`-small (`FunctorToTypes.Small.{u}`).

## Cited inputs

The printed proof cites results that the Book has not proved. Two of them remain, as explicit
hypotheses of `prR_admitsSmallLimits_and_preservesSmallLimits`, each the printed statement:

* `PresentableFibrationClassification`: HTT Proposition 5.5.3.3(1);
* `SectionPresentability`: HTT Proposition 5.5.3.17 (see `sectionPresentability_of_upstream`).

The others are proved. `Ĉat∞` admits small limits (HTT §3.3.3 with Corollary 4.2.4.8) by
`largeCatInfinityHasSmallLimits`. HTT Proposition 5.4.7.7 and HTT Corollary 5.5.2.4 are
`adjointFunctorsAccessible` and `presentableAdmitsSmallLimits`.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

open CartesianSections

noncomputable section

/-! ### Results cited by the printed proof -/

open PresentableSectionLocalization in
/-- **HTT Proposition 5.5.3.3(1)**, for Cartesian fibrations classified by maps to
`(Ĉat∞)ᵒᵖ = largeCatInfinity.{u}ᵒᵖ`. A Cartesian fibration `p : X → S` (a marked object over
`S♯` with the right lifting property against marked anodyne maps) classified by
`χ : S → (Ĉat∞)ᵒᵖ` is a presentable fibration if and only if `χ` factors through
`(Pr^R)ᵒᵖ ⊆ (Ĉat∞)ᵒᵖ`. -/
@[expose] def PresentableFibrationClassification : Prop :=
  ∀ {S : SSet.{u + 2}} (Z : MarkedSSetOver S) (χ : S ⟶ largeCatInfinity.{u}.op),
    MarkedSSet.markedAnodyne.rlp Z.hom → CartesianFibrationClassifiedBy Z χ →
      (IsPresentableFibration.{u, u + 2} Z.hom.hom ↔
        ∃ χ₀ : S ⟶ ((prR.{u}).op : SSet.{u + 2}), χ₀ ≫ (prR.{u}).op.ι = χ)

open PresentableSectionLocalization in
/-- Statement of HTT Proposition 5.5.3.17 for the conditional assembly.
The general case remains open. The assertion is as follows: for a presentable
fibration `p : X → S` over a `u`-small simplicial set, the ∞-category of sections is presentable
and the full subcategory of Cartesian sections is strongly reflective. Clause (2) of the printed
statement says that the Cartesian sections are the essential image of an accessible
localization functor. "Strongly reflective" (`IsStronglyReflectiveSubcategory`: presentable,
stable under equivalence, with a left adjoint to the inclusion) is the equivalent form given
after it on printed p. 483 ("Equivalently, C0 is strongly reflective if it is presentable,
…"). Accessibility and presentability are in the compact-generation form of HTT
Proposition 5.4.2.2(3). -/
@[expose] def SectionPresentability : Prop :=
  ∀ {X S : SSet.{u + 2}} (p : X ⟶ S), IsPresentableFibration.{u, u + 2} p →
    FunctorToTypes.Small.{u} S →
      IsPresentableQuasicategory.{u, u + 2} (sectionSpace p (𝟙 S)) ∧
        IsStronglyReflectiveSubcategory.{u, u + 2} (cartesianSectionsProperty p)

open PresentableSectionLocalization in
/-- The assembly of HTT Proposition 5.5.3.17 supplies `SectionPresentability` from the results
of §5.4.7, §5.5.2 and §5.5.4 that its printed proof cites: accessibility of section
∞-categories (HTT Corollary 5.4.7.17), left adjoints of the edge restrictions (HTT
Corollary 5.5.2.9), preimages of strongly reflective subcategories under right adjoints (HTT
Lemma 5.5.4.17), and small intersections of strongly reflective subcategories (HTT
Lemma 5.5.4.18). -/
theorem sectionPresentability_of_upstream
    (hAcc : ∀ {X S : SSet.{u + 2}} (p : X ⟶ S), IsPresentableFibration.{u, u + 2} p →
      FunctorToTypes.Small.{u} S →
      ∃ κ : Cardinal.{u}, IsKappaAccessibleQuasicategory.{u + 2, u, u} (sectionSpace p (𝟙 S)) κ)
    (hAccEdge : ∀ {X S : SSet.{u + 2}} (p : X ⟶ S), IsPresentableFibration.{u, u + 2} p →
      FunctorToTypes.Small.{u} S → ∀ e : (Δ[1] : SSet.{u + 2}) ⟶ S,
      ∃ κ : Cardinal.{u},
        IsKappaAccessibleQuasicategory.{u + 2, u, u} (sectionSpace (pullback.snd p e) (𝟙 Δ[1])) κ)
    (hLeft : ∀ {X S : SSet.{u + 2}} (p : X ⟶ S), IsPresentableFibration.{u, u + 2} p →
      FunctorToTypes.Small.{u} S → ∀ e : (Δ[1] : SSet.{u + 2}) ⟶ S,
      ∃ L, IsQuasicategoryLeftAdjoint L (edgeRestriction p e))
    (h17 : ∀ {C D : SSet.{u + 2}} [C.Quasicategory] [D.Quasicategory] {f : C ⟶ D} {g : D ⟶ C},
      IsPresentableQuasicategory.{u, u + 2} C → IsPresentableQuasicategory.{u, u + 2} D →
      IsQuasicategoryLeftAdjoint f g → ∀ P : ObjectProperty C.HomotopyCategory,
      IsStronglyReflectiveSubcategory.{u, u + 2} P →
      IsStronglyReflectiveSubcategory.{u, u + 2} (P.inverseImage (mapHomotopyCategory g)))
    (hInter : ∀ {X S : SSet.{u + 2}} (p : X ⟶ S) {I : Type (u + 2)} [Small.{u} I]
      (P : I → ObjectProperty (sectionSpace p (𝟙 S)).HomotopyCategory),
      IsPresentableQuasicategory.{u, u + 2} (sectionSpace p (𝟙 S)) →
      (∀ i, IsStronglyReflectiveSubcategory.{u, u + 2} (P i)) →
      IsStronglyReflectiveSubcategory.{u, u + 2} (fun x ↦ ∀ i, P i x)) :
    SectionPresentability.{u} := by
  intro X S p hp hS
  exact proposition_5_5_3_17_of_upstream hp (hAcc p hp hS) (hAccEdge p hp hS) (hLeft p hp hS)
    h17 (hInter p)

/-! ### The cone point of a limit of presentable ∞-categories -/

set_option backward.isDefEq.respectTransparency false in
private theorem simplicialRightConePoint_comp_simplicialLeftConeOpIso_inv (K : SSet.{u}) :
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
  have hn := simplicialJoinInr_naturality (𝟙 K.op) (stdSimplex.opIso.{u} ⦋0⦌).hom
  erw [hn, Iso.inv_hom_id_assoc]

/-- The cone point of the actual opposite of a cone is the opposite of its cone point. -/
theorem oppositeLimitConeDiagram_app_vertex {K C : SSet.{u}} (q : simplicialLeftCone K ⟶ C) :
    (oppositeLimitConeDiagram q).app (op ⦋0⦌) (simplicialRightConeVertex K.op) =
      opObjEquiv.symm (q.app (op ⦋0⦌) (simplicialLeftConeVertex K)) := by
  have h : SSet.yonedaEquiv (simplicialRightConePoint.app K.op ≫ oppositeLimitConeDiagram q) =
      opObjEquiv.symm (SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ q)) := by
    rw [oppositeLimitConeDiagram, ← Category.assoc,
      simplicialRightConePoint_comp_simplicialLeftConeOpIso_inv, Category.assoc,
      ← Functor.map_comp, yonedaEquiv_map_op]
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp] at h
  exact h

private theorem sharpDiagram_id_eq (S : SSet.{u}) :
    MarkedSSet.sharpDiagram (𝟙 S) = MarkedSSetOver.mk (MarkedSSet.sharp.obj S) (𝟙 S) := by
  rw [MarkedSSet.sharpDiagram, MarkedSSet.sharp.map_id]
  rfl

/-- The sections of a Cartesian fibrant object `Z` over `S♯` are the Cartesian sections of its
underlying Cartesian fibration. -/
private theorem nonempty_cartesianSections_iso_flatMapOver {S : SSet.{u}} (Z : MarkedSSetOver S)
    (hZ : MarkedSSet.markedAnodyne.rlp Z.hom) :
    ∃ _ : IsCartesianFibration Z.hom.hom,
      Nonempty ((cartesianSections Z.hom.hom : SSet.{u}) ≅
        (MarkedSSet.flatMapOver (MarkedSSet.sharpDiagram (𝟙 S)) Z : SSet.{u})) := by
  obtain ⟨hp, hm⟩ := (MarkedSSet.rlp_markedAnodyne_toSharp_iff Z.left Z.hom.hom).1 hZ
  refine ⟨hp, ⟨cartesianSectionsIsoFlatMapOver Z.hom.hom hp ≪≫ ?_⟩⟩
  let N := MarkedSSet.natural Z.hom.hom hp
  let f : N ⟶ Z.left :=
    { hom := 𝟙 _
      map_mem := fun {e} he ↦ by
        exact (hm e).2 he }
  let g : Z.left ⟶ N :=
    { hom := 𝟙 _
      map_mem := fun {e} he ↦ by
        exact (hm e).1 he }
  let e : MarkedSSetOver.mk N Z.hom.hom ≅ Z :=
    Over.isoMk { hom := f, inv := g, hom_inv_id := rfl, inv_hom_id := rfl } rfl
  exact eqToIso (congrArg (fun A ↦ (MarkedSSet.flatMapOver A
      (MarkedSSetOver.mk (MarkedSSet.natural Z.hom.hom hp) Z.hom.hom) : SSet.{u}))
    (sharpDiagram_id_eq S).symm) ≪≫
      (MarkedSSet.flatMapOverFunctor (MarkedSSet.sharpDiagram (𝟙 S))).mapIso e

open PresentableSectionLocalization in
/-- **The first step of the printed proof of HTT Theorem 5.5.3.18.** The cone point of a small
limit cone in `Ĉat∞` over a diagram in `Pr^R` is a presentable ∞-category. By HTT
Corollary 3.3.3.2 the cone point is equivalent to the ∞-category of Cartesian sections of the
classified Cartesian fibration, which is a presentable fibration by HTT Proposition 5.5.3.3(1);
its ∞-category of Cartesian sections is presentable by HTT Proposition 5.5.3.17. -/
theorem conePoint_mem_prR (h3 : PresentableFibrationClassification.{u})
    (h17 : SectionPresentability.{u}) {K : SSet.{u + 2}} [hK : FunctorToTypes.Small.{u} K]
    (q : simplicialLeftCone K ⟶ largeCatInfinity.{u}) (d : K ⟶ (prR.{u} : SSet.{u + 2}))
    (hd : simplicialLeftConeDiagram.app K ≫ q = d ≫ prR.{u}.ι) (hq : IsLimitDiagram q) :
    q.app (op ⦋0⦌) (simplicialLeftConeVertex K) ∈ prR.{u}.obj (op ⦋0⦌) := by
  have hlim : IsLimitDiagram (oppositeCoconeDiagram (oppositeLimitConeDiagram q)) :=
    (isColimitDiagram_iff_isLimitDiagram_opposite _).1
      ((isLimitDiagram_iff_isColimitDiagram_opposite q).1 hq)
  let χ := simplicialRightConeDiagram.app K.op ≫ oppositeLimitConeDiagram q
  have hχ : χ = opFunctor.map (d ≫ prR.{u}.ι) := by
    dsimp only [χ, oppositeLimitConeDiagram]
    rw [simplicialLeftConeOpIso_inv_diagram_assoc, ← Functor.map_comp, hd]
  have hχ₀ : ∃ χ₀ : K.op ⟶ ((prR.{u}).op : SSet.{u + 2}), χ₀ ≫ (prR.{u}).op.ι = χ := by
    refine ⟨Subcomplex.lift χ ?_, Subcomplex.lift_ι _ _⟩
    rintro n _ ⟨x, rfl⟩
    rw [hχ]
    exact (d.app _ x).2
  let Z := cartesianClassifierPullback χ
  have hZ : MarkedSSet.markedAnodyne.rlp Z.hom := cartesianClassifierPullback_rlp χ
  have hpres : IsPresentableFibration.{u, u + 2} Z.hom.hom :=
    (h3 Z χ hZ (cartesianFibrationClassifiedBy_cartesianClassifierPullback χ)).2 hχ₀
  have hKop : FunctorToTypes.Small.{u} K.op := fun n ↦ hK _
  have hC := (h17 Z.hom.hom hpres hKop).2.2.2
  obtain ⟨f, hf⟩ := exists_categoricalEquivalence_limit_cartesianSections χ Z hZ
    (cartesianFibrationClassifiedBy_cartesianClassifierPullback χ) _ rfl hlim
  obtain ⟨hp, ⟨e⟩⟩ := nonempty_cartesianSections_iso_flatMapOver Z hZ
  let : (cartesianSections Z.hom.hom : SSet.{u + 2}).Quasicategory :=
    quasicategory_cartesianSections_of_isCartesianFibration hp
  have hfe : SSet.categoricalEquivalences (f ≫ e.inv) :=
    SSet.categoricalEquivalences.comp_mem _ _ hf (SSet.categoricalEquivalences.of_isIso _)
  have hlift := (isPresentableQuasicategory_iff_of_categoricalEquivalences hfe).2 hC
  erw [oppositeLimitConeDiagram_app_vertex, Equiv.apply_symm_apply] at hlift
  rw [mem_prR_obj_zero_iff]
  have := (catInfinity.vertexEquiv (q.app (op ⦋0⦌) (simplicialLeftConeVertex K))).2
  exact (IsPresentableQuasicategory.ulift_iff.{u, u + 1} _).1 hlift

/-! ### Cones in `Pr^R` -/

private theorem eq_of_stdSimplex_zero {Y : SSet.{u}} (f g : Y ⟶ (Δ[0] : SSet.{u})) : f = g := by
  ext

/-- Every simplex in the image of a map from `Δ[m]` lies in a subcomplex containing the
corresponding `m`-simplex. -/
private theorem app_mem_of_simplex_mem {X : SSet.{u}} (A : X.Subcomplex) {m : ℕ}
    (f : (Δ[m] : SSet.{u}) ⟶ X) (hf : SSet.yonedaEquiv f ∈ A.obj (op ⦋m⦌))
    (n : SimplexCategoryᵒᵖ) (a : (Δ[m] : SSet.{u}).obj n) :
    f.app n a ∈ A.obj n := by
  rw [← Equiv.symm_apply_apply SSet.yonedaEquiv f, SSet.yonedaEquiv_symm_app]
  exact A.map _ hf

/-- **The second step of the printed proof of HTT Theorem 5.5.3.18.** A cone in `Ĉat∞` over a
diagram in `Pr^R` factors through `Pr^R` as soon as its cone point is presentable and each of its
legs is an accessible, limit-preserving functor between presentable ∞-categories: these are the
only edges of the cone which do not belong to the diagram or are degenerate. -/
theorem exists_lift_prR_of_legs {K : SSet.{u + 2}}
    (q : simplicialLeftCone K ⟶ largeCatInfinity.{u}) (d : K ⟶ (prR.{u} : SSet.{u + 2}))
    (hd : simplicialLeftConeDiagram.app K ≫ q = d ≫ prR.{u}.ι)
    (hpt : q.app (op ⦋0⦌) (simplicialLeftConeVertex K) ∈ prR.{u}.obj (op ⦋0⦌))
    (hleg : ∀ k : K _⦋0⦌, SSet.yonedaEquiv (simplicialLeftConeLeg k ≫ q) ∈ prR.{u}.obj (op ⦋1⦌)) :
    ∃ q₀ : simplicialLeftCone K ⟶ (prR.{u} : SSet.{u + 2}), q₀ ≫ prR.{u}.ι = q := by
  refine ⟨Subcomplex.lift q (isEdgeDeterminedSubcomplex_prR q fun e ↦ ?_), Subcomplex.lift_ι _ _⟩
  rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff, SSet.yonedaEquiv_comp]
  generalize SSet.yonedaEquiv e = e
  rcases simplicialJoin_edge_mem_range_cases e with ⟨a, rfl⟩ | ⟨b, rfl⟩ | ⟨x, k, w, rfl⟩
  · -- An edge at the cone point.
    have h : SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ q) ∈ prR.{u}.obj (op ⦋0⦌) := by
      rw [SSet.yonedaEquiv_comp]
      exact hpt
    exact app_mem_of_simplex_mem prR.{u} _ h _ a
  · -- An edge of the diagram.
    have h := ConcreteCategory.congr_hom (congr_app hd (op ⦋1⦌)) b
    change q.app _ ((simplicialJoinInr (Δ[0] : SSet.{u + 2}) K).app _ b) = _ at h
    erw [h]
    exact (d.app _ b).2
  · -- A leg of the cone.
    have hx : (SSet.const x : (Δ[0] : SSet.{u + 2}) ⟶ Δ[0]) = 𝟙 _ := eq_of_stdSimplex_zero _ _
    rw [hx]
    let i := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 2} 0 0
    have hg : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ SSet.const k) ≫ q =
        i.hom ≫ (simplicialLeftConeLeg k ≫ q) := by
      rw [simplicialLeftConeLeg]
      exact (i.hom_inv_id_assoc _).symm.trans (Category.assoc _ _ _).symm
    change (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ SSet.const k) ≫ q).app _ w ∈ _
    rw [hg]
    exact app_mem_of_simplex_mem prR.{u} _ (hleg k) _ (i.hom.app _ w)

/-- The triangle `{0 < 1} ⋆ {k}` in `Δ[1] ⋆ K`. -/
private abbrev joinTriangle {K X : SSet.{u + 1}} (r : simplicialJoin (Δ[1] : SSet.{u + 1}) K ⟶ X)
    (k : K _⦋0⦌) : (Δ[2] : SSet.{u + 1}) ⟶ X :=
  (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 1 0).inv ≫
    simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u + 1}) ×ₘ SSet.const k) ≫ r

set_option backward.isDefEq.respectTransparency false in
private theorem joinTriangle_leftFace {K X : SSet.{u + 1}} (r : simplicialJoin (Δ[1] : SSet.{u + 1}) K ⟶ X)
    (k : K _⦋0⦌) (i : Fin 2) :
    stdSimplex.δ i.castSucc ≫ joinTriangle r k =
      simplicialLeftConeLeg k ≫ (simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 K) ≫ r :
        simplicialLeftCone K ⟶ X) := by
  have h1 := LeanFormalizations.Quasicategories.joinTriangle_leftCoface.{u + 1} i
  have h2 : simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u + 1}) ×ₘ SSet.const k) =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ SSet.const k) ≫
        simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 K) := by
    rw [← Functor.map_comp, ← Functor.map_comp, prod_comp, prod_comp, Category.comp_id,
      Category.id_comp, Category.comp_id, Category.id_comp]
  calc stdSimplex.δ i.castSucc ≫ joinTriangle r k
      = (stdSimplex.δ i.castSucc ≫
          (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 1 0).inv) ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u + 1}) ×ₘ SSet.const k) ≫ r :=
        (Category.assoc _ _ _).symm
    _ = ((LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 0).inv ≫
          LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
            (stdSimplex.δ i ×ₘ 𝟙 (Δ[0] : SSet.{u + 1}))) ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u + 1}) ×ₘ SSet.const k) ≫ r := by
        rw [h1]
    _ = (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 0).inv ≫
          (simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u + 1}) ×ₘ SSet.const k)) ≫ r :=
        (Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _).symm)
    _ = (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 0).inv ≫
          (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ SSet.const k) ≫
            simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 K)) ≫ r := by
        rw [h2]
    _ = _ := (congrArg _ (Category.assoc _ _ _)).trans (Category.assoc _ _ _).symm

set_option backward.isDefEq.respectTransparency false in
private theorem joinTriangle_lastFace {K X : SSet.{u + 1}} (r : simplicialJoin (Δ[1] : SSet.{u + 1}) K ⟶ X)
    (k : K _⦋0⦌) :
    stdSimplex.δ (2 : Fin 3) ≫ joinTriangle r k = simplicialJoinInl (Δ[1] : SSet.{u + 1}) K ≫ r := by
  have h1 := LeanFormalizations.Quasicategories.joinTriangle_lastCoface.{u + 1}
  have h2 := simplicialJoinInl_naturality (𝟙 (Δ[1] : SSet.{u + 1}))
    (SSet.const k : (Δ[0] : SSet.{u + 1}) ⟶ K)
  rw [Category.id_comp] at h2
  calc stdSimplex.δ (2 : Fin 3) ≫ joinTriangle r k
      = (stdSimplex.δ (2 : Fin 3) ≫
          (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 1 0).inv) ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u + 1}) ×ₘ SSet.const k) ≫ r :=
        (Category.assoc _ _ _).symm
    _ = (simplicialJoinInl (Δ[1] : SSet.{u + 1}) Δ[0] ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u + 1}) ×ₘ SSet.const k)) ≫ r := by
        rw [h1, Category.assoc]; rfl
    _ = _ := by rw [h2]

/-! ### Two further results cited by the printed proof -/

/-- **HTT Proposition 5.4.7.7**, for ∞-categories in `Ĉat∞`: let `G : C → C'` be a functor
between accessible ∞-categories. If `G` admits a right or a left adjoint, then `G` is
accessible. The printed proof of HTT Theorem 5.5.3.18 uses it, through HTT Proposition 5.5.3.17,
for the accessibility of the inclusion of Cartesian sections into all sections.
`adjointFunctorsAccessible` proves it. -/
@[expose] def AdjointFunctorsAccessible : Prop :=
  ∀ {C D : SSet.{u + 2}} [C.Quasicategory] [D.Quasicategory] (G : C ⟶ D),
    IsAccessibleQuasicategory.{u, u + 2} C → IsAccessibleQuasicategory.{u, u + 2} D →
      ((∃ F : D ⟶ C, IsQuasicategoryLeftAdjoint F G) ∨
        ∃ H : D ⟶ C, IsQuasicategoryLeftAdjoint G H) →
      IsAccessibleFunctor.{u, u + 2} G

/-- **HTT Corollary 5.5.2.4**, for ∞-categories in `Ĉat∞`: a presentable ∞-category admits all
(small) limits. The printed proof of HTT Theorem 5.5.3.18 uses it, through HTT Proposition
5.1.2.2, for limits in ∞-categories of sections of a presentable fibration.
`presentableAdmitsSmallLimits` proves it. -/
@[expose] def PresentableAdmitsSmallLimits : Prop :=
  ∀ C : SSet.{u + 2}, IsPresentableQuasicategory.{u, u + 2} C →
    PresentableSectionLocalization.AdmitsSmallLimits.{u, u + 2} C

/-- **HTT Proposition 5.4.7.7** in `Ĉat∞`, from `exists_isSmallKappaContinuous_of_hasAdjoint`
(`Chapter5.AccessibilityOfAdjoints`). Accessibility of a quasicategory is compared with its
Ind-presentation in the ambient universe by `isKappaAccessibleQuasicategory_iff_inAmbient`. -/
theorem adjointFunctorsAccessible : AdjointFunctorsAccessible.{u} := by
  intro C D _ _ G hC hD h
  obtain ⟨-, κ, hκ⟩ := hC
  obtain ⟨-, κD, hκD⟩ := hD
  have r := hκ.1.isRegular
  have rD := hκD.1.isRegular
  exact exists_isSmallKappaContinuous_of_hasAdjoint.{u, u + 2} G r rD
    ((isKappaAccessibleQuasicategory_iff_inAmbient.{u, u, u + 2} r).1 hκ)
    ((isKappaAccessibleQuasicategory_iff_inAmbient.{u, u, u + 2} rD).1 hκD) h.symm

/-- **HTT Corollary 5.5.2.4** in `Ĉat∞`, from `IsPresentableQuasicategory.exists_limitDiagram`
(`Chapter5.PresentableSmallLimits`). -/
theorem presentableAdmitsSmallLimits : PresentableAdmitsSmallLimits.{u} := by
  intro C h K _ d
  obtain ⟨κ, hκ⟩ := h.1.2
  let : C.Quasicategory := hκ.1.quasicategory
  exact IsPresentableQuasicategory.exists_limitDiagram.{u, u + 2} h d

/-! ### The legs of a limit cone as evaluation functors -/

private theorem app_edge_eq_yonedaEquiv {X : SSet.{u}} (a : (Δ[1] : SSet.{u}) ⟶ X) (i : Fin 2) :
    a.app _ (stdSimplex.obj₀Equiv.symm i) = SSet.yonedaEquiv (edgeEndpointPoint a i) :=
  (SSet.yonedaEquiv_const _).symm

set_option backward.isDefEq.respectTransparency false in
private theorem δ_zero_comp_opIso_inv {X : SSet.{u}} (g : (Δ[1] : SSet.{u}) ⟶ X) :
    stdSimplex.δ (0 : Fin 2) ≫ (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map g =
      (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (stdSimplex.δ (1 : Fin 2) ≫ g) := by
  have hNat := stdSimplex_opIso_inv_naturality.{u} (SimplexCategory.δ (0 : Fin 2))
  have hRev : SimplexCategory.rev.map (SimplexCategory.δ (0 : Fin 2)) =
      SimplexCategory.δ (1 : Fin 2) := by
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j; fin_cases j; rfl
  rw [hRev] at hNat
  change (stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ (stdSimplex.opIso ⦋1⦌).inv) ≫
    opFunctor.map g = _
  rw [hNat, Category.assoc, ← Functor.map_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem δ_one_comp_opIso_inv {X : SSet.{u}} (g : (Δ[1] : SSet.{u}) ⟶ X) :
    stdSimplex.δ (1 : Fin 2) ≫ (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map g =
      (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (stdSimplex.δ (0 : Fin 2) ≫ g) := by
  have hNat := stdSimplex_opIso_inv_naturality.{u} (SimplexCategory.δ (1 : Fin 2))
  have hRev : SimplexCategory.rev.map (SimplexCategory.δ (1 : Fin 2)) =
      SimplexCategory.δ (0 : Fin 2) := by
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j; fin_cases j; rfl
  rw [hRev] at hNat
  change (stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ (stdSimplex.opIso ⦋1⦌).inv) ≫
    opFunctor.map g = _
  rw [hNat, Category.assoc, ← Functor.map_comp]
  rfl

private theorem opIso_inv_comp_const {X : SSet.{u}} (k : X _⦋0⦌) :
    (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (SSet.const k : (Δ[0] : SSet.{u}) ⟶ X) =
      SSet.const (opObjEquiv.symm k) := by
  apply SSet.yonedaEquiv.injective
  rw [yonedaEquiv_map_op, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const]

open PresentableSectionLocalization in
/-- The Cartesian fibrations over the opposite cone which are classified by the opposite of a
small limit cone over a diagram in `Pr^R`: restriction of their Cartesian sections to the
diagram is an equivalence (HTT Corollary 3.3.3.2), their restriction to the diagram is a
presentable fibration (HTT Proposition 5.5.3.3(1)), and evaluation at the cone point is an
equivalence. -/
private theorem coneFibration_facts (h3 : PresentableFibrationClassification.{u})
    {K : SSet.{u + 2}} (q : simplicialLeftCone K ⟶ largeCatInfinity.{u})
    (d : K ⟶ (prR.{u} : SSet.{u + 2})) (hd : simplicialLeftConeDiagram.app K ≫ q = d ≫ prR.{u}.ι)
    (hq : IsLimitDiagram q) {E : SSet.{u + 2}} (pW : E ⟶ simplicialRightCone K.op)
    (hW : IsCartesianFibration pW)
    (hiso : Nonempty (naturalOver pW hW ≅ cartesianClassifierPullback (oppositeLimitConeDiagram q))) :
    SSet.categoricalEquivalences
        (cartesianSectionsRestriction pW hW (simplicialRightConeDiagram.app K.op)) ∧
      IsPresentableFibration.{u, u + 2}
          (pullback.snd pW (simplicialRightConeDiagram.app K.op)) ∧
      SSet.categoricalEquivalences
        (cartesianSectionsEvaluation pW (simplicialRightConeVertex K.op)) := by
  let ι := simplicialRightConeDiagram.app K.op
  let pbar := oppositeLimitConeDiagram q
  have hlim : IsLimitDiagram (oppositeCoconeDiagram pbar) :=
    (isColimitDiagram_iff_isLimitDiagram_opposite _).1
      ((isLimitDiagram_iff_isColimitDiagram_opposite q).1 hq)
  let N := naturalOver pW hW
  have hN := rlp_naturalOver pW hW
  have hcl : CartesianFibrationClassifiedBy N pbar := cartesianFibrationClassifiedBy_of_iso hiso.some
  refine ⟨?_, ?_, ?_⟩
  · exact categoricalEquivalences_cartesianSectionsRestriction_of_markedSectionRestriction N hN hW ι
      ((isLimitDiagram_opposite_iff_cartesianSectionPullbackRestriction pbar N hN hcl).1 hlim)
  · have hY : IsCartesianFibration (pullback.snd pW ι) :=
      isCartesianFibration_of_isPullback (IsPullback.of_hasPullback pW ι) hW
    obtain ⟨e⟩ := nonempty_naturalOver_pullback_iso N hN pbar hiso ι hY
    refine (h3 (naturalOver (pullback.snd pW ι) hY) (ι ≫ pbar) (rlp_naturalOver _ _)
      (cartesianFibrationClassifiedBy_of_iso e)).2 ?_
    have hχ : ι ≫ pbar = opFunctor.map (d ≫ prR.{u}.ι) := by
      dsimp only [ι, pbar, oppositeLimitConeDiagram]
      rw [simplicialLeftConeOpIso_inv_diagram_assoc, ← Functor.map_comp, hd]
    refine ⟨Subcomplex.lift (ι ≫ pbar) ?_, Subcomplex.lift_ι _ _⟩
    rintro n _ ⟨x, rfl⟩
    rw [hχ]
    exact (d.app _ x).2
  · have hb : SSet.const (simplicialRightConeVertex K.op) = simplicialRightConePoint.app K.op :=
      SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _)
    have hv : rightAnodyneExtensions
        (SSet.const (X := (Δ[0] : SSet.{u + 2})) (simplicialRightConeVertex K.op)) := by
      rw [hb]
      exact (isRightAnodyne_iff_rightAnodyneExtensions _).1
        (isRightAnodyne_simplicialRightConePoint K.op)
    exact categoricalEquivalences_of_trivialKanFibrations'
      (trivialKanFibrations_cartesianSectionsEvaluation_of_rightAnodyne pW hW _ hv)

open PresentableSectionLocalization in
/-- Evaluation of Cartesian sections of the restriction to the diagram, at any vertex, is
accessible and preserves small limits. -/
private theorem restriction_evaluation_facts (h17 : SectionPresentability.{u})
    {K : SSet.{u + 2}} [hK : FunctorToTypes.Small.{u} K] {E : SSet.{u + 2}} {Y : E ⟶ K.op}
    (hY : IsPresentableFibration.{u, u + 2} Y) (s : K.op _⦋0⦌) :
    IsAccessibleFunctor.{u, u + 2} (cartesianSectionsEvaluation Y s) ∧
      PreservesSmallLimits.{u, u + 2} (cartesianSectionsEvaluation Y s) := by
  have hKop : FunctorToTypes.Small.{u} K.op := fun n ↦ hK _
  obtain ⟨hSect, hSR⟩ := h17 Y hY hKop
  let : (sectionSpace Y (𝟙 K.op)).Quasicategory := hY.quasicategory_sectionSpace
  let : (cartesianSections Y : SSet.{u + 2}).Quasicategory := hY.quasicategory_cartesianSections
  have hι : IsAccessibleFunctor.{u, u + 2} (cartesianSections Y).ι :=
    adjointFunctorsAccessible (cartesianSections Y).ι hSR.2.2.1 hSect.1 (Or.inl hSR.1)
  exact accessible_and_preservesSmallLimits_cartesianSectionsEvaluation hY
    (fun t ↦ presentableAdmitsSmallLimits _ (hY.fiberPresentable t)) hSect hSR.1 hι s

set_option backward.isDefEq.respectTransparency false in
open PresentableSectionLocalization in
/-- **The leg assertion of the printed proof of HTT Theorem 5.5.3.18.** Each leg `C → X_s` of a
small limit cone in `Ĉat∞` over a diagram in `Pr^R` is accessible and preserves small limits.
By HTT Corollary 3.3.3.2 the leg is identified with the evaluation functor
`C ⊆ Map_S(S, X) → X_s` on Cartesian sections. -/
theorem accessible_and_preservesSmallLimits_simplicialLeftConeLeg
    (h3 : PresentableFibrationClassification.{u}) (h17 : SectionPresentability.{u})
    {K : SSet.{u + 2}} [hK : FunctorToTypes.Small.{u} K]
    (q : simplicialLeftCone K ⟶ largeCatInfinity.{u}) (d : K ⟶ (prR.{u} : SSet.{u + 2}))
    (hd : simplicialLeftConeDiagram.app K ≫ q = d ≫ prR.{u}.ι) (hq : IsLimitDiagram q)
    (k : K _⦋0⦌) :
    IsAccessibleFunctor.{u, u + 1} (catInfinityEdgeFunctor (simplicialLeftConeLeg k ≫ q)) ∧
      PreservesSmallLimits.{u, u + 1} (catInfinityEdgeFunctor (simplicialLeftConeLeg k ≫ q)) := by
  let ι := simplicialRightConeDiagram.app K.op
  let pbar := oppositeLimitConeDiagram q
  let Z := cartesianClassifierPullback pbar
  have hZ : MarkedSSet.markedAnodyne.rlp Z.hom := cartesianClassifierPullback_rlp pbar
  have hp : IsCartesianFibration Z.hom.hom :=
    ((MarkedSSet.rlp_markedAnodyne_toSharp_iff Z.left Z.hom.hom).1 hZ).1
  have facts := coneFibration_facts h3 q d hd hq Z.hom.hom hp ⟨naturalOverIso Z hZ hp⟩
  have hres := facts.1
  have hY := facts.2.1
  have hev := facts.2.2
  let a : (Δ[1] : SSet.{u + 2}) ⟶ simplicialRightCone K.op :=
    (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (simplicialLeftConeLeg k) ≫
      (simplicialLeftConeOpIso K).hom
  have ha : a ≫ pbar = (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (simplicialLeftConeLeg k ≫ q) := by
    dsimp only [a, pbar, oppositeLimitConeDiagram]
    rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp]
  have ha1 : a.app _ (stdSimplex.obj₀Equiv.symm 1) = simplicialRightConeVertex K.op := by
    rw [app_edge_eq_yonedaEquiv, edgeEndpointPoint_one]
    have h : stdSimplex.δ (0 : Fin 2) ≫ a = simplicialRightConePoint.app K.op := by
      dsimp only [a]
      rw [← Category.assoc, ← Category.assoc, Category.assoc (stdSimplex.δ 0),
        δ_zero_comp_opIso_inv, simplicialLeftConeLeg_source,
        ← simplicialRightConePoint_comp_simplicialLeftConeOpIso_inv, Category.assoc,
        Iso.inv_hom_id, Category.comp_id]
    rw [h]
    rfl
  have ha0 : a.app _ (stdSimplex.obj₀Equiv.symm 0) = ι.app _ (opObjEquiv.symm k) := by
    rw [app_edge_eq_yonedaEquiv, edgeEndpointPoint_zero]
    have h : stdSimplex.δ (1 : Fin 2) ≫ a = SSet.const (opObjEquiv.symm k) ≫ ι := by
      dsimp only [a]
      rw [← Category.assoc, ← Category.assoc, Category.assoc (stdSimplex.δ 1),
        δ_one_comp_opIso_inv, simplicialLeftConeLeg_target, Functor.map_comp,
        ← opIso_inv_comp_const, Category.assoc, Category.assoc,
        ← simplicialLeftConeOpIso_inv_diagram, Category.assoc, Iso.inv_hom_id, Category.comp_id,
        Category.assoc]
    rw [h, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    rfl
  have hT := accessible_and_preservesSmallLimits_catInfinityEdgeFunctor_iff.{u, u + 1} pbar a
    (simplicialLeftConeLeg k ≫ q) ha (by rw [ha1]; exact hev)
  rw [hT, ha0, ← cartesianSectionsRestriction_comp_evaluation Z.hom.hom hp ι]
  let : (cartesianSections Z.hom.hom : SSet.{u + 2}).Quasicategory :=
    quasicategory_cartesianSections_of_isCartesianFibration hp
  let : (cartesianSections (pullback.snd Z.hom.hom ι) : SSet.{u + 2}).Quasicategory :=
    hY.quasicategory_cartesianSections
  let : (pullback Z.hom.hom (SSet.const (X := (Δ[0] : SSet.{u + 2}))
      (ι.app _ (opObjEquiv.symm k)))).Quasicategory :=
    quasicategory_strictFiber_of_isCartesianFibration hp _
  let : (pullback (pullback.snd Z.hom.hom ι) (SSet.const (X := (Δ[0] : SSet.{u + 2}))
      (opObjEquiv.symm k))).Quasicategory := hY.quasicategory_strictFiber _
  rw [accessible_and_preservesSmallLimits_comp_left_iff hres,
    accessible_and_preservesSmallLimits_comp_right_iff (SSet.categoricalEquivalences.of_isIso _)]
  exact restriction_evaluation_facts h17 hY _

/-! ### The reduction of the printed proof -/

/-- The reduction made at the start and at the end of the printed proof of HTT Theorem 5.5.3.18.
Suppose that `Pr^R` is closed under small limit diagrams in `Ĉat∞`: a small limit cone in `Ĉat∞`
over a diagram in `Pr^R` factors through `Pr^R`, and for every cone in `Pr^R` over the same
diagram the cone point component of each comparison map lies in `Pr^R`. Since `Ĉat∞` admits
small limits (`largeCatInfinityHasSmallLimits`), `Pr^R` admits small limits and the inclusion
`Pr^R ⊆ Ĉat∞` preserves them. The
limit is transferred to `Pr^R` by `isLimitDiagram_of_isEdgeDeterminedSubcomplex`, and every
other limit in `Pr^R` is carried to a limit by `isLimitDiagram_comp_ι_of_isLimitDiagram`. -/
theorem prR_admitsSmallLimits_and_preservesSmallLimits_of_cones
    (hPrR : IsClosedUnderSmallLimitDiagrams prR.{u}) :
    PresentableSectionLocalization.AdmitsSmallLimits.{u, u + 2} (prR.{u} : SSet.{u + 2}) ∧
      PreservesSmallLimits.{u, u + 2} prR.{u}.ι := by
  -- Every small diagram in `Pr^R` has a limit cone in `Pr^R` which is a limit cone in `Ĉat∞`.
  have hExists : ∀ {K : SSet.{u + 2}} [FunctorToTypes.Small.{u} K]
      (d : K ⟶ (prR.{u} : SSet.{u + 2})),
      ∃ q₀ : simplicialLeftCone K ⟶ (prR.{u} : SSet.{u + 2}),
        simplicialLeftConeDiagram.app K ≫ q₀ = d ∧ IsLimitDiagram q₀ ∧
          IsLimitDiagram (q₀ ≫ prR.{u}.ι) := by
    intro K hK d
    obtain ⟨c, hcp, hc⟩ := largeCatInfinityHasSmallLimits (d ≫ prR.{u}.ι)
    have hp : Subcomplex.range (simplicialJoinInr _ K ≫ c) ≤ prR.{u} := by
      rw [hcp]
      rintro _ _ ⟨k, rfl⟩
      exact (d.app _ k).property
    obtain ⟨hcD, hF⟩ := hPrR c hp hc
    have hlift : Subcomplex.lift c hcD ≫ prR.{u}.ι = c := Subcomplex.lift_ι _ _
    refine ⟨Subcomplex.lift c hcD, ?_, ?_, ?_⟩
    · apply (cancel_mono prR.{u}.ι).1
      exact (Category.assoc _ _ _).trans ((congrArg _ hlift).trans hcp)
    · refine isLimitDiagram_of_isEdgeDeterminedSubcomplex isEdgeDeterminedSubcomplex_prR _
        (by rw [hlift]; exact hc) fun F hFinr h1 h0 ↦ ?_
      rw [hlift] at hFinr h0
      exact hF F hFinr h1 h0
    · rw [hlift]
      exact hc
  refine ⟨fun {K} _ d ↦ ?_, fun {K} _ q' hq' ↦ ?_⟩
  · obtain ⟨q₀, hd, hq₀, -⟩ := hExists d
    exact ⟨q₀, hd, hq₀⟩
  · have : FunctorToTypes.Small.{u} ((𝟭 SSet.{u + 2}).obj K) := ‹FunctorToTypes.Small.{u} K›
    obtain ⟨q₀, hd, hq₀, hq₀S⟩ := hExists (simplicialLeftConeDiagram.app K ≫ q')
    exact isLimitDiagram_comp_ι_of_isLimitDiagram q' q₀ hd.symm hq' hq₀ hq₀S

/-! ### HTT Theorem 5.5.3.18 -/

private theorem vertex_mem_prR_of_comp_ι {T : SSet.{u + 2}} (x : (Δ[0] : SSet.{u + 2}) ⟶ T)
    (g : T ⟶ (prR.{u} : SSet.{u + 2})) :
    SSet.yonedaEquiv (x ≫ g ≫ prR.{u}.ι) ∈ prR.{u}.obj (op ⦋0⦌) := by
  rw [← Category.assoc, SSet.yonedaEquiv_comp]
  exact (SSet.yonedaEquiv (x ≫ g)).2

private theorem edge_mem_prR_of_comp_ι {T : SSet.{u + 2}} (e : (Δ[1] : SSet.{u + 2}) ⟶ T)
    (g : T ⟶ (prR.{u} : SSet.{u + 2})) :
    SSet.yonedaEquiv (e ≫ g ≫ prR.{u}.ι) ∈ prR.{u}.obj (op ⦋1⦌) := by
  rw [← Category.assoc, SSet.yonedaEquiv_comp]
  exact (SSet.yonedaEquiv (e ≫ g)).2

/-- The legs of a small limit cone in `Ĉat∞` over a diagram in `Pr^R` are morphisms of `Pr^R`,
given that its cone point is presentable and the leg functors are accessible and preserve
small limits. -/
theorem simplicialLeftConeLeg_mem_prR {K : SSet.{u + 2}}
    (q : simplicialLeftCone K ⟶ largeCatInfinity.{u}) (d : K ⟶ (prR.{u} : SSet.{u + 2}))
    (hd : simplicialLeftConeDiagram.app K ≫ q = d ≫ prR.{u}.ι)
    (hpt : q.app (op ⦋0⦌) (simplicialLeftConeVertex K) ∈ prR.{u}.obj (op ⦋0⦌)) (k : K _⦋0⦌)
    (hk : IsAccessibleFunctor.{u, u + 1} (catInfinityEdgeFunctor (simplicialLeftConeLeg k ≫ q)) ∧
      PreservesSmallLimits.{u, u + 1} (catInfinityEdgeFunctor (simplicialLeftConeLeg k ≫ q))) :
    SSet.yonedaEquiv (simplicialLeftConeLeg k ≫ q) ∈ prR.{u}.obj (op ⦋1⦌) := by
  refine (mem_prR_obj_one_iff _).2 ⟨?_, ?_, hk⟩
  · rw [← mem_prR_obj_zero_iff, edgeEndpointPoint_zero, ← Category.assoc,
      simplicialLeftConeLeg_source, SSet.yonedaEquiv_comp]
    exact hpt
  · rw [← mem_prR_obj_zero_iff, edgeEndpointPoint_one, ← Category.assoc,
      simplicialLeftConeLeg_target, Category.assoc, hd]
    exact vertex_mem_prR_of_comp_ι _ d

set_option backward.isDefEq.respectTransparency false in
/-- The final vertex of `(Δ[1] ⋆ K)ᵒᵖ`, the opposite of the vertex `0` of `Δ[1]`, is right
anodyne. -/
private theorem rightAnodyneExtensions_opJoin_vertex {K : SSet.{u}} :
    rightAnodyneExtensions (edgeEndpointPoint ((stdSimplex.opIso ⦋1⦌).inv ≫
      opFunctor.map (simplicialJoinInl (Δ[1] : SSet.{u}) K)) 1) := by
  let E : (simplicialJoin (Δ[1] : SSet.{u}) K).op ≅ simplicialJoin K.op (Δ[1] : SSet.{u}) :=
    simplicialJoinOpIso Δ[1] K ≪≫
      simplicialJoinBifunctor.mapIso ((Iso.refl K.op).prod (stdSimplex.opIso ⦋1⦌))
  have h0 : stdSimplex.δ (0 : Fin 2) ≫ (stdSimplex.opIso ⦋1⦌).inv =
      (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (stdSimplex.δ (1 : Fin 2)) := by
    have hNat := stdSimplex_opIso_inv_naturality.{u} (SimplexCategory.δ (0 : Fin 2))
    have hRev : SimplexCategory.rev.map (SimplexCategory.δ (0 : Fin 2)) =
        SimplexCategory.δ (1 : Fin 2) := by
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j; fin_cases j; rfl
    rw [hRev] at hNat
    exact hNat
  have hδ : ((stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (stdSimplex.δ (1 : Fin 2))) ≫
      (stdSimplex.opIso ⦋1⦌).hom = stdSimplex.δ (0 : Fin 2) := by
    rw [← h0, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hE : edgeEndpointPoint ((stdSimplex.opIso ⦋1⦌).inv ≫
      opFunctor.map (simplicialJoinInl (Δ[1] : SSet.{u}) K)) 1 ≫ E.hom =
      stdSimplex.δ (0 : Fin 2) ≫ simplicialJoinInr K.op (Δ[1] : SSet.{u}) := by
    rw [edgeEndpointPoint_one, δ_zero_comp_opIso_inv]
    change (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (stdSimplex.δ (1 : Fin 2)) ≫
      (opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[1] : SSet.{u}) K) ≫
        (simplicialJoinOpIso Δ[1] K).hom) ≫
        simplicialJoinBifunctor.map (𝟙 K.op ×ₘ (stdSimplex.opIso ⦋1⦌).hom) = _
    rw [simplicialJoinOpIso_inl]
    have hn := simplicialJoinInr_naturality (𝟙 K.op) (stdSimplex.opIso.{u} ⦋1⦌).hom
    erw [hn]
    rw [← Category.assoc (opFunctor.map _), ← Category.assoc, ← Category.assoc, hδ]
  have hpt : edgeEndpointPoint ((stdSimplex.opIso ⦋1⦌).inv ≫
      opFunctor.map (simplicialJoinInl (Δ[1] : SSet.{u}) K)) 1 =
      stdSimplex.δ (0 : Fin 2) ≫ simplicialJoinInr K.op (Δ[1] : SSet.{u}) ≫ E.inv := by
    rw [← Category.assoc, ← hE, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [hpt]
  have hδ0 : rightAnodyneExtensions (stdSimplex.δ.{u} (0 : Fin 2)) := by
    have h := PresentableSectionLocalization.rightAnodyneExtensions_const_last.{u} 1
    have he : (SSet.const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm (Fin.last 1)) :
        (Δ[0] : SSet.{u}) ⟶ Δ[1]) = stdSimplex.δ (0 : Fin 2) := by
      rw [← Category.comp_id (stdSimplex.δ (0 : Fin 2)), ← edgeEndpointPoint_one]
      rfl
    rwa [he] at h
  have hinr : rightAnodyneExtensions (simplicialJoinInr K.op (Δ[1] : SSet.{u})) :=
    (isRightAnodyne_iff_rightAnodyneExtensions _).1
      (isRightAnodyne_simplicialJoinInr_of_anodyne_vertex (stdSimplex.δ (1 : Fin 2))
        LeanFormalizations.CompleteSegalSpaces.anodyneExtensions_initialVertexStdSimplexOne)
  have hiso : rightAnodyneExtensions E.inv := fun _ _ _ _ ↦ inferInstance
  exact rightFibrations.llp.comp_mem _ _ hδ0 (rightFibrations.llp.comp_mem _ _ hinr hiso)

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
open PresentableSectionLocalization in
/-- **The comparison assertion of the printed proof of HTT Theorem 5.5.3.18.** Let `q` be a small
limit cone in `Ĉat∞` over a diagram in `Pr^R`, with cone point `C`, and let `r` be a natural
transformation from a cone `r₀` in `Pr^R` over the same diagram, with cone point `D`, to `q`.
If `D` is presentable, then the functor `F : D → C` of `r` is accessible and preserves small
limits. Its composites `D → C → X_s` with the legs are the legs of `r₀`; by HTT Corollary
3.3.3.2 and HTT Proposition 5.1.2.2 they detect these properties of `F`. -/
theorem accessible_and_preservesSmallLimits_comparison
    (h3 : PresentableFibrationClassification.{u})
    {K : SSet.{u + 2}} [hK : FunctorToTypes.Small.{u} K]
    (q : simplicialLeftCone K ⟶ largeCatInfinity.{u}) (d : K ⟶ (prR.{u} : SSet.{u + 2}))
    (hd : simplicialLeftConeDiagram.app K ≫ q = d ≫ prR.{u}.ι) (hq : IsLimitDiagram q)
    (r : simplicialJoin (Δ[1] : SSet.{u + 2}) K ⟶ largeCatInfinity.{u})
    (r₀ : simplicialLeftCone K ⟶ (prR.{u} : SSet.{u + 2}))
    (h₀ : simplicialJoinBifunctor.map (stdSimplex.δ 0 ×ₘ 𝟙 K) ≫ r = q)
    (h₁ : simplicialJoinBifunctor.map (stdSimplex.δ 1 ×ₘ 𝟙 K) ≫ r = r₀ ≫ prR.{u}.ι)
    (hsrc : IsPresentableQuasicategory.{u, u + 1}
      (catInfinityEdgeSource (simplicialJoinInl (Δ[1] : SSet.{u + 2}) K ≫ r)).1) :
    IsAccessibleFunctor.{u, u + 1}
        (catInfinityEdgeFunctor (simplicialJoinInl (Δ[1] : SSet.{u + 2}) K ≫ r)) ∧
      PreservesSmallLimits.{u, u + 1}
        (catInfinityEdgeFunctor (simplicialJoinInl (Δ[1] : SSet.{u + 2}) K ≫ r)) := by
  have hKop : FunctorToTypes.Small.{u} K.op := fun n ↦ hK _
  let ι := simplicialRightConeDiagram.app K.op
  let pbar := oppositeLimitConeDiagram q
  let T : SSet.{u + 2} := (simplicialJoin (Δ[1] : SSet.{u + 2}) K).op
  let χr : T ⟶ largeCatInfinity.{u}.op := opFunctor.map r
  let Zr := cartesianClassifierPullback χr
  have hZr : MarkedSSet.markedAnodyne.rlp Zr.hom := cartesianClassifierPullback_rlp χr
  have hpr : IsCartesianFibration Zr.hom.hom :=
    ((MarkedSSet.rlp_markedAnodyne_toSharp_iff Zr.left Zr.hom.hom).1 hZr).1
  let pr := Zr.hom.hom
  -- The opposite of the cone `q` inside `(Δ[1] ⋆ K)ᵒᵖ`.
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
  have facts := coneFibration_facts h3 q d hd hq W hW hisoW
  have hY := facts.2.1
  -- The edge `F` and its target vertex `D`.
  let aF : (Δ[1] : SSet.{u + 2}) ⟶ T :=
    (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (simplicialJoinInl (Δ[1] : SSet.{u + 2}) K)
  have haF : aF ≫ χr = (stdSimplex.opIso ⦋1⦌).inv ≫
      opFunctor.map (simplicialJoinInl (Δ[1] : SSet.{u + 2}) K ≫ r) := by
    dsimp only [aF, χr]
    rw [Category.assoc, ← Functor.map_comp]
  have hevD : SSet.categoricalEquivalences
      (cartesianSectionsEvaluation pr (aF.app _ (stdSimplex.obj₀Equiv.symm 1))) :=
    categoricalEquivalences_of_trivialKanFibrations'
      (trivialKanFibrations_cartesianSectionsEvaluation_of_rightAnodyne pr hpr _
        rightAnodyneExtensions_opJoin_vertex)
  have hTF := catInfinityEdgeFunctor_iff_cartesianSectionsEvaluation.{u, u + 1} χr aF _ haF hevD
  have hA : IsPresentableQuasicategory.{u, u + 2} (cartesianSections pr : SSet.{u + 2}) :=
    hTF.2.1 hsrc
  rw [hTF.1]
  have haF0 : aF.app _ (stdSimplex.obj₀Equiv.symm 0) =
      jc.app _ (simplicialRightConeVertex K.op) := by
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
  rw [haF0, ← cartesianSectionsRestriction_comp_evaluation pr hpr jc]
  let : (cartesianSections pr : SSet.{u + 2}).Quasicategory :=
    quasicategory_cartesianSections_of_isCartesianFibration hpr
  let : (cartesianSections W : SSet.{u + 2}).Quasicategory :=
    quasicategory_cartesianSections_of_isCartesianFibration hW
  let : (pullback W (SSet.const (X := (Δ[0] : SSet.{u + 2})) (simplicialRightConeVertex K.op))).Quasicategory :=
    quasicategory_strictFiber_of_isCartesianFibration hW _
  let : (pullback pr (SSet.const (X := (Δ[0] : SSet.{u + 2}))
      (jc.app _ (simplicialRightConeVertex K.op)))).Quasicategory :=
    quasicategory_strictFiber_of_isCartesianFibration hpr _
  let : (cartesianSections (pullback.snd W ι) : SSet.{u + 2}).Quasicategory :=
    hY.quasicategory_cartesianSections
  rw [accessible_and_preservesSmallLimits_comp_right_iff
      (SSet.categoricalEquivalences.comp_mem _ _ facts.2.2 (SSet.categoricalEquivalences.of_isIso _)),
    ← accessible_and_preservesSmallLimits_comp_right_iff facts.1]
  refine accessible_and_preservesSmallLimits_of_cartesianSectionsEvaluation hY
    (fun t ↦ presentableAdmitsSmallLimits _ (hY.fiberPresentable t)) (hKop (op ⦋0⦌)) hA _
    (fun s ↦ ?_)
  let : (pullback (pullback.snd W ι) (SSet.const (X := (Δ[0] : SSet.{u + 2})) s)).Quasicategory :=
    hY.quasicategory_strictFiber _
  let : (pullback pr (SSet.const (X := (Δ[0] : SSet.{u + 2})) (jc.app _ (ι.app _ s)))).Quasicategory :=
    quasicategory_strictFiber_of_isCartesianFibration hpr _
  have c1 := cartesianSectionsRestriction_comp_evaluation W hW ι s
  have c2 := cartesianSectionsRestriction_comp_evaluation pr hpr jc (ι.app _ s)
  rw [← accessible_and_preservesSmallLimits_comp_right_iff (SSet.categoricalEquivalences.of_isIso
    ((strictFiberPullbackIso W ι s).hom ≫ (strictFiberPullbackIso pr jc (ι.app _ s)).hom))]
  have e : ((cartesianSectionsRestriction pr hpr jc ≫ cartesianSectionsRestriction W hW ι) ≫
      cartesianSectionsEvaluation (pullback.snd W ι) s) ≫
        (strictFiberPullbackIso W ι s).hom ≫ (strictFiberPullbackIso pr jc (ι.app _ s)).hom =
      cartesianSectionsEvaluation pr (jc.app _ (ι.app _ s)) := by
    rw [← c2, ← c1]
    simp only [Category.assoc]
  rw [e]
  -- The leg of `r₀` at the vertex `k` of `K` corresponding to `s`.
  let k : K _⦋0⦌ := opObjEquiv s
  let ak : (Δ[1] : SSet.{u + 2}) ⟶ T := (stdSimplex.opIso ⦋1⦌).inv ≫
    opFunctor.map (simplicialLeftConeLeg k ≫ simplicialJoinBifunctor.map (stdSimplex.δ 1 ×ₘ 𝟙 K))
  let fk := simplicialLeftConeLeg k ≫ simplicialJoinBifunctor.map (stdSimplex.δ 1 ×ₘ 𝟙 K) ≫ r
  have hak : ak ≫ χr = (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map fk := by
    dsimp only [ak, χr, fk]
    rw [Category.assoc, ← Functor.map_comp, Category.assoc]
  have hak1 : ak.app _ (stdSimplex.obj₀Equiv.symm 1) = aF.app _ (stdSimplex.obj₀Equiv.symm 1) := by
    rw [app_edge_eq_yonedaEquiv, app_edge_eq_yonedaEquiv, edgeEndpointPoint_one,
      edgeEndpointPoint_one, δ_zero_comp_opIso_inv, δ_zero_comp_opIso_inv,
      ← Category.assoc (stdSimplex.δ 1), simplicialLeftConeLeg_source]
    congr 3
    change simplicialJoinInl (Δ[0] : SSet.{u + 2}) K ≫ _ = _
    exact simplicialJoinInl_naturality _ _
  have hak0 : ak.app _ (stdSimplex.obj₀Equiv.symm 0) = jc.app _ (ι.app _ s) := by
    rw [app_edge_eq_yonedaEquiv, edgeEndpointPoint_zero, δ_one_comp_opIso_inv,
      ← Category.assoc (stdSimplex.δ 0), simplicialLeftConeLeg_target, Category.assoc,
      Functor.map_comp, ← Category.assoc, opIso_inv_comp_const]
    have h : ι ≫ jc = opFunctor.map (simplicialLeftConeDiagram.app K ≫
        simplicialJoinBifunctor.map (stdSimplex.δ 1 ×ₘ 𝟙 K)) := by
      dsimp only [jc, ι]
      rw [← Category.assoc, simplicialLeftConeOpIso_inv_diagram, ← Functor.map_comp]
      congr 1
      change simplicialJoinInr (Δ[0] : SSet.{u + 2}) K ≫ _ = simplicialJoinInr (Δ[0] : SSet.{u + 2}) K ≫ _
      rw [simplicialJoinInr_naturality, simplicialJoinInr_naturality]
    rw [← h, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    rfl
  have hTk := (catInfinityEdgeFunctor_iff_cartesianSectionsEvaluation.{u, u + 1} χr ak fk hak
    (by rw [hak1]; exact hevD)).1
  rw [← hak0]
  refine hTk.1 ?_
  have hfk : fk = simplicialLeftConeLeg k ≫ r₀ ≫ prR.{u}.ι := by
    dsimp only [fk]
    rw [h₁]
  have hmem := edge_mem_prR_of_comp_ι (simplicialLeftConeLeg k) r₀
  rw [← hfk] at hmem
  exact ((mem_prR_obj_one_iff _).1 hmem).2.2

/-- **HTT Theorem 5.5.3.18, in the form its printed proof establishes (conditional).** `Pr^R` is
closed under small limit diagrams in `Ĉat∞` (`IsClosedUnderSmallLimitDiagrams`): a small limit
cone in `Ĉat∞` over a diagram in `Pr^R` lies in `Pr^R` (its cone point is presentable and its
legs are accessible and preserve small limits), and a functor into the cone point whose
composites with the legs are morphisms of `Pr^R` is a morphism of `Pr^R`. The hypotheses are
HTT Proposition 5.5.3.3(1) and HTT Proposition 5.5.3.17. This is the input
`IsClosedUnderSmallLimitDiagrams prR` of `largePrRKappa_hasSmallLimits_and_preserves`
(HTT Proposition 5.5.7.6). -/
theorem prR_isClosedUnderSmallLimitDiagrams
    (h3 : PresentableFibrationClassification.{u}) (h17 : SectionPresentability.{u}) :
    IsClosedUnderSmallLimitDiagrams prR.{u} := by
  intro K _ c hp hq
  obtain ⟨q, rfl⟩ : ∃ q : simplicialLeftCone K ⟶ largeCatInfinity.{u}, q = c := ⟨c, rfl⟩
  let d : K ⟶ (prR.{u} : SSet.{u + 2}) := Subcomplex.lift _ hp
  have hd : simplicialLeftConeDiagram.app K ≫ q = d ≫ prR.{u}.ι := (Subcomplex.lift_ι _ _).symm
  have hpt := conePoint_mem_prR h3 h17 q d hd hq
  obtain ⟨q₀, hq₀⟩ := exists_lift_prR_of_legs q d hd hpt fun k ↦ simplicialLeftConeLeg_mem_prR
    q d hd hpt k (accessible_and_preservesSmallLimits_simplicialLeftConeLeg h3 h17 q d hd hq k)
  refine ⟨?_, fun r _ h₁ h₀ ↦ ?_⟩
  · rw [← hq₀]
    rintro _ _ ⟨x, rfl⟩
    exact (q₀.app _ x).2
  let r₀ : simplicialLeftCone K ⟶ (prR.{u} : SSet.{u + 2}) := Subcomplex.lift _ h₁
  replace h₁ : simplicialJoinBifunctor.map (stdSimplex.δ 1 ×ₘ 𝟙 K) ≫ r = r₀ ≫ prR.{u}.ι :=
    (Subcomplex.lift_ι _ _).symm
  have hsrc : IsPresentableQuasicategory.{u, u + 1}
      (catInfinityEdgeSource (simplicialJoinInl (Δ[1] : SSet.{u + 2}) K ≫ r)).1 := by
    rw [← mem_prR_obj_zero_iff, edgeEndpointPoint_zero]
    have h : stdSimplex.δ (1 : Fin 2) ≫ simplicialJoinInl (Δ[1] : SSet.{u + 2}) K ≫ r =
        simplicialLeftConePoint.app K ≫ r₀ ≫ prR.{u}.ι := by
      rw [← h₁]
      change _ = simplicialJoinInl (Δ[0] : SSet.{u + 2}) K ≫
        simplicialJoinBifunctor.map (stdSimplex.δ 1 ×ₘ 𝟙 K) ≫ r
      rw [← Category.assoc, ← Category.assoc, simplicialJoinInl_naturality]
    rw [h]
    exact vertex_mem_prR_of_comp_ι _ r₀
  have htgt : IsPresentableQuasicategory.{u, u + 1}
      (catInfinityEdgeTarget (simplicialJoinInl (Δ[1] : SSet.{u + 2}) K ≫ r)).1 := by
    rw [← mem_prR_obj_zero_iff, edgeEndpointPoint_one]
    have h : stdSimplex.δ (0 : Fin 2) ≫ simplicialJoinInl (Δ[1] : SSet.{u + 2}) K ≫ r =
        simplicialLeftConePoint.app K ≫ q := by
      change _ = simplicialJoinInl (Δ[0] : SSet.{u + 2}) K ≫ q
      rw [← h₀, ← Category.assoc, ← Category.assoc, simplicialJoinInl_naturality]
    rw [h, SSet.yonedaEquiv_comp]
    exact hpt
  rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff]
  exact (mem_prR_obj_one_iff _).2 ⟨hsrc, htgt,
    accessible_and_preservesSmallLimits_comparison h3 q d hd hq r r₀ h₀ h₁ hsrc⟩

/-- **HTT Theorem 5.5.3.18 (conditional).** The ∞-category `Pr^R` admits small limits, and the
inclusion `Pr^R ⊆ Ĉat∞` preserves small limits.

The proof follows the printed one. The two results it cites which are not yet formalized are
explicit hypotheses, each the printed statement: HTT Proposition 5.5.3.3(1) and HTT
Proposition 5.5.3.17 (see `sectionPresentability_of_upstream` for the results this one depends
on). That `Ĉat∞` admits small limits (the consequence of HTT Corollary 4.2.4.8 stated in §3.3.3,
printed p. 214) is `largeCatInfinityHasSmallLimits`. HTT Proposition 5.4.7.7
and HTT Corollary 5.5.2.4 are used through `adjointFunctorsAccessible` and
`presentableAdmitsSmallLimits`. The legs of a limit cone and the comparison functors are
identified with evaluation of Cartesian sections
(`accessible_and_preservesSmallLimits_simplicialLeftConeLeg` and
`accessible_and_preservesSmallLimits_comparison`), which gives
`prR_isClosedUnderSmallLimitDiagrams`. -/
theorem prR_admitsSmallLimits_and_preservesSmallLimits
    (h3 : PresentableFibrationClassification.{u}) (h17 : SectionPresentability.{u}) :
    PresentableSectionLocalization.AdmitsSmallLimits.{u, u + 2} (prR.{u} : SSet.{u + 2}) ∧
      PreservesSmallLimits.{u, u + 2} prR.{u}.ι :=
  prR_admitsSmallLimits_and_preservesSmallLimits_of_cones
    (prR_isClosedUnderSmallLimitDiagrams h3 h17)

end

end HigherToposTheory
