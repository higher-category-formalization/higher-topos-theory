module

public import HigherToposTheory.Chapter6.RepresentedSiteLimits
public import HigherToposTheory.Chapter6.OrdinarySieveDensity
public import HigherToposTheory.Chapter2.NerveSimplices

import all HigherToposTheory.Chapter5.IndOrdinaryCategories
import all HigherToposTheory.Chapter5.TruncatedObjects
import all HigherToposTheory.Chapter6.InitialSheaves
import all HigherToposTheory.Chapter5.DiagramsIntoTruncated
import all HigherToposTheory.Chapter7.WielandCoveringSieveLimits
import all HigherToposTheory.Chapter6.RepresentedSiteLimits
import all HigherToposTheory.Chapter6.OrdinarySieveDensity
import all HigherToposTheory.Chapter6.OrdinaryPrintedYonedaDensity
import all HigherToposTheory.Chapter4.FilteredPointedRightCones
import all HigherToposTheory.Chapter5.StrictArrowDiagrams
import all LeanFormalizations.Quasicategories.OvercategoryOpposite
import all HigherToposTheory.Chapter4.WeaklyContractibleColimits
import all HigherToposTheory.Chapter6.CechMonomorphism
import all HigherToposTheory.Chapter5.FactorizationSystems
import all HigherToposTheory.Chapter5.FactorizationSystemUniverseLift
import all LeanFormalizations.Quasicategories.KappaRightExactUniverse
import all HigherToposTheory.Chapter4.StrictKanLimitCones
import all LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory

/-!
# The actual covering diagrams of the Wieland infinity site

Transport the ordinary homotopy-category sieve of a genuine native
covering to the original finite quotient site, using the canonical
ordinary nerve equivalence and the actual topology. The proof retains the
original ordinary source, covered object, and every covering arrow. A
comparison of native cones is assembled from its actual ordinary base and
apex maps, with the mixed legs as compatibility conditions. This is the
site comparison for [HTT Definition 6.2.2.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=597)
and Warning 7.2.2.31 (April 2017).
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.LocalEquivalences HigherToposTheory.OrdinarySieveComparison HigherToposTheory.OrdinaryTruncatedPresheaves
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.OrdinaryPresheafDensity
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.WielandProfiniteSite

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The canonical inverse nerve equivalence used in the actual ordinary-site
Grothendieck topology comparison. -/
def nerveCounitEquivalence (I : Type u) [SmallCategory I] :
    (nerve I).HomotopyCategory ≌ I :=
  Cat.equivOfIso (asIso (nerveAdjunction.counit.app (Cat.of I)))

variable {I : Type u} [SmallCategory I]

set_option backward.isDefEq.respectTransparency false in
theorem nerveCounitEquivalence_functor_comp :
    ordinaryNerveHomotopyFunctor (J := I) ⋙ (nerveCounitEquivalence I).functor = 𝟭 I := by
  let E := (nerveCounitEquivalence I).functor
  have h₀ (x : I) : (ordinaryNerveHomotopyFunctor ⋙ E).obj x = x := SiteSheaves.counit_obj_mk₀ x
  refine CategoryTheory.Functor.ext h₀ (fun x y f ↦ ?_)
  have h := ConcreteCategory.congr_hom
    (congr_app (nerveAdjunction.right_triangle_components (Cat.of I)) (op ⦋1⦌))
    (ComposableArrows.mk₁ f : (nerve I) _⦋1⦌)
  change (nerveMap E).app (op ⦋1⦌)
    ((nerveAdjunction.unit.app (nerve I)).app (op ⦋1⦌) (nerve.edgeMk f).edge) =
    ComposableArrows.mk₁ f at h
  rw [unit_edge, nerveMap_app_mk₁] at h
  change (ComposableArrows.mk₁ (E.map (homMk (nerve.edgeMk f))) : ComposableArrows I 1) =
    ComposableArrows.mk₁ f at h
  have he := CategoryTheory.Functor.congr_hom h (homOfLE (by decide : (0 : Fin 2) ≤ 1))
  change E.map (homMk (nerve.edgeMk f)) = eqToHom (h₀ x) ≫ f ≫ eqToHom (h₀ y).symm
  exact he

/-- The inverse of the ordinary nerve functor chosen in the density theorem
is naturally isomorphic to the canonical counit functor. -/
def densitySourceCounitIso :
    (ordinaryNerveHomotopyFunctor (J := I)).asEquivalence.inverse ≅
      (nerveCounitEquivalence I).functor := by
  let N := (ordinaryNerveHomotopyFunctor (J := I)).asEquivalence
  let E := nerveCounitEquivalence I
  exact (Functor.rightUnitor N.inverse).symm ≪≫
    (Functor.isoWhiskerLeft N.inverse (eqToIso (nerveCounitEquivalence_functor_comp (I := I))).symm) ≪≫
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight N.counitIso E.functor ≪≫ Functor.leftUnitor _

variable {p : ℕ} [Fact p.Prime] {c : (nerve (WielandObj p)) _⦋0⦌}
variable (S : Sieve (HomotopyCategory.mk c))

/-- The actual original ordinary sieve corresponding to the given
homotopy-category sieve under the canonical topology equivalence. -/
def transportedCoverSieve :
    Sieve ((nerveCounitEquivalence (WielandObj p)).functor.obj (HomotopyCategory.mk c)) :=
  Sieve.functorPullback (nerveCounitEquivalence (WielandObj p)).inverse
    (S.pullback ((nerveCounitEquivalence (WielandObj p)).unitInv.app (HomotopyCategory.mk c)))

theorem transportedCoverSieve_mem
    (h : sieveEquivObjectSieve c S ∈ (wielandInfinityTopology p).sieves c) :
    transportedCoverSieve S ∈ wielandTopology p _ := by
  have hh : S ∈ (infinityGrothendieckTopologyEquivHomotopy _
      (wielandInfinityTopology p)) (HomotopyCategory.mk c) := h
  unfold wielandInfinityTopology infinityGrothendieckTopologyNerveEquiv at hh
  change S ∈ (infinityGrothendieckTopologyEquivHomotopy _
    ((infinityGrothendieckTopologyEquivHomotopy _).symm
      ((grothendieckTopologyEquivOfEquivalence (nerveCounitEquivalence (WielandObj p))).symm
        (wielandTopology p)))) (HomotopyCategory.mk c) at hh
  rw [Equiv.apply_symm_apply] at hh
  exact hh

/-- The original covering-slice source is the canonical ordinary image of
the actual homotopy-category sieve element. -/
@[expose] def coverTransportFunctor :
    S.functor.Elementsᵒᵖ ⥤ WielandSieveSlice (transportedCoverSieve S) where
  obj e :=
    ⟨Over.mk ((nerveCounitEquivalence (WielandObj p)).functor.map e.unop.val.val), by
      let E := nerveCounitEquivalence (WielandObj p)
      change S (E.inverse.map (E.functor.map e.unop.val.val) ≫ E.unitInv.app (HomotopyCategory.mk c))
      change S ((E.functor ⋙ E.inverse).map e.unop.val.val ≫ E.unitInv.app (HomotopyCategory.mk c))
      rw [E.unitInv.naturality]
      exact S.downward_closed e.unop.val.property _⟩
  map {e e'} f := ObjectProperty.homMk
    (Over.homMk ((nerveCounitEquivalence (WielandObj p)).functor.map
      ((elementSource S.functor).map f)) (by
      let E := (nerveCounitEquivalence (WielandObj p)).functor
      change E.map ((elementSource S.functor).map f) ≫ E.map e'.unop.val.val = E.map e.unop.val.val
      rw [← Functor.map_comp]
      exact congrArg E.map
        (congrArg Subtype.val f.unop.map_val)))
  map_id e := by
    apply ObjectProperty.hom_ext
    apply Over.OverMorphism.ext
    exact (nerveCounitEquivalence (WielandObj p)).functor.map_id _
  map_comp f g := by
    apply ObjectProperty.hom_ext
    apply Over.OverMorphism.ext
    let E := (nerveCounitEquivalence (WielandObj p)).functor
    change E.map ((elementSource S.functor).map (f ≫ g)) =
      E.map ((elementSource S.functor).map f) ≫ E.map ((elementSource S.functor).map g)
    rw [Functor.map_comp, Functor.map_comp]

theorem coverTransportFunctor_source :
    coverTransportFunctor S ⋙ wielandSieveSliceSource (transportedCoverSieve S) =
      elementSource S.functor ⋙ (nerveCounitEquivalence (WielandObj p)).functor := by
  unfold coverTransportFunctor wielandSieveSliceSource
  rfl

instance coverTransportFunctor_isEquivalence : (coverTransportFunctor S).IsEquivalence := by
  let E := nerveCounitEquivalence (WielandObj p)
  let ff := E.fullyFaithfulFunctor
  let F := coverTransportFunctor S
  have ffaithful : F.Faithful := ⟨fun {a b f g} w ↦ by
    apply Quiver.Hom.unop_inj
    apply Functor.Elements.hom_ext
    apply Quiver.Hom.unop_inj
    apply ff.map_injective
    exact congrArg (fun f : F.obj a ⟶ F.obj b ↦ f.hom.left) w⟩
  have ffull : F.Full := ⟨fun {a b} f ↦ by
    let g : (elementSource S.functor).obj a ⟶ (elementSource S.functor).obj b :=
      ff.preimage f.hom.left
    have hg : g ≫ b.unop.val.val = a.unop.val.val := by
      apply ff.map_injective
      rw [Functor.map_comp, ff.map_preimage f.hom.left]
      exact f.hom.w
    refine ⟨(Functor.Elements.homMk g.op (Subtype.ext hg)).op, ?_⟩
    apply ObjectProperty.hom_ext
    apply Over.OverMorphism.ext
    exact ff.map_preimage f.hom.left⟩
  have fess : F.EssSurj := ⟨fun a ↦ by
    let d := a.obj.left
    let f := E.inverse.map a.obj.hom ≫ E.unitInv.app (HomotopyCategory.mk c)
    have hf : S f := a.property
    let e := op (S.functor.elementsMk (op (E.inverse.obj d)) ⟨f, hf⟩)
    have hw : (E.counitIso.app d).hom ≫ a.obj.hom = E.functor.map f := by
      dsimp only [f]
      rw [Functor.map_comp, ← E.counit_app_functor]
      exact (E.counit.naturality a.obj.hom).symm
    exact ⟨e, ⟨ObjectProperty.isoMk _ (Over.isoMk (E.counitIso.app d) hw)⟩⟩⟩
  exact { faithful := ffaithful, full := ffull, essSurj := fess }

/-- The canonical ordinary source diagram used by the native sieve density
comparison agrees naturally with the source of the transported original sieve. -/
def coverTransportSourceIso :
    sieveNativeSource S ≅ coverTransportFunctor S ⋙ wielandSieveSliceSource (transportedCoverSieve S) := by
  rw [coverTransportFunctor_source]
  unfold sieveNativeSource
  exact Functor.isoWhiskerLeft (elementSource S.functor) densitySourceCounitIso

/-- The original-site cocone on the actual homotopy-sieve element index,
obtained by the genuine equivalence with the transported original sieve slice. -/
def nativeCoverSiteCocone :
    simplicialRightCone (ElementsIndex S.functor) ⟶
      (SSet.uliftFunctor.{1,0}).obj (nerve (WielandObj p)) :=
  simplicialRightConeFunctor.map ((SSet.uliftFunctor.{1,0}).map
    (nerveMap (coverTransportFunctor S))) ≫ wielandSieveSiteCocone (transportedCoverSieve S)

theorem nativeCoverSiteCocone_base :
    simplicialRightConeDiagram.app _ ≫ nativeCoverSiteCocone S =
      (SSet.uliftFunctor.{1,0}).map
        (nerveMap (elementSource S.functor ⋙ (nerveCounitEquivalence (WielandObj p)).functor)) := by
  rw [nativeCoverSiteCocone, ← Category.assoc, ← simplicialRightConeDiagram.naturality,
    Category.assoc, wielandSieveSiteCocone_base, Functor.id_map, ← Functor.map_comp]
  exact congrArg (fun F : S.functor.Elementsᵒᵖ ⥤ WielandObj p ↦
    (SSet.uliftFunctor.{1,0}).map (nerveMap F)) (coverTransportFunctor_source S)

theorem nativeCoverSiteCocone_apex :
    (nativeCoverSiteCocone S).app (op ⦋0⦌) (simplicialRightConeVertex _) =
      ULift.up (nerveVertex ((nerveCounitEquivalence (WielandObj p)).functor.obj
        (HomotopyCategory.mk c))) := by
  let b := (SSet.uliftFunctor.{1,0}).map (nerveMap (coverTransportFunctor S))
  have h : (simplicialRightConeFunctor.map b).app (op ⦋0⦌) (simplicialRightConeVertex _) =
      simplicialRightConeVertex _ := by
    change (simplicialRightConeFunctor.map b).app (op ⦋0⦌)
      (SSet.yonedaEquiv (simplicialRightConePoint.app _)) =
        SSet.yonedaEquiv (simplicialRightConePoint.app _)
    rw [← SSet.yonedaEquiv_comp, ← simplicialRightConePoint.naturality]
    rfl
  change (wielandSieveSiteCocone (transportedCoverSieve S)).app (op ⦋0⦌)
      ((simplicialRightConeFunctor.map b).app (op ⦋0⦌) (simplicialRightConeVertex _)) = _
  rw [h]
  exact wielandSieveSiteCocone_apex _

private theorem sitePresheafCone_reindex {A : SSet.{u}} {J K : SSet.{u+1}}
    (f : J ⟶ K) (q : simplicialRightCone K ⟶ (SSet.uliftFunctor.{u+1,u}).obj A)
    (z : (printedPresheaves A) _⦋0⦌) :
    sitePresheafCone z (simplicialRightConeFunctor.map f ≫ q) =
      simplicialLeftConeFunctor.map (opFunctor.map f) ≫ sitePresheafCone z q := by
  unfold sitePresheafCone siteOppositeCocone oppositeCoconeDiagram
  rw [Functor.map_comp]
  have h := oppositeUnderJoinSimplexIso_inv_diagram_naturality f ⦋0⦌
  change simplicialLeftConeFunctor.map (opFunctor.map f) ≫ (oppositeUnderJoinSimplexIso K ⦋0⦌).inv =
    (oppositeUnderJoinSimplexIso J ⦋0⦌).inv ≫ opFunctor.map (simplicialRightConeFunctor.map f) at h
  simp only [Category.assoc]
  rw [← Category.assoc (oppositeUnderJoinSimplexIso J ⦋0⦌).inv, ← h, Category.assoc]

/-- Transport the represented limit of the original sieve to the actual
native index along the equivalence of covering categories. -/
theorem nativeCoverSiteCocone_represented_isLimit_of_original
    (F : (printedPresheaves (nerve (WielandObj p))) _⦋0⦌)
    (hLimit : IsLimitDiagram (representedCocone F
      (wielandSieveSiteCocone (transportedCoverSieve S) ≫ printedYonedaEmbedding _))) :
    IsLimitDiagram (representedCocone F
      (nativeCoverSiteCocone S ≫ printedYonedaEmbedding (nerve (WielandObj p)))) := by
  let b := (SSet.uliftFunctor.{1,0}).map (nerveMap (coverTransportFunctor S))
  have hb : categoricalEquivalences b :=
    categoricalEquivalences_uliftFunctor_map
      (isCategoricalEquivalence_nerveMap_of_isEquivalence (coverTransportFunctor S)).categoricalEquivalences
  have hc : IsCofinal (opFunctor.map (opFunctor.map b)) :=
    isCofinal_of_isCategoricalEquivalence (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      ((categoricalEquivalences_op_iff _).2 ((categoricalEquivalences_op_iff _).2 hb)))
  apply (isLimitDiagram_representedYonedaSiteCone_iff F _).2
  unfold nativeCoverSiteCocone
  rw [sitePresheafCone_reindex]
  apply (isLimitDiagram_restrict_iff_of_op_cofinal hc _).1
  exact (isLimitDiagram_representedYonedaSiteCone_iff F _).1
    hLimit

/-- The represented cone on the actual native homotopy-sieve index is
limiting for the original F′ whenever the sieve genuinely covers. -/
theorem nativeCoverSiteCocone_represented_isLimit
    (hS : sieveEquivObjectSieve c S ∈ (wielandInfinityTopology p).sieves c)
    (K : CompactlyGeneratedWeakHausdorff.{0}) :
    IsLimitDiagram (representedCocone (circleLoopSpacePresheaf p (cgForgetToTop.obj K))
      (nativeCoverSiteCocone S ≫ printedYonedaEmbedding (nerve (WielandObj p)))) :=
  nativeCoverSiteCocone_represented_isLimit_of_original S _
    (wielandSieveSiteCocone_represented_isLimit (transportedCoverSieve S) K (transportedCoverSieve_mem S hS))

section MixedEdges

variable {X Y : SSet.{u}}

/-- The actual mixed leg of a simplicial join, given its two vertices as
maps from the point. -/
@[expose] def mixedJoinLeg (x : (Δ[0] : SSet.{u}) ⟶ X) (y : (Δ[0] : SSet.{u}) ⟶ Y) :
    (Δ[1] : SSet.{u}) ⟶ simplicialJoin X Y :=
  (simplicialJoinStdIso 0 0).inv ≫ simplicialJoinBifunctor.map (x ×ₘ y)

@[reassoc]
theorem mixedJoinLeg_source (x : (Δ[0] : SSet.{u}) ⟶ X) (y : (Δ[0] : SSet.{u}) ⟶ Y) :
    stdSimplex.δ (1 : Fin 2) ≫ mixedJoinLeg x y = x ≫ simplicialJoinInl X Y := by
  rw [mixedJoinLeg, ← Category.assoc, CechTruncation.δ_one_comp_simplicialJoinStdIso_inv,
    simplicialJoinInl_naturality]

@[reassoc]
theorem mixedJoinLeg_target (x : (Δ[0] : SSet.{u}) ⟶ X) (y : (Δ[0] : SSet.{u}) ⟶ Y) :
    stdSimplex.δ (0 : Fin 2) ≫ mixedJoinLeg x y = y ≫ simplicialJoinInr X Y := by
  rw [mixedJoinLeg, ← Category.assoc, CechTruncation.δ_zero_comp_simplicialJoinStdIso_inv,
    simplicialJoinInr_naturality]

private theorem joinInl_ne_joinInr_point (x : (Δ[0] : SSet.{u}) ⟶ X)
    (y : (Δ[0] : SSet.{u}) ⟶ Y) :
    x ≫ simplicialJoinInl X Y ≠ y ≫ simplicialJoinInr X Y := by
  intro h
  let p := stdSimplex.isTerminalObj₀.from X
  let q := stdSimplex.isTerminalObj₀.from Y
  have e := congrArg (fun f ↦ f ≫ simplicialJoinBifunctor.map (p ×ₘ q) ≫
    (simplicialJoinStdIso.{u} 0 0).hom) h
  have hx : (x ≫ simplicialJoinInl X Y) ≫ simplicialJoinBifunctor.map (p ×ₘ q) ≫
      (simplicialJoinStdIso.{u} 0 0).hom = stdSimplex.δ (1 : Fin 2) := by
    rw [Category.assoc x, ← Category.assoc (simplicialJoinInl X Y), simplicialJoinInl_naturality]
    rw [Category.assoc p, ← Category.assoc x p, show x ≫ p = 𝟙 _ from stdSimplex.isTerminalObj₀.hom_ext _ _,
      Category.id_comp, ← CechTruncation.δ_one_comp_simplicialJoinStdIso_inv,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hy : (y ≫ simplicialJoinInr X Y) ≫ simplicialJoinBifunctor.map (p ×ₘ q) ≫
      (simplicialJoinStdIso.{u} 0 0).hom = stdSimplex.δ (0 : Fin 2) := by
    rw [Category.assoc y, ← Category.assoc (simplicialJoinInr X Y), simplicialJoinInr_naturality]
    rw [Category.assoc q, ← Category.assoc y q, show y ≫ q = 𝟙 _ from stdSimplex.isTerminalObj₀.hom_ext _ _,
      Category.id_comp, ← CechTruncation.δ_zero_comp_simplicialJoinStdIso_inv,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hz := hx.symm.trans (e.trans hy)
  have hbad := congrArg SSet.yonedaEquiv hz
  exact (by decide : (0 : Fin 2) ≠ 1) (congrArg (fun a : (Δ[1] : SSet.{u}) _⦋0⦌ ↦
    stdSimplex.obj₀Equiv a) hbad)

/-- A simplex of a join with a source in the left summand and a target in the
right summand is the canonical mixed edge. -/
theorem mixedJoinLeg_unique (x : (Δ[0] : SSet.{u}) ⟶ X) (y : (Δ[0] : SSet.{u}) ⟶ Y)
    (e : (Δ[1] : SSet.{u}) ⟶ simplicialJoin X Y)
    (h₀ : stdSimplex.δ (1 : Fin 2) ≫ e = x ≫ simplicialJoinInl X Y)
    (h₁ : stdSimplex.δ (0 : Fin 2) ≫ e = y ≫ simplicialJoinInr X Y) : e = mixedJoinLeg x y := by
  rcases simplicialJoin_edge_cases (SSet.yonedaEquiv e) with ⟨a, ha⟩ | ⟨a, ha⟩ | ⟨x', y', ha⟩
  · have he : SSet.yonedaEquiv.symm a ≫ simplicialJoinInl X Y = e :=
      SSet.yonedaEquiv.injective (by rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, ha])
    rw [← he, ← Category.assoc] at h₁
    exact (joinInl_ne_joinInr_point _ _ h₁).elim
  · have he : SSet.yonedaEquiv.symm a ≫ simplicialJoinInr X Y = e :=
      SSet.yonedaEquiv.injective (by rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, ha])
    rw [← he, ← Category.assoc] at h₀
    exact (joinInl_ne_joinInr_point _ _ h₀.symm).elim
  · have he : mixedJoinLeg (SSet.const x') (SSet.const y') = e :=
      SSet.yonedaEquiv.injective (by exact ha)
    rw [← he, mixedJoinLeg_source] at h₀
    rw [← he, mixedJoinLeg_target] at h₁
    let : Mono (simplicialJoinInl X Y) := LeanFormalizations.Quasicategories.mono_inl X Y
    let : Mono (simplicialJoinInr X Y) := LeanFormalizations.Quasicategories.mono_inr X Y
    rw [cancel_mono] at h₀ h₁
    rw [← h₀, ← h₁, he]

/-- The mixed edge of an ordinary nerve left cone is sent to its literal
ordinary cone leg. -/
theorem nerveLeftCone_mixedLeg {J D : Type u} [SmallCategory J] [SmallCategory D]
    {G : J ⥤ D} (t : Cone G) (j : J) :
    SSet.yonedaEquiv (mixedJoinLeg (𝟙 (Δ[0] : SSet.{u})) (SSet.const (nerveVertex j)) ≫
      nerveLeftCone t) = ComposableArrows.mk₁ (t.π.app j) := by
  let P := Discrete PUnit.{u+1}
  let v : P := ⟨PUnit.unit⟩
  let s := mixedJoinLeg (nervePoint v) (SSet.const (nerveVertex j)) ≫ (nerveJoinIso P J).inv
  have hs₀ : SSet.stdSimplex.δ (1 : Fin 2) ≫ s = NerveSimplices.point (Join.left v : Join P J) := by
    dsimp only [s]
    rw [← Category.assoc, mixedJoinLeg_source, Category.assoc]
    exact (congrArg (nervePoint v ≫ ·) (nerveJoinIso_inl P J)).trans
      (NerveSimplices.point_map _ _)
  have hs₁ : SSet.stdSimplex.δ (0 : Fin 2) ≫ s = NerveSimplices.point (Join.right j : Join P J) := by
    dsimp only [s]
    rw [← Category.assoc, mixedJoinLeg_target, Category.assoc]
    exact (congrArg ((SSet.const (nerveVertex j) : Δ[0] ⟶ nerve J) ≫ ·) (nerveJoinIso_inr P J)).trans
      (NerveSimplices.point_map _ _)
  have hs : s = NerveSimplices.edge (Join.edge v j) := by
    obtain ⟨a, b, f, hf⟩ := NerveSimplices.edge_exists s
    have ha : a = Join.left v := NerveSimplices.point_injective
      ((NerveSimplices.edge_source f).symm.trans (by rwa [← hf] at hs₀))
    have hb : b = Join.right j := NerveSimplices.point_injective
      ((NerveSimplices.edge_target f).symm.trans (by rwa [← hf] at hs₁))
    subst a
    subst b
    rw [← hf, Subsingleton.elim f (Join.edge v j)]
  have hmix : mixedJoinLeg (𝟙 (Δ[0] : SSet.{u})) (SSet.const (nerveVertex j)) ≫
      simplicialJoinBifunctor.map (nervePoint v ×ₘ 𝟙 (nerve J)) =
      mixedJoinLeg (nervePoint v) (SSet.const (nerveVertex j)) := by
    unfold mixedJoinLeg
    rw [Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp, Category.comp_id]
  unfold nerveLeftCone joinConeMap
  rw [← Category.assoc, ← Category.assoc, hmix]
  change SSet.yonedaEquiv (s ≫ nerveMap (coneFunctor t)) = _
  rw [hs, NerveSimplices.edge_map]
  rfl

/-- The opposite of the actual right-cone mixed leg is the canonical mixed
leg of the opposite left cone. -/
theorem opposite_mixedRightLeg {X : SSet.{u}} (k : X _⦋0⦌) :
    edgeOp (mixedJoinLeg (SSet.const k) (𝟙 (Δ[0] : SSet.{u}))) ≫
      (oppositeUnderJoinSimplexIso X ⦋0⦌).hom =
    mixedJoinLeg (𝟙 (Δ[0] : SSet.{u})) (SSet.const (SSet.opObjEquiv.symm k)) := by
  apply mixedJoinLeg_unique
  · unfold edgeOp
    rw [← Category.assoc, ← Category.assoc, delta_one_comp_opIso_inv]
    simp only [Category.assoc]
    rw [← Functor.map_comp_assoc, mixedJoinLeg_target, Category.id_comp]
    have h : opFunctor.map (simplicialJoinInr X (Δ[0] : SSet.{u})) ≫
        (oppositeUnderJoinSimplexIso X ⦋0⦌).hom =
          (SSet.stdSimplex.opIso ⦋0⦌).hom ≫ simplicialJoinInl Δ[0] X.op :=
      oppositeUnderJoinSimplexIso_free X ⦋0⦌
    rw [h, Iso.inv_hom_id_assoc, Category.id_comp]
  · unfold edgeOp
    rw [← Category.assoc, ← Category.assoc, delta_zero_comp_opIso_inv]
    simp only [Category.assoc]
    rw [← Functor.map_comp_assoc, mixedJoinLeg_source, Functor.map_comp, Category.assoc]
    have h : opFunctor.map (simplicialJoinInl X (Δ[0] : SSet.{u})) ≫
        (oppositeUnderJoinSimplexIso X ⦋0⦌).hom = simplicialJoinInr Δ[0] X.op :=
      oppositeUnderJoinSimplexIso_fixed X ⦋0⦌
    rw [h, ← Category.assoc, opPointIso_inv_comp_const]

/-- Lifting the initial-point mixed leg of a left cone preserves that
literal mixed leg under the lifted cone comparison. -/
theorem lifted_mixedLeftLeg {X : SSet.{u}} (k : X _⦋0⦌) :
    (uliftStdIso.{u, u+1} ⦋1⦌).inv ≫ SSet.uliftFunctor.{u+1,u}.map
      (mixedJoinLeg (𝟙 (Δ[0] : SSet.{u})) (SSet.const k)) ≫ (printedYonedaLiftedConeIso X).hom =
    mixedJoinLeg (𝟙 (Δ[0] : SSet.{u+1})) (SSet.const
      (ULift.up k : (SSet.uliftFunctor.{u+1,u}.obj X) _⦋0⦌)) := by
  let L := SSet.uliftFunctor.{u+1,u}
  apply mixedJoinLeg_unique
  · have hδ : stdSimplex.δ (1 : Fin 2) ≫ (uliftStdIso.{u,u+1} ⦋1⦌).inv =
        (uliftStdIso.{u,u+1} ⦋0⦌).inv ≫ L.map (stdSimplex.δ (1 : Fin 2)) :=
      uliftStdIso_inv_natural (SimplexCategory.δ (1 : Fin 2))
    rw [← Category.assoc, ← Category.assoc, hδ]
    simp only [Category.assoc]
    rw [← Functor.map_comp_assoc, mixedJoinLeg_source, Category.id_comp, Category.id_comp]
    have h : L.map (simplicialJoinInl Δ[0] X) ≫ (printedYonedaLiftedConeIso X).hom =
        (uliftStdIso.{u,u+1} ⦋0⦌).hom ≫ simplicialJoinInl Δ[0] (L.obj X) :=
      uliftStdJoinIso_inl.{u, u+1} ⦋0⦌ X
    rw [h, Iso.inv_hom_id_assoc]
    rfl
  · have hδ : stdSimplex.δ (0 : Fin 2) ≫ (uliftStdIso.{u,u+1} ⦋1⦌).inv =
        (uliftStdIso.{u,u+1} ⦋0⦌).inv ≫ L.map (stdSimplex.δ (0 : Fin 2)) :=
      uliftStdIso_inv_natural (SimplexCategory.δ (0 : Fin 2))
    rw [← Category.assoc, ← Category.assoc, hδ]
    simp only [Category.assoc]
    rw [← Functor.map_comp_assoc, mixedJoinLeg_target, Functor.map_comp, Category.assoc]
    have h : L.map (simplicialJoinInr Δ[0] X) ≫ (printedYonedaLiftedConeIso X).hom =
        simplicialJoinInr Δ[0] (L.obj X) := uliftStdJoinIso_inr.{u,u+1} ⦋0⦌ X
    rw [h, ← Category.assoc, lift_const_zero]
    rfl

@[reassoc]
theorem mixedJoinLeg_naturality {X' Y' : SSet.{u}} (x : (Δ[0] : SSet.{u}) ⟶ X)
    (y : (Δ[0] : SSet.{u}) ⟶ Y) (f : X ⟶ X') (g : Y ⟶ Y') :
    mixedJoinLeg x y ≫ simplicialJoinBifunctor.map (f ×ₘ g) =
      mixedJoinLeg (x ≫ f) (y ≫ g) := by
  rw [mixedJoinLeg, mixedJoinLeg, Category.assoc, ← Functor.map_comp, prod_comp]

end MixedEdges

section SiteLegs

/-- Opposite site cocones preserve the actual reversed mixed leg. -/
private theorem siteOppositeCocone_mixedLeg {A : SSet.{u}} {K : SSet.{u+1}}
    (b : simplicialRightCone K ⟶ (SSet.uliftFunctor.{u+1,u}).obj A) (k : K _⦋0⦌) :
    edgeOp (mixedJoinLeg (SSet.const k) (𝟙 (Δ[0] : SSet.{u+1})) ≫ b) ≫ (liftedOpposite A).inv =
      mixedJoinLeg (𝟙 (Δ[0] : SSet.{u+1})) (SSet.const (SSet.opObjEquiv.symm k)) ≫
        siteOppositeCocone b := by
  rw [← opposite_mixedRightLeg, siteOppositeCocone]
  simp only [Category.assoc, oppositeCoconeDiagram, Iso.hom_inv_id_assoc, edgeOp, Functor.map_comp]

private theorem nerveOpIso_mk₁ {D : Type u} [SmallCategory D] {a b : D} (f : a ⟶ b) :
    (nerveOpIso D).hom.app (op ⦋1⦌) (ComposableArrows.mk₁ f.op) =
      SSet.opObjEquiv.symm (ComposableArrows.mk₁ f) := by
  apply SSet.opObjEquiv.injective
  refine ComposableArrows.ext₁ rfl rfl ?_
  exact ((Category.id_comp _).trans (Category.comp_id f)).symm

private theorem originalSiteLeg_op_value {n : ℕ} (T : Sieve (⟨n⟩ : WielandObj p))
    (a : WielandSieveSlice T) :
    SSet.yonedaEquiv
      (mixedJoinLeg (𝟙 (Δ[0] : SSet.{1}))
        (SSet.const (SSet.opObjEquiv.symm (ULift.up (nerveVertex a))))
        ≫ wielandSieveOppositeSiteCone T) =
      ULift.up (SSet.opObjEquiv.symm (ComposableArrows.mk₁ a.obj.hom)) := by
  let L := SSet.uliftFunctor.{1,0}
  let e := wielandSieveOppositeIndexIso T
  let k := (SSet.opObjEquiv.symm (ULift.up (nerveVertex a)) :
    (L.obj (nerve (WielandSieveSlice T))).op _⦋0⦌)
  have hk : e.hom.app (op ⦋0⦌) k = ULift.up (nerveVertex (op a)) := by
    apply ULift.ext
    change (nerveOpIso (WielandSieveSlice T)).inv.app _ (opObjEquiv.symm (nerveVertex a)) = _
    rw [nerveOpIso_inv_app]
    exact ComposableArrows.ext₀ rfl
  unfold wielandSieveOppositeSiteCone
  rw [← Category.assoc]
  have h : mixedJoinLeg (𝟙 (Δ[0] : SSet.{1})) (SSet.const k) ≫
      simplicialLeftConeFunctor.map e.hom =
        mixedJoinLeg (𝟙 (Δ[0] : SSet.{1})) (SSet.const (ULift.up (nerveVertex (op a)))) := by
    change _ ≫ simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{1}) ×ₘ e.hom) = _
    rw [mixedJoinLeg_naturality, Category.id_comp, SSet.const_comp, hk]
  rw [h]
  have hLift : mixedJoinLeg (𝟙 (Δ[0] : SSet.{1}))
      (SSet.const (ULift.up (nerveVertex (op a)))) ≫
        (printedYonedaLiftedConeIso (nerve (WielandSieveSlice T)ᵒᵖ)).inv =
      (uliftStdIso.{0,1} ⦋1⦌).inv ≫ L.map
        (mixedJoinLeg (𝟙 (Δ[0] : SSet.{0})) (SSet.const (nerveVertex (op a)))) :=
    (Iso.comp_inv_eq _).2 (lifted_mixedLeftLeg (nerveVertex (op a))).symm
  rw [← Category.assoc (mixedJoinLeg _ _), hLift]
  simp only [Category.assoc, ← Functor.map_comp]
  have he : SSet.yonedaEquiv ((uliftStdIso.{0,1} ⦋1⦌).inv ≫ L.map
      (mixedJoinLeg (𝟙 (Δ[0] : SSet.{0})) (SSet.const (nerveVertex (op a))) ≫
        nerveLeftCone (wielandSieveSliceCocone T).op ≫ (nerveOpIso (WielandObj p)).hom)) =
      ULift.up (SSet.yonedaEquiv
        (mixedJoinLeg (𝟙 (Δ[0] : SSet.{0})) (SSet.const (nerveVertex (op a))) ≫
          nerveLeftCone (wielandSieveSliceCocone T).op ≫ (nerveOpIso (WielandObj p)).hom)) := by
    with_unfolding_all rfl
  let t := mixedJoinLeg (𝟙 (Δ[0] : SSet.{0})) (SSet.const (nerveVertex (op a)))
  let f := nerveLeftCone (wielandSieveSliceCocone T).op ≫ (nerveOpIso (WielandObj p)).hom
  change SSet.yonedaEquiv (((uliftStdIso.{0,1} ⦋1⦌).inv ≫ L.map t) ≫ L.map f) = _
  have hh : ((uliftStdIso.{0,1} ⦋1⦌).inv ≫ L.map t) ≫ L.map f =
      (uliftStdIso.{0,1} ⦋1⦌).inv ≫ L.map (t ≫ f) :=
    (Category.assoc _ _ _).trans (congrArg ((uliftStdIso.{0,1} ⦋1⦌).inv ≫ ·) (L.map_comp t f).symm)
  refine (congrArg SSet.yonedaEquiv hh).trans (he.trans ?_)
  apply ULift.ext
  change SSet.yonedaEquiv (t ≫ f) = _
  dsimp only [t, f]
  rw [← Category.assoc, yonedaEquiv_comp, nerveLeftCone_mixedLeg]
  exact nerveOpIso_mk₁ a.obj.hom

/-- The actual original site cocone leg is the actual arrow belonging to
the covering sieve object, on the lifted ordinary nerve. -/
theorem wielandSieveSiteCocone_mixedLeg {n : ℕ} (T : Sieve (⟨n⟩ : WielandObj p))
    (a : WielandSieveSlice T) :
    SSet.yonedaEquiv
      (mixedJoinLeg (SSet.const (ULift.up (nerveVertex a))) (𝟙 (Δ[0] : SSet.{1})) ≫
        wielandSieveSiteCocone T) =
      ULift.up (ComposableArrows.mk₁ a.obj.hom) := by
  let X := (SSet.uliftFunctor.{1,0}).obj (nerve (WielandSieveSlice T))
  let k : X _⦋0⦌ := ULift.up (nerveVertex a)
  let b := wielandSieveSiteCocone T
  have h := siteOppositeCocone_mixedLeg b k
  have h' := congrArg SSet.yonedaEquiv h
  change _ = SSet.yonedaEquiv (mixedJoinLeg (𝟙 (Δ[0] : SSet.{1}))
    (SSet.const (opObjEquiv.symm k)) ≫ siteOppositeCocone b) at h'
  have hκ : siteOppositeCocone b = wielandSieveOppositeSiteCone T :=
    siteOppositeCocone_siteCoconeOfOpposite _
  rw [hκ, originalSiteLeg_op_value T a] at h'
  rw [SSet.yonedaEquiv_comp, edgeOp, yonedaEquiv_map_op] at h'
  apply SSet.opObjEquiv.symm.injective
  apply (ConcreteCategory.bijective_of_isIso ((liftedOpposite (nerve (WielandObj p))).inv.app (op ⦋1⦌))).1
  exact h'

/-- On the actual homotopy-sieve index, the original covering site cocone
leg is the canonical ordinary counit image of that sieve arrow itself. -/
theorem nativeCoverSiteCocone_mixedLeg (e : S.functor.Elementsᵒᵖ) :
    SSet.yonedaEquiv
      (mixedJoinLeg (SSet.const (ULift.up (nerveVertex e))) (𝟙 (Δ[0] : SSet.{1})) ≫
        nativeCoverSiteCocone S) =
      ULift.up (ComposableArrows.mk₁ ((nerveCounitEquivalence (WielandObj p)).functor.map e.unop.val.val)) := by
  let F := coverTransportFunctor S
  let k := (SSet.uliftFunctor.{1,0}).map (nerveMap F)
  have h : mixedJoinLeg (SSet.const (ULift.up (nerveVertex e))) (𝟙 (Δ[0] : SSet.{1})) ≫
      simplicialRightConeFunctor.map k =
        mixedJoinLeg (SSet.const (ULift.up (nerveVertex (F.obj e)))) (𝟙 (Δ[0] : SSet.{1})) := by
    change _ ≫ simplicialJoinBifunctor.map (k ×ₘ 𝟙 (Δ[0] : SSet.{1})) = _
    rw [mixedJoinLeg_naturality, Category.id_comp, SSet.const_comp]
    have h' : k.app (op ⦋0⦌) (ULift.up (nerveVertex e)) = ULift.up (nerveVertex (F.obj e)) := by
      apply ULift.ext
      exact ComposableArrows.ext₀ rfl
    exact congrArg (fun v : (SSet.uliftFunctor.{1,0}.obj (nerve (WielandSieveSlice
        (transportedCoverSieve S)))) _⦋0⦌ ↦ mixedJoinLeg (SSet.const v) (𝟙 (Δ[0] : SSet.{1}))) h'
  unfold nativeCoverSiteCocone
  rw [← Category.assoc, h, wielandSieveSiteCocone_mixedLeg]
  rfl

end SiteLegs


section OrdinaryConeComparison

variable {J J' : Type u} [SmallCategory J] [SmallCategory J']

private abbrev L := SSet.uliftFunctor.{u+1,u}

private theorem liftedNerveHomotopyFunctor_eq_ordinary :
    liftedNerveHomotopyFunctor (J := J) =
      ordinaryNerveHomotopyFunctor ⋙ homotopyCategoryULiftUp.{u+1} (nerve J) := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun a b f ↦ ?_)
  change homMk (OrdinaryPresheafDensity.liftedNerveEdge f) = 𝟙 _ ≫
    (homotopyCategoryULiftUp.{u+1} (nerve J)).map (homMk (nerve.edgeMk f)) ≫ 𝟙 _
  rw [homotopyCategoryULiftUp_map, Category.id_comp, Category.comp_id]
  congr 1
  apply Edge.ext
  rw [OrdinaryPresheafDensity.liftedNerveEdge_eq]
  rfl

private theorem liftedNerveHomotopyFunctor_natural (F : J ⥤ J') :
    liftedNerveHomotopyFunctor ⋙ mapHomotopyCategory (L.map (nerveMap F)) =
      F ⋙ liftedNerveHomotopyFunctor := by
  rw [liftedNerveHomotopyFunctor_naturality F, liftedNerveHomotopyFunctor_eq_ordinary]

/-- The canonical actual shape equivalence used to read the homotopy category
of a native right cone on a lifted ordinary nerve. -/
def ordinaryConeHomotopyFunctor (J : Type u) [SmallCategory J] :
    OrdinaryRightCone J ⥤ (simplicialRightCone (L.obj (nerve J))).HomotopyCategory := by
  exact liftedNerveHomotopyFunctor ⋙ mapHomotopyCategory (liftedOrdinaryRightConeIso J).hom

instance ordinaryConeHomotopyFunctor_isEquivalence :
    (ordinaryConeHomotopyFunctor J).IsEquivalence := by
  unfold ordinaryConeHomotopyFunctor
  let : (mapHomotopyCategory (liftedOrdinaryRightConeIso J).hom).IsEquivalence :=
    (SimplicialMap.IsCategoricalEquivalence.of_isIso _).isEquivalence_mapHomotopyCategory
  infer_instance

variable {C : SSet.{u+1}}

/-- The native homotopy-category diagram of the entire ordinary right cone. -/
@[expose] def ordinaryConeDiagram (q : simplicialRightCone (L.obj (nerve J)) ⟶ C) :
    OrdinaryRightCone J ⥤ C.HomotopyCategory :=
  ordinaryConeHomotopyFunctor J ⋙ mapHomotopyCategory q

theorem ordinaryConeDiagram_base (q : simplicialRightCone (L.obj (nerve J)) ⟶ C) :
    OrdinaryRightCone.incl J ⋙ ordinaryConeDiagram q =
      liftedNerveHomotopyFunctor ⋙ mapHomotopyCategory (colimitConeDiagram q) := by
  have h : liftedNerveHomotopyFunctor ⋙
      mapHomotopyCategory (L.map (nerveMap (OrdinaryRightCone.incl J))) =
        OrdinaryRightCone.incl J ⋙ liftedNerveHomotopyFunctor :=
    liftedNerveHomotopyFunctor_natural _
  unfold ordinaryConeDiagram ordinaryConeHomotopyFunctor
  rw [← Functor.assoc, ← Functor.assoc, ← h]
  have h₁ : mapHomotopyCategory (L.map (nerveMap (OrdinaryRightCone.incl J))) ⋙
      mapHomotopyCategory (liftedOrdinaryRightConeIso J).hom =
        mapHomotopyCategory (simplicialRightConeDiagram.app (L.obj (nerve J))) := by
    rw [← show mapHomotopyCategory (_ ≫ (liftedOrdinaryRightConeIso J).hom) =
      mapHomotopyCategory (L.map (nerveMap (OrdinaryRightCone.incl J))) ⋙
        mapHomotopyCategory (liftedOrdinaryRightConeIso J).hom from congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _),
      liftedOrdinaryRightConeIso_base]
  have h₂ : mapHomotopyCategory (simplicialRightConeDiagram.app (L.obj (nerve J))) ⋙
      mapHomotopyCategory q = mapHomotopyCategory (colimitConeDiagram q) :=
    (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)).symm
  change liftedNerveHomotopyFunctor ⋙ ((mapHomotopyCategory (L.map (nerveMap (OrdinaryRightCone.incl J))) ⋙
    mapHomotopyCategory (liftedOrdinaryRightConeIso J).hom) ⋙ mapHomotopyCategory q) = _
  rw [h₁, h₂]
  rfl


theorem ordinaryConeDiagram_apex (q : simplicialRightCone (L.obj (nerve J)) ⟶ C) :
    (ordinaryConeDiagram q).obj (OrdinaryRightCone.apex J) = HomotopyCategory.mk (colimitConeApex q) := by
  change HomotopyCategory.mk (q.app (op ⦋0⦌)
    ((liftedOrdinaryRightConeIso J).hom.app (op ⦋0⦌)
      (liftedNerveVertex (OrdinaryRightCone.apex J)))) = _
  have h := liftedOrdinaryRightConeIso_apex (C := J)
  rw [← h, Iso.inv_hom_id_app_apply]
  rfl

private theorem liftedConeOrdinaryVertex (j : J) :
    (liftedOrdinaryRightConeIso J).hom.app (op ⦋0⦌)
      (ULift.up (nerveVertex ((OrdinaryRightCone.incl J).obj j))) =
        (simplicialRightConeDiagram.app (L.obj (nerve J))).app (op ⦋0⦌)
          (ULift.up (nerveVertex j)) := by
  have h := ConcreteCategory.congr_hom
    (congr_app (liftedOrdinaryRightConeIso_base J) (op ⦋0⦌)) (liftedNerveVertex j)
  have h' : (L.map (nerveMap (OrdinaryRightCone.incl J))).app (op ⦋0⦌)
      (ULift.up (nerveVertex j)) = ULift.up (nerveVertex ((OrdinaryRightCone.incl J).obj j)) := by
    apply ULift.ext
    exact ComposableArrows.ext₀ rfl
  change (liftedOrdinaryRightConeIso J).hom.app _ ((L.map (nerveMap (OrdinaryRightCone.incl J))).app _
    (ULift.up (nerveVertex j))) = _ at h
  exact (congrArg ((liftedOrdinaryRightConeIso J).hom.app _) h'.symm).trans h

private theorem liftedConeOrdinaryApex :
    (liftedOrdinaryRightConeIso J).hom.app (op ⦋0⦌)
      (liftedNerveVertex (OrdinaryRightCone.apex J)) =
        simplicialRightConeVertex (L.obj (nerve J)) := by
  rw [← liftedOrdinaryRightConeIso_apex (C := J), Iso.inv_hom_id_app_apply]

private theorem liftedConeOrdinaryLeg (j : J) :
    SSet.yonedaEquiv.symm
      (((OrdinaryPresheafDensity.liftedNerveEdge (Join.edge j (ULift.up 0))).map
        (liftedOrdinaryRightConeIso J).hom).edge) =
      mixedJoinLeg (SSet.const (ULift.up (nerveVertex j))) (𝟙 (Δ[0] : SSet.{u+1})) := by
  let e := (OrdinaryPresheafDensity.liftedNerveEdge (Join.edge j (ULift.up 0))).map
    (liftedOrdinaryRightConeIso J).hom
  apply mixedJoinLeg_unique
  · rw [e.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
    change SSet.const ((liftedOrdinaryRightConeIso J).hom.app (op ⦋0⦌)
      (ULift.up (nerveVertex ((OrdinaryRightCone.incl J).obj j)))) = _
    rw [liftedConeOrdinaryVertex, SSet.const_comp]
    rfl
  · rw [e.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
    change SSet.const ((liftedOrdinaryRightConeIso J).hom.app (op ⦋0⦌)
      (liftedNerveVertex (OrdinaryRightCone.apex J))) = _
    rw [liftedConeOrdinaryApex, Category.id_comp]
    exact (SSet.yonedaEquiv_symm_zero _).symm.trans (Equiv.symm_apply_apply _ _)

/-- The ordinary source vertex of a native right cone agrees with its base vertex. -/
theorem ordinaryConeDiagram_baseVertex (q : simplicialRightCone (L.obj (nerve J)) ⟶ C) (j : J) :
    (ordinaryConeDiagram q).obj ((OrdinaryRightCone.incl J).obj j) =
      HomotopyCategory.mk ((colimitConeDiagram q).app (op ⦋0⦌) (ULift.up (nerveVertex j))) :=
  Functor.congr_obj (ordinaryConeDiagram_base q) j

/-- Reading a mixed edge in the ordinary right cone gives precisely the
native colimit-cone leg in the actual homotopy category. -/
theorem ordinaryConeDiagram_leg (q : simplicialRightCone (L.obj (nerve J)) ⟶ C) (j : J) :
    (ordinaryConeDiagram q).map (Join.edge j (ULift.up 0)) ≫
        eqToHom (ordinaryConeDiagram_apex q) =
      eqToHom (ordinaryConeDiagram_baseVertex q j) ≫
        homMk (colimitConeLeg q (ULift.up (nerveVertex j))) := by
  let e := (OrdinaryPresheafDensity.liftedNerveEdge (Join.edge j (ULift.up 0))).map
    (liftedOrdinaryRightConeIso J).hom
  have he : (e.map q).edge = (colimitConeLeg q (ULift.up (nerveVertex j))).edge := by
    rw [colimitConeLeg_edge]
    have h := congrArg (fun f : (Δ[1] : SSet.{u+1}) ⟶ simplicialRightCone (L.obj (nerve J)) ↦
      SSet.yonedaEquiv (f ≫ q)) (liftedConeOrdinaryLeg j)
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h
    exact h
  have h₀ : (q.app (op ⦋0⦌) ((liftedOrdinaryRightConeIso J).hom.app (op ⦋0⦌)
      (ULift.up (nerveVertex ((OrdinaryRightCone.incl J).obj j))))) =
      (colimitConeDiagram q).app (op ⦋0⦌) (ULift.up (nerveVertex j)) :=
    congrArg (q.app (op ⦋0⦌)) (liftedConeOrdinaryVertex j)
  have h₁ : (q.app (op ⦋0⦌) ((liftedOrdinaryRightConeIso J).hom.app (op ⦋0⦌)
      (liftedNerveVertex (OrdinaryRightCone.apex J)))) = colimitConeApex q :=
    congrArg (q.app (op ⦋0⦌)) liftedConeOrdinaryApex
  have hE : (e.map q).ofEq h₀ h₁ = colimitConeLeg q (ULift.up (nerveVertex j)) := Edge.ext he
  have h := LeanFormalizations.Quasicategories.homMk_ofEq (e.map q) h₀ h₁
  rw [hE] at h
  exact h.symm

section ConeTransform

variable {H : Type*} [Category H] {Q R : OrdinaryRightCone J ⥤ H}
variable (β : OrdinaryRightCone.incl J ⋙ Q ⟶ OrdinaryRightCone.incl J ⋙ R)
variable (φ : Q.obj (OrdinaryRightCone.apex J) ⟶ R.obj (OrdinaryRightCone.apex J))

private def coneApexNatTrans :
    Join.inclRight J (ULift.{u} (Fin 1)) ⋙ Q ⟶ Join.inclRight J (ULift.{u} (Fin 1)) ⋙ R where
  app d := eqToHom (congrArg (fun d : ULift.{u} (Fin 1) ↦ Q.obj (Join.right d))
      (Subsingleton.elim d (ULift.up 0))) ≫ φ ≫
    eqToHom (congrArg (fun d : ULift.{u} (Fin 1) ↦ R.obj (Join.right d))
      (Subsingleton.elim (ULift.up 0) d))
  naturality {a b} f := by
    have ha : a = ULift.up (0 : Fin 1) := Subsingleton.elim _ _
    have hb : b = ULift.up (0 : Fin 1) := Subsingleton.elim _ _
    subst a
    subst b
    rw [Subsingleton.elim f (𝟙 _)]
    simp

private theorem coneApexNatTrans_at :
    (coneApexNatTrans φ).app (ULift.up 0) = φ := by
  unfold coneApexNatTrans
  simp

/-- A map of ordinary right-cone diagrams is specified by its natural base
map and its apex map, provided every mixed leg commutes. -/
def ordinaryRightConeNatTrans
    (h : ∀ j, Q.map (Join.edge j (ULift.up 0)) ≫ φ =
      β.app j ≫ R.map (Join.edge j (ULift.up 0))) : Q ⟶ R :=
  Join.mkNatTrans β (coneApexNatTrans φ) (by
    apply NatTrans.ext
    funext d
    obtain ⟨j, d⟩ := d
    have hd : d = ULift.up (0 : Fin 1) := Subsingleton.elim _ _
    subst d
    change Q.map (Join.edge j (ULift.up 0)) ≫ (coneApexNatTrans φ).app (ULift.up 0) =
      β.app j ≫ R.map (Join.edge j (ULift.up 0))
    rw [coneApexNatTrans_at]
    exact h j)

theorem ordinaryRightConeNatTrans_base
    (h : ∀ j, Q.map (Join.edge j (ULift.up 0)) ≫ φ =
      β.app j ≫ R.map (Join.edge j (ULift.up 0))) (j : J) :
    (ordinaryRightConeNatTrans β φ h).app ((OrdinaryRightCone.incl J).obj j) = β.app j := by
  unfold ordinaryRightConeNatTrans
  rfl

theorem ordinaryRightConeNatTrans_apex
    (h : ∀ j, Q.map (Join.edge j (ULift.up 0)) ≫ φ =
      β.app j ≫ R.map (Join.edge j (ULift.up 0))) :
    (ordinaryRightConeNatTrans β φ h).app (OrdinaryRightCone.apex J) = φ :=
  coneApexNatTrans_at φ

end ConeTransform

/-- A comparison of actual native cocones, indexed by the ordinary right
cone, from their compatible base and apex maps. -/
def ordinaryNativeConeComparison (q r : simplicialRightCone (L.obj (nerve J)) ⟶ C)
    (β : liftedNerveHomotopyFunctor ⋙ mapHomotopyCategory (colimitConeDiagram q) ⟶
      liftedNerveHomotopyFunctor ⋙ mapHomotopyCategory (colimitConeDiagram r))
    (φ : HomotopyCategory.mk (colimitConeApex q) ⟶ HomotopyCategory.mk (colimitConeApex r))
    (h : ∀ j : J, homMk (colimitConeLeg q (ULift.up (nerveVertex j))) ≫ φ =
      β.app j ≫ homMk (colimitConeLeg r (ULift.up (nerveVertex j)))) :
    ordinaryConeDiagram q ⟶ ordinaryConeDiagram r := by
  let Q := ordinaryConeDiagram q
  let R := ordinaryConeDiagram r
  let β' : OrdinaryRightCone.incl J ⋙ Q ⟶ OrdinaryRightCone.incl J ⋙ R :=
    eqToHom (ordinaryConeDiagram_base q) ≫ β ≫ eqToHom (ordinaryConeDiagram_base r).symm
  let φ' : Q.obj (OrdinaryRightCone.apex J) ⟶ R.obj (OrdinaryRightCone.apex J) :=
    eqToHom (ordinaryConeDiagram_apex q) ≫ φ ≫ eqToHom (ordinaryConeDiagram_apex r).symm
  apply ordinaryRightConeNatTrans β' φ'
  intro j
  change Q.map (Join.edge j (ULift.up 0)) ≫ eqToHom (ordinaryConeDiagram_apex q) ≫ φ ≫
      eqToHom (ordinaryConeDiagram_apex r).symm =
    β'.app j ≫ R.map (Join.edge j (ULift.up 0))
  rw [← Category.assoc (Q.map _), ordinaryConeDiagram_leg, Category.assoc]
  have hb : β'.app j =
      eqToHom (ordinaryConeDiagram_baseVertex q j) ≫ β.app j ≫
        eqToHom (ordinaryConeDiagram_baseVertex r j).symm := by
    dsimp only [β', NatTrans.comp_app]
    rw [eqToHom_app, eqToHom_app]
  rw [hb]
  have hr := ordinaryConeDiagram_leg r j
  have hr' : eqToHom (ordinaryConeDiagram_baseVertex r j).symm ≫
      R.map (Join.edge j (ULift.up 0)) =
        homMk (colimitConeLeg r (ULift.up (nerveVertex j))) ≫
          eqToHom (ordinaryConeDiagram_apex r).symm := by
    apply (cancel_mono (eqToHom (ordinaryConeDiagram_apex r))).1
    rw [Category.assoc, hr, ← Category.assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  rw [Category.assoc, Category.assoc, hr']
  rw [← Category.assoc (homMk (colimitConeLeg q _)), h j, Category.assoc]

section NativeTransform

variable (q r : simplicialRightCone (L.obj (nerve J)) ⟶ C)
variable (β : liftedNerveHomotopyFunctor ⋙ mapHomotopyCategory (colimitConeDiagram q) ⟶
      liftedNerveHomotopyFunctor ⋙ mapHomotopyCategory (colimitConeDiagram r))
variable (φ : HomotopyCategory.mk (colimitConeApex q) ⟶ HomotopyCategory.mk (colimitConeApex r))
variable (h : ∀ j : J, homMk (colimitConeLeg q (ULift.up (nerveVertex j))) ≫ φ =
      β.app j ≫ homMk (colimitConeLeg r (ULift.up (nerveVertex j))))

private theorem ordinaryNativeConeComparison_base_app (j : J) :
    (ordinaryNativeConeComparison q r β φ h).app ((OrdinaryRightCone.incl J).obj j) =
      eqToHom (ordinaryConeDiagram_baseVertex q j) ≫ β.app j ≫
        eqToHom (ordinaryConeDiagram_baseVertex r j).symm := by
  unfold ordinaryNativeConeComparison
  rw [ordinaryRightConeNatTrans_base, NatTrans.comp_app, NatTrans.comp_app, eqToHom_app, eqToHom_app]

private theorem ordinaryNativeConeComparison_apex_app :
    (ordinaryNativeConeComparison q r β φ h).app (OrdinaryRightCone.apex J) =
      eqToHom (ordinaryConeDiagram_apex q) ≫ φ ≫ eqToHom (ordinaryConeDiagram_apex r).symm := by
  unfold ordinaryNativeConeComparison
  rw [ordinaryRightConeNatTrans_apex]

/-- Lift the ordinary compatible base/apex map to the homotopy-category
natural transformation of the actual simplicial right cone. -/
def nativeConeComparison : mapHomotopyCategory q ⟶ mapHomotopyCategory r := by
  let E := ordinaryConeHomotopyFunctor J
  let ff := Functor.FullyFaithful.ofFullyFaithful
    ((Functor.whiskeringLeft _ _ C.HomotopyCategory).obj E)
  exact ff.preimage (ordinaryNativeConeComparison q r β φ h)

theorem nativeConeComparison_whisker :
    Functor.whiskerLeft (ordinaryConeHomotopyFunctor J) (nativeConeComparison q r β φ h) =
      ordinaryNativeConeComparison q r β φ h := by
  let E := ordinaryConeHomotopyFunctor J
  let ff := Functor.FullyFaithful.ofFullyFaithful
    ((Functor.whiskeringLeft _ _ C.HomotopyCategory).obj E)
  exact ff.map_preimage (X := mapHomotopyCategory q) (Y := mapHomotopyCategory r)
    (ordinaryNativeConeComparison q r β φ h)

private theorem ordinaryConeHomotopyFunctor_baseVertex (j : J) :
    (ordinaryConeHomotopyFunctor J).obj ((OrdinaryRightCone.incl J).obj j) =
      HomotopyCategory.mk ((simplicialRightConeDiagram.app (L.obj (nerve J))).app (op ⦋0⦌)
        (liftedNerveVertex j)) := congrArg HomotopyCategory.mk (liftedConeOrdinaryVertex j)

private theorem ordinaryConeHomotopyFunctor_apex :
    (ordinaryConeHomotopyFunctor J).obj (OrdinaryRightCone.apex J) =
      HomotopyCategory.mk (simplicialRightConeVertex _) := congrArg HomotopyCategory.mk liftedConeOrdinaryApex

/-- The natural comparison has exactly the prescribed arrow class at each
ordinary vertex of the actual base. -/
theorem nativeConeComparison_base (j : J) :
    (nativeConeComparison q r β φ h).app (HomotopyCategory.mk
      ((simplicialRightConeDiagram.app _).app (op ⦋0⦌) (ULift.up (nerveVertex j)))) = β.app j := by
  let E := ordinaryConeHomotopyFunctor J
  let t := nativeConeComparison q r β φ h
  have hE := ordinaryConeHomotopyFunctor_baseVertex j
  have hs := congr_app (nativeConeComparison_whisker q r β φ h) ((OrdinaryRightCone.incl J).obj j)
  change t.app (E.obj ((OrdinaryRightCone.incl J).obj j)) =
    (ordinaryNativeConeComparison q r β φ h).app ((OrdinaryRightCone.incl J).obj j) at hs
  rw [ordinaryNativeConeComparison_base_app] at hs
  have hn := t.naturality (eqToHom hE)
  rw [eqToHom_map, eqToHom_map, hs] at hn
  change eqToHom (ordinaryConeDiagram_baseVertex q j) ≫ t.app (HomotopyCategory.mk
      ((simplicialRightConeDiagram.app (L.obj (nerve J))).app (op ⦋0⦌)
        (liftedNerveVertex j))) =
    (eqToHom (ordinaryConeDiagram_baseVertex q j) ≫ β.app j ≫
      eqToHom (ordinaryConeDiagram_baseVertex r j).symm) ≫
        eqToHom (ordinaryConeDiagram_baseVertex r j) at hn
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id, cancel_epi] at hn
  exact hn

/-- The natural comparison has exactly the prescribed arrow class at the actual apex. -/
theorem nativeConeComparison_apex :
    (nativeConeComparison q r β φ h).app (HomotopyCategory.mk (simplicialRightConeVertex _)) = φ := by
  let E := ordinaryConeHomotopyFunctor J
  let t := nativeConeComparison q r β φ h
  have hE := ordinaryConeHomotopyFunctor_apex (J := J)
  have hs := congr_app (nativeConeComparison_whisker q r β φ h) (OrdinaryRightCone.apex J)
  change t.app (E.obj (OrdinaryRightCone.apex J)) =
      (ordinaryNativeConeComparison q r β φ h).app (OrdinaryRightCone.apex J) at hs
  rw [ordinaryNativeConeComparison_apex_app] at hs
  have hn := t.naturality (eqToHom hE)
  rw [eqToHom_map, eqToHom_map, hs] at hn
  change eqToHom (ordinaryConeDiagram_apex q) ≫ t.app (HomotopyCategory.mk
      (simplicialRightConeVertex (L.obj (nerve J)))) =
    (eqToHom (ordinaryConeDiagram_apex q) ≫ φ ≫ eqToHom (ordinaryConeDiagram_apex r).symm) ≫
      eqToHom (ordinaryConeDiagram_apex r) at hn
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id, cancel_epi] at hn
  exact hn

end NativeTransform

end OrdinaryConeComparison


end

end HigherToposTheory.WielandProfiniteSite
