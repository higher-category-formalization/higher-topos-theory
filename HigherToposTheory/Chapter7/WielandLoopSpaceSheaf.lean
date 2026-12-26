module

public import HigherToposTheory.Chapter7.WielandNativeCoverComparison

import HigherToposTheory.Chapter6.LeftExactDetection
import all HigherToposTheory.Chapter7.WielandNativeCoverComparison
import all HigherToposTheory.Chapter6.OrdinarySieveDensity
import all HigherToposTheory.Chapter6.RepresentedConeLocality
import all HigherToposTheory.Chapter7.ImageFactorization

/-!
# The loop-space sheaf on the Wieland infinity site

The original loop presheaf in HTT Warning 7.2.2.31 satisfies the actual
covering-subobject locality condition of
[Definition 6.2.2.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=597).
For each covering monomorphism, the canonical density cone is compared
to the actual transported site cone along the ordinary sieve arrows.
The represented site limit then gives invertibility of native
precomposition for the original monomorphism.
-/

public section

open CategoryTheory Limits Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open HigherToposTheory.OrdinaryPresheafDensity HigherToposTheory.LocalEquivalences
  HigherToposTheory.OrdinarySieveComparison HigherToposTheory.OrdinaryTruncatedPresheaves
open scoped Simplicial

namespace HigherToposTheory.WielandProfiniteSite

noncomputable section

set_option backward.isDefEq.respectTransparency false

section NativeSheafLocality

variable {p : ℕ} [Fact p.Prime] {c : (nerve (WielandObj p)) _⦋0⦌}
variable (S : Sieve (HomotopyCategory.mk c))


/-- The actual printed Yoneda image of the transported original site cone. -/
def nativeCoverPrintedCone :
    simplicialRightCone (ElementsIndex S.functor) ⟶ printedPresheaves (nerve (WielandObj p)) :=
  nativeCoverSiteCocone S ≫ printedYonedaEmbedding _

private def sourceHoIso : (nerveCounitEquivalence (WielandObj p)).functor ⋙
    ordinaryNerveHomotopyFunctor ≅ 𝟭 (nerve (WielandObj p)).HomotopyCategory :=
  Functor.isoWhiskerRight (densitySourceCounitIso (I := WielandObj p)).symm
    ordinaryNerveHomotopyFunctor ≪≫ ordinaryNerveHomotopyFunctor.asEquivalence.counitIso

theorem nativeCoverPrintedCone_base :
    colimitConeDiagram (nativeCoverPrintedCone S) =
      printedYonedaFamily (elementSource S.functor ⋙ (nerveCounitEquivalence (WielandObj p)).functor) := by
  change simplicialRightConeDiagram.app _ ≫
    (nativeCoverSiteCocone S ≫ printedYonedaEmbedding (nerve (WielandObj p))) = _
  rw [← Category.assoc, nativeCoverSiteCocone_base]
  rfl

theorem nativeCoverPrintedCone_apex :
    colimitConeApex (nativeCoverPrintedCone S) =
      printedYonedaVertex (nerveVertex ((nerveCounitEquivalence (WielandObj p)).functor.obj
        (HomotopyCategory.mk c))) := by
  change (nativeCoverPrintedCone S).app (op ⦋0⦌) (simplicialRightConeVertex _) = _
  unfold nativeCoverPrintedCone
  change (printedYonedaEmbedding (nerve (WielandObj p))).app (op ⦋0⦌)
    ((nativeCoverSiteCocone S).app (op ⦋0⦌) (simplicialRightConeVertex _)) = _
  rw [nativeCoverSiteCocone_apex]

/-- The actual printed site cone apex corresponds to the original covered
representable under the canonical nerve equivalence. -/
def nativeCoverPrintedApexIso :
    HomotopyCategory.mk (colimitConeApex (nativeCoverPrintedCone S)) ≅
      HomotopyCategory.mk (printedYonedaVertex c) := by
  let j := (sourceHoIso (p := p)).app (HomotopyCategory.mk c)
  let i := (homotopyYoneda (nerve (WielandObj p))).mapIso j
  refine eqToIso (congrArg HomotopyCategory.mk (nativeCoverPrintedCone_apex S)) ≪≫ ?_
  exact i


private theorem nativeCoverPrintedBaseEq :
    liftedNerveHomotopyFunctor ⋙ mapHomotopyCategory (colimitConeDiagram (nativeCoverPrintedCone S)) =
      (elementSource S.functor ⋙ (nerveCounitEquivalence (WielandObj p)).functor) ⋙
      ordinaryNerveHomotopyFunctor ⋙ homotopyYoneda (nerve (WielandObj p)) := by
  rw [nativeCoverPrintedCone_base, printedYonedaFamily_homotopyCategory]


private def compositeSourceIso {J₀ A₀ B₀ H : Type*} [Category J₀] [Category A₀]
    [Category B₀] [Category H] {G : J₀ ⥤ A₀} {E : A₀ ⥤ B₀} {N : B₀ ⥤ A₀}
    (i : E ⋙ N ≅ 𝟭 A₀) (Y : A₀ ⥤ H) {F : J₀ ⥤ H}
    (h : F = (G ⋙ E) ⋙ N ⋙ Y) : F ≅ G ⋙ Y :=
  eqToIso h ≪≫ Functor.isoWhiskerRight
    (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft G i ≪≫ Functor.rightUnitor _) Y

private theorem compositeSourceIso_app {J₀ A₀ B₀ H : Type*} [Category J₀] [Category A₀]
    [Category B₀] [Category H] {G : J₀ ⥤ A₀} {E : A₀ ⥤ B₀} {N : B₀ ⥤ A₀}
    (i : E ⋙ N ≅ 𝟭 A₀) (Y : A₀ ⥤ H) {F : J₀ ⥤ H}
    (h : F = (G ⋙ E) ⋙ N ⋙ Y) (j : J₀) :
    (compositeSourceIso i Y h).hom.app j =
      eqToHom (Functor.congr_obj h j) ≫ Y.map (i.hom.app (G.obj j)) := by
  unfold compositeSourceIso
  simp

/-- The base of the actual printed site cone corresponds naturally to all
original homotopy-category sieve sources. -/
def nativeCoverPrintedBaseIso :
    liftedNerveHomotopyFunctor ⋙ mapHomotopyCategory (colimitConeDiagram (nativeCoverPrintedCone S)) ≅
      elementSource S.functor ⋙ homotopyYoneda (nerve (WielandObj p)) :=
  compositeSourceIso (sourceHoIso (p := p)) (homotopyYoneda (nerve (WielandObj p)))
    (nativeCoverPrintedBaseEq S)

private theorem nativeCoverPrintedBaseVertex (e : S.functor.Elementsᵒᵖ) :
    (colimitConeDiagram (nativeCoverPrintedCone S)).app (op ⦋0⦌) (ULift.up (nerveVertex e)) =
      printedYonedaVertex (nerveVertex ((nerveCounitEquivalence (WielandObj p)).functor.obj
        ((elementSource S.functor).obj e))) := by
  rw [nativeCoverPrintedCone_base]
  exact printedYonedaFamily_vertex _ _

set_option maxHeartbeats 50000 in
private theorem nativeCoverPrintedBaseIso_app (e : S.functor.Elementsᵒᵖ) :
    (nativeCoverPrintedBaseIso S).hom.app e =
      eqToHom (Functor.congr_obj (nativeCoverPrintedBaseEq S) e) ≫
        (homotopyYoneda (nerve (WielandObj p))).map
          (X := ((nerveCounitEquivalence (WielandObj p)).functor ⋙ ordinaryNerveHomotopyFunctor).obj
            ((elementSource S.functor).obj e)) (Y := (elementSource S.functor).obj e)
          ((sourceHoIso (p := p)).hom.app ((elementSource S.functor).obj e)) := by
  exact compositeSourceIso_app (sourceHoIso (p := p))
    (homotopyYoneda (nerve (WielandObj p))) (nativeCoverPrintedBaseEq S) e

set_option maxHeartbeats 50000 in
private theorem nativeCoverPrintedApexIso_hom :
    (nativeCoverPrintedApexIso S).hom =
      eqToHom (congrArg HomotopyCategory.mk (nativeCoverPrintedCone_apex S)) ≫
        (homotopyYoneda (nerve (WielandObj p))).map
          (X := ((nerveCounitEquivalence (WielandObj p)).functor ⋙ ordinaryNerveHomotopyFunctor).obj
            (HomotopyCategory.mk c)) (Y := HomotopyCategory.mk c)
          ((sourceHoIso (p := p)).hom.app (HomotopyCategory.mk c)) := by
  unfold nativeCoverPrintedApexIso
  rfl

/-- After the canonical source and apex identifications, the actual printed
site leg is the original homotopy-sieve arrow under Yoneda. -/
theorem nativeCoverPrintedCone_leg (e : S.functor.Elementsᵒᵖ) :
    homMk (colimitConeLeg (nativeCoverPrintedCone S) (ULift.up (nerveVertex e))) ≫
        (nativeCoverPrintedApexIso S).hom =
      (nativeCoverPrintedBaseIso S).hom.app e ≫
        (homotopyYoneda (nerve (WielandObj p))).map e.unop.val.val := by
  let E := (nerveCounitEquivalence (WielandObj p)).functor
  let Y := homotopyYoneda (nerve (WielandObj p))
  let f := E.map e.unop.val.val
  let l := colimitConeLeg (nativeCoverPrintedCone S) (ULift.up (nerveVertex e))
  have he : l.edge = (SieveSubobjects.yonedaEdge (nerve.edgeMk f)).edge := by
    dsimp only [l]
    rw [colimitConeLeg_edge]
    change SSet.yonedaEquiv (mixedJoinLeg (SSet.const (ULift.up (nerveVertex e)))
      (𝟙 (Δ[0] : SSet.{1})) ≫ (nativeCoverSiteCocone S ≫
        printedYonedaEmbedding (nerve (WielandObj p)))) = _
    rw [← Category.assoc, SSet.yonedaEquiv_comp, nativeCoverSiteCocone_mixedLeg]
    rfl
  have hE : l.ofEq (nativeCoverPrintedBaseVertex S e) (nativeCoverPrintedCone_apex S) =
      SieveSubobjects.yonedaEdge (nerve.edgeMk f) := Edge.ext he
  have hmap := LeanFormalizations.Quasicategories.homMk_ofEq l
    (nativeCoverPrintedBaseVertex S e) (nativeCoverPrintedCone_apex S)
  rw [hE, ← homotopyYoneda_map_homMk] at hmap
  rw [nativeCoverPrintedApexIso_hom, nativeCoverPrintedBaseIso_app]
  -- Normalize the base equality to the actual value equality before composition.
  change _ = (eqToHom (congrArg HomotopyCategory.mk (nativeCoverPrintedBaseVertex S e)) ≫ _) ≫ _
  rw [← Category.assoc, ← hmap]
  simp only [Category.assoc, ← Functor.map_comp]
  have hn := (sourceHoIso (p := p)).hom.naturality e.unop.val.val
  change homMk (nerve.edgeMk f) ≫ (sourceHoIso (p := p)).hom.app (HomotopyCategory.mk c) =
    (sourceHoIso (p := p)).hom.app ((elementSource S.functor).obj e) ≫ e.unop.val.val at hn
  rw [hn]

variable {U : (presheaves (nerve (WielandObj p))) _⦋0⦌}
variable (m : Edge U (printedYonedaVertex c)) (hm : IsMonomorphism m)
variable (hS : SiteSheaves.CorrespondsToSieve (sieveEquivObjectSieve c S) (SSet.yonedaEquiv.symm m.edge))

/-- The base of a literal native printed sieve density cone, with the
canonical original homotopy-category source. -/
def densityOriginalBaseIso
    (q : simplicialRightCone (ElementsIndex S.functor) ⟶ printedPresheaves (nerve (WielandObj p)))
    (hb : colimitConeDiagram q = printedYonedaFamily (sieveNativeSource S)) :
    liftedNerveHomotopyFunctor ⋙ mapHomotopyCategory (colimitConeDiagram q) ≅
      elementSource S.functor ⋙ homotopyYoneda (nerve (WielandObj p)) :=
  eqToIso (congrArg (fun b ↦ liftedNerveHomotopyFunctor ⋙ mapHomotopyCategory b) hb) ≪≫
    sieveNativeRepresentableIso S

private theorem densityOriginalBaseIso_app
    (q : simplicialRightCone (ElementsIndex S.functor) ⟶ printedPresheaves (nerve (WielandObj p)))
    (hb : colimitConeDiagram q = printedYonedaFamily (sieveNativeSource S))
    (e : S.functor.Elementsᵒᵖ) :
    (densityOriginalBaseIso S q hb).hom.app e =
      eqToHom (congrArg (fun b : ElementsIndex S.functor ⟶ printedPresheaves (nerve (WielandObj p)) ↦
        HomotopyCategory.mk (b.app (op ⦋0⦌) (ULift.up (nerveVertex e)))) hb) ≫
      (sieveNativeRepresentableIso S).hom.app e := by
  unfold densityOriginalBaseIso
  rw [Iso.trans_hom, NatTrans.comp_app, eqToIso.hom, eqToHom_app]

/-- The canonical native density leg, followed by the chosen apex equivalence
and the actual sieve monomorphism, agrees with the original sieve arrow. -/
theorem canonicalDensityCone_leg_comp
    (q : simplicialRightCone (ElementsIndex S.functor) ⟶ printedPresheaves (nerve (WielandObj p)))
    (hb : colimitConeDiagram q = printedYonedaFamily (sieveNativeSource S))
    (χ : HomotopyCategory.mk (colimitConeApex q) ⟶ HomotopyCategory.mk U)
    (hχ : sievePrintedConeLegs S q hb ≫ (Functor.const _).map χ =
      sieveFactorDiagramNatTrans m S hm hS) (e : S.functor.Elementsᵒᵖ) :
    homMk (colimitConeLeg q (ULift.up (nerveVertex e))) ≫ χ ≫ homMk m =
      (densityOriginalBaseIso S q hb).hom.app e ≫
        (homotopyYoneda (nerve (WielandObj p))).map e.unop.val.val := by
  let k : (ElementsIndex S.functor) _⦋0⦌ := ULift.up (nerveVertex e)
  let v := fun b : ElementsIndex S.functor ⟶ printedPresheaves (nerve (WielandObj p)) ↦
    HomotopyCategory.mk (b.app (op ⦋0⦌) k)
  have h := congr_app (sieveDensityCone_legs_comp m S hm hS q hb χ hχ) e
  change (((eqToHom (congrArg mapHomotopyCategory hb.symm)).app (HomotopyCategory.mk k)) ≫
      homMk (colimitConeLeg q k)) ≫ (χ ≫ homMk m) =
      (sieveNativeRepresentableIso S).hom.app e ≫
        (homotopyYoneda (nerve (WielandObj p))).map e.unop.val.val at h
  rw [eqToHom_app, Category.assoc] at h
  change eqToHom (congrArg v hb.symm) ≫ (homMk (colimitConeLeg q k) ≫ χ ≫ homMk m) = _ at h
  change homMk (colimitConeLeg q k) ≫ χ ≫ homMk m = _
  rw [densityOriginalBaseIso_app]
  have h' := congrArg (eqToHom (congrArg v hb) ≫ ·) h
  rw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp, ← Category.assoc] at h'
  exact (Category.assoc _ _ _).symm.trans (h'.trans (Category.assoc _ _ _).symm)

include hm hS in
/-- The ordinary site limit gives locality for the actual covering mono.
The density comparison is independent of the presheaf being tested. -/
theorem isIso_nativePrecomposition_of_wielandSiteLimit
    (z : (printedPresheaves (nerve (WielandObj p))) _⦋0⦌)
    (hr : IsLimitDiagram (representedCocone z (nativeCoverPrintedCone S))) :
    IsIso (nativePrecomposition z (SSet.yonedaEquiv.symm m.edge)) := by
  obtain ⟨q, hb, hq, χ, hχIso, hχ⟩ := exists_sieveDensityCone_canonical m S hm hS
  let : IsIso χ := hχIso
  let r := nativeCoverPrintedCone S
  let j := nativeCoverPrintedApexIso S
  let βq := densityOriginalBaseIso S q hb
  let βr := nativeCoverPrintedBaseIso S
  let β := (βq ≪≫ βr.symm).hom
  let φ := χ ≫ homMk m ≫ j.inv
  have hlegs (e : S.functor.Elementsᵒᵖ) :
      homMk (colimitConeLeg q (ULift.up (nerveVertex e))) ≫ φ =
        β.app e ≫ homMk (colimitConeLeg r (ULift.up (nerveVertex e))) := by
    let Y := homotopyYoneda (nerve (WielandObj p))
    have hr := nativeCoverPrintedCone_leg S e
    have h := canonicalDensityCone_leg_comp S m hm hS q hb χ hχ e
    have hh : Y.map e.unop.val.val ≫ j.inv =
        βr.inv.app e ≫ homMk (colimitConeLeg r (ULift.up (nerveVertex e))) := by
      apply (cancel_mono j.hom).1
      rw [Category.assoc, j.inv_hom_id]
      simp only [Category.assoc]
      rw [show homMk (colimitConeLeg r (ULift.up (nerveVertex e))) ≫ j.hom =
        βr.hom.app e ≫ Y.map e.unop.val.val from hr]
      rw [Iso.inv_hom_id_app_assoc]
      exact Category.comp_id (Y.map (X := (elementSource S.functor).obj e)
        (Y := HomotopyCategory.mk c) e.unop.val.val)
    calc
      _ = (homMk (colimitConeLeg q (ULift.up (nerveVertex e))) ≫ χ ≫ homMk m) ≫ j.inv := by
        simp only [φ, Category.assoc]
      _ = (βq.hom.app e ≫ Y.map e.unop.val.val) ≫ j.inv := congrArg (· ≫ j.inv) h
      _ = _ := by
        rw [Category.assoc, hh]
        change _ = (βq.hom.app e ≫ βr.inv.app e) ≫ _
        rw [Category.assoc]
  let t := nativeConeComparison q r β φ hlegs
  have htr : ∀ v, IsTruncatedObject 0 (r.app (op ⦋0⦌) v) := by
    intro v
    let w := (nativeCoverSiteCocone S).app (op ⦋0⦌) v
    change IsTruncatedObject 0 (printedYonedaVertex w.down)
    exact isTruncatedObject_printedYonedaVertex_nerve _ _
  have ht : ∀ k : (ElementsIndex S.functor) _⦋0⦌, IsIso (t.app (HomotopyCategory.mk
      ((simplicialRightConeDiagram.app (ElementsIndex S.functor)).app (op ⦋0⦌) k))) := by
    intro k
    obtain ⟨e, he⟩ := nerveVertex_surjective k.down
    have hk : k = ULift.up (nerveVertex e) := ULift.ext he.symm
    subst k
    change IsIso ((nativeConeComparison q r β φ hlegs).app _)
    rw [nativeConeComparison_base]
    exact ((βq ≪≫ βr.symm).app e).isIso_hom
  have hcomp : t.app (HomotopyCategory.mk (simplicialRightConeVertex (ElementsIndex S.functor))) ≫ j.hom =
      χ ≫ homMk m := by
    change (nativeConeComparison q r β φ hlegs).app
      (HomotopyCategory.mk (simplicialRightConeVertex (ElementsIndex S.functor))) ≫ j.hom = _
    rw [nativeConeComparison_apex]
    change (χ ≫ homMk m ≫ j.inv) ≫ j.hom = _
    simp
  exact isIso_nativePrecomposition_of_coneComparison _ q r hq hr htr t ht m (asIso χ) j hcomp

include hm hS in
/-- The actual precomposition map of a covering sieve monomorphism is
invertible into the original loop-space presheaf. -/
theorem isIso_circleLoopSpacePresheaf_coveringMono
    (hCover : sieveEquivObjectSieve c S ∈ (wielandInfinityTopology p).sieves c)
    (K : CompactlyGeneratedWeakHausdorff.{0}) :
    IsIso (nativePrecomposition (circleLoopSpacePresheaf p (cgForgetToTop.obj K))
      (SSet.yonedaEquiv.symm m.edge)) :=
  isIso_nativePrecomposition_of_wielandSiteLimit S m hm hS _
    (nativeCoverSiteCocone_represented_isLimit S hCover K)

/-- It suffices to test the represented limits on the original covering
sieves, with their actual arrows into each covered object. -/
theorem mem_wielandInfinitySheaves_of_siteLimits
    (z : (printedPresheaves (nerve (WielandObj p))) _⦋0⦌)
    (hLimit : ∀ {n : ℕ} (T : Sieve (⟨n⟩ : WielandObj p)), T ∈ wielandTopology p ⟨n⟩ →
      IsLimitDiagram (representedCocone z (wielandSieveSiteCocone T ≫ printedYonedaEmbedding _))) :
    z ∈ (wielandInfinitySheaves p).obj (op ⦋0⦌) := by
  rw [SiteSheaves.mem_sheavesOnSite_iff, isLocal_iff_nativePrecomposition]
  intro w hw
  rcases hw with ⟨hm, c₀, R, hR, hc⟩
  let S₀ := (sieveEquivObjectSieve c₀).symm R
  let m₀ := (edgeOfMap w).ofEq rfl hc.1
  have hm₀ : IsMonomorphism m₀ :=
    (isTruncatedMorphism_iff_of_edge (k := -1) (f := edgeOfMap w) (g := m₀) rfl).1 hm
  have he : SSet.yonedaEquiv.symm m₀.edge = w := Equiv.symm_apply_apply _ _
  have hS₀ : SiteSheaves.CorrespondsToSieve (sieveEquivObjectSieve c₀ S₀)
      (SSet.yonedaEquiv.symm m₀.edge) := by
    rw [he]
    change SiteSheaves.CorrespondsToSieve ((sieveEquivObjectSieve c₀) ((sieveEquivObjectSieve c₀).symm R)) w
    rw [OrderIso.apply_symm_apply]
    exact hc
  have hCover : sieveEquivObjectSieve c₀ S₀ ∈ (wielandInfinityTopology p).sieves c₀ := by
    change (sieveEquivObjectSieve c₀) ((sieveEquivObjectSieve c₀).symm R) ∈ _
    rw [OrderIso.apply_symm_apply]
    exact hR
  rw [← he]
  exact isIso_nativePrecomposition_of_wielandSiteLimit S₀ m₀ hm₀ hS₀ z
    (nativeCoverSiteCocone_represented_isLimit_of_original S₀ z
      (hLimit _ (transportedCoverSieve_mem S₀ hCover)))

/-- A strict presheaf of Kan complexes satisfies native descent if its
canonical cone is limiting on every finite deck groupoid. -/
theorem mem_wielandInfinitySheaves_of_deckLimits
    (F : (WielandObj p)ᵒᵖ ⥤ SSet.{0}) (hF : ∀ x, (F.obj x).KanComplex)
    (z : (printedPresheaves (nerve (WielandObj p))) _⦋0⦌)
    (hz : printedPresheafMap _ z =
      (SSet.uliftFunctor.{1,0}.mapIso (nerveOpIso (WielandObj p)).symm).hom ≫
        strictKanDiagramNerve F hF)
    (hDeck : ∀ {m n : ℕ} (h : n ≤ m),
      IsLimitDiagram (strictKanCone (nerveLeftCone (wielandDeckSiteCone p h)) F hF)) :
    z ∈ (wielandInfinitySheaves p).obj (op ⦋0⦌) := by
  apply mem_wielandInfinitySheaves_of_siteLimits
  intro n T hT
  exact (wielandSieveSiteCocone_represented_iff T F hF z hz).2
    (wielandSieveCone_isLimit_of_deck T hT F hF hDeck)

/-- The actual loop-space presheaf F′ of HTT Warning 7.2.2.31 is a sheaf
in the original infinity-category of sheaves on the Wieland site. -/
theorem circleLoopSpacePresheaf_mem_wielandInfinitySheaves (K : CompactlyGeneratedWeakHausdorff.{0}) :
    circleLoopSpacePresheaf p (cgForgetToTop.obj K) ∈
      (wielandInfinitySheaves p).obj (op ⦋0⦌) :=
  mem_wielandInfinitySheaves_of_deckLimits _ _ _ (printedPresheafMap_circleLoopSpacePresheaf p _)
    (fun h => wielandDeckSiteCone_isLimit p h K)

/-- The original loop-space presheaf as an actual vertex of the native
infinity-category of sheaves. -/
@[expose] def circleLoopSpaceSheaf (p : ℕ) [Fact p.Prime] (K : CompactlyGeneratedWeakHausdorff.{0}) :
    (wielandInfinitySheaves p : SSet.{1}) _⦋0⦌ :=
  ⟨circleLoopSpacePresheaf p (cgForgetToTop.obj K), circleLoopSpacePresheaf_mem_wielandInfinitySheaves K⟩

theorem circleLoopSpaceSheaf_val (p : ℕ) [Fact p.Prime] (K : CompactlyGeneratedWeakHausdorff.{0}) :
    (circleLoopSpaceSheaf p K).val = circleLoopSpacePresheaf p (cgForgetToTop.obj K) := rfl

end NativeSheafLocality

end

end HigherToposTheory.WielandProfiniteSite
