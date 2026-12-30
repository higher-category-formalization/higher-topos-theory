module

public import HigherToposTheory.Chapter7.WielandOrbitCharts
public import HigherToposTheory.Chapter7.WielandSieveRightKanIndex
public import HigherToposTheory.Chapter7.WielandFiniteSiteSheaves
public import HigherToposTheory.Chapter7.HomotopyCategorySheaves
public import HigherToposTheory.Chapter7.OrdinarySiteSheaves
public import HigherToposTheory.Chapter5.SmallSetLocalityTransfer

import HigherToposTheory.Chapter5.PresheafRestrictionYoneda
import HigherToposTheory.Chapter6.RepresentedConeLocality
import HigherToposTheory.Chapter6.TopologicalLocalizations.SiteSheavesComparison
import HigherToposTheory.Chapter7.LeftAdjointableReflections
import HigherToposTheory.Chapter7.NisnevichSmallSite
import all HigherToposTheory.Chapter6.TruncatedGeneratorLocality
import all HigherToposTheory.Chapter7.OrdinarySiteSheaves
import all HigherToposTheory.Chapter4.LeftKanExtensionAtObject
import all HigherToposTheory.Chapter4.OppositeLimitDiagrams
import all HigherToposTheory.Chapter6.SheafPlusCounitMate

/-! # Descent for right extension from the original Wieland orbit site

The finite-action presentation of HTT Warning 7.2.2.31 uses restriction
along the original orbit inclusion. The adjunction transfers the native
descent test to the restriction of the same covering map. On zero-truncated
sheaves the restricted Hom comparison identifies this arrow with the ordinary
sieve inclusion. The site-locality criterion for truncated generators then
gives the result for all orbit space sheaves.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.WielandProfiniteSite.SieveComponents

noncomputable section

variable (p : ℕ) [Fact p.Prime]

/-- Literal restriction along the given original orbit inclusion. -/
abbrev orbitRestriction :=
  CoveringSievePlus.restrict (nerveMap (orbitInclusion p))

/-- The right extension takes every original space sheaf to a finite-action space sheaf. -/
def RightExtensionPreservesSheaves
    (R : presheaves (nerve (WielandObj p)) ⟶ presheaves (nerve (FiniteSite p))) : Prop :=
  ∀ F : (presheaves (nerve (WielandObj p))) _⦋0⦌,
    F ∈ (wielandInfinitySheaves p).obj (op ⦋0⦌) →
    R.app (op ⦋0⦌) F ∈ (SiteSheaves.sheavesOnSite (finiteInfinityTopology p)).obj (op ⦋0⦌)

/-- The adjunction transfers the test on each literal covering map to precomposition
along its actual restriction to the orbit site. -/
theorem nativePrecomposition_rightExtension_iff
    {R : presheaves (nerve (WielandObj p)) ⟶ presheaves (nerve (FiniteSite p))}
    (hR : IsQuasicategoryLeftAdjoint (orbitRestriction p) R)
    (F : (presheaves (nerve (WielandObj p))) _⦋0⦌)
    (w : (Δ[1] : SSet.{1}) ⟶ presheaves (nerve (FiniteSite p))) :
    IsIso (LocalEquivalences.nativePrecomposition (R.app (op ⦋0⦌) F) w) ↔
      IsIso (LocalEquivalences.nativePrecomposition F (w ≫ orbitRestriction p)) := by
  rw [LocalEquivalences.isIso_nativePrecomposition_iff_representedEdge,
    LocalEquivalences.isIso_nativePrecomposition_iff_representedEdge]
  exact SmallSetLocality.isEquivalenceEdge_representedEdge_rightAdjoint_iff hR w F

/-- Exact source-side criterion for sheaf preservation by the chosen right adjoint. -/
theorem rightExtensionPreservesSheaves_iff
    {R : presheaves (nerve (WielandObj p)) ⟶ presheaves (nerve (FiniteSite p))}
    (hR : IsQuasicategoryLeftAdjoint (orbitRestriction p) R) :
    RightExtensionPreservesSheaves p R ↔
      ∀ F : (presheaves (nerve (WielandObj p))) _⦋0⦌,
        GrothendieckSiteSheaves.IsSheaf (wielandInfinityTopology p) F →
        ∀ w ∈ SiteSheaves.coveringSubobjectMaps (finiteInfinityTopology p),
          IsIso (LocalEquivalences.nativePrecomposition F (w ≫ orbitRestriction p)) := by
  unfold RightExtensionPreservesSheaves
  constructor
  · intro h F hF w hw
    have hF' : F ∈ (wielandInfinitySheaves p).obj (op ⦋0⦌) :=
      (GrothendieckSiteSheaves.mem_sheavesOnSite_iff_isSheaf _ _).2 hF
    have h' := (GrothendieckSiteSheaves.mem_sheavesOnSite_iff_isSheaf _ _).1 (h F hF')
    exact (nativePrecomposition_rightExtension_iff p hR F w).1
      ((GrothendieckSiteSheaves.isSheaf_iff_nativePrecomposition _ _).1 h' w hw)
  · intro h F hF
    apply (GrothendieckSiteSheaves.mem_sheavesOnSite_iff_isSheaf _ _).2
    apply (GrothendieckSiteSheaves.isSheaf_iff_nativePrecomposition _ _).2
    intro w hw
    exact (nativePrecomposition_rightExtension_iff p hR F w).2 (h F ((GrothendieckSiteSheaves.mem_sheavesOnSite_iff_isSheaf _ _).1 hF) w hw)

/-- Maps out of the sum of the original orbit sieves give one map on each orbit. -/
private def orbitChartBranchesHomEquiv {X : FiniteSite p} (R : Sieve X)
    (F : (WielandObj p)ᵒᵖ ⥤ Type) :
    (orbitChartBranches p R ⟶ F) ≃
      (∀ c : Branch p X, (orbitChartSieve p R c).functor ⟶ F) where
  toFun f c := sigmaPresheaf.tag (fun c ↦ (orbitChartSieve p R c).functor) c ≫ f
  invFun f :=
    { app := fun U ↦ ↾fun a ↦ (f a.1).app U a.2
      naturality := by
        intro U V g
        apply ConcreteCategory.hom_ext
        rintro ⟨c, a⟩
        exact ConcreteCategory.congr_hom ((f c).naturality g) a }
  left_inv f := by
    apply NatTrans.ext
    funext U
    exact ConcreteCategory.hom_ext _ _ fun ⟨c, a⟩ ↦ rfl
  right_inv f := by
    funext c
    apply NatTrans.ext
    funext U
    exact ConcreteCategory.hom_ext _ _ fun a ↦ rfl

/-- For a set-valued orbit sheaf, the literal restricted sieve-to-representable arrow
induces a bijection. The branchwise test is the original orbit-site sheaf condition. -/
theorem bijective_precomp_restrictedCover {X : FiniteSite p} (R : Sieve X)
    (hR : R ∈ finiteTopology p X) (F : (WielandObj p)ᵒᵖ ⥤ Type)
    (hF : Presheaf.IsSheaf (wielandTopology p) F) :
    Function.Bijective (fun g : (orbitInclusion p).op ⋙ yoneda.obj X ⟶ F ↦
      Functor.whiskerLeft (orbitInclusion p).op R.functorInclusion ≫ g) := by
  let T : Sieve X := ⊤
  let v := (restrictedSieveOrbitIso p T) ≪≫ restrictedTopIsoYoneda (p := p) (X := X)
  let u := restrictedSieveOrbitIso p R
  let m := orbitChartBranchesInclusion p (le_top : R ≤ T)
  have hs : m ≫ v.hom = u.hom ≫ Functor.whiskerLeft (orbitInclusion p).op R.functorInclusion := by
    change m ≫ (restrictedSieveOrbitIso p T).hom ≫ restrictedTopIsoYoneda.hom = _
    rw [restrictedSieveOrbitIso_inclusion_assoc, restrictedInclusion_top_comp_yoneda]
  apply (OrdinarySiteSheaves.bijective_precomp_iff_of_comm m _ u v hs F).1
  let eR := orbitChartBranchesHomEquiv p R F
  let eT := orbitChartBranchesHomEquiv p T F
  let f (c : Branch p X) :
      ((orbitChartSieve p T c).functor ⟶ F) → ((orbitChartSieve p R c).functor ⟶ F) :=
    fun g ↦ Sieve.natTransOfLe (orbitChartSieve_mono p (le_top : R ≤ T) c) ≫ g
  have hf (c : Branch p X) : Function.Bijective (f c) := by
    let t : (orbitChartSieve p T c).functor ≅ yoneda.obj ⟨finiteOrbitLevel p X c⟩ :=
      NatIso.ofComponents (fun _ ↦ (Equiv.subtypeUnivEquiv (fun a ↦ (mem_orbitChartSieve p T c a).2 trivial)).toIso) (fun _ ↦ rfl)
    have h := (OrdinarySiteSheaves.ordinarySheaf_iff_bijective _ _).1 hF _
      (orbitChartSieve p R c) ((covering_iff_orbitChartSieves p R).1 hR c)
    exact (OrdinarySiteSheaves.bijective_precomp_iff_of_comm _ _ (Iso.refl _) t (by rfl) F).2 h
  have he : eR ∘ (fun g ↦ m ≫ g) = (fun g c ↦ f c (g c)) ∘ eT := by
    funext g c
    apply NatTrans.ext
    funext U
    apply ConcreteCategory.hom_ext
    intro a
    rfl
  exact (eR.bijective.of_comp_iff' _).1
    (he.symm ▸ (Function.Bijective.piMap hf).comp eT.bijective)

section OriginalBranchLimits

open OrdinaryPresheafDensity (Index)

variable {p : ℕ} [Fact p.Prime] {X : FiniteSite p} (R : Sieve X)

/-- The original orbit-sieve slices in the universe of the input space presheaf. -/
abbrev liftedOriginalOrbitSieveBranches :=
  (SSet.uliftFunctor.{1,0}).obj
    (nerve (Σ c : Branch p X, (WielandSieveSlice (orbitChartSieve p R c))ᵒᵖ))

/-- Lift the public slice splitting to the native right Kan extension universe. -/
def liftedOriginalOrbitSieveBranchesIso :
    liftedOriginalOrbitSieveBranches R ≅ liftedRestrictedOver R :=
  (SSet.uliftFunctor.{1,0}).mapIso (nerveFunctor.mapIso (orbitSliceOverOpIso R))

/-- The branch index comparison has exactly the original projection on probes. -/
theorem liftedOriginalOrbitSieveBranchesIso_comp_proj :
    (liftedOriginalOrbitSieveBranchesIso R).hom ≫ liftedRestrictedOverProj R =
      (SSet.uliftFunctor.{1,0}).map
        (nerveMap (orbitSliceSigmaProj R) ≫ (nerveOpIso (WielandObj p)).hom) := by
  change (SSet.uliftFunctor.{1,0}).map (nerveMap (orbitSliceOverOpIso R).hom.toFunctor) ≫
    liftedRestrictedOverProj R = _
  rw [liftedRestrictedOverProj, ← Functor.map_comp, ← Category.assoc]
  exact congrArg (fun f ↦ (SSet.uliftFunctor.{1,0}).map
    (nerveMap f ≫ (nerveOpIso (WielandObj p)).hom)) (orbitSliceOverOpIso_comp_proj R)

/-- The same cone on the original orbit-sieve branches and on the iterated right Kan
index is limiting on either shape exactly when it is limiting on the other. -/
theorem isLimitDiagram_originalOrbitSieveBranches_iff_factorizations
    {C : SSet.{1}} [C.Quasicategory] (q : simplicialLeftCone (liftedRestrictedOver R) ⟶ C) :
    IsLimitDiagram (simplicialLeftConeFunctor.map (liftedOriginalOrbitSieveBranchesIso R).hom ≫ q) ↔
      IsLimitDiagram (simplicialLeftConeFunctor.map (liftedComposeFactorization R) ≫ q) :=
  (isLimitDiagram_restrict_iff_of_op_cofinal
    (isCofinal_of_isIso (SSet.opFunctor.map (liftedOriginalOrbitSieveBranchesIso R).hom)) q).symm.trans
    (isLimitDiagram_iff_factorizations R q)


end OriginalBranchLimits

section EmptyAction

open PointwiseKanExtension LeftKanExtension OrdinaryPresheafDensity

private abbrev orbitIndexMap :=
  (SSet.uliftFunctor.{1, 0}).map (SSet.opFunctor.map (nerveMap (orbitInclusion p)))

private theorem comma_isEmpty_of_isEmpty_points (X : FiniteSite p)
    [IsEmpty ((finitePoints p).obj X)] (n : SimplexCategoryᵒᵖ) :
    IsEmpty ((orbitRightKanIndex p X).obj n) := by
  let i := (liftedOrbitRightKanIndexIso p X).inv
  refine ⟨fun σ ↦ ?_⟩
  let a := ((i.app n σ).down.obj 0)
  let z := (orbitComparison p a.right.unop).inv.hom.hom (0 : ZMod (p ^ a.right.unop.level))
  exact IsEmpty.false ((finitePoints p).map a.hom.unop z)

set_option backward.isDefEq.respectTransparency false in
/-- The value of the mounted pointwise right extension on the empty action is
terminal in spaces. This uses the actual cone of the extension cylinder. -/
theorem rightExtension_isFinal_at_empty
    {R : presheaves (nerve (WielandObj p)) ⟶ presheaves (nerve (FiniteSite p))}
    (hR : CoveringSievePlus.IsPointwiseRightExtensionFunctor
      ((SSet.uliftFunctor.{1, 0}).map (SSet.opFunctor.map (nerveMap (orbitInclusion p)))) R)
    (F : (presheaves (nerve (WielandObj p))) _⦋0⦌)
    (X : FiniteSite p) [IsEmpty ((finitePoints p).obj X)] :
    IsFinal spaces.{0} (((functionSpaceVertexEquiv _ _).symm
      (R.app (op ⦋0⦌) F)).app (op ⦋0⦌) (siteVertex X)) := by
  let A := Index (D := WielandObj p)
  let B := Index (D := FiniteSite p)
  let δ := SSet.opFunctor.map (orbitIndexMap p)
  let b : B.op _⦋0⦌ := SSet.opObjEquiv.symm (siteVertex X)
  let D := spaces.{0}.op
  let : spaces.{0}.Quasicategory := spaces.quasicategory
  let : D.Quasicategory := quasicategory_op
  let : A.Quasicategory := (quasicategory_ulift_iff _).2 quasicategory_op
  let : B.Quasicategory := (quasicategory_ulift_iff _).2 quasicategory_op
  let : A.op.Quasicategory := quasicategory_op
  let : B.op.Quasicategory := quasicategory_op
  obtain ⟨H, _, hTarget, w, _⟩ := hR ((functionSpaceVertexEquiv _ _).symm F)
  let j := HigherToposTheory.j δ
  let q := CoveringSievePlus.comparisonIntervalMap δ
  let : Mono j := (comparisonFactor δ).hi
  have hj : categoricalEquivalences j :=
    categoricalEquivalences.of_postcomp _ _
      (categoricalEquivalence_of_rlp_monomorphisms (comparisonFactor δ).hp)
      ((comparisonFactor δ).fac.symm ▸ categoricalEquivalences_cylinderComparison δ)
  obtain ⟨G, hG, hKan⟩ := (show IsLeftKanExtensionAlong H from ⟨w⟩).exists_factorization_diagram
    q j hj (j_over δ)
  let y := (HigherToposTheory.t δ).app (op ⦋0⦌) b
  let K := CoveringSievePlus.canonicalComma δ b
  let σ : (Δ[0] : SSet.{1}) ⟶ B := SSet.const (siteVertex X)
  have hσ : (SSet.stdSimplex.opIso.{1} ⦋0⦌).inv ≫ SSet.opFunctor.map σ = SSet.const b := by
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_map_op, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const]
  let e := oppositeRelativeLinkIso (orbitIndexMap p) σ (Iso.refl _) (Category.id_comp _)
    (SSet.stdSimplex.opIso.{1} ⦋0⦌).symm hσ
  let f : K ⟶ (orbitRightKanIndex p X).op :=
    CoveringSievePlus.canonicalCommaToOriginal δ b ≫ e.inv ≫
      SSet.opFunctor.map (pullbackSymmetry _ _).hom
  have hEmpty (n : SimplexCategoryᵒᵖ) : IsEmpty (K.obj n) :=
    ⟨fun a ↦ (comma_isEmpty_of_isEmpty_points p X n).false (SSet.opObjEquiv (f.app n a))⟩
  have hK : Limits.IsInitial K :=
    Limits.IsInitial.ofUniqueHom
      (fun T ↦ { app := fun n ↦ TypeCat.ofHom (hEmpty n).elim
                 naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun a ↦ (hEmpty _).elim a })
      (fun T g ↦ by
        apply SSet.hom_ext
        intro n
        exact ConcreteCategory.hom_ext _ _ fun a ↦ (hEmpty _).elim a)
  have h₁ : HigherToposTheory.s δ ≫ 𝟙 _ = sourceZero δ ≫ zeroFiberInclusion q := by
    rw [Category.comp_id, sourceZero_inclusion]
  have h₂ : (SSet.const y : Δ[0] ⟶ _) ≫ 𝟙 _ = SSet.yonedaEquiv.symm y := by
    rw [Category.comp_id, SSet.yonedaEquiv_symm_zero]
  let m := linkPostcomp h₁ h₂
  let : (Δ[1] : SSet.{1}).Quasicategory := quasicategory_stdSimplex 1
  let : InnerFibration q := (innerFibration_iff_quasicategory_of_iso_nerve
    (stdSimplex.isoNerve.{1} 1) q).2 inferInstance
  let : (zeroFiber q).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd q zeroEndpoint)
  let : (relativeLink (zeroFiberInclusion q) (SSet.yonedaEquiv.symm y)).Quasicategory :=
    quasicategory_relativeLink _ _
  have hm := isCofinal_of_categoricalEquivalence m
    (categoricalEquivalences_linkPostcomp h₁ h₂ (categoricalEquivalences_sourceZero δ)
      (categoricalEquivalences.id_mem _))
  let K' := relativeLink (zeroFiberInclusion q) (SSet.yonedaEquiv.symm y)
  let c₀ : simplicialRightConeFunctor.obj K' ⟶ D := zeroFiberCone q G y
  let c : simplicialRightConeFunctor.obj K ⟶ D :=
    simplicialRightConeFunctor.map (m : K ⟶ K') ≫ c₀
  have hc : IsColimitDiagram c := isColimitDiagram_restrict_left hm (hKan y)
  have hApex : SSet.yonedaEquiv (simplicialJoinInr K _ ≫ c) =
      (LeftExtensionCylinder.targetIn δ ≫ H).app (op ⦋0⦌) b := by
    change SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c) = _
    have hpt : simplicialRightConePoint.app K ≫ simplicialRightConeFunctor.map (m : K ⟶ K') =
        simplicialRightConePoint.app K' :=
      (simplicialRightConePoint.naturality m).symm.trans (Category.id_comp _)
    dsimp only [c]
    rw [← Category.assoc, hpt]
    change SSet.yonedaEquiv (simplicialJoinInr _ _ ≫ zeroFiberCone q G y) = _
    rw [zeroFiberCone_inr, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    change ((LeftExtensionCylinder.targetIn δ ≫ j) ≫ G).app (op ⦋0⦌) b = _
    rw [Category.assoc, hG]
  have h := (isColimitDiagram_iff_isInitial_of_isInitial hK c).1 hc
  change LeanFormalizations.Quasicategories.IsInitial D
    (SSet.yonedaEquiv (simplicialJoinInr K _ ≫ c)) at h
  change LeftExtensionCylinder.targetIn δ ≫ H =
    SSet.opFunctor.map ((functionSpaceVertexEquiv B spaces.{0}).symm
      (R.app (op ⦋0⦌) ((functionSpaceVertexEquiv A spaces.{0})
        ((functionSpaceVertexEquiv A spaces.{0}).symm F)))) at hTarget
  rw [Equiv.apply_symm_apply] at hTarget
  rw [hApex, hTarget] at h
  exact (isFinal_iff_isInitial_op _).2 h

end EmptyAction

section SheafPreservation

open SSet.HomotopyCategory (homMk)
open OrdinarySieveComparison OrdinaryTruncatedPresheaves OrdinarySiteSheaves

set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

universe u

private theorem liftUp_naturality {A B : SSet.{u}} [A.Quasicategory] (f : A ⟶ B) :
    mapHomotopyCategory f ⋙ homotopyCategoryULiftUp.{u + 1} B =
      homotopyCategoryULiftUp.{u + 1} A ⋙ mapHomotopyCategory (SSet.uliftFunctor.{u + 1, u}.map f) := by
  refine CategoryTheory.Functor.ext (fun x ↦ ?_) (fun x y g ↦ ?_)
  · induction x using HomotopyCategory.rec
    rfl
  · induction x using HomotopyCategory.rec
    induction y using HomotopyCategory.rec
    obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom g
    simp only [Functor.comp_map, mapHomotopyCategory_map_homMk, homotopyCategoryULiftUp_map,
      eqToHom_refl, Category.id_comp, Category.comp_id]
    congr 1

private def homotopyYonedaPushforwardIso {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    (f : A ⟶ B) :
    homotopyYoneda A ⋙ mapHomotopyCategory (presheaves.pushforward f) ≅
      mapHomotopyCategory f ⋙ homotopyYoneda B := by
  let U := SSet.uliftFunctor.{u + 1, u}
  let L := presheaves.pushforward f
  let Y₀ := printedYonedaEmbedding A
  let Y₁ := printedYonedaEmbedding B
  let k := Classical.choice (presheaves.pushforward_printedYoneda_square (f := f)).nonempty_mapHomotopyCategory_iso
  have hComp {X Y Z : SSet.{u + 1}} (a : X ⟶ Y) (b : Y ⟶ Z) :
      mapHomotopyCategory (a ≫ b) = mapHomotopyCategory a ⋙ mapHomotopyCategory b :=
    congrArg Cat.Hom.toFunctor (hoFunctor.map_comp a b)
  calc
    homotopyYoneda A ⋙ mapHomotopyCategory L ≅
        homotopyCategoryULiftUp.{u + 1} A ⋙ mapHomotopyCategory (Y₀ ≫ L) := by
      rw [hComp]
      exact Functor.associator _ _ _
    _ ≅ homotopyCategoryULiftUp.{u + 1} A ⋙ mapHomotopyCategory (U.map f ≫ Y₁) :=
      Functor.isoWhiskerLeft _ k
    _ ≅ mapHomotopyCategory f ⋙ homotopyYoneda B := by
      rw [hComp, ← Functor.assoc, ← liftUp_naturality]
      exact Functor.associator _ _ _

/-- Restricted Hom commutes with restriction of the actual presheaf, naturally in the presheaf. -/
private def restrictedHomRestrictIso {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    (f : A ⟶ B) :
    mapHomotopyCategory (presheaves.restrict f) ⋙ restrictedHom A ≅
      restrictedHom B ⋙ (Functor.whiskeringLeft _ _ _).obj (mapHomotopyCategory f).op := by
  let L := mapHomotopyCategory (presheaves.pushforward f)
  let R := mapHomotopyCategory (presheaves.restrict f)
  let adj : L ⊣ R := Classical.choice (presheaves.printedPresheafFunctor_adjunction f).1.nonempty_adjunction
  let k := homotopyYonedaPushforwardIso f
  let e (P : (presheaves B).HomotopyCategory) (x : A.HomotopyCategoryᵒᵖ) :=
    (adj.homEquiv ((homotopyYoneda A).obj x.unop) P).symm.trans
      ((k.app x.unop).homCongr (Iso.refl P))
  refine NatIso.ofComponents (fun P ↦ NatIso.ofComponents (fun x ↦ (e P x).toIso) ?_) ?_
  · rename_i P
    intro x y g
    apply ConcreteCategory.hom_ext
    intro z
    change (e P y) ((homotopyYoneda A).map g.unop ≫ z) =
      (homotopyYoneda B).map ((mapHomotopyCategory f).map g.unop) ≫ e P x z
    dsimp [e, Iso.homCongr]
    rw [adj.homEquiv_naturality_left_symm]
    have h := k.inv.naturality g.unop
    change (homotopyYoneda B).map ((mapHomotopyCategory f).map g.unop) ≫ k.inv.app x.unop =
      k.inv.app y.unop ≫ L.map ((homotopyYoneda A).map g.unop) at h
    simp only [Category.comp_id, reassoc_of% h]
  · intro P Q g
    apply NatTrans.ext
    funext x
    apply ConcreteCategory.hom_ext
    intro z
    change (e Q x) (z ≫ R.map g) = e P x z ≫ g
    dsimp [e, Iso.homCongr]
    rw [adj.homEquiv_naturality_right_symm]
    simp

private def sievePushIso {C D : Type} [SmallCategory C] [SmallCategory D]
    (F : C ⥤ D) [F.Full] [F.Faithful] {x : C} (S : Sieve x) :
    S.functor ≅ F.op ⋙ (S.functorPushforward F).functor :=
  NatIso.ofComponents (fun _ ↦
    ((Functor.FullyFaithful.ofFullyFaithful F).homEquiv.subtypeEquiv
      (fun f ↦ (Sieve.mem_functorPushforward_iff_of_full_of_faithful F S f).symm)).toIso)
    fun f ↦ by
      apply ConcreteCategory.hom_ext
      intro a
      exact Subtype.ext (F.map_comp f.unop a.val)

private def yonedaPushIso {C D : Type} [SmallCategory C] [SmallCategory D]
    (F : C ⥤ D) [F.Full] [F.Faithful] (x : C) :
    yoneda.obj x ≅ F.op ⋙ yoneda.obj (F.obj x) :=
  NatIso.ofComponents (fun _ ↦ (Functor.FullyFaithful.ofFullyFaithful F).homEquiv.toIso)
    fun f ↦ by
      apply ConcreteCategory.hom_ext
      intro a
      exact (F.map_comp f.unop a)

private theorem sievePushIso_comm {C D : Type} [SmallCategory C] [SmallCategory D]
    (F : C ⥤ D) [F.Full] [F.Faithful] {x : C} (S : Sieve x) :
    S.functorInclusion ≫ (yonedaPushIso F x).hom =
      (sievePushIso F S).hom ≫ Functor.whiskerLeft F.op
        (S.functorPushforward F).functorInclusion := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro a
  rfl

variable (p : ℕ) [Fact p.Prime]

private abbrev A := nerve (WielandObj p)
private abbrev B := nerve (FiniteSite p)
private abbrev orbitNerveInclusion := nerveMap (orbitInclusion p)
private abbrev H := mapHomotopyCategory (orbitNerveInclusion p)
private abbrev EA := OrdinarySiteSheaves.nerveOrdinaryEquivalence (WielandObj p)
private abbrev EB := OrdinarySiteSheaves.nerveOrdinaryEquivalence (FiniteSite p)

private theorem counit_naturality :
    H p ⋙ (EB p).functor = (EA p).functor ⋙ orbitInclusion p := by
  unfold H EA EB orbitNerveInclusion
  exact congrArg Cat.Hom.toFunctor (nerveAdjunction.counit.naturality (orbitInclusion p).toCatHom)

private theorem covering_pushforward {c : (B p) _⦋0⦌} (S : Sieve (HomotopyCategory.mk c))
    (hS : sieveEquivObjectSieve c S ∈ (finiteInfinityTopology p).sieves c) :
    S.functorPushforward (EB p).functor ∈ finiteTopology p _ := by
  have hJ : S ∈ (OrdinarySiteSheaves.ordinaryTopologyOnHomotopy _ (finiteTopology p)) _ :=
    (OrdinarySiteSheaves.mem_cover_iff _ _ _ _).1 hS
  rw [Sieve.functorPushforward_functor S (EB p)]
  exact hJ

private abbrev wh (f : (A p).HomotopyCategory ⥤ FiniteSite p) :
    ((FiniteSite p)ᵒᵖ ⥤ Type 1) ⥤ ((A p).HomotopyCategoryᵒᵖ ⥤ Type 1) :=
  (Functor.whiskeringLeft _ _ _).obj f.op

private abbrev liftOrbitPresheaf :=
  ((Functor.whiskeringRight (WielandObj p)ᵒᵖ (Type 0) (Type 1)).obj uliftFunctor.{1,0}) ⋙
    (Functor.whiskeringLeft _ _ _).obj (EA p).functor.op

private def liftOrbitComparison :
    ((Functor.whiskeringRight (FiniteSite p)ᵒᵖ (Type 0) (Type 1)).obj uliftFunctor.{1,0}) ⋙
      (wh p (H p ⋙ (EB p).functor)) ≅
    ((Functor.whiskeringRight (FiniteSite p)ᵒᵖ (Type 0) (Type 1)).obj uliftFunctor.{1,0}) ⋙
      (wh p ((EA p).functor ⋙ orbitInclusion p)) :=
  Functor.isoWhiskerLeft _ (eqToIso (congrArg (wh p) (counit_naturality p)))

private def pushedSieveOrbitIso {c : (B p) _⦋0⦌}
    (S : Sieve (HomotopyCategory.mk c)) :
    (H p).op ⋙ (S.functor ⋙ uliftFunctor.{1,0}) ≅
      (liftOrbitPresheaf p).obj (restrictedSieve p (S.functorPushforward (EB p).functor)) := by
  let e := Functor.isoWhiskerLeft (H p).op (Functor.isoWhiskerRight
    (sievePushIso (EB p).functor S) uliftFunctor.{1,0})
  exact e ≪≫ (liftOrbitComparison p).app (S.functorPushforward (EB p).functor).functor

private def pushedYonedaOrbitIso (c : (B p) _⦋0⦌) :
    (H p).op ⋙ (yoneda.obj (HomotopyCategory.mk c) ⋙ uliftFunctor.{1,0}) ≅
      (liftOrbitPresheaf p).obj ((orbitInclusion p).op ⋙ yoneda.obj ((EB p).functor.obj (HomotopyCategory.mk c))) := by
  let e := Functor.isoWhiskerLeft (H p).op (Functor.isoWhiskerRight
    (yonedaPushIso (EB p).functor (HomotopyCategory.mk c)) uliftFunctor.{1,0})
  exact e ≪≫ (liftOrbitComparison p).app (yoneda.obj ((EB p).functor.obj (HomotopyCategory.mk c)))

private theorem pushedOrbitIso_comm {c : (B p) _⦋0⦌} (S : Sieve (HomotopyCategory.mk c)) :
    Functor.whiskerLeft (H p).op (Functor.whiskerRight S.functorInclusion uliftFunctor.{1,0}) ≫
      (pushedYonedaOrbitIso p c).hom =
    (pushedSieveOrbitIso p S).hom ≫ (liftOrbitPresheaf p).map
      (Functor.whiskerLeft (orbitInclusion p).op (S.functorPushforward (EB p).functor).functorInclusion) := by
  unfold pushedSieveOrbitIso pushedYonedaOrbitIso
  simp only [Iso.trans_hom, ← Category.assoc, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, ← Functor.whiskerLeft_comp, ← Functor.whiskerRight_comp,
    sievePushIso_comm]
  let S' := S.functorPushforward (EB p).functor
  let inc := S'.functorInclusion
  have h := (liftOrbitComparison p).hom.naturality inc
  change (H p).op.whiskerLeft (Functor.whiskerRight ((EB p).functor.op.whiskerLeft inc)
      uliftFunctor.{1,0}) ≫ ((liftOrbitComparison p).app (yoneda.obj _)).hom =
    ((liftOrbitComparison p).app S'.functor).hom ≫ (liftOrbitPresheaf p).map
      ((orbitInclusion p).op.whiskerLeft inc) at h
  simp only [Functor.whiskerRight_comp, Functor.whiskerLeft_comp, Category.assoc]
  rw [h]

private abbrev orbitComponentPresheaf (F : (presheaves (A p)) _⦋0⦌)
    (ht : IsTruncatedObject 0 F) : (WielandObj p)ᵒᵖ ⥤ Type :=
  (EA p).inverse.op ⋙ (ordinaryPresheaf (WielandObj p)).obj ⟨HomotopyCategory.mk F, ht⟩

private theorem orbitComponentPresheaf_isSheaf (F : (presheaves (A p)) _⦋0⦌)
    (ht : IsTruncatedObject 0 F)
    (hF : GrothendieckSiteSheaves.IsSheaf (wielandInfinityTopology p) F) :
    Presheaf.IsSheaf (wielandTopology p) (orbitComponentPresheaf p F ht) := by
  let I := WielandObj p
  let J := OrdinarySiteSheaves.ordinaryTopologyOnHomotopy I (wielandTopology p)
  let E := EA p
  let P := (ordinaryPresheaf I).obj ⟨HomotopyCategory.mk F, ht⟩
  have h : Presheaf.IsSheaf J P :=
    (OrdinarySiteSheaves.isLocal_iff_ordinarySheaf I J ht).1 hF
  have hJ : J = E.functor.inducedTopology (wielandTopology p) :=
    transportedTopology_eq_induced E (wielandTopology p)
  let : E.inverse.IsDenseSubsite (wielandTopology p) J := by
    rw [hJ]
    exact inferInstanceAs (E.symm.functor.IsDenseSubsite _ (E.symm.inverse.inducedTopology _))
  exact E.inverse.op_comp_isSheaf_of_isSheaf (wielandTopology p) J P h

private def orbitComponentPresheafIso (F : (presheaves (A p)) _⦋0⦌)
    (ht : IsTruncatedObject 0 F) :
    (restrictedHom (A p)).obj (HomotopyCategory.mk F) ≅
      (liftOrbitPresheaf p).obj (orbitComponentPresheaf p F ht) := by
  let E := EA p
  let P := (ordinaryPresheaf (WielandObj p)).obj ⟨HomotopyCategory.mk F, ht⟩
  let u : 𝟭 _ ≅ E.functor.op ⋙ E.inverse.op := (NatIso.op E.unitIso).symm
  exact objectComparison (WielandObj p) ⟨HomotopyCategory.mk F, ht⟩ ≪≫
    (Functor.leftUnitor (P ⋙ uliftFunctor.{1,0})).symm ≪≫
    Functor.isoWhiskerRight u (P ⋙ uliftFunctor.{1,0})

private theorem bijective_precomp_target_iso {C : Type*} [Category C]
    {a b x y : C} (m : a ⟶ b) (e : x ≅ y) :
    Function.Bijective (fun g : b ⟶ x ↦ m ≫ g) ↔
      Function.Bijective (fun g : b ⟶ y ↦ m ≫ g) := by
  have h : (e.homToEquiv (Z := a)) ∘ (fun g : b ⟶ x ↦ m ≫ g) =
      (fun g : b ⟶ y ↦ m ≫ g) ∘ e.homToEquiv (Z := b) := by
    funext g
    exact Category.assoc _ _ _
  rw [← (e.homToEquiv (Z := a)).bijective.of_comp_iff', h,
    (e.homToEquiv (Z := b)).bijective.of_comp_iff]

private theorem restrictedHom_precomp_iff (I : Type) [SmallCategory I]
    {a b z : (presheaves (nerve I)) _⦋0⦌}
    (ha : IsTruncatedObject 0 a) (hb : IsTruncatedObject 0 b) (hz : IsTruncatedObject 0 z)
    (m : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b) :
    Function.Bijective (fun (g : HomotopyCategory.mk b ⟶ HomotopyCategory.mk z) ↦ m ≫ g) ↔
      Function.Bijective (fun (g : (restrictedHom (nerve I)).obj (HomotopyCategory.mk b) ⟶
          (restrictedHom (nerve I)).obj (HomotopyCategory.mk z)) ↦ (restrictedHom (nerve I)).map m ≫ g) := by
  let Q := truncatedObjectProperty 0 (presheaves (nerve I))
  let a₀ : Q.FullSubcategory := ⟨HomotopyCategory.mk a, ha⟩
  let b₀ : Q.FullSubcategory := ⟨HomotopyCategory.mk b, hb⟩
  let z₀ : Q.FullSubcategory := ⟨HomotopyCategory.mk z, hz⟩
  let m₀ : a₀ ⟶ b₀ := ObjectProperty.homMk m
  exact (OrdinarySiteSheaves.bijective_precomp_iff_of_fullyFaithful
    Q.fullyFaithfulι m₀ z₀).symm.trans
    (OrdinarySiteSheaves.bijective_precomp_iff_of_fullyFaithful (restrictedHomFullyFaithful I) m₀ z₀)

private theorem restrictedSieveComparison {c : (B p) _⦋0⦌} {U : (presheaves (B p)) _⦋0⦌}
    (m : Edge U (printedYonedaVertex c)) (S : Sieve (HomotopyCategory.mk c))
    (hm : IsMonomorphism m)
    (hC : SiteSheaves.CorrespondsToSieve (sieveEquivObjectSieve c S)
      (SSet.yonedaEquiv.symm m.edge)) :
    let e := m.map (orbitRestriction p)
    let S' := S.functorPushforward (EB p).functor
    let L := liftOrbitPresheaf p
    let O := restrictedHom (A p)
    ∃ i₀ : O.obj (HomotopyCategory.mk ((orbitRestriction p).app (op ⦋0⦌) U)) ≅
      L.obj (restrictedSieve p S'),
      ∃ i₁ : O.obj (HomotopyCategory.mk
          ((orbitRestriction p).app (op ⦋0⦌) (printedYonedaVertex c))) ≅ L.obj
        ((orbitInclusion p).op ⋙ yoneda.obj ((EB p).functor.obj (HomotopyCategory.mk c))),
        O.map (homMk e) ≫ i₁.hom =
          i₀.hom ≫ L.map (Functor.whiskerLeft (orbitInclusion p).op S'.functorInclusion) := by
  dsimp only
  let ρ := orbitRestriction p
  let Hρ := mapHomotopyCategory ρ
  let e := m.map ρ
  let S' := S.functorPushforward (EB p).functor
  let inc := Functor.whiskerLeft (orbitInclusion p).op S'.functorInclusion
  let L := liftOrbitPresheaf p
  let O := restrictedHom (A p)
  let OB := restrictedHom (B p)
  let β := restrictedHomRestrictIso (orbitNerveInclusion p)
  let α₀ := sieveIso m S hC hm
  let α₁ := representableIso (B p) (HomotopyCategory.mk c)
  let W := (Functor.whiskeringLeft _ _ (Type 1)).obj (H p).op
  let i₀ : O.obj (HomotopyCategory.mk (ρ.app (op ⦋0⦌) U)) ≅ L.obj (restrictedSieve p S') :=
    β.app (HomotopyCategory.mk U) ≪≫ W.mapIso α₀ ≪≫ pushedSieveOrbitIso p S
  let i₁ : O.obj (HomotopyCategory.mk (ρ.app (op ⦋0⦌) (printedYonedaVertex c))) ≅
      L.obj ((orbitInclusion p).op ⋙ yoneda.obj ((EB p).functor.obj (HomotopyCategory.mk c))) :=
    β.app (HomotopyCategory.mk (printedYonedaVertex c)) ≪≫ W.mapIso α₁ ≪≫ pushedYonedaOrbitIso p c
  refine ⟨i₀, i₁, ?_⟩
  have hβ := β.hom.naturality (homMk m)
  change O.map (Hρ.map (homMk m)) ≫ (β.app (HomotopyCategory.mk (printedYonedaVertex c))).hom =
    (β.app (HomotopyCategory.mk U)).hom ≫ W.map (OB.map (homMk m)) at hβ
  rw [mapHomotopyCategory_map_homMk] at hβ
  have hα := congrArg W.map (sieveIso_commutes m S hC hm)
  simp only [Functor.map_comp] at hα
  simp only [i₀, i₁, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  rw [reassoc_of% hβ, reassoc_of% hα]
  have hs : W.map (Functor.whiskerRight S.functorInclusion uliftFunctor.{1,0}) ≫
      (pushedYonedaOrbitIso p c).hom =
      (pushedSieveOrbitIso p S).hom ≫ L.map inc :=
    pushedOrbitIso_comm p S
  exact congrArg (fun k ↦ (β.app (HomotopyCategory.mk U)).hom ≫ W.map α₀.hom ≫ k) hs

private theorem restrictedLocalityOfTruncated (F : (presheaves (A p)) _⦋0⦌)
    (ht : IsTruncatedObject 0 F)
    (hF : GrothendieckSiteSheaves.IsSheaf (wielandInfinityTopology p) F)
    (w : (Δ[1] : SSet.{1}) ⟶ presheaves (B p))
    (hw : w ∈ SiteSheaves.coveringSubobjectMaps (finiteInfinityTopology p)) :
    IsIso (LocalEquivalences.nativePrecomposition F (w ≫ orbitRestriction p)) := by
  obtain ⟨hm₀, c, T, hCover, hCorr⟩ := hw
  let S := (sieveEquivObjectSieve c).symm T
  have hS : sieveEquivObjectSieve c S = T := OrderIso.apply_symm_apply _ _
  let m : Edge (edgeVertex w 0) (printedYonedaVertex c) := (edgeOfMap w).ofEq rfl hCorr.1
  have hm : IsMonomorphism m := (OrdinarySiteSheaves.isMonomorphism_iff_of_edge_eq
    (e := edgeOfMap w) (e' := m) rfl).1 hm₀
  have hM : SSet.yonedaEquiv.symm m.edge = w := Equiv.symm_apply_apply _ _
  have hC : SiteSheaves.CorrespondsToSieve (sieveEquivObjectSieve c S)
      (SSet.yonedaEquiv.symm m.edge) := by
    rw [hS, hM]
    exact hCorr
  let ρ := orbitRestriction p
  let e := m.map ρ
  rw [LocalEquivalences.isIso_nativePrecomposition_iff_representedEdge]
  have he : SSet.yonedaEquiv.symm e.edge = w ≫ ρ := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
    rfl
  rw [← he]
  apply (LocalEquivalences.isEquivalenceEdge_representedEdge_iff_bijective e ht).2
  have trMap (a₀ : (presheaves (B p)) _⦋0⦌) (ha₀ : IsTruncatedObject 0 a₀) :
      IsTruncatedObject 0 (ρ.app (op ⦋0⦌) a₀) :=
    (HomotopyCategorySheaves.isLeftExact_restrict (orbitNerveInclusion p)).isTruncatedObject_map
      (fun _ hK d ↦ presheaves.finiteLimits_functorSpace _ hK d) 0 ha₀
  apply (restrictedHom_precomp_iff (WielandObj p)
    (trMap _ (OrdinarySiteSheaves.isTruncatedObject_sieve_source _ hm))
    (trMap _ (isTruncatedObject_printedYonedaVertex_nerve _ _)) ht (homMk e)).2
  apply (bijective_precomp_target_iso _ (orbitComponentPresheafIso p F ht)).2
  let S' := S.functorPushforward (EB p).functor
  let inc := Functor.whiskerLeft (orbitInclusion p).op S'.functorInclusion
  obtain ⟨i₀, i₁, hComm⟩ := restrictedSieveComparison p m S hm hC
  apply (OrdinarySiteSheaves.bijective_precomp_iff_of_comm _ _ i₀ i₁ hComm _).2
  let ff : (liftOrbitPresheaf p).FullyFaithful := ((fullyFaithfulULiftFunctor.{1,0}).whiskeringRight _).comp
    (Functor.FullyFaithful.ofFullyFaithful ((Functor.whiskeringLeft _ _ _).obj (EA p).functor.op))
  apply (OrdinarySiteSheaves.bijective_precomp_iff_of_fullyFaithful ff inc _).1
  exact bijective_precomp_restrictedCover p S' (covering_pushforward p S (hS.symm ▸ hCover))
    _ (orbitComponentPresheaf_isSheaf p F ht hF)

/-- The actual right adjoint of the original orbit restriction preserves space-valued sheaves. -/
theorem rightExtensionPreservesSheaves (p : ℕ) [Fact p.Prime]
    {R : presheaves (nerve (WielandObj p)) ⟶ presheaves (nerve (FiniteSite p))}
    (hR : IsQuasicategoryLeftAdjoint (orbitRestriction p) R) :
    RightExtensionPreservesSheaves p R := by
  let J := wielandInfinityTopology p
  let D : SSet.{1} := SiteSheaves.sheavesOnSite J
  let i : D ⟶ presheaves (A p) := (SiteSheaves.sheavesOnSite J).ι
  have hJ := NisnevichSmallSite.isSheafTopos_of_infinityGrothendieckTopology J
  let : D.Quasicategory := GrothendieckSiteSheaves.quasicategory_sheavesOnSite J
  have hFin : AdmitsFiniteColimits D.op := hJ.isInfinityTopos.admitsFiniteColimits_op
  have hi : IsGeometricPushforward i := hJ.isGeometricMorphism_ι
  obtain ⟨a, ha, hLex⟩ := hJ.isGeometricMorphism_ι
  have adj : IsQuasicategoryLeftAdjoint (orbitRestriction p ≫ a) (i ≫ R) :=
    isQuasicategoryLeftAdjoint_comp _ _ _ _ hR ha
  have hLeft := (HomotopyCategorySheaves.isLeftExact_restrict (orbitNerveInclusion p)).comp hLex
  let W := SiteSheaves.coveringSubobjectMaps (finiteInfinityTopology p)
  have htr : ∀ w ∈ W, ∀ j : Fin 2, IsTruncatedObject 0 (edgeVertex w j) := by
    intro w hw j
    simpa using GrothendieckSiteSheaves.coveringSubobjectMaps_truncated_endpoints
      (by decide : (0 : ℤ) ≤ 1) (isNCategory_one_nerve (FiniteSite p))
      (finiteInfinityTopology p) w hw j
  have hLocal := (adj.forall_isLocal_iff_truncated_isLocal hLeft
    (GrothendieckSiteSheaves.admitsFiniteColimits_op_presheaves _) hFin 0 W htr).2
    (fun d hd ↦ (LocalEquivalences.isLocal_iff_nativePrecomposition _ _).2 fun w hw ↦ by
      let F := i.app (op ⦋0⦌) d
      have hF : GrothendieckSiteSheaves.IsSheaf J F :=
        (GrothendieckSiteSheaves.mem_sheavesOnSite_iff_isSheaf _ _).1 d.property
      have hTF := hi.isTruncatedObject_map hFin 0 d hd
      exact (nativePrecomposition_rightExtension_iff p hR F w).2
        (restrictedLocalityOfTruncated p F hTF hF w hw))
  intro F hF
  exact (GrothendieckSiteSheaves.mem_sheavesOnSite_iff_isSheaf _ _).2 (hLocal ⟨F, hF⟩)

/-- The right adjoint returned by the mounted existence theorem preserves sheaves
and retains its native pointwise right Kan property. -/
theorem exists_orbitRightExtensionPreservingSheaves :
    ∃ R : presheaves (nerve (WielandObj p)) ⟶ presheaves (nerve (FiniteSite p)),
      IsQuasicategoryLeftAdjoint (orbitRestriction p) R ∧
      CoveringSievePlus.IsPointwiseRightExtensionFunctor
        ((SSet.uliftFunctor.{1,0}).map (SSet.opFunctor.map (nerveMap (orbitInclusion p)))) R ∧
      RightExtensionPreservesSheaves p R := by
  obtain ⟨R, adj, pointwise⟩ :=
    HomotopyCategorySheaves.exists_restrict_rightAdjoint (nerveMap (orbitInclusion p))
  exact ⟨R, adj, pointwise, rightExtensionPreservesSheaves p adj⟩

section OrbitRestriction

variable (p : ℕ) [Fact p.Prime]

private local instance orbitHomotopyFaithful : (H p).Faithful :=
  Functor.Faithful.of_comp_eq (counit_naturality p)

private local instance orbitHomotopyFull : (H p).Full :=
  Functor.Full.of_comp_faithful_iso (eqToIso (counit_naturality p))

private theorem orbit_covering_pushforward {c : (A p) _⦋0⦌}
    (S : Sieve (HomotopyCategory.mk c))
    (hS : sieveEquivObjectSieve c S ∈ (wielandInfinityTopology p).sieves c) :
    sieveEquivObjectSieve ((orbitNerveInclusion p).app (op ⦋0⦌) c)
      (S.functorPushforward (H p)) ∈
        (finiteInfinityTopology p).sieves ((orbitNerveInclusion p).app (op ⦋0⦌) c) := by
  have h : (S.functorPushforward (H p)).functorPushforward (EB p).functor ∈ finiteTopology p _ := by
    rw [← Sieve.functorPushforward_comp]
    let Covers (f : (A p).HomotopyCategory ⥤ FiniteSite p) :=
      S.functorPushforward f ∈ finiteTopology p (f.obj (HomotopyCategory.mk c))
    change Covers (H p ⋙ (EB p).functor)
    rw [counit_naturality]
    change S.functorPushforward ((EA p).functor ⋙ orbitInclusion p) ∈ finiteTopology p _
    rw [Sieve.functorPushforward_comp]
    apply (orbit_pushforward_cover_iff p _).2
    rw [Sieve.functorPushforward_functor S (EA p)]
    exact (OrdinarySiteSheaves.mem_cover_iff _ _ _ _).1 hS
  rw [Sieve.functorPushforward_functor _ (EB p)] at h
  exact (OrdinarySiteSheaves.mem_cover_iff _ _ _ _).2 h

private theorem orbitSieveArrowComparison {c : (A p) _⦋0⦌}
    {U : (presheaves (A p)) _⦋0⦌} (m : Edge U (printedYonedaVertex c))
    (S : Sieve (HomotopyCategory.mk c)) (hm : IsMonomorphism m)
    (hC : SiteSheaves.CorrespondsToSieve (sieveEquivObjectSieve c S)
      (SSet.yonedaEquiv.symm m.edge))
    {V : (presheaves (B p)) _⦋0⦌}
    (n : Edge V (printedYonedaVertex ((orbitNerveInclusion p).app (op ⦋0⦌) c)))
    (hn : IsMonomorphism n)
    (hD : SiteSheaves.CorrespondsToSieve
      (sieveEquivObjectSieve ((orbitNerveInclusion p).app (op ⦋0⦌) c) (S.functorPushforward (H p)))
      (SSet.yonedaEquiv.symm n.edge)) :
    let e := n.map (orbitRestriction p)
    ∃ i : HomotopyCategory.mk U ≅ HomotopyCategory.mk ((orbitRestriction p).app (op ⦋0⦌) V),
      ∃ j : HomotopyCategory.mk (printedYonedaVertex c) ≅ HomotopyCategory.mk
          ((orbitRestriction p).app (op ⦋0⦌) (printedYonedaVertex
            ((orbitNerveInclusion p).app (op ⦋0⦌) c))),
        homMk m ≫ j.hom = i.hom ≫ homMk e := by
  dsimp only
  let ρ := orbitRestriction p
  let e := n.map ρ
  let T := S.functorPushforward (H p)
  let O := restrictedHom (A p)
  let W := (Functor.whiskeringLeft _ _ (Type 1)).obj (H p).op
  let β := restrictedHomRestrictIso (orbitNerveInclusion p)
  let i₀ := sieveIso m S hC hm
  let i₁ := representableIso (A p) (HomotopyCategory.mk c)
  let j₀ := β.app (HomotopyCategory.mk V) ≪≫ W.mapIso (sieveIso n T hD hn)
  let j₁ := β.app (HomotopyCategory.mk (printedYonedaVertex
    ((orbitNerveInclusion p).app (op ⦋0⦌) c))) ≪≫
      W.mapIso (representableIso (B p) ((H p).obj (HomotopyCategory.mk c)))
  let k₀ := Functor.isoWhiskerRight (sievePushIso (H p) S) uliftFunctor.{1,0}
  let k₁ := Functor.isoWhiskerRight (yonedaPushIso (H p) (HomotopyCategory.mk c))
    uliftFunctor.{1,0}
  let I := i₀ ≪≫ k₀ ≪≫ j₀.symm
  let J := i₁ ≪≫ k₁ ≪≫ j₁.symm
  have h₁ := sieveIso_commutes m S hC hm
  have h₂ := congrArg (Functor.whiskerRight · CategoryTheory.uliftFunctor.{1,0})
    (sievePushIso_comm (H p) S)
  have h₃ := congrArg W.map (sieveIso_commutes n T hD hn)
  have hβ := β.hom.naturality (homMk n)
  change O.map ((mapHomotopyCategory ρ).map (homMk n)) ≫
      (β.app _).hom = (β.app (HomotopyCategory.mk V)).hom ≫
        W.map ((restrictedHom (B p)).map (homMk n)) at hβ
  rw [mapHomotopyCategory_map_homMk] at hβ
  have rightComm : O.map (homMk e) ≫ j₁.hom = j₀.hom ≫
      W.map (Functor.whiskerRight T.functorInclusion uliftFunctor.{1,0}) := by
    simp only [j₀, j₁, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
    rw [reassoc_of% hβ]
    simp only [Functor.map_comp] at h₃
    exact congrArg ((β.app (HomotopyCategory.mk V)).hom ≫ ·) h₃
  have hJ : O.map (homMk m) ≫ J.hom = I.hom ≫ O.map (homMk e) := by
    apply (cancel_mono j₁.hom).1
    simp only [I, J, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, rightComm, Iso.inv_hom_id_assoc]
    have leftComm : O.map (homMk m) ≫ i₁.hom = i₀.hom ≫
        Functor.whiskerRight S.functorInclusion CategoryTheory.uliftFunctor.{1,0} := h₁
    rw [reassoc_of% leftComm]
    simp only [Functor.whiskerRight_comp] at h₂
    simp only [k₁, k₀, Functor.isoWhiskerRight_hom]
    exact congrArg (i₀.hom ≫ ·) h₂
  have hTr (x : (presheaves (B p)) _⦋0⦌) (hx : IsTruncatedObject 0 x) :
      IsTruncatedObject 0 (ρ.app (op ⦋0⦌) x) :=
    (HomotopyCategorySheaves.isLeftExact_restrict (orbitNerveInclusion p)).isTruncatedObject_map
      (fun _ hK d ↦ presheaves.finiteLimits_functorSpace _ hK d) 0 hx
  let Q := truncatedObjectProperty 0 (presheaves (A p))
  let a : Q.FullSubcategory := ⟨HomotopyCategory.mk U, OrdinarySiteSheaves.isTruncatedObject_sieve_source _ hm⟩
  let b : Q.FullSubcategory := ⟨HomotopyCategory.mk (printedYonedaVertex c),
    isTruncatedObject_printedYonedaVertex_nerve _ _⟩
  let a' : Q.FullSubcategory := ⟨HomotopyCategory.mk (ρ.app (op ⦋0⦌) V),
    hTr _ (OrdinarySiteSheaves.isTruncatedObject_sieve_source _ hn)⟩
  let d := (orbitNerveInclusion p).app (op ⦋0⦌) c
  let b' : Q.FullSubcategory := ⟨HomotopyCategory.mk (ρ.app (op ⦋0⦌) (printedYonedaVertex d)),
    hTr _ (isTruncatedObject_printedYonedaVertex_nerve _ d)⟩
  let ff : (Q.ι ⋙ O).FullyFaithful := restrictedHomFullyFaithful (WielandObj p)
  let i := ff.preimageIso (X := a) (Y := a') I
  let j := ff.preimageIso (X := b) (Y := b') J
  refine ⟨Q.ι.mapIso i, Q.ι.mapIso j, ?_⟩
  have hh : (ObjectProperty.homMk (homMk m) : a ⟶ b) ≫ j.hom =
      i.hom ≫ (ObjectProperty.homMk (homMk e) : a' ⟶ b') := by
    apply ff.map_injective
    rw [Functor.map_comp, Functor.map_comp]
    change O.map (homMk m) ≫ (Q.ι ⋙ O).map (ff.preimage (X := b) (Y := b') J.hom) =
      (Q.ι ⋙ O).map (ff.preimage (X := a) (Y := a') I.hom) ≫ O.map (homMk e)
    rw [ff.map_preimage, ff.map_preimage]
    exact hJ
  exact congrArg Q.ι.map hh

/-- Each native orbit-site covering map is isomorphic, on restriction, to the
native covering map of the finite sieve it generates. This identifies the
locality tests for the same space-valued orbit presheaf. -/
theorem exists_finiteCover_matching_orbitCover
    (w : (Δ[1] : SSet.{1}) ⟶ presheaves (nerve (WielandObj p)))
    (hw : w ∈ SiteSheaves.coveringSubobjectMaps (wielandInfinityTopology p)) :
    ∃ v ∈ SiteSheaves.coveringSubobjectMaps (finiteInfinityTopology p),
      ∀ F : (presheaves (nerve (WielandObj p))) _⦋0⦌,
        IsIso (LocalEquivalences.nativePrecomposition F w) ↔
          IsIso (LocalEquivalences.nativePrecomposition F (v ≫ orbitRestriction p)) := by
  obtain ⟨hm₀, c, T, hCover, hCorr⟩ := hw
  let S := (sieveEquivObjectSieve c).symm T
  have hS : sieveEquivObjectSieve c S = T := OrderIso.apply_symm_apply _ _
  let m : Edge (edgeVertex w 0) (printedYonedaVertex c) := (edgeOfMap w).ofEq rfl hCorr.1
  have hm : IsMonomorphism m := (OrdinarySiteSheaves.isMonomorphism_iff_of_edge_eq
    (e := edgeOfMap w) (e' := m) rfl).1 hm₀
  have hM : SSet.yonedaEquiv.symm m.edge = w := Equiv.symm_apply_apply _ _
  have hC : SiteSheaves.CorrespondsToSieve (sieveEquivObjectSieve c S)
      (SSet.yonedaEquiv.symm m.edge) := by
    rw [hS, hM]
    exact hCorr
  let d := (orbitNerveInclusion p).app (op ⦋0⦌) c
  let P := sieveEquivObjectSieve d (S.functorPushforward (H p))
  let v := monoOfSieve P
  have hv := correspondsToSieve_monoOfSieve P
  have hvMono := isMonomorphism_monoOfSieve P
  let n : Edge (edgeVertex v 0) (printedYonedaVertex d) := (edgeOfMap v).ofEq rfl hv.1
  have hn : IsMonomorphism n := (OrdinarySiteSheaves.isMonomorphism_iff_of_edge_eq
    (e := Edge.mk' (SSet.yonedaEquiv v)) (e' := n) rfl).1 hvMono
  have hN : SSet.yonedaEquiv.symm n.edge = v := Equiv.symm_apply_apply _ _
  have hD : SiteSheaves.CorrespondsToSieve P (SSet.yonedaEquiv.symm n.edge) := by
    rw [hN]
    exact hv
  have hvMono' : IsMonomorphism (edgeOfMap v) :=
    (OrdinarySiteSheaves.isMonomorphism_iff_of_edge_eq
      (e := Edge.mk' (SSet.yonedaEquiv v)) (e' := edgeOfMap v) rfl).1 hvMono
  refine ⟨v, ⟨hvMono', d, P, orbit_covering_pushforward p S (hS.symm ▸ hCover), hv⟩, fun F ↦ ?_⟩
  obtain ⟨i, j, h⟩ := orbitSieveArrowComparison p m S hm hC n hn hD
  have he : SSet.yonedaEquiv.symm (n.map (orbitRestriction p)).edge = v ≫ orbitRestriction p := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
    rfl
  rw [← hM, ← he, LocalEquivalences.isIso_nativePrecomposition_iff_representedEdge,
    LocalEquivalences.isIso_nativePrecomposition_iff_representedEdge]
  exact LocalEquivalences.representedEdge_iff_of_arrowIso F i j h

end OrbitRestriction

end SheafPreservation

end

end HigherToposTheory.WielandProfiniteSite.SieveComponents
