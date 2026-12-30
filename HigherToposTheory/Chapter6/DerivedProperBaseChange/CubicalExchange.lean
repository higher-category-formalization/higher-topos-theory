module

import all HigherToposTheory.Chapter6.DerivedProperBaseChange.KInjectiveDirectImage
import all HigherToposTheory.Chapter6.DerivedProperBaseChange.KInjectiveProduct
import all HigherToposTheory.Chapter6.DerivedProperBaseChange.TailColimit
import all HigherToposTheory.Chapter6.DerivedProperBaseChange.StalkSections
import all HigherToposTheory.Chapter6.DerivedProperBaseChange.CubicalSectionProvider
import all HigherToposTheory.Chapter6.DerivedProperBaseChangeCubicalCohomology
import all HigherToposTheory.Chapter6.DerivedProperBaseChangeCubicalGeometry
import all HigherToposTheory.Chapter6.HypercompleteProperBaseChangeStageSheaves
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Homology.Functor
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.Limits

/-!
# The cubical consumer for the unbounded proper base-change exchange

The original Hilbert-cube construction for HTT Remark 6.5.4.3 (printed pp. 682–683), using the
positive-dimensional cube construction in the paper witness on Hub #4003.
The cubical geometry and coefficient are imported from the sibling candidate
`1be8910f67acd937fd3c0c5b6f8a1bf4584ecfc2`. The product, stalk and integer-tail
calculations use the actual section and stalk functors.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Opposite
open TopologicalSpace Topology HigherToposTheory HigherToposTheory.DerivedProperBaseChange
open HigherToposTheory.DerivedProperBaseChange.KInjectiveDirectImage

namespace HigherToposTheory.DerivedProperBaseChange.CubicalExchange

noncomputable section

attribute [local instance] HasDerivedCategory.standard

abbrev Total := TopCat.of TotalSpaceU.{0}
abbrev Base := TopCat.of IntervalU.{0}
abbrev Fibre := TopCat.of HilbertCubeU.{0}
abbrev Point := TopCat.of PointU.{0}

abbrev projection : Total ⟶ Base := TopCat.ofHom properBaseChangeProj
abbrev zeroInclusion : Point ⟶ Base := TopCat.ofHom properBaseChangeZeroIncl
abbrev fibreInclusion : Fibre ⟶ Total := TopCat.ofHom properBaseChangeFiberIncl
abbrev fibreProjection : Fibre ⟶ Point := TopCat.ofHom properBaseChangeFiberProj

/-- The stage of dimension `n+1`, transported to the exact ambient space of the Book square. -/
def stageMap (n : ℕ) : CubeSpace (n + 1) ⟶ Total :=
  TopCat.ofHom ((⟨ambientLift, ambientLift.continuous⟩ : C(_, _)).comp (cubicalStage n))

/-- The chosen ordinary injective resolutions of the supported abelian cubical coefficients. -/
abbrev StageResolutions := ∀ n : ℕ, InjectiveResolution (cubicalCoefficient (n + 1))

abbrev chosenStageResolutions : StageResolutions := fun n ↦
  InjectiveResolution.of (cubicalCoefficient (n + 1))

/-- The ordinary injective resolution, extended from ℕ to ℤ and shifted by the cube dimension,
gives the specified derived stage input. -/
def shiftedResolutionIso (n : ℕ) (R : StageResolutions) :
    (((DerivedCategory.singleFunctor (AbSh (CubeSpace (n + 1))) 0).obj
      (cubicalCoefficient (n + 1)))⟦(n : ℤ) + 1⟧) ≅
      DerivedCategory.Q.obj (shiftedCubicalResolution n (R n)) := by
  let A := cubicalCoefficient (n + 1)
  let shift := (n : ℤ) + 1
  let e := ComplexShape.embeddingUpNat
  let q := (DerivedCategory.Q (C := AbSh (CubeSpace (n + 1))))
  let extend := HomologicalComplex.extendMap (R n).ι e
  let singleIso := HomologicalComplex.extendSingleIso e A 0 0 rfl
  exact (shiftFunctor _ shift).mapIso
    ((DerivedCategory.singleFunctorIsoCompQ (AbSh (CubeSpace (n + 1))) 0).app A ≪≫
      q.mapIso singleIso.symm ≪≫ asIso (q.map extend)) ≪≫
        (q.commShiftIso shift).symm.app ((R n).cocomplex.extend e)

/-- The represented value of the stage direct image on the shifted supported coefficient. -/
abbrev stageComplex (R : StageResolutions) (n : ℕ) : CochainComplex (AbSh Total) ℤ :=
  directImageComplex (stageMap n) (shiftedCubicalResolution n (R n))

theorem stageComplex_isKInjective (R : StageResolutions) (n : ℕ) :
    (stageComplex R n).IsKInjective := by
  exact directImage_isKInjective (stageMap n) (shiftedCubicalResolution n (R n))

/-- The degreewise product is the supplied unbounded K-injective model on the total space. -/
abbrev totalModel (R : StageResolutions) : CochainComplex (AbSh Total) ℤ :=
  ∏ᶜ stageComplex R

theorem totalModel_isKInjective (R : StageResolutions) : (totalModel R).IsKInjective := by
  let : ∀ n, (stageComplex R n).IsKInjective := stageComplex_isKInjective R
  exact HigherToposTheory.DerivedProperBaseChange.isKInjective_product (stageComplex R)

/-- The actual projection direct image of the product is again K-injective. -/
theorem projectionModel_isKInjective (R : StageResolutions) :
    (directImageComplex projection (totalModel R)).IsKInjective := by
  let := totalModel_isKInjective R
  exact directImage_isKInjective projection (totalModel R)

/-- The localization of the degreewise product is the product of the localized stage values. -/
def totalModel_isDerivedProduct (R : StageResolutions) :
    IsLimit (Fan.mk (DerivedCategory.Q.obj (totalModel R))
      (fun n ↦ DerivedCategory.Q.map (Pi.π (stageComplex R) n))) := by
  let : ∀ n, (stageComplex R n).IsKInjective := stageComplex_isKInjective R
  let quotient := HomotopyCategory.quotient (AbSh Total) (.up ℤ)
  let e := DerivedCategory.quotientCompQhIso (AbSh Total)
  let E : Discrete.functor (fun n ↦ DerivedCategory.Qh.obj (quotient.obj (stageComplex R n))) ≅
      Discrete.functor (fun n : ℕ ↦ DerivedCategory.Q.obj (stageComplex R n)) :=
    Discrete.natIso (fun n ↦ e.app (stageComplex R n.as))
  refine (IsLimit.equivOfNatIsoOfIso E _ ?_ ?_).toFun
    (HigherToposTheory.DerivedProperBaseChange.derivedProduct (stageComplex R))
  refine Cone.ext (e.app (totalModel R)) fun ⟨n⟩ ↦ ?_
  exact e.hom.naturality (Pi.π (stageComplex R) n)

open HomologicalComplex

set_option quotPrecheck false in
local notation "Ab" => AddCommGrpCat.{0}

section SectionProducts

private def familyComplex (K : ℕ → CochainComplex Ab ℤ) :
    CochainComplex (Discrete ℕ ⥤ Ab) ℤ where
  X d := Discrete.functor (fun n ↦ (K n).X d)
  d d e := Discrete.natTrans (fun n ↦ (K n.as).d d e)
  shape d e h := by
    apply NatTrans.ext
    funext n
    exact (K n.as).shape d e h
  d_comp_d' d e f _ _ := by
    apply NatTrans.ext
    funext n
    exact (K n.as).d_comp_d d e f

local instance : (lim : (Discrete ℕ ⥤ Ab) ⥤ Ab).Additive :=
  Functor.additive_of_preserves_binary_products _

private abbrev limitComplex (K : ℕ → CochainComplex Ab ℤ) : CochainComplex Ab ℤ :=
  ((lim : (Discrete ℕ ⥤ Ab) ⥤ Ab).mapHomologicalComplex (.up ℤ)).obj (familyComplex K)

private def limitComplexProjection (K : ℕ → CochainComplex Ab ℤ) (n : ℕ) :
    limitComplex K ⟶ K n :=
  ((lim.π (Discrete.mk n)).mapHomologicalComplex (.up ℤ)).app (familyComplex K)

private def limitComplex_isLimit (K : ℕ → CochainComplex Ab ℤ) :
    IsLimit (Fan.mk (limitComplex K) (limitComplexProjection K)) := by
  apply HomologicalComplex.isLimitOfEval
  intro d
  exact (Fan.isLimitMapConeEquiv (eval Ab (.up ℤ) d) K _).symm
    (limit.isLimit ((familyComplex K).X d))

private theorem homology_limitComplexProjection (K : ℕ → CochainComplex Ab ℤ) (d : ℤ)
    (n : ℕ) :
    homologyMap (limitComplexProjection K n) d =
      (((familyComplex K).sc d).mapHomologyIso lim).hom ≫
        limit.π ((familyComplex K).homology d) (Discrete.mk n) ≫
        (((familyComplex K).sc d).mapHomologyIso ((evaluation _ _).obj (Discrete.mk n))).inv :=
  ShortComplex.homologyMap_mapNatTrans ((familyComplex K).sc d) (lim.π (Discrete.mk n))

private def limitComplexHomology_isLimit (K : ℕ → CochainComplex Ab ℤ) (d : ℤ) :
    IsLimit (Fan.mk ((limitComplex K).homology d)
      (fun n ↦ homologyMap (limitComplexProjection K n) d)) := by
  let S := (familyComplex K).sc d
  let E : S.homology ≅ Discrete.functor (fun n ↦ (K n).homology d) :=
    Discrete.natIso fun n ↦
      (S.mapHomologyIso ((evaluation (Discrete ℕ) Ab).obj n)).symm
  refine (IsLimit.equivOfNatIsoOfIso E _ _ ?_).toFun (limit.isLimit S.homology)
  refine Cone.ext (S.mapHomologyIso lim).symm fun ⟨n⟩ ↦ ?_
  change _ = (S.mapHomologyIso lim).inv ≫ homologyMap (limitComplexProjection K n) d
  rw [homology_limitComplexProjection]
  exact (Iso.inv_hom_id_assoc (((familyComplex K).sc d).mapHomologyIso lim) _).symm

/-- Degreewise products of abelian groups commute with homology, with their actual projections. -/
def homologyOfProductCone (K : ℕ → CochainComplex Ab ℤ) (d : ℤ)
    {L : CochainComplex Ab ℤ} (π : ∀ n, L ⟶ K n)
    (hπ : IsLimit (Fan.mk L π)) :
    IsLimit (Fan.mk (L.homology d) (fun n ↦ homologyMap (π n) d)) := by
  let h := limitComplex_isLimit K
  let e := h.conePointUniqueUpToIso hπ
  refine IsLimit.ofIsoLimit (limitComplexHomology_isLimit K d) ?_
  refine Fan.ext ((homologyFunctor _ _ d).mapIso e) fun n ↦ ?_
  have he : e.hom ≫ π n = limitComplexProjection K n := hπ.fac _ (Discrete.mk n)
  exact (congrArg ((homologyFunctor _ _ d).map) he).symm.trans
    ((homologyFunctor _ _ d).map_comp _ _)

abbrev underlyingComplex {X : TopCat.{0}} (I : CochainComplex (AbSh X) ℤ) :
    CochainComplex ((Opens X)ᵒᵖ ⥤ Ab) ℤ :=
  ((TopCat.Sheaf.forget Ab X).mapHomologicalComplex (.up ℤ)).obj I

abbrev sectionDiagram {X : TopCat.{0}} (I : CochainComplex (AbSh X) ℤ) :
    (Opens X)ᵒᵖ ⥤ CochainComplex Ab ℤ :=
  (underlyingComplex I).asFunctor

abbrev sectionHomology {X : TopCat.{0}} (I : CochainComplex (AbSh X) ℤ) (d : ℤ) :
    (Opens X)ᵒᵖ ⥤ Ab :=
  sectionDiagram I ⋙ homologyFunctor _ _ d

/-- Presheaf homology is the homology of the section complexes, naturally in the open. -/
def sectionHomologyIso {X : TopCat.{0}} (I : CochainComplex (AbSh X) ℤ) (d : ℤ) :
    (underlyingComplex I).homology d ≅ sectionHomology I d := by
  let S := (underlyingComplex I).sc d
  let evalAt := evaluation (Opens X)ᵒᵖ Ab
  refine NatIso.ofComponents (fun U ↦ (S.mapHomologyIso (evalAt.obj U)).symm) ?_
  intro U V g
  let τ := evalAt.map g
  change τ.app S.homology ≫ _ = _ ≫ homologyMap ((sectionDiagram I).map g) d
  have h := ShortComplex.homologyMap_mapNatTrans S τ
  change homologyMap ((sectionDiagram I).map g) d = _ at h
  rw [h]
  exact (Iso.inv_hom_id_assoc (S.mapHomologyIso (evalAt.obj U)) _).symm

/-- The stalk of the homology sheaf is the filtered colimit of section homology. -/
def stalkSectionHomologyIso {X : TopCat.{0}} (I : CochainComplex (AbSh X) ℤ)
    (x : X) (d : ℤ) :
    (HigherToposTheory.DerivedProperBaseChange.stalkAt x).obj (I.homology d) ≅
      colimit ((OpenNhds.inclusion x).op ⋙ sectionHomology I d) := by
  let F := TopCat.Presheaf.stalkFunctor Ab x
  letI : F.Additive := inferInstanceAs (TopCat.Presheaf.stalkFunctor Ab x).Additive
  letI : F.PreservesHomology := by
    change (((Functor.whiskeringLeft _ _ Ab).obj (OpenNhds.inclusion x).op) ⋙ colim).PreservesHomology
    infer_instance
  exact HigherToposTheory.DerivedProperBaseChange.homologyStalkIso I x d ≪≫
    ((underlyingComplex I).sc d).mapHomologyIso F ≪≫
      colim.mapIso (Functor.isoWhiskerLeft _ (sectionHomologyIso I d))

/-- The homology of the total section complex has the product universal property on the
homology of the literal stage section complexes. -/
def sectionProductCone (R : StageResolutions) (U : Opens Total) (d : ℤ) :
    IsLimit (Fan.mk ((sectionHomology (totalModel R) d).obj (op U))
      (fun n ↦ homologyMap
        (((abelianOpenSections U).mapHomologicalComplex (.up ℤ)).map
          (Pi.π (stageComplex R) n)) d)) := by
  let F := abelianOpenSections U
  let : PreservesLimitsOfShape (Discrete ℕ) ((evaluation (Opens Total)ᵒᵖ Ab).obj (op U)) :=
    evaluation_preservesLimitsOfShape (J := Discrete ℕ) (op U)
  let : PreservesLimitsOfShape (Discrete ℕ) (TopCat.Sheaf.forget Ab Total) :=
    (sheafificationAdjunction (Opens.grothendieckTopology Total) Ab).rightAdjoint_preservesLimits.1
  let : PreservesLimitsOfShape (Discrete ℕ) F :=
    comp_preservesLimitsOfShape (TopCat.Sheaf.forget Ab Total)
      ((evaluation (Opens Total)ᵒᵖ Ab).obj (op U))
  let G := F.mapHomologicalComplex (.up ℤ)
  exact homologyOfProductCone _ d _ (isLimitFanMkObjOfIsLimit G (stageComplex R)
    (Pi.π (stageComplex R)) (limit.isLimit _))

/-- The map on section homology induced by an actual cochain map of sheaves. -/
abbrev sectionHomologyMap {X : TopCat.{0}} {I J : CochainComplex (AbSh X) ℤ}
    (f : I ⟶ J) (d : ℤ) : sectionHomology I d ⟶ sectionHomology J d :=
  Functor.whiskerRight
    (complexOfFunctorsToFunctorToComplex.map
      (((TopCat.Sheaf.forget Ab X).mapHomologicalComplex (.up ℤ)).map f))
    (homologyFunctor _ _ d)

/-- Transport an open from the cubical geometry to the exact total space of the Book square. -/
def liftOpen (U : Opens (HilbertCube × unitInterval)) : Opens Total :=
  Opens.comap (⟨ambientLift.symm, ambientLift.symm.continuous⟩ : C(_, _)) U

theorem stagePreimage_liftOpen (n : ℕ) (U : Opens (HilbertCube × unitInterval)) :
    Opens.comap (stageMap n).hom (liftOpen U) = Opens.comap (cubicalStage n) U := by
  ext x
  change ambientLift.symm (ambientLift (cubicalStage n x)) ∈ U ↔ cubicalStage n x ∈ U
  rw [ambientLift.symm_apply_apply]

/-- Sections of a pushed stage are the sibling's literal sections of the shifted resolution. -/
def stageSectionsIso (R : StageResolutions) (n : ℕ) (U : Opens (HilbertCube × unitInterval)) :
    (sectionDiagram (stageComplex R n)).obj (op (liftOpen U)) ≅
      shiftedStageSections n (R n) U := by
  let F := sectionDiagram (shiftedCubicalResolution n (R n))
  change F.obj (op (Opens.comap (stageMap n).hom (liftOpen U))) ≅
    F.obj (op (Opens.comap (cubicalStage n) U))
  exact F.mapIso (eqToIso (congrArg op (stagePreimage_liftOpen n U)))

end SectionProducts

section FibreEndpoint

open scoped ZeroObject

/-- The outstanding finite-cube input for the right endpoint. After shifting by the
stage dimension, the literal section complex on a surviving box prefix of length `m`
has zero homology in every degree strictly between `-m` and `m`. -/
def SurvivingBoxVanishing (R : StageResolutions) : Prop :=
  ∀ {m n : ℕ} (J : Fin m → ProperBaseChangeCounterexample.BasicUnitInterval)
    {ε : ℝ}, m ≤ n + 1 → stageHeight n < ε → ∀ d : ℤ, d.natAbs < m →
      IsZero ((shiftedStageSections n (R n) (boxStrip J ε)).homology d)

private theorem stageBoxHomology_isZero (R : StageResolutions) (h : SurvivingBoxVanishing R)
    {m n : ℕ} (J : Fin m → ProperBaseChangeCounterexample.BasicUnitInterval)
    {ε : ℝ} (hε : ε < 1 / (m + 1 : ℝ)) (d : ℤ) (hd : d.natAbs < m) :
    IsZero ((shiftedStageSections n (R n) (boxStrip J ε)).homology d) := by
  by_cases hm : m ≤ n + 1
  · by_cases hs : stageHeight n < ε
    · exact h J hm hs d hd
    · exact ((shiftedStageSections_acyclic_of_empty (R n)
        (cubicalStage_preimage_box_eq_bot J (le_of_not_gt hs))) d).isZero_homology
  · exact ((shiftedStageSections_acyclic_small_dimension J (R n) hε
      (Nat.lt_of_not_ge hm)) d).isZero_homology

/-- On sufficiently fine boxes, exact countable products give the vanishing of
section homology of the actual product model in each fixed degree. -/
theorem boxSectionHomology_isZero (R : StageResolutions) (h : SurvivingBoxVanishing R)
    {m : ℕ} (J : Fin m → ProperBaseChangeCounterexample.BasicUnitInterval)
    {ε : ℝ} (hε : ε < 1 / (m + 1 : ℝ)) (d : ℤ) (hd : d.natAbs < m) :
    IsZero ((sectionHomology (totalModel R) d).obj (op (liftOpen (boxStrip J ε)))) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  apply (sectionProductCone R (liftOpen (boxStrip J ε)) d).hom_ext
  intro ⟨n⟩
  have hn := stageBoxHomology_isZero R h (n := n) J hε d hd
  have hzero := hn.of_iso ((homologyFunctor _ _ d).mapIso
    (stageSectionsIso R n (boxStrip J ε)))
  exact hzero.eq_of_tgt _ _

private theorem colimit_isZero_of_refinements {J : Type} [SmallCategory J] [CategoryTheory.IsFiltered J]
    (F : J ⥤ Ab) (h : ∀ j, ∃ k, Nonempty (j ⟶ k) ∧ IsZero (F.obj k)) :
    IsZero (colimit F) := by
  apply (AddCommGrpCat.isZero_iff_subsingleton (G := colimit F)).mpr
  have hz (x : (colimit F : Ab)) : x = 0 := by
    obtain ⟨j, y, rfl⟩ := Concrete.colimit_exists_rep F x
    obtain ⟨k, ⟨f⟩, hk⟩ := h j
    rw [← colimit.w F f]
    rw [show F.map f = 0 from hk.eq_of_tgt _ _]
    simp
  exact ⟨fun x y ↦ (hz x).trans (hz y).symm⟩

/-- At each point of the exact height-zero fibre, the total model has zero stalk homology. -/
theorem totalFibreStalk_isZero (R : StageResolutions) (h : SurvivingBoxVanishing R)
    (x : Fibre) (d : ℤ) :
    IsZero ((HigherToposTheory.DerivedProperBaseChange.stalkAt (fibreInclusion x)).obj
      ((totalModel R).homology d)) := by
  apply IsZero.of_iso ?_ (stalkSectionHomologyIso (totalModel R) (fibreInclusion x) d)
  apply colimit_isZero_of_refinements
  intro j
  let U : Opens Total := j.unop.1
  let W : Opens (HilbertCube × unitInterval) :=
    Opens.comap (⟨ambientLift, ambientLift.continuous⟩ : C(_, _)) U
  have hx : (x.down, (0 : unitInterval)) ∈ W := j.unop.2
  obtain ⟨m, J, ε, hm, _, hε, hmem, hle⟩ := exists_boxStrip_subset d.natAbs x.down W hx
  have hpoint : fibreInclusion x ∈ liftOpen (boxStrip J ε) := hmem
  have hsmaller : liftOpen (boxStrip J ε) ≤ U := by
    intro z hz
    have := hle hz
    change ambientLift (ambientLift.symm z) ∈ U at this
    simpa only [ambientLift.apply_symm_apply] using this
  refine ⟨op ⟨liftOpen (boxStrip J ε), hpoint⟩, ⟨(homOfLE hsmaller).op⟩, ?_⟩
  exact boxSectionHomology_isZero R h J hε d (by omega)

/-- The literal degreewise pullback of the total model to the original closed fibre. -/
abbrev fibreComplex (R : StageResolutions) : CochainComplex (AbSh Fibre) ℤ :=
  letI := inverseImage_additive fibreInclusion
  ((TopCat.Sheaf.pullback Ab fibreInclusion).mapHomologicalComplex (.up ℤ)).obj (totalModel R)

theorem fibreComplex_acyclic (R : StageResolutions) (h : SurvivingBoxVanishing R) :
    (fibreComplex R).Acyclic := by
  let L := TopCat.Sheaf.pullback Ab fibreInclusion
  let := inverseImage_additive fibreInclusion
  let := inverseImage_preservesFiniteLimits fibreInclusion
  let : PreservesColimitsOfSize.{0, 0} L :=
    (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat fibreInclusion).leftAdjoint_preservesColimits
  intro d
  rw [HomologicalComplex.exactAt_iff_isZero_homology,
    TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero]
  intro x
  refine (totalFibreStalk_isZero R h x d).of_iso ?_
  exact (HigherToposTheory.DerivedProperBaseChange.stalkAt x).mapIso
    (((totalModel R).sc d).mapHomologyIso L) ≪≫
      (HigherToposTheory.DerivedProperBaseChange.pullbackStalkIso fibreInclusion x).app
        ((totalModel R).homology d)

private theorem zeroComplex_isKInjective {C : Type*} [Category C] [Abelian C] :
    CochainComplex.IsKInjective (0 : CochainComplex C ℤ) where
  nonempty_homotopy_zero g _ := ⟨Homotopy.ofEq ((Limits.isZero_zero _).eq_of_tgt g 0)⟩

/-- Acyclicity furnishes the specific zero complex as a K-injective fibre model. -/
def fibreZeroModelIso (R : StageResolutions) (h : SurvivingBoxVanishing R) :
    (derivedInverseImage fibreInclusion).obj (DerivedCategory.Q.obj (totalModel R)) ≅
      DerivedCategory.Q.obj (0 : CochainComplex (AbSh Fibre) ℤ) := by
  let g : fibreComplex R ⟶ 0 := 0
  let : QuasiIso g := by
    rw [quasiIso_iff]
    intro d
    have hz := HomologicalComplex.acyclic_of_isZero _ (Limits.isZero_zero (CochainComplex (AbSh Fibre) ℤ))
    exact (quasiIsoAt_iff_exactAt g d (fibreComplex_acyclic R h d)).2 (hz d)
  exact inverseImageModelIso fibreInclusion g

/-- The proper-square mate with the exact product model and its zero fibre model. -/
def cubicalExchange (R : StageResolutions) (h : SurvivingBoxVanishing R) :
    (derivedInverseImage zeroInclusion).obj
        (directImageValue projection (totalModel R)) ⟶
      directImageValue fibreProjection (0 : CochainComplex (AbSh Fibre) ℤ) := by
  let := zeroComplex_isKInjective (C := AbSh Fibre)
  exact properSquareExchange (totalModel R) 0 (fibreZeroModelIso R h).hom

theorem cubicalExchange_target_isZero :
    IsZero (directImageValue fibreProjection (0 : CochainComplex (AbSh Fibre) ℤ)) := by
  let := directImage_additive fibreProjection
  exact DerivedCategory.Q.map_isZero
    (((TopCat.Sheaf.pushforward Ab fibreProjection).mapHomologicalComplex (.up ℤ)).map_isZero
      (Limits.isZero_zero _))

end FibreEndpoint

section ProjectionEndpoint

open HigherToposTheory.DerivedProperBaseChange (Tails)

abbrev baseZero : Base := ULift.up (0 : unitInterval)

def reciprocalBaseStrip (N : ℕ) : Opens Base :=
  ⟨{x | (x.down : ℝ) < 1 / (N + 1 : ℝ)},
    isOpen_lt (continuous_subtype_val.comp continuous_uliftDown) continuous_const⟩

theorem projectionPreimage_strip (N : ℕ) :
    (Opens.map projection).obj (reciprocalBaseStrip N) =
      liftOpen (heightStrip (1 / (N + 1 : ℝ))) := by
  ext z
  rfl

theorem stagePreimage_strip (n N : ℕ) :
    (Opens.map (stageMap n)).obj ((Opens.map projection).obj (reciprocalBaseStrip N)) =
      if N ≤ n then ⊤ else ⊥ := by
  rw [projectionPreimage_strip]
  exact (stagePreimage_liftOpen n _).trans (cubicalStage_preimage_reciprocal_strip n N)

private theorem reciprocalBaseStrip_antitone : Antitone reciprocalBaseStrip :=
  by
    intro M N h z hz
    have hreal : (M : ℝ) + 1 ≤ (N : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ h
    exact hz.trans_le (one_div_le_one_div_of_le (by positivity) hreal)

/-- The cofinal reciprocal strips as a diagram of neighborhoods of the actual zero point. -/
def reciprocalNeighborhoods : ℕ ⥤ (OpenNhds baseZero)ᵒᵖ where
  obj N := op ⟨reciprocalBaseStrip N, by
    change (0 : ℝ) < 1 / (N + 1 : ℝ)
    positivity⟩
  map f := (homOfLE (reciprocalBaseStrip_antitone (leOfHom f))).op
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

theorem reciprocalNeighborhoods_final : reciprocalNeighborhoods.Final := by
  apply Functor.final_of_exists_of_isFiltered
  · intro U
    let V : Opens unitInterval := Opens.comap (⟨ULift.up, continuous_uliftUp⟩ : C(_, _)) U.unop.1
    have hz : (0 : unitInterval) ∈ V := U.unop.2
    obtain ⟨ε, hε, hV⟩ := Metric.isOpen_iff.mp V.isOpen _ hz
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, ⟨(homOfLE (show reciprocalBaseStrip N ≤ U.unop.1 from ?_)).op⟩⟩
    intro z hz
    have hz' : dist z.down (0 : unitInterval) < ε := by
      rw [Subtype.dist_eq, show ((0 : unitInterval) : ℝ) = 0 from rfl, Real.dist_eq, sub_zero,
        abs_of_nonneg z.down.2.1]
      exact hz.trans hN
    exact hV hz'
  · intro d c f g
    exact ⟨c, 𝟙 c, Subsingleton.elim _ _⟩

/-- Actual homology on the whole cube after the original shift. -/
abbrev fullStageHomology (R : StageResolutions) (n : ℕ) : Ab :=
  (sectionHomology (shiftedCubicalResolution n (R n)) 0).obj (op ⊤)

/-- The remaining left-endpoint input is one integer comparison on the whole cube per stage.
Naturality of restriction and discarded factors are deduced from the checked geometry. -/
abbrev FullCubeDegreeZero (R : StageResolutions) :=
  ∀ n : ℕ, fullStageHomology R n ≅ AddCommGrpCat.of ℤ

abbrev stripHomology (K : CochainComplex (AbSh Total) ℤ) : ℕ ⥤ Ab :=
  reciprocalNeighborhoods ⋙ (OpenNhds.inclusion baseZero).op ⋙
    sectionHomology (directImageComplex projection K) 0

private abbrev stageStrips (n : ℕ) : ℕ ⥤ (Opens (CubeSpace (n + 1)))ᵒᵖ :=
  reciprocalNeighborhoods ⋙ (OpenNhds.inclusion baseZero).op ⋙
    (Opens.map projection).op ⋙ (Opens.map (stageMap n)).op

private abbrev stageStripHomology (R : StageResolutions) (n : ℕ) : ℕ ⥤ Ab :=
  stageStrips n ⋙ sectionHomology (shiftedCubicalResolution n (R n)) 0

/-- A retained stage uses its whole cube, through the actual preimage identification. -/
private def retainedStageIso (R : StageResolutions) {N n : ℕ} (h : N ≤ n) :
    (stageStripHomology R n).obj N ≅ fullStageHomology R n :=
  (sectionHomology (shiftedCubicalResolution n (R n)) 0).mapIso
    (eqToIso (congrArg op ((stagePreimage_strip n N).trans (by simp [h]))))

private theorem retainedStageIso_naturality (R : StageResolutions) {M N n : ℕ}
    (f : M ⟶ N) (h : N ≤ n) :
    (stageStripHomology R n).map f ≫ (retainedStageIso R h).hom =
      (retainedStageIso R ((leOfHom f).trans h)).hom := by
  let F := sectionHomology (shiftedCubicalResolution n (R n)) 0
  change F.map ((stageStrips n).map f) ≫ F.map _ = F.map _
  rw [← F.map_comp]
  exact congrArg F.map (Subsingleton.elim _ _)

/-- Stages outside the retained tail have zero homology by the actual empty-preimage theorem. -/
private theorem discardedStage_isZero (R : StageResolutions) {N n : ℕ} (h : n < N) :
    IsZero ((stageStripHomology R n).obj N) := by
  have e : (stageStrips n).obj N =
      op (Opens.comap (cubicalStage n) (heightStrip (1 / (N + 1 : ℝ)))) := by
    exact (congrArg (fun U ↦ op (Opens.comap (stageMap n).hom U))
      (projectionPreimage_strip N)).trans (congrArg op (stagePreimage_liftOpen n _))
  change IsZero ((sectionHomology (shiftedCubicalResolution n (R n)) 0).obj
    ((stageStrips n).obj N))
  rw [e]
  exact ((shiftedStageSections_acyclic_reciprocal_strip (R n) h) 0).isZero_homology

private abbrev stripProjection (R : StageResolutions) (n : ℕ) :
    stripHomology (totalModel R) ⟶ stageStripHomology R n := by
  letI := directImage_additive projection
  let g := ((TopCat.Sheaf.pushforward Ab projection).mapHomologicalComplex (.up ℤ)).map
    (Pi.π (stageComplex R) n)
  exact Functor.whiskerLeft (reciprocalNeighborhoods ⋙ (OpenNhds.inclusion baseZero).op)
    (sectionHomologyMap g 0)

private def stripProductCone (R : StageResolutions) (N : ℕ) :
    IsLimit (Fan.mk ((stripHomology (totalModel R)).obj N)
      (fun n ↦ (stripProjection R n).app N)) :=
  sectionProductCone R ((Opens.map projection).obj (reciprocalBaseStrip N)) 0

private abbrev retainedIntegerIso (R : StageResolutions) (H : FullCubeDegreeZero R)
    {N n : ℕ} (h : N ≤ n) : (stageStripHomology R n).obj N ≅ AddCommGrpCat.of ℤ :=
  retainedStageIso R h ≪≫ H n

private def tailEval (N : ℕ) (k : {n : ℕ // N ≤ n}) :
    Tails.obj N ⟶ AddCommGrpCat.of ℤ :=
  AddCommGrpCat.ofHom
    { toFun := fun a ↦ a k
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }

private def tailStageProjection (R : StageResolutions) (H : FullCubeDegreeZero R)
    (N n : ℕ) : Tails.obj N ⟶ (stageStripHomology R n).obj N :=
  if h : N ≤ n then tailEval N ⟨n, h⟩ ≫ (retainedIntegerIso R H h).inv else 0

/-- The same product property after presenting the discarded factors as zero
and the retained factors as the actual product of integers. -/
private def tailProductCone (R : StageResolutions) (H : FullCubeDegreeZero R) (N : ℕ) :
    IsLimit (Fan.mk (Tails.obj N) (tailStageProjection R H N)) := by
  refine Fan.IsLimit.mk _ (fun s ↦ AddCommGrpCat.ofHom
    { toFun := fun x k ↦ (retainedIntegerIso R H k.property).hom (s.proj k.val x)
      map_zero' := by ext k; simp
      map_add' := by intro x y; ext k; simp }) ?_ ?_
  · intro s n
    by_cases h : N ≤ n
    · change _ ≫ tailStageProjection R H N n = s.proj n
      rw [tailStageProjection, dite_eq_left h]
      ext x
      change (retainedIntegerIso R H h).inv
        ((retainedIntegerIso R H h).hom (s.proj n x)) = _
      exact ConcreteCategory.congr_hom (retainedIntegerIso R H h).hom_inv_id (s.proj n x)
    · exact (discardedStage_isZero R (Nat.lt_of_not_ge h)).eq_of_tgt _ _
  · intro s m hm
    refine ConcreteCategory.hom_ext _ _ (fun x ↦ ?_)
    funext k
    have hk : m ≫ tailStageProjection R H N k.val = s.proj k.val := hm k.val
    rw [tailStageProjection, dite_eq_left k.property] at hk
    have hh := congrArg (fun f ↦ f ≫ (retainedIntegerIso R H k.property).hom) hk
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at hh
    exact ConcreteCategory.congr_hom hh x

def stripTailIso (R : StageResolutions) (H : FullCubeDegreeZero R) (N : ℕ) :
    (stripHomology (totalModel R)).obj N ≅ Tails.obj N :=
  (stripProductCone R N).conePointUniqueUpToIso (tailProductCone R H N)

private theorem stripTailIso_eval (R : StageResolutions) (H : FullCubeDegreeZero R)
    (N : ℕ) (k : {n : ℕ // N ≤ n}) :
    (stripTailIso R H N).hom ≫ tailEval N k =
      (stripProjection R k.val).app N ≫ (retainedIntegerIso R H k.property).hom := by
  apply (cancel_mono (retainedIntegerIso R H k.property).inv).mp
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have h : (stripTailIso R H N).hom ≫ tailStageProjection R H N k.val =
      (stripProjection R k.val).app N :=
    (tailProductCone R H N).fac _ (Discrete.mk k.val)
  rw [tailStageProjection, dite_eq_left k.property] at h
  exact h

private theorem tailMap_eval {M N : ℕ} (f : M ⟶ N) (k : {n : ℕ // N ≤ n}) :
    Tails.map f ≫ tailEval N k = tailEval M ⟨k.val, (leOfHom f).trans k.property⟩ := rfl

/-- Shrinking strips acts by the literal tail projections on the integer coordinates. -/
def stripTailDiagramIso (R : StageResolutions) (H : FullCubeDegreeZero R) :
    stripHomology (totalModel R) ≅ Tails := by
  refine NatIso.ofComponents (stripTailIso R H) ?_
  intro M N f
  ext x k
  have hk : (stripHomology (totalModel R)).map f ≫
      (stripTailIso R H N).hom ≫ tailEval N k =
    (stripTailIso R H M).hom ≫ Tails.map f ≫ tailEval N k := by
    rw [stripTailIso_eval, tailMap_eval, stripTailIso_eval, ← Category.assoc,
      (stripProjection R k.val).naturality f, Category.assoc]
    change _ ≫ (stageStripHomology R k.val).map f ≫
      ((retainedStageIso R k.property).hom ≫ (H k.val).hom) = _
    rw [← Category.assoc ((stageStripHomology R k.val).map f),
      retainedStageIso_naturality]
    rfl
  exact ConcreteCategory.congr_hom hk x

/-- Degree-zero stalk homology on the actual projection direct image is the colimit of integer tails. -/
def projectionStalkTailIso (R : StageResolutions) (H : FullCubeDegreeZero R) :
    (HigherToposTheory.DerivedProperBaseChange.stalkAt baseZero).obj
      ((directImageComplex projection (totalModel R)).homology 0) ≅ colimit Tails := by
  letI := reciprocalNeighborhoods_final
  exact stalkSectionHomologyIso (directImageComplex projection (totalModel R)) baseZero 0 ≪≫
    (Functor.Final.colimitIso reciprocalNeighborhoods
      ((OpenNhds.inclusion baseZero).op ⋙
        sectionHomology (directImageComplex projection (totalModel R)) 0)).symm ≪≫
    colim.mapIso (stripTailDiagramIso R H)

/-- The quotient by the eventually-zero sequences, with the representative map from the audit. -/
def projectionStalkQuotientIso (R : StageResolutions) (H : FullCubeDegreeZero R) :
    (HigherToposTheory.DerivedProperBaseChange.stalkAt baseZero).obj
      ((directImageComplex projection (totalModel R)).homology 0) ≅
      AddCommGrpCat.of ((ℕ → ℤ) ⧸ HigherToposTheory.DerivedProperBaseChange.eventuallyZero) :=
  projectionStalkTailIso R H ≪≫
    HigherToposTheory.DerivedProperBaseChange.tailColimitQuotient.symm.toAddCommGrpIso

end ProjectionEndpoint

section Failure

open scoped ZeroObject
open HigherToposTheory.DerivedProperBaseChange (Tails)

abbrev pointHomologyStalk : DerivedCategory (AbSh Point) ⥤ Ab :=
  DerivedCategory.homologyFunctor (AbSh Point) 0 ⋙
    HigherToposTheory.DerivedProperBaseChange.stalkAt (X := Point) PUnit.unit

/-- The original topological square is a pullback, with a proper projection. -/
theorem cubicalSquare_isPullback : IsPullback fibreInclusion fibreProjection projection zeroInclusion :=
  IsPullback.of_isLimit (PullbackCone.IsLimit.mk properSquare_comm
    (fun s ↦ TopCat.ofHom (ContinuousMap.fst.comp s.fst.hom))
    (fun s ↦ TopCat.ext fun x ↦
      Prod.ext rfl (congrArg (fun f : s.pt ⟶ Base ↦ f x) s.condition).symm)
    (fun _ ↦ TopCat.ext fun _ ↦ Subsingleton.elim _ _)
    (fun s _ hf _ ↦ TopCat.ext fun x ↦
      congrArg Prod.fst (congrArg (fun f : s.pt ⟶ Total ↦ f x) hf)))

theorem projection_isProper : IsProperMap projection :=
  isProperMap_properBaseChangeProj

/-- The source of the represented mate has the same nonzero tail group after
pullback to the point of the square. -/
def exchangeSourceHomologyIso (R : StageResolutions) (H : FullCubeDegreeZero R) :
    pointHomologyStalk.obj ((derivedInverseImage zeroInclusion).obj
      (directImageValue projection (totalModel R))) ≅ colimit Tails := by
  let K := directImageComplex projection (totalModel R)
  let L := TopCat.Sheaf.pullback Ab zeroInclusion
  letI := inverseImage_additive zeroInclusion
  letI := inverseImage_preservesFiniteLimits zeroInclusion
  letI : PreservesColimitsOfSize.{0, 0} L :=
    (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat zeroInclusion).leftAdjoint_preservesColimits
  let H0 := DerivedCategory.homologyFunctor (AbSh Point) 0
  let stalk := HigherToposTheory.DerivedProperBaseChange.stalkAt (X := Point) PUnit.unit
  exact stalk.mapIso (H0.mapIso (L.mapDerivedCategoryFactors.app K) ≪≫
    (DerivedCategory.homologyFunctorFactors (AbSh Point) 0).app
      ((L.mapHomologicalComplex (.up ℤ)).obj K) ≪≫
    (K.sc 0).mapHomologyIso L) ≪≫
      (HigherToposTheory.DerivedProperBaseChange.pullbackStalkIso zeroInclusion PUnit.unit).app (K.homology 0) ≪≫
      projectionStalkTailIso R H

theorem cubicalExchange_source_not_isZero (R : StageResolutions) (H : FullCubeDegreeZero R) :
    ¬ IsZero ((derivedInverseImage zeroInclusion).obj
      (directImageValue projection (totalModel R))) := by
  intro h
  have hzH := (DerivedCategory.homologyFunctor (AbSh Point) 0).map_isZero h
  have hzS := (TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero _).mp hzH (PUnit.unit : Point)
  let hz := hzS.of_iso (exchangeSourceHomologyIso R H).symm
  let := (AddCommGrpCat.isZero_iff_subsingleton (G := colimit Tails)).mp hz
  exact HigherToposTheory.DerivedProperBaseChange.allOnes_survives (Subsingleton.elim _ _)

/-- The exchange map with the supplied cubical models fails to be invertible. -/
theorem cubicalExchange_not_isIso (R : StageResolutions) (HL : FullCubeDegreeZero R)
    (HR : SurvivingBoxVanishing R) : ¬ IsIso (cubicalExchange R HR) := by
  intro h
  exact cubicalExchange_source_not_isZero R HL
    (cubicalExchange_target_isZero.of_iso (asIso (cubicalExchange R HR)))

/-- For any actual derived right adjunctions, their mate already fails on the
localization of the constructed product model. -/
theorem cubicalGlobalMate_not_isIso (R : StageResolutions) (HL : FullCubeDegreeZero R)
    (HR : SurvivingBoxVanishing R)
    {Rp : DerivedCategory (AbSh Total) ⥤ DerivedCategory (AbSh Base)}
    {Rp' : DerivedCategory (AbSh Fibre) ⥤ DerivedCategory (AbSh Point)}
    (adjP : derivedInverseImage projection ⊣ Rp) (adjP' : derivedInverseImage fibreProjection ⊣ Rp') :
    ¬ IsIso ((mateEquiv adjP adjP' (derivedInverseImageSquare properSquare_comm).hom).app
      (DerivedCategory.Q.obj (totalModel R))) := by
  intro hm
  let := inverseImage_additive projection
  let := inverseImage_preservesFiniteLimits projection
  let := directImage_additive projection
  let := inverseImage_additive fibreProjection
  let := inverseImage_preservesFiniteLimits fibreProjection
  let := directImage_additive fibreProjection
  let : PreservesColimitsOfSize.{0, 0} (TopCat.Sheaf.pullback Ab projection) :=
    (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat projection).leftAdjoint_preservesColimits
  let : PreservesColimitsOfSize.{0, 0} (TopCat.Sheaf.pullback Ab fibreProjection) :=
    (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat fibreProjection).leftAdjoint_preservesColimits
  let := totalModel_isKInjective R
  let := zeroComplex_isKInjective (C := AbSh Fibre)
  let ε := (modelIsoRightAdjoint (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat fibreProjection) 0 adjP').hom
  have h : IsIso (cubicalExchange R HR ≫ ε) := by
    change IsIso (modelExchange properSquare_comm (totalModel R) 0
      (fibreZeroModelIso R HR).hom ≫
      (modelIsoRightAdjoint (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat fibreProjection) 0 adjP').hom)
    rw [modelExchange_eq_mate properSquare_comm (totalModel R) 0
      (fibreZeroModelIso R HR).hom adjP adjP']
    infer_instance
  exact cubicalExchange_not_isIso R HL HR
    (IsIso.of_isIso_comp_right (cubicalExchange R HR) ε)

end Failure

section SiblingProvider

open HigherToposTheory.DerivedProperBaseChange (CubicalSectionProvider shiftedCubicalSections)

/-- The whole-cube degree-zero clause of the sibling's exact provider. -/
def fullCubeDegreeZero_of_provider (R : StageResolutions) (P : CubicalSectionProvider) :
    FullCubeDegreeZero R :=
  fun n ↦ (P.whole_cube n (R n)).1.some

/-- The two surviving-box clauses of the sibling's exact provider imply the
degreewise vanishing needed on arbitrarily fine cofinal boxes. -/
theorem survivingBoxVanishing_of_provider (R : StageResolutions) (P : CubicalSectionProvider) :
    SurvivingBoxVanishing R := by
  intro m n J ε hm hε d hd
  let U := Opens.comap (cubicalStage n) (boxStrip J ε)
  have he : U = ProperBaseChangeCounterexample.cubeOpenBox hm J := by
    dsimp only [U]
    rw [cubicalStage_preimage_box J ε hm]
    simp [hε]
  change IsZero ((shiftedCubicalSections n (R n) U).homology d)
  rw [he]
  by_cases hB : ∃ i, (0 : unitInterval) ∈ (J i).set ∨ (1 : unitInterval) ∈ (J i).set
  · exact (P.boundary_prefix hm J (R n) hB d).isZero_homology
  · have hi (i : Fin m) : (0 : unitInterval) ∉ (J i).set ∧ (1 : unitInterval) ∉ (J i).set :=
      ⟨fun h ↦ hB ⟨i, Or.inl h⟩, fun h ↦ hB ⟨i, Or.inr h⟩⟩
    have hd' : d ≠ -(m : ℤ) := by
      intro heq
      simp [heq] at hd
    exact (P.interior_prefix hm J (R n) hi).2 d hd'

/-- The original proper pullback square fails base change on the chosen stage resolutions
as soon as the sibling's explicit cubical section provider is supplied. -/
theorem cubicalCounterexample_of_provider (P : CubicalSectionProvider) :
    IsPullback fibreInclusion fibreProjection projection zeroInclusion ∧
      IsProperMap projection ∧
      ¬ IsIso (cubicalExchange chosenStageResolutions
        (survivingBoxVanishing_of_provider chosenStageResolutions P)) :=
  ⟨cubicalSquare_isPullback, projection_isProper,
    cubicalExchange_not_isIso chosenStageResolutions
      (fullCubeDegreeZero_of_provider chosenStageResolutions P)
      (survivingBoxVanishing_of_provider chosenStageResolutions P)⟩

end SiblingProvider


end

end HigherToposTheory.DerivedProperBaseChange.CubicalExchange
