module

public import HigherToposTheory.Chapter5.Localizations
public import HigherToposTheory.Chapter5.ReflectiveBousfieldLocalizations
public import HigherToposTheory.Chapter7.RelativeSingularSheafification
public import HigherToposTheory.Chapter7.RelativeSingularToposCorollary

import HigherToposTheory.Chapter1.SimplicialQuillenAdjunctionCriterion
import HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter7.RelativeSingularSectionsSheaf

/-!
# Sheafification by relative realization, on mapping spaces

[HTT Theorem 7.1.4.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=720), printed p. 702.

Let `B` be the basis of open `F_σ` subsets of a paracompact Hausdorff space `X`, and let `F` be a
projectively cofibrant simplicial presheaf on `B`. The theorem says that the unit
`F ⟶ Sing_X |F|_X` exhibits `Sing_X |F|_X` as a sheafification of `F`. By HTT Definition 5.2.7.6
this is a statement on mapping spaces. We prove it in two forms, for every basis of paracompact
open sets which is closed under finite intersections and contains the empty set.

* `unit_mappingSpace_local`: precomposition with the unit is an isomorphism from the mapping
  space `Map(Sing_X |F|_X, H)` to `Map(F, H)` in the homotopy category of spaces, for every
  fibrant sheaf `H`.
* `isLocalizationMorphism_of_unit`: the statement in the ∞-category `N((SSet^{Bᵒᵖ})°)` of
  fibrant-cofibrant presheaves. An edge which represents the unit exhibits its target as a
  localization of its source with respect to the full subcategory of sheaves, in the sense of
  `IsLocalizationMorphism`. Such an edge exists (`exists_edge_isLocalizationMorphism_unit`).

HTT Lemma 7.1.4.2 is a hypothesis of the constructions for HTT Corollary 7.1.4.4 in
`HigherToposTheory.Chapter7.RelativeSingularToposCorollary`. It is supplied by
`relativeSheafUnitWeakEquivalence`.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory MorphismProperty Opposite SSet
open TopologicalSpace HigherToposTheory.SpacesOverBaseModel
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.RelativeSingularSheafification

noncomputable section

/-- **HTT Theorem 7.1.4.3**, on mapping spaces. The unit `F ⟶ Sing_X |F|_X` induces an isomorphism
on derived mapping spaces into every fibrant homotopy sheaf `H`. -/
theorem unit_mappingSpace_local
    {X : TopCat.{u}} [T2Space X] {B : Set (Opens X)}
    (hBasis : IsTopologicalBasis (Set.range fun W : B ↦ (W.1 : Set X)))
    (hInter : ∀ S : Finset B, RealizedCoveringNerve.intersection (id : B → B) S ∈ B)
    (hBot : (⊥ : Opens X) ∈ B)
    (hParacompact : ∀ W : B, ParacompactSpace W.1)
    (F : Bᵒᵖ ⥤ SSet.{u})
    [_hCof : letI := kanQuillenModelCategory.{u}
      letI := projectiveKanQuillenModelCategory Bᵒᵖ; IsCofibrant F]
    (H : Bᵒᵖ ⥤ SSet.{u})
    [hH : letI := kanQuillenModelCategory.{u}
      letI := projectiveKanQuillenModelCategory Bᵒᵖ; IsFibrant H]
    (hSheaf : letI := basisOpensSemilatticeInf hInter
      IsHomotopySheaf (basisOpensCover (B := B)) H) :
    letI := spacesOverBaseEnrichedOrdinaryCategory X
    letI := simplicialPresheafEnrichedOrdinaryCategory B
    letI := kanQuillenModelCategory.{u}
    letI := projectiveKanQuillenModelCategory Bᵒᵖ
    IsIso ((derivedMappingInto (simplicialPresheafSimplicialTensorCotensor B)
      (projectiveKanQuillen_isModelCompatible B) H).map
        ((MorphismProperty.Q (weakEquivalences (Bᵒᵖ ⥤ SSet.{u}))).map
          ((relativeRealizationAdjunction X B).unit.app F)).op) := by
  let := spacesOverBaseEnrichedOrdinaryCategory X
  let := simplicialPresheafEnrichedOrdinaryCategory B
  let := kanQuillenModelCategory.{u}
  let := projectiveKanQuillenModelCategory Bᵒᵖ
  let := spacesOverBaseModelCategory X B
  let : SemilatticeInf B := basisOpensSemilatticeInf hInter
  let adj := relativeRealizationAdjunction X B
  let Sg := enrichedUnderlying (relativeSingularOnBasisEnrichedFunctor X B)
  let T := simplicialPresheafSimplicialTensorCotensor B
  have hT : T.IsModelCompatible := projectiveKanQuillen_isModelCompatible B
  let QP := MorphismProperty.Q (weakEquivalences (Bᵒᵖ ⥤ SSet.{u}))
  let QO := MorphismProperty.Q (weakEquivalences (Over X))
  let RF := (relativeRealizationFunctor X B).obj F
  let fac := factorizationData (cofibrations (Bᵒᵖ ⥤ SSet.{u}))
    (trivialFibrations (Bᵒᵖ ⥤ SSet.{u})) (adj.unit.app F)
  let P := fac.Z
  let a : F ⟶ P := fac.i
  let q : P ⟶ Sg.obj RF := fac.p
  have haq : a ≫ q = adj.unit.app F := fac.fac
  have : Cofibration a := (cofibration_iff _).2 fac.hi
  have : IsCofibrant P := isCofibrant_of_cofibration a
  have hq : WeakEquivalence q := (weakEquivalence_iff _).2 fac.hp.2
  have hqO : WeakEquivalence ((adj.homEquiv P RF).symm q) :=
    isWeakEquivalence_relativeRealization_derivedCounit hBasis hInter hBot hParacompact RF P q
  have hcomp : (relativeRealizationFunctor X B).map a ≫ (adj.homEquiv P RF).symm q = 𝟙 RF := by
    rw [← adj.homEquiv_naturality_left_symm, haq, ← adj.homEquiv_id, Equiv.symm_apply_apply]
  have hRa : WeakEquivalence ((relativeRealizationFunctor X B).map a) :=
    weakEquivalence_of_postcomp_of_fac hcomp
  have hQ := relativeRealization_isQuillenAdjunction X B
  have hCofObj : ∀ (E : Bᵒᵖ ⥤ SSet.{u}) [IsCofibrant E],
      IsCofibrant ((relativeRealizationFunctor X B).obj E) := fun E _ ↦ by
    have := hQ
    exact hQ.isCofibrant_obj E
  have := hCofObj F
  have := hCofObj P
  let S : MorphismProperty (weakEquivalences (Bᵒᵖ ⥤ SSet.{u})).Localization :=
    MorphismProperty.ofHoms (fun _ : Unit ↦ QP.map a)
  have hSing : ∀ (Y : Over X) [IsFibrant (Sg.obj Y)], IsFibrantMappingLocal T hT S (Sg.obj Y) := by
    intro Y _ A A' f hf
    have hYf : IsFibrant Y := isFibrant_spacesOverBaseModelCategory X B Y
    have key : IsIso ((derivedMappingInto T hT (Sg.obj Y)).map (QP.map a).op) := by
      rw [isIso_derivedMappingInto_map_iff]
      have h1 : simplicialGeometricWeakEquivalences
          (eHomWhiskerRight SSet.{u} ((relativeRealizationFunctor X B).map a) Y) := by
        rw [← isIso_derivedMappingInto_map_iff (spacesOverBaseSimplicialTensorCotensor X)
          (spacesOverBase_isModelCompatible X B)]
        have : IsIso (QO.map ((relativeRealizationFunctor X B).map a)) :=
          (weakEquivalence_iff_localization_isIso _).1 hRa
        infer_instance
      have hn := enrichedAdjunctionHom_precomp adj a Y
      have hF : IsIso (enrichedAdjunctionHom adj F Y) :=
        relativeRealization_isIso_enrichedAdjunctionHom X B F Y
      have hP : IsIso (enrichedAdjunctionHom adj P Y) :=
        relativeRealization_isIso_enrichedAdjunctionHom X B P Y
      rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map] at h1 ⊢
      have hn' := congrArg
        (LeanFormalizations.Quasicategories.toKanHomotopyCategory.map) hn
      rw [Functor.map_comp, Functor.map_comp] at hn'
      exact (isIso_comp_left_iff (LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
        (enrichedAdjunctionHom adj P Y)) _).1 (hn' ▸ inferInstance)
    have aux : ∀ {E E' : (weakEquivalences (Bᵒᵖ ⥤ SSet.{u})).Localization} (g : E ⟶ E'),
        S g → IsIso ((derivedMappingInto T hT (Sg.obj Y)).map g.op) := by
      rintro _ _ _ ⟨⟨⟩⟩
      exact key
    exact aux f.unop hf
  -- a sheaf is linked to some `Sing_X Y` by projective weak equivalences of fibrant objects
  let R := CofibrantObject.HoCat.resolutionObj H
  let r : R ⟶ H := CofibrantObject.HoCat.pResolutionObj H
  have : IsFibrant R := isFibrant_of_fibration r
  have hrW : ∀ W, simplicialGeometricWeakEquivalences (r.app W) := by
    have h := (weakEquivalence_iff r).1 inferInstance
    rwa [projectiveKanQuillenModelCategory_geometricWeakEquivalences] at h
  have hSheafR : IsHomotopySheaf (basisOpensCover (B := B)) R :=
    (isHomotopySheaf_iff_of_weakEquivalence _ r hrW).2 hSheaf
  let η : R ⟶ Sg.obj ((relativeRealizationFunctor X B).obj R) := adj.unit.app R
  have hUnitR : WeakEquivalence η :=
    isWeakEquivalence_relativeRealization_unit_of_isHomotopySheaf
      hBasis hInter hBot hParacompact R hSheafR
  have hSgFib : IsFibrant (Sg.obj ((relativeRealizationFunctor X B).obj R)) :=
    relativeSingularPresheaf_isProjectivelyFibrant hInter _
  have hlocR : IsFibrantMappingLocal T hT S R :=
    (isFibrantMappingLocal_iff_of_weakEquivalence T hT S η).2 (hSing _)
  have hlocH : IsFibrantMappingLocal T hT S H :=
    (isFibrantMappingLocal_iff_of_weakEquivalence T hT S r).1 hlocR
  have hiso : IsIso ((derivedMappingInto T hT H).map (QP.map a).op) :=
    hlocH _ (MorphismProperty.ofHoms_iff _ _ |>.2 ⟨(), rfl⟩)
  have hqI : IsIso (QP.map q) := (weakEquivalence_iff_localization_isIso q).1 hq
  have hfac : QP.map (adj.unit.app F) = QP.map a ≫ QP.map q := by
    rw [← QP.map_comp, haq]
  change IsIso ((derivedMappingInto T hT H).map (QP.map (adj.unit.app F)).op)
  rw [hfac, op_comp, Functor.map_comp]
  infer_instance

/-- The vertices of the ∞-category of fibrant-cofibrant simplicial presheaves on `B` which are
homotopy sheaves. -/
@[expose] def homotopySheafObjects {X : TopCat.{u}} {B : Set (Opens X)}
    (hInter : ∀ S : Finset B, RealizedCoveringNerve.intersection (id : B → B) S ∈ B) :
    letI := simplicialPresheafEnrichedOrdinaryCategory B
    letI := projectiveKanQuillenModelCategory Bᵒᵖ
    ObjectProperty (bifibrantNerve (Bᵒᵖ ⥤ SSet.{u})).HomotopyCategory :=
  letI := simplicialPresheafEnrichedOrdinaryCategory B
  letI := projectiveKanQuillenModelCategory Bᵒᵖ
  letI := basisOpensSemilatticeInf hInter
  fun z ↦ IsHomotopySheaf (basisOpensCover (B := B))
    (BifibrantNerve.object (HomotopyCategory.objEquiv z))

/-- **HTT Theorem 7.1.4.3**, in the ∞-category of simplicial presheaves on `B`. Let `x` be a
fibrant replacement of `F` and `y` a cofibrant replacement of `Sing_X |F|_X`. An edge `x ⟶ y` which
represents the unit exhibits `y` as a sheafification of `x`. -/
theorem isLocalizationMorphism_of_unit
    {X : TopCat.{u}} [T2Space X] {B : Set (Opens X)}
    (hBasis : IsTopologicalBasis (Set.range fun W : B ↦ (W.1 : Set X)))
    (hInter : ∀ S : Finset B, RealizedCoveringNerve.intersection (id : B → B) S ∈ B)
    (hBot : (⊥ : Opens X) ∈ B)
    (hParacompact : ∀ W : B, ParacompactSpace W.1)
    (F : Bᵒᵖ ⥤ SSet.{u})
    [_hCof : letI := projectiveKanQuillenModelCategory Bᵒᵖ; IsCofibrant F] :
    letI := spacesOverBaseEnrichedOrdinaryCategory X
    letI := simplicialPresheafEnrichedOrdinaryCategory B
    letI := projectiveKanQuillenModelCategory Bᵒᵖ
    ∀ {x y : (bifibrantNerve (Bᵒᵖ ⥤ SSet.{u})) _⦋0⦌} (j : F ⟶ BifibrantNerve.object x)
      (_ : WeakEquivalence j)
      (k : BifibrantNerve.object y ⟶
        (enrichedUnderlying (relativeSingularOnBasisEnrichedFunctor X B)).obj
          ((relativeRealizationFunctor X B).obj F))
      (_ : WeakEquivalence k) (e : Edge x y)
      (_ : j ≫ BifibrantNerve.morphism e ≫ k = (relativeRealizationAdjunction X B).unit.app F),
      IsLocalizationMorphism (homotopySheafObjects hInter) (SSet.yonedaEquiv.symm e.edge) := by
  let := spacesOverBaseEnrichedOrdinaryCategory X
  let := simplicialPresheafEnrichedOrdinaryCategory B
  let := projectiveKanQuillenModelCategory Bᵒᵖ
  let : SemilatticeInf B := basisOpensSemilatticeInf hInter
  intro x y j hj k hk e he
  have hT := projectiveKanQuillen_isModelCompatible B
  have hC : IsSimplicialModelCategory.{u} (Bᵒᵖ ⥤ SSet.{u}) :=
    projectiveKanQuillen_isSimplicialModelCategory B
  have : (bifibrantNerve (Bᵒᵖ ⥤ SSet.{u})).Quasicategory := BifibrantNerve.quasicategory hC
  have hUnit := relativeRealization_unit_sheafification hBasis hInter hBot hParacompact F
  refine (isLocalizationMorphism_iff_isIso_precompose_edge _ e).2 ⟨?_, fun z hz ↦ ?_⟩
  · have hkW : ∀ W, simplicialGeometricWeakEquivalences (k.app W) := by
      have h := (weakEquivalence_iff k).1 hk
      rwa [projectiveKanQuillenModelCategory_geometricWeakEquivalences] at h
    exact (isHomotopySheaf_iff_of_weakEquivalence _ k hkW).2
      ((isHomotopySheaf_iff_of_kanValues _ _
        (fun W ↦ relativeSingularSet_kanComplex _ W.unop.1)).2 hUnit.1)
  · rw [BifibrantNerve.isIso_homotopyHomPrecompose_iff_derived hC _ hT,
      BifibrantNerve.toLocalization_map_homMk]
    let QP := MorphismProperty.Q (weakEquivalences (Bᵒᵖ ⥤ SSet.{u}))
    let D := derivedMappingInto (simplicialPresheafSimplicialTensorCotensor B) hT
      (BifibrantNerve.object z)
    have h : IsIso (D.map (QP.map ((relativeRealizationAdjunction X B).unit.app F)).op) :=
      unit_mappingSpace_local hBasis hInter hBot hParacompact F (BifibrantNerve.object z) hz
    have hjI : IsIso (QP.map j) := (weakEquivalence_iff_localization_isIso j).1 hj
    have hkI : IsIso (QP.map k) := (weakEquivalence_iff_localization_isIso k).1 hk
    have hfac : QP.map (BifibrantNerve.morphism e) =
        inv (QP.map j) ≫ QP.map ((relativeRealizationAdjunction X B).unit.app F) ≫
          inv (QP.map k) := by
      rw [← he]
      simp
    change IsIso (D.map (QP.map (BifibrantNerve.morphism e)).op)
    rw [hfac, op_comp, op_comp, D.map_comp, D.map_comp]
    infer_instance

/-- **HTT Theorem 7.1.4.3.** For a projectively cofibrant presheaf `F` on the basis of open `F_σ`
subsets of a paracompact Hausdorff space `X`, the unit `F ⟶ Sing_X |F|_X` exhibits `Sing_X |F|_X`
as a sheafification of `F`: it is represented, up to weak equivalences `j` and `k`, by an edge of
the ∞-category of simplicial presheaves which is a localization with respect to the sheaves. -/
theorem exists_edge_isLocalizationMorphism_unit
    {X : TopCat.{u}} [T2Space X] [ParacompactSpace X] (F : (paracompactOpens X)ᵒᵖ ⥤ SSet.{u})
    [_hCof : letI := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ; IsCofibrant F] :
    letI := spacesOverBaseEnrichedOrdinaryCategory X
    letI := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens X)
    letI := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ
    ∃ (x y : (bifibrantNerve ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u})) _⦋0⦌)
      (j : F ⟶ BifibrantNerve.object x)
      (k : BifibrantNerve.object y ⟶
        (enrichedUnderlying (relativeSingularOnBasisEnrichedFunctor X (paracompactOpens X))).obj
          ((relativeRealizationFunctor X (paracompactOpens X)).obj F)) (e : Edge x y),
      WeakEquivalence j ∧ WeakEquivalence k ∧
      j ≫ BifibrantNerve.morphism e ≫ k =
        (relativeRealizationAdjunction X (paracompactOpens X)).unit.app F ∧
      IsLocalizationMorphism (homotopySheafObjects (intersection_mem_paracompactOpens X))
        (SSet.yonedaEquiv.symm e.edge) := by
  let := spacesOverBaseEnrichedOrdinaryCategory X
  let := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens X)
  let := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ
  let C := (paracompactOpens X)ᵒᵖ ⥤ SSet.{u}
  let η := (relativeRealizationAdjunction X (paracompactOpens X)).unit.app F
  let G : C := (enrichedUnderlying (relativeSingularOnBasisEnrichedFunctor X
    (paracompactOpens X))).obj ((relativeRealizationFunctor X (paracompactOpens X)).obj F)
  have : IsFibrant G :=
    relativeSingularPresheaf_isProjectivelyFibrant (intersection_mem_paracompactOpens X) _
  let a := factorizationData (trivialCofibrations C) (fibrations C) (terminal.from F)
  let b := factorizationData (cofibrations C) (trivialFibrations C) (initial.to G)
  have : Cofibration a.i := (cofibration_iff _).2 a.hi.1
  have hai : WeakEquivalence a.i := (weakEquivalence_iff _).2 a.hi.2
  have : Fibration b.p := (fibration_iff _).2 b.hp.1
  have hbp : WeakEquivalence b.p := (weakEquivalence_iff _).2 b.hp.2
  have haC : IsCofibrant a.Z := isCofibrant_of_cofibration a.i
  have haF : IsFibrant a.Z := by
    rw [isFibrant_iff, Subsingleton.elim (terminal.from a.Z) a.p, fibration_iff]
    exact a.hp
  have hbC : IsCofibrant b.Z := by
    rw [isCofibrant_iff, Subsingleton.elim (initial.to b.Z) b.i, cofibration_iff]
    exact b.hi
  have hbF : IsFibrant b.Z := isFibrant_of_fibration b.p
  have sq₁ : CommSq η a.i (terminal.from G) (terminal.from a.Z) := ⟨Subsingleton.elim _ _⟩
  have : Fibration (terminal.from G) := (isFibrant_iff G).1 inferInstance
  have sq₂ : CommSq (initial.to b.Z) (initial.to a.Z) b.p sq₁.lift := ⟨Subsingleton.elim _ _⟩
  have : Cofibration (initial.to a.Z) := (isCofibrant_iff a.Z).1 inferInstance
  let x : BifibrantObject C := ⟨a.Z, ⟨haC, haF⟩⟩
  let y : BifibrantObject C := ⟨b.Z, ⟨hbC, hbF⟩⟩
  let f : x ⟶ y := ObjectProperty.homMk sq₂.lift
  let vx : (bifibrantNerve C) _⦋0⦌ := (simplicialNerveVertexEquiv _).symm x
  let vy : (bifibrantNerve C) _⦋0⦌ := (simplicialNerveVertexEquiv _).symm y
  let e : Edge vx vy := nerveEdgeOfHom f
  have he : BifibrantNerve.morphism e = sq₂.lift :=
    congrArg (fun g : x ⟶ y ↦ g.hom) (homOfNerveEdge_nerveEdgeOfHom f)
  let j : F ⟶ BifibrantNerve.object vx := a.i
  let k : BifibrantNerve.object vy ⟶ G := b.p
  have hf : j ≫ BifibrantNerve.morphism e ≫ k = η := by
    rw [he]
    change a.i ≫ sq₂.lift ≫ b.p = η
    rw [sq₂.fac_right, sq₁.fac_left]
  exact ⟨vx, vy, j, k, e, hai, hbp, hf, isLocalizationMorphism_of_unit
    (isTopologicalBasis_paracompactOpens X) (intersection_mem_paracompactOpens X)
    empty_mem_paracompactOpenBasis
    (fun W ↦ paracompactSpace_of_mem_paracompactOpenBasis W.2) F j hai k hbp e hf⟩

/-- HTT Lemma 7.1.4.2 in the form of the hypothesis `RelativeSheafUnitWeakEquivalence` of the
constructions for HTT Corollary 7.1.4.4. -/
theorem relativeSheafUnitWeakEquivalence (X : TopCat.{u}) [T2Space X] [ParacompactSpace X] :
    RelativeSheafUnitWeakEquivalence X := by
  let := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ
  let := basisOpensSemilatticeInf (intersection_mem_paracompactOpens X)
  intro F _ hF hSheaf
  have h := isWeakEquivalence_relativeRealization_unit_of_isHomotopySheaf_paracompactOpens F
    ((isHomotopySheaf_iff_of_kanValues _ F ((isProjectivelyFibrant_iff_kanValues F).1 hF)).2 hSheaf)
  rw [weakEquivalence_iff, projectiveKanQuillenModelCategory_geometricWeakEquivalences] at h
  exact h

end

end HigherToposTheory.RelativeSingularSheafification
