module

public import HigherToposTheory.Chapter7.HomotopyGroupCommGrpNatural
public import HigherToposTheory.Chapter7.HomotopyGroupGrp
public import HigherToposTheory.Chapter7.CechNerveGroupNaturality
import HigherToposTheory.Chapter7.LoopGroupComparison
import HigherToposTheory.Chapter7.HomotopyGroupFunctors
import all HigherToposTheory.Chapter6.GroupoidResolutionMappings
import all HigherToposTheory.Chapter7.FunctorFilteredColimits
import all HigherToposTheory.Chapter7.IteratedLoopObjects
import all HigherToposTheory.Chapter7.HomotopyGroupBasePoint
import all HigherToposTheory.Chapter7.HomotopyGroupCommGrp
import all HigherToposTheory.Chapter7.HomotopyGroupCommGrpNatural
import all HigherToposTheory.Chapter7.GroupObjectMultiplication
import all HigherToposTheory.Chapter7.CechNerveGroupNaturality

/-!
# The functor `π₁` to group objects
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint boundaryLastVertex)
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial MonObj

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Čech nerves in functor categories -/

section CechNerve

variable {C : SSet.{u}} [C.Quasicategory] {Z : SSet.{u}}

/-- An augmented simplicial object of `Fun(Z, C)` is a Čech nerve if all its values are. -/
theorem isCechNerve_functor_of_pointwise (W : AugmentedSimplicialObjectIn ((ihom Z).obj C))
    (h : ∀ z : Z _⦋0⦌, IsCechNerve (W ≫ evalAtVertex z C)) : IsCechNerve W := by
  have : ((ihom Z).obj C).Quasicategory := functorSimplicialSet_quasicategory Z C
  rw [isCechNerve_iff]
  refine ⟨fun n S T s hU hI ↦ isLimitDiagram_functor_of_pointwise _ fun z ↦ ?_,
    isLimitDiagram_functor_of_pointwise _ fun z ↦ ?_⟩
  · exact ((isCechNerve_iff _).1 (h z)).1 n S T s hU hI
  · exact ((isCechNerve_iff _).1 (h z)).2

/-- The Čech nerves of the values of a functor `G : Z ⟶ C_*`, as one augmented simplicial object of
`Fun(Z, C)`. -/
def cechNerveFamily (hL : GroupoidResolution.HasZeroTruncationLimits C)
    (G : Z ⟶ (pointedObjects C : SSet.{u})) : AugmentedSimplicialObjectIn ((ihom Z).obj C) :=
  SliceClassification.swapFamily (G ≫ (pointedObjects C).ι ≫ cechNerveFunctor C hL)

theorem cechNerveFamily_evalAtVertex (hL : GroupoidResolution.HasZeroTruncationLimits C)
    (G : Z ⟶ (pointedObjects C : SSet.{u})) (z : Z _⦋0⦌) :
    cechNerveFamily hL G ≫ evalAtVertex z C =
      (functionSpaceVertexEquiv augmentedSimplicialObjectIndex.{u} C).symm
        ((cechNerveFunctor C hL).app (op ⦋0⦌) (G.app (op ⦋0⦌) z).1) :=
  SliceClassification.swapFamily_evaluation _ z

/-- The family of Čech nerves is the Čech nerve of the natural transformation of base points. -/
theorem isCechNerveOf_cechNerveFamily (hL : GroupoidResolution.HasZeroTruncationLimits C)
    (G : Z ⟶ (pointedObjects C : SSet.{u})) :
    IsCechNerveOf (cechNerveFamily hL G) (basePointEdge G) := by
  refine ⟨isCechNerve_functor_of_pointwise _ fun z ↦ ?_, ?_⟩
  · rw [cechNerveFamily_evalAtVertex]
    exact (isCechNerveOf_cechNerveFunctor C hL _).1
  · have h : augmentationEdgeMap ≫ cechNerveFamily hL G =
        SliceClassification.swapFamily (G ≫ (pointedObjects C).ι) := by
      rw [cechNerveFamily, SliceClassification.comp_swapFamily, Category.assoc, Category.assoc]
      change SliceClassification.swapFamily (G ≫ (pointedObjects C).ι ≫ cechNerveFunctor C hL ≫
        cechAugmentationRestriction C) = _
      rw [cechNerveFunctor_comp_augmentationRestriction, Category.comp_id]
    rw [augmentationEdgeMap_comp] at h
    exact (Equiv.apply_symm_apply _ _).symm.trans (congrArg SSet.yonedaEquiv h)

end CechNerve

section EilenbergMacLane

variable {C : SSet.{u}} [C.Quasicategory] [CartesianMonoidalCategory (discreteObjectsCategory C)]
  [CartesianMonoidalCategory C.HomotopyCategory] (hC : ConnectivityAmbient C)

private theorem hasIdComponents_simplicialObjectCompIso {C D : SSet.{u}} (U : SimplicialObjectIn C)
    (F : C ⟶ D) : HasIdComponents (homotopySimplicialObjectCompIso U F) :=
  (hasIdComponents_mapHomotopyCategoryCompIso U F).whiskerLeft _

omit [CartesianMonoidalCategory (discreteObjectsCategory C)] in
/-- The Čech nerve of a point of `C` has the lifting property for pairs of morphisms. -/
private theorem liftsFacePairs_discreteCechNerve
    (z : (eilenbergMacLaneObjects C 1 : SSet.{u}) _⦋0⦌) :
    LiftsFacePairs (homotopySimplicialObject (discreteCechNerve hC z ≫ (truncatedObjects 0 C).ι)) := by
  have hC' := hC.admitsFiniteColimits_op
  have hW := isCechNerveOf_cechNerveFunctor C hC.hasZeroTruncationLimits z.1
  have hs := isFinal_of_mem_pointedObjects (eilenbergMacLaneObjects_le_pointedObjects 1 _ z.2)
  obtain ⟨P⟩ := nonempty_slicePullback hC.isCartesianFibration (arrowVertexEdge z.1)
  obtain ⟨q, hq, hlim⟩ := hC.exists_isLimitDiagram (∂Δ[2] : SSet.{u})
    (SSet.const ((arrowEndpoint C 1).app (op ⦋0⦌) z.1))
  have := (hasFiniteProductDiagrams_overcategory hC'
    ((arrowEndpoint C 1).app (op ⦋0⦌) z.1)).hasFiniteProducts
  let _ : CartesianMonoidalCategory (simplicialOvercategory (SSet.const
      ((arrowEndpoint C 1).app (op ⦋0⦌) z.1) : (Δ[0] : SSet.{u}) ⟶ C)).HomotopyCategory :=
    .ofHasFiniteProducts
  have := P.preservesFiniteProducts_fibreFunctor hC' hs
  let _ : P.fibreFunctor.Monoidal := .ofChosenFiniteProducts _
  have h := (hW.hasFaceMultiplication_cotensorEvaluation (isCartesianFibration_of_admits hC') hs P
    hq hlim).2
  rw [discreteCechNerve_ι, cechUnderlyingGroupoid_vertex_eq]
  exact h

private theorem comparison_eq {D E : Type*} [Category* D] [Category* E] (I : D ⥤ E) {a b c : D}
    (h₁ : a = b) (f : b ≅ c) {x y w w' : E} (h₂ : I.obj a = x) (φ : x ⟶ w) (h₃ : I.obj b = y)
    {g : y ⟶ w'} {x' : E} {ψ : x' ⟶ w} (h₄ : y = x') (h₅ : x' = x) (h : w' = w)
    (hg : g ≫ eqToHom h = eqToHom h₄ ≫ ψ) (hψ : ψ = eqToHom h₅ ≫ φ) :
    (I.mapIso (eqToIso h₁ ≪≫ f)).inv ≫ eqToHom h₂ ≫ φ =
      (I.map f.inv ≫ eqToHom h₃ ≫ g) ≫ eqToHom h := by
  subst h₁ hψ h₂ h₅ h₃
  simp [hg]

/-- The property `MulFaces` for the composite of two functors which preserve finite products. -/
private theorem MulFaces.map_comp {A B D : Type*} [Category* A] [Category* B] [Category* D]
    [CartesianMonoidalCategory A] [CartesianMonoidalCategory B] [CartesianMonoidalCategory D]
    (F : A ⥤ B) (K : B ⥤ D) [F.Monoidal] [K.Monoidal] [_inst : (F ⋙ K).Monoidal] {M : A} [MonObj M]
    {S : SimplicialObject B} {i : S.obj (op ⦋1⦌) ⟶ F.obj M}
    (h : @MulFaces _ _ _ S _ (F.monObjObj M) i) :
    @MulFaces _ _ _ (S ⋙ K) ((F ⋙ K).obj M) (@Functor.monObjObj _ _ _ _ _ _ (F ⋙ K)
      _inst.toLaxMonoidal M _) (K.map i) := by
  obtain rfl : _inst = Functor.Monoidal.instComp F K := Subsingleton.elim _ _
  let _ := F.monObjObj M
  let _ := K.monObjObj (F.obj M)
  let _ := (F ⋙ K).monObjObj M
  have h' : IsMonHom (M := K.obj (F.obj M)) (N := (F ⋙ K).obj M) (𝟙 (K.obj (F.obj M))) := by
    constructor
    · refine (Category.comp_id _).trans ?_
      change Functor.LaxMonoidal.ε K ≫ K.map (Functor.LaxMonoidal.ε F ≫ F.map η) =
        (Functor.LaxMonoidal.ε K ≫ K.map (Functor.LaxMonoidal.ε F)) ≫ K.map (F.map η)
      rw [K.map_comp, Category.assoc]
    · rw [Category.comp_id, id_tensorHom_id, Category.id_comp]
      change Functor.LaxMonoidal.μ K _ _ ≫ K.map (Functor.LaxMonoidal.μ F M M ≫ F.map μ) =
        (Functor.LaxMonoidal.μ K _ _ ≫ K.map (Functor.LaxMonoidal.μ F M M)) ≫ K.map (F.map μ)
      rw [K.map_comp, Category.assoc]
  have := (MulFaces.map K h).comp_isMonHom (G' := (F ⋙ K).obj M) (𝟙 (K.obj (F.obj M)))
  rwa [Category.comp_id] at this

private theorem MulFaces.map_comp_iso {A B D : Type*} [Category* A] [Category* B] [Category* D]
    [CartesianMonoidalCategory A] [CartesianMonoidalCategory B] [CartesianMonoidalCategory D]
    (F : A ⥤ B) (K : B ⥤ D) [F.Monoidal] [K.Monoidal] [_inst : (F ⋙ K).Monoidal] {M : A} [MonObj M]
    {S : SimplicialObject B} (i : S.obj (op ⦋1⦌) ≅ F.obj M)
    (h : @MulFaces _ _ _ S _ (F.monObjObj M) i.hom) {S' : SimplicialObject D} (e : S' ≅ S ⋙ K) :
    @MulFaces _ _ _ S' ((F ⋙ K).obj M) (@Functor.monObjObj _ _ _ _ _ _ (F ⋙ K)
      _inst.toLaxMonoidal M _) (e.app (op ⦋1⦌) ≪≫ K.mapIso i).hom :=
  letI := @Functor.monObjObj _ _ _ _ _ _ (F ⋙ K) _inst.toLaxMonoidal M _
  (MulFaces.map_comp F K h).comp_hom e.hom

/-- Two images of groups, whose multiplications are given by faces, are isomorphic as groups. -/
private theorem isMonHom_of_mulFaces_map {A B D N : Type*} [Category* A] [Category* B] [Category* D]
    [Category* N] [CartesianMonoidalCategory A] [CartesianMonoidalCategory B]
    [CartesianMonoidalCategory D] [CartesianMonoidalCategory N] (I : N ⥤ D) [I.Monoidal] {T a : N}
    [GrpObj T] {S₀ : SimplicialObject N} (h₁ : S₀.obj (op ⦋1⦌) = a) (f : a ≅ T)
    (ha : MulFaces S₀ (eqToHom h₁ ≫ f.hom)) (hS : LiftsFacePairs (S₀ ⋙ I))
    (F : A ⥤ B) (K : B ⥤ D) [F.Monoidal] [K.Monoidal] (hFK : (F ⋙ K).Monoidal) {M : A} [GrpObj M]
    {S : SimplicialObject B} (i : S.obj (op ⦋1⦌) ≅ F.obj M)
    (h : @MulFaces _ _ _ S _ (F.monObjObj M) i.hom) (e : S₀ ⋙ I ≅ S ⋙ K)
    {φ : I.obj T ⟶ (F ⋙ K).obj M} (hφ : (I.mapIso (eqToIso h₁ ≪≫ f)).inv ≫
      (e.app (op ⦋1⦌) ≪≫ K.mapIso i).hom = φ) :
    @IsMonHom _ _ _ _ _ (I.monObjObj T) (@Functor.monObjObj _ _ _ _ _ _ (F ⋙ K) hFK.toLaxMonoidal
      M _) φ := by
  subst hφ
  let _ : GrpObj (I.obj T) := I.grpObjObj
  let _ : GrpObj ((F ⋙ K).obj M) := @Functor.grpObjObj _ _ _ _ _ _ (F ⋙ K) hFK _ _
  have ha' : MulFaces (S₀ ⋙ I) (G := I.obj T) (I.mapIso (eqToIso h₁ ≪≫ f)).hom := ha.map I
  have hb := MulFaces.map_comp_iso F K (_inst := hFK) i h e
  exact isMonHom_of_mul_faces hS (G' := (F ⋙ K).obj M) (I.mapIso (eqToIso h₁ ≪≫ f))
    (e.app (op ⦋1⦌) ≪≫ K.mapIso i) ha' hb

omit [CartesianMonoidalCategory (discreteObjectsCategory C)]
  [CartesianMonoidalCategory C.HomotopyCategory] in
/-- The functor `v ↦ W₁` underlying the family `W` of Čech nerves. -/
private theorem functionSpaceVertexEquiv_discreteCechLoop :
    functionSpaceVertexEquiv _ C (discreteCechLoop hC ≫ (truncatedObjects 0 C).ι) =
      (cechNerveFamily hC.hasZeroTruncationLimits (Subcomplex.homOfLE
        (eilenbergMacLaneObjects_le_pointedObjects (C := C) 1))).forget.app (op ⦋0⦌)
          (simplexVertex 1) := by
  let k := simplicialObjectAugmentationInclusion.{u}
  let W := cechNerveFamily hC.hasZeroTruncationLimits (Subcomplex.homOfLE
    (eilenbergMacLaneObjects_le_pointedObjects (C := C) 1))
  have h : W.forget.app (op ⦋0⦌) (simplexVertex 1) =
      W.app (op ⦋0⦌) (k.app (op ⦋0⦌) (simplexVertex 1)) := rfl
  refine Eq.trans ?_ h.symm
  rw [show W = SliceClassification.swapFamily _ from rfl, SliceClassification.swapFamily_app]
  rw [discreteCechLoop_ι, cechUnderlyingGroupoid, evalAtDegree]
  refine congrArg _ ?_
  simp only [Category.assoc]
  exact congrArg (fun k ↦ _ ≫ _ ≫ cechNerveFunctor C hC.hasZeroTruncationLimits ≫ k)
    (SliceClassification.pre_evaluation _ _)

/-- **The group structure of `π₁`, naturally, before the truncation.** Let `x` be the functor
`(1 ⟶ x) ↦ x` on `EM_1(C)`, an object of `Fun(EM_1(C), C)`, and let `q` be a limit cone which
computes the cotensor `x ^ S¹`, a group object of the slice over `x`. Let `m : EM_1(C) ⟶ C` be the
functor which underlies its pullback along the base points `1 ⟶ x`. Then the functor to
`Grp(Disc C)` of
[HTT Proposition 7.2.2.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=746) is naturally
isomorphic to `m` by an isomorphism whose value at every `z` is a homomorphism. -/
theorem exists_natIso_eilenbergMacLaneGrpFunctor [(discreteObjectsInclusion C).Monoidal]
    [CartesianMonoidalCategory (simplicialOvercategory (SSet.const
      (functionSpaceVertexEquiv _ C (Subcomplex.homOfLE (eilenbergMacLaneObjects_le_pointedObjects
        (C := C) 1) ≫ pointedObjectsTarget C)) : (Δ[0] : SSet.{u}) ⟶
      (ihom (eilenbergMacLaneObjects C 1 : SSet.{u})).obj C)).HomotopyCategory]
    (P : SlicePullback (SSet.const _) (SSet.const _) (SSet.yonedaEquiv.symm
      (basePointEdge (Subcomplex.homOfLE
        (eilenbergMacLaneObjects_le_pointedObjects (C := C) 1))).edge))
    [hP : ∀ z, (P.fibreFunctorAt z).Monoidal]
    {q : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[2] : SSet.{u}) ⟶
      (ihom (eilenbergMacLaneObjects C 1 : SSet.{u})).obj C}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const _) (hlim : IsLimitDiagram q)
    (m : (eilenbergMacLaneObjects C 1 : SSet.{u}) ⟶ C)
    (hm : functionSpaceVertexEquiv _ C m =
      (simplicialOvercategoryProjection _).app (op ⦋0⦌) (P.functor.app (op ⦋0⦌)
        (cotensorEvaluation q hq (boundaryLastVertex 1)))) :
    letI := functorSimplicialSet_quasicategory (eilenbergMacLaneObjects C 1 : SSet.{u}) C
    letI := sphereEvaluationGrpObj (n := 0) hq hlim
    ∃ A : eilenbergMacLaneGrpFunctor hC ⋙ Grp.forget _ ⋙
        discreteObjectsInclusion C ≅ mapHomotopyCategory m,
      ∀ (z : (eilenbergMacLaneObjects C 1 : SSet.{u}) _⦋0⦌)
        (h : (mapHomotopyCategory m).obj (HomotopyCategory.mk z) = (P.fibreFunctorAt z).obj
          (HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex 1)))),
        letI := (discreteObjectsInclusion C).monObjObj
          ((eilenbergMacLaneGrpFunctor hC).obj (HomotopyCategory.mk z)).X
        letI := (P.fibreFunctorAt z).monObjObj
          (HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex 1)))
        IsMonHom (M := (discreteObjectsInclusion C).obj
          ((eilenbergMacLaneGrpFunctor hC).obj (HomotopyCategory.mk z)).X)
          (N := (P.fibreFunctorAt z).obj
            (HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex 1))))
          (A.hom.app (HomotopyCategory.mk z) ≫ eqToHom h) := by
  let Z : SSet.{u} := eilenbergMacLaneObjects C 1
  let G : Z ⟶ (pointedObjects C : SSet.{u}) :=
    Subcomplex.homOfLE (eilenbergMacLaneObjects_le_pointedObjects 1)
  have hC' := hC.admitsFiniteColimits_op
  have : Z.Quasicategory := fullSubcategory_quasicategory _
  have : ((ihom Z).obj C).Quasicategory := functorSimplicialSet_quasicategory Z C
  have hD := FunctorFilteredColimits.admitsFiniteLimits_functor Z C hC'
  let _ := sphereEvaluationGrpObj (n := 0) hq hlim
  let W := HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex 1))
  have hs := isFinal_basePointEdge_source G
  -- Finite products in the homotopy category of `Fun(Z, C)`.
  have := (hasFiniteProductDiagrams_of_admits hD).hasFiniteProducts
  let _ : CartesianMonoidalCategory ((ihom Z).obj C).HomotopyCategory := .ofHasFiniteProducts
  have := P.preservesFiniteProducts_fibreFunctor hD hs
  let _ : P.fibreFunctor.Monoidal := .ofChosenFiniteProducts _
  have hev (z : Z _⦋0⦌) : PreservesFiniteProducts (mapHomotopyCategory (evalAtVertex z C)) := by
    refine preservesFiniteProducts_mapHomotopyCategory _ fun A _ d ↦ ?_
    obtain ⟨q, hq, hlim, h⟩ := exists_pointwiseLimitDiagram d fun z ↦
      hasFiniteProductDiagrams_of_admits hC' A (d ≫ evalAtVertex z C)
    exact ⟨q, hq, hlim, h z⟩
  let _ (z : Z _⦋0⦌) : (mapHomotopyCategory (evalAtVertex z C)).Monoidal :=
    .ofChosenFiniteProducts _
  -- The comparison in `Fun(Z, C)`.
  let V := cechNerveFamily hC.hasZeroTruncationLimits G
  have hV := isCechNerveOf_cechNerveFamily hC.hasZeroTruncationLimits G
  let _ := P.fibreFunctor.monObjObj W
  obtain ⟨i, hi⟩ := (hV.hasFaceMultiplication_cotensorEvaluation
    (isCartesianFibration_of_admits hD) hs P hq hlim).1
  obtain ⟨j, hj⟩ := exists_natIso_mulFaces_eilenbergMacLaneOneToGrp hC
  obtain ⟨ε, hε⟩ : ∃ ε : Edge (V.forget.app (op ⦋0⦌) (simplexVertex 1))
      ((simplicialOvercategoryProjection _).app (op ⦋0⦌) (P.functor.app (op ⦋0⦌)
        (cotensorEvaluation q hq (boundaryLastVertex 1)))), homMk ε = i.hom :=
    exists_edge_homMk' _
  obtain ⟨B, hB⟩ := exists_natIso_of_edge ε (fun z ↦ by
      have : IsIso (homMk ε) := hε ▸ inferInstanceAs (IsIso i.hom)
      exact inferInstanceAs (IsIso ((mapHomotopyCategory (evalAtVertex z C)).map (homMk ε))))
    (discreteCechLoop hC ≫ (truncatedObjects 0 C).ι) m
    (functionSpaceVertexEquiv_discreteCechLoop hC) hm
  let I := discreteObjectsInclusion C
  let A : eilenbergMacLaneGrpFunctor hC ⋙ Grp.forget _ ⋙ I ≅ mapHomotopyCategory m :=
    Functor.isoWhiskerRight j.symm I ≪≫
      (IntervalCorrespondence.mapHomotopyCategoryCompIso (discreteCechLoop hC)
        (truncatedObjects 0 C).ι).symm ≪≫ B
  refine ⟨A, fun z h ↦ ?_⟩
  obtain ⟨h₁, hj⟩ := hj z
  let T := (eilenbergMacLaneGrpFunctor hC).obj (HomotopyCategory.mk z)
  let S := homotopySimplicialObject (discreteCechNerve hC z)
  have hnerve : discreteCechNerve hC z ≫ (truncatedObjects 0 C).ι =
      V.forget ≫ evalAtVertex z C := by
    rw [discreteCechNerve_ι, cechUnderlyingGroupoid_vertex_eq]
    exact (congrArg AugmentedSimplicialObjectIn.forget
      (cechNerveFamily_evalAtVertex hC.hasZeroTruncationLimits G z)).symm
  let e : S ⋙ I ≅ homotopySimplicialObject V.forget ⋙ mapHomotopyCategory (evalAtVertex z C) :=
    (homotopySimplicialObjectCompIso _ _).symm ≪≫
      eqToIso (congrArg homotopySimplicialObject hnerve) ≪≫ homotopySimplicialObjectCompIso _ _
  have he : HasIdComponents e := (hasIdComponents_simplicialObjectCompIso _ _).symm.trans
    ((hasIdComponents_eqToIso _).trans (hasIdComponents_simplicialObjectCompIso _ _))
  have hS : LiftsFacePairs (S ⋙ I) :=
    (liftsFacePairs_discreteCechNerve hC z).of_iso (homotopySimplicialObjectCompIso _ _).symm
  obtain ⟨k, hk⟩ := he (op ⦋1⦌)
  obtain ⟨k', hk'⟩ := (hasIdComponents_mapHomotopyCategoryCompIso (discreteCechLoop hC)
    (truncatedObjects 0 C).ι).symm (HomotopyCategory.mk z)
  have hz := congrArg HomotopyCategory.mk ((evalAtVertex_app_functionSpaceVertexEquiv
    (discreteCechLoop hC ≫ (truncatedObjects 0 C).ι) z).symm.trans
      (congrArg _ (functionSpaceVertexEquiv_discreteCechLoop hC)))
  have h₂ : (e.app (op ⦋1⦌) ≪≫ (mapHomotopyCategory (evalAtVertex z C)).mapIso i).hom =
      eqToHom k ≫ (mapHomotopyCategory (evalAtVertex z C)).map i.hom :=
    congrArg (· ≫ (mapHomotopyCategory (evalAtVertex z C)).map i.hom) hk
  have h₃ : A.hom.app (HomotopyCategory.mk z) =
      I.map (j.app (HomotopyCategory.mk z)).inv ≫ eqToHom k' ≫ B.hom.app (HomotopyCategory.mk z) :=
    congrArg (fun f ↦ I.map (j.app (HomotopyCategory.mk z)).inv ≫ f ≫
      B.hom.app (HomotopyCategory.mk z)) hk'
  have h₄ : homMk (ε.map (evalAtVertex z C)) =
      𝟙 _ ≫ (mapHomotopyCategory (evalAtVertex z C)).map i.hom :=
    (congrArg (mapHomotopyCategory (evalAtVertex z C)).map hε).trans (Category.id_comp _).symm
  have h₅ := comparison_eq I h₁ (j.app (HomotopyCategory.mk z)) k
    ((mapHomotopyCategory (evalAtVertex z C)).map i.hom) k' hz rfl h (hB z hz h) h₄
  exact isMonHom_of_mulFaces_map I (T := T.X) (S₀ := S) h₁ (j.app (HomotopyCategory.mk z)) hj hS
    P.fibreFunctor (mapHomotopyCategory (evalAtVertex z C)) (hP z) (M := W)
    (S := homotopySimplicialObject V.forget) i hi e
    (((congrArg (_ ≫ ·) h₂).trans h₅).trans (congrArg (· ≫ eqToHom h) h₃.symm))

end EilenbergMacLane

end

end HigherToposTheory
