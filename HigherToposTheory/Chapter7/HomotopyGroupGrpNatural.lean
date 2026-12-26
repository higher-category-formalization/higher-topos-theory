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
# The homotopy group functor `π₁` to group objects

This is clause (2) of
[HTT Proposition 7.2.2.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=746) (April 9, 2017,
printed p. 728) as a statement about the functor `π₁`. Let `X` be an ∞-topos. The functor `π₁` on
`EM_1(X)` takes `v : 1 ⟶ x` to the pullback `v^* π₁(x)` of the homotopy group of
[Definition 6.5.1.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=676). We prove that it
lifts to an equivalence from `EM_1(X)` to the nerve of `Grp(Disc X)`, and that the group structure
of its value at `v` is the pullback of the one of `π₁(x)`, whose multiplication is induced by the
comultiplication of the circle.

For the homotopy groups of degree at least two
(`HigherToposTheory.Chapter7.HomotopyGroupCommGrpNatural`) the comparison of the group structures
follows from the naturality, by the Eckmann-Hilton argument. This argument is not available here,
where the group `G` and its opposite are both natural structures. Instead the comparison
`IsCechNerveOf.hasFaceMultiplication_cotensorEvaluation` of the fundamental group with the Čech
nerve of a point is applied in the ∞-category `Fun(EM_1(X), X)`, to the natural transformation given
by the points `1 ⟶ x`, and then evaluated at each of them.

- `isCechNerveOf_cechNerveFamily`: Čech nerves in functor categories are formed pointwise.
- `exists_natIso_eilenbergMacLaneGrpFunctor`: the comparison, naturally, before the truncation
  `x ^ S¹ ⟶ π₁(x)`.
- `exists_natIso_eilenbergMacLaneOne_homotopyGroup`: the comparison after the truncation.
- `IsInfinityTopos.exists_homotopyGroupFunctor_grp_natural`: the equivalence.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint boundaryLastVertex)
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial MonObj

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Transport of group structures -/

section TransportStructure

/-- **Transport of structure along a natural isomorphism.** Let `T` be a functor to group objects
and `A` a natural isomorphism from its underlying functor to `U`. Then `U` lifts to a functor `T'`
to group objects, equal to `U` after forgetting the structure, such that `A` is an isomorphism
`T ≅ T'`. -/
private theorem exists_grpFunctor_of_iso {K D : Type*} [Category* K] [Category* D]
    [CartesianMonoidalCategory D] {T : K ⥤ Grp D} {U : K ⥤ D}
    (A : T ⋙ Grp.forget D ≅ U) :
    ∃ (T' : K ⥤ Grp D) (B : T ≅ T') (h : T' ⋙ Grp.forget D = U),
      ∀ z, (B.hom.app z).hom.hom ≫ eqToHom (Functor.congr_obj h z) = A.hom.app z := by
  let a (z : K) : (T.obj z).X ≅ U.obj z := A.app z
  let G (z : K) : GrpObj (U.obj z) := .ofIso (a z)
  have hA (z : K) : letI := G z; IsMonHom (a z).hom := isMonHom_ofIso (a z)
  let c (z : K) : Grp D := @Grp.mk D _ _ (U.obj z) (G z)
  let β (z : K) : T.obj z ≅ c z :=
    letI := G z
    Grp.mkIso (H := c z) (a z) (hA z).one_hom (hA z).mul_hom
  let T' : K ⥤ Grp D :=
    { obj := c
      map f := (β _).inv ≫ T.map f ≫ (β _).hom
      map_id z := by rw [T.map_id, Category.id_comp, Iso.inv_hom_id]
      map_comp f g := by
        rw [T.map_comp, Category.assoc, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc] }
  have hmap {z w : K} (f : z ⟶ w) : (T' ⋙ Grp.forget D).map f = U.map f := by
    change (A.app z).inv ≫ (T.map f).hom.hom ≫ (A.app w).hom = U.map f
    rw [Iso.inv_comp_eq]
    exact A.hom.naturality f
  have hT' : T' ⋙ Grp.forget D = U :=
    CategoryTheory.Functor.ext (fun z ↦ Eq.refl (U.obj z)) fun z w f ↦
      (hmap f).trans ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine ⟨T', NatIso.ofComponents β fun f ↦ ?_, hT', fun z ↦ ?_⟩
  · exact (Iso.hom_inv_id_assoc _ _).symm
  · exact Category.comp_id (A.hom.app z)

end TransportStructure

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
    LiftsFacePairs
      (homotopySimplicialObject (discreteCechNerve hC z ≫ (truncatedObjects 0 C).ι)) := by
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

/-- **The homotopy group `π₁`, naturally.** Let `x` be the functor `(1 ⟶ x) ↦ x` on `EM_1(C)`,
an object of `Fun(EM_1(C), C)`. Let `τ : x ^ S¹ ⟶ t` be a morphism over `x` whose values are
`1`-connective, where the values of `t ⟶ x` are `0`-truncated. So `t` is `π₁(x)`. Let `m` be the
functor `v ↦ v^* t` which underlies the pullback of `t` along the base points `1 ⟶ x`. Then the
functor to `Grp(Disc C)` of
[HTT Proposition 7.2.2.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=746) is naturally
isomorphic to `m`. The value of the isomorphism at every `z` is a homomorphism, for the group
structure of `t(z)` for which `τ(z)` is a homomorphism. Here `m(z)` is identified with the pullback
of `t(z)` by any natural isomorphism `θ` as in `SlicePullback.nonempty_fibreFunctorAt_iso`. -/
theorem exists_natIso_eilenbergMacLaneOne_homotopyGroup [(discreteObjectsInclusion C).Monoidal]
    (P : SlicePullback (SSet.const _) (SSet.const (eilenbergMacLaneTargetVertex C 1))
      (SSet.yonedaEquiv.symm (basePointEdge (Subcomplex.homOfLE
        (eilenbergMacLaneObjects_le_pointedObjects (C := C) 1))).edge))
    {q : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[2] : SSet.{u}) ⟶
      (ihom (eilenbergMacLaneObjects C 1 : SSet.{u})).obj C}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const (eilenbergMacLaneTargetVertex C 1))
    (hlim : IsLimitDiagram q)
    {t : (simplicialOvercategory (SSet.const (eilenbergMacLaneTargetVertex C 1) :
      (Δ[0] : SSet.{u}) ⟶ (ihom (eilenbergMacLaneObjects C 1 : SSet.{u})).obj C)) _⦋0⦌}
    (τ : Edge (cotensorEvaluation q hq (boundaryLastVertex 1)) t)
    (hτ : ∀ z, IsNConnective 1
      ((τ.map (simplicialOvercategoryProjection _)).map (evalAtVertex z C)))
    (ht : ∀ z, IsTruncatedMorphism 0 ((overVertexEdgeStruct _ t).map (evalAtVertex z C)))
    (m : (eilenbergMacLaneObjects C 1 : SSet.{u}) ⟶ C)
    (hm : functionSpaceVertexEquiv _ C m =
      (simplicialOvercategoryProjection _).app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) t)) :
    ∃ A : eilenbergMacLaneGrpFunctor hC ⋙ Grp.forget _ ⋙
        discreteObjectsInclusion C ≅ mapHomotopyCategory m,
      ∀ (z : (eilenbergMacLaneObjects C 1 : SSet.{u}) _⦋0⦌)
        [CartesianMonoidalCategory (simplicialOvercategory (SSet.const
          ((evalAtVertex z C).app (op ⦋0⦌) (eilenbergMacLaneTargetVertex C 1)) :
            (Δ[0] : SSet.{u}) ⟶ C)).HomotopyCategory]
        {s' : C _⦋0⦌}
        {e' : Edge s' ((evalAtVertex z C).app (op ⦋0⦌) (eilenbergMacLaneTargetVertex C 1))}
        (P' : SlicePullback (SSet.const s') (SSet.const _) (SSet.yonedaEquiv.symm e'.edge))
        [P'.fibreFunctor.Monoidal]
        (θ : P.fibreFunctorAt z ≅
          mapHomotopyCategory (pointSliceMap (evalAtVertex z C) _) ⋙ P'.fibreFunctor)
        (hq' : simplicialJoinInr _ _ ≫ q ≫ evalAtVertex z C = SSet.const _)
        (hlim' : IsLimitDiagram (q ≫ evalAtVertex z C))
        [GrpObj (HomotopyCategory.mk (sliceValueAt z t))]
        (_ : letI := sphereEvaluationGrpObj (n := 0) hq' hlim'
          IsMonHom (homMk (cotensorEdgeAt z τ hq')))
        (h : (mapHomotopyCategory m).obj (HomotopyCategory.mk z) =
          (P.fibreFunctorAt z).obj (HomotopyCategory.mk t)),
        letI := (discreteObjectsInclusion C).monObjObj
          ((eilenbergMacLaneGrpFunctor hC).obj (HomotopyCategory.mk z)).X
        letI := P'.fibreFunctor.monObjObj
          (HomotopyCategory.mk (sliceValueAt z t))
        IsMonHom (M := (discreteObjectsInclusion C).obj
          ((eilenbergMacLaneGrpFunctor hC).obj (HomotopyCategory.mk z)).X)
          (N := P'.fibreFunctor.obj
            (HomotopyCategory.mk (sliceValueAt z t)))
          (A.hom.app (HomotopyCategory.mk z) ≫ eqToHom h ≫ θ.hom.app (HomotopyCategory.mk t)) := by
  let Z : SSet.{u} := eilenbergMacLaneObjects C 1
  let G : Z ⟶ (pointedObjects C : SSet.{u}) :=
    Subcomplex.homOfLE (eilenbergMacLaneObjects_le_pointedObjects 1)
  let g : ((ihom Z).obj C) _⦋0⦌ := eilenbergMacLaneTargetVertex C 1
  have hC' := hC.admitsFiniteColimits_op
  have : Z.Quasicategory := fullSubcategory_quasicategory _
  have : ((ihom Z).obj C).Quasicategory := functorSimplicialSet_quasicategory Z C
  have : (simplicialOvercategory
      (SSet.const g : (Δ[0] : SSet.{u}) ⟶ (ihom Z).obj C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hs := isFinal_basePointEdge_source G
  have hprod := hasFiniteProductDiagrams_overcategory
    (FunctorFilteredColimits.admitsFiniteLimits_functor Z C hC') g
  have := hprod.hasFiniteProducts
  let _ : CartesianMonoidalCategory (simplicialOvercategory
      (SSet.const g : (Δ[0] : SSet.{u}) ⟶ (ihom Z).obj C)).HomotopyCategory :=
    .ofHasFiniteProducts
  have (z : Z _⦋0⦌) := preservesFiniteProducts_fibreAt hC' hs P z
  let _ (z : Z _⦋0⦌) : (P.fibreFunctorAt z).Monoidal := .ofChosenFiniteProducts _
  let _ := sphereEvaluationGrpObj (n := 0) hq hlim
  let W := HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex 1))
  obtain ⟨m₀, hm₀⟩ := (functionSpaceVertexEquiv Z C).surjective
    ((simplicialOvercategoryProjection _).app (op ⦋0⦌) (P.functor.app (op ⦋0⦌)
      (cotensorEvaluation q hq (boundaryLastVertex 1))))
  obtain ⟨A₀, hA₀⟩ := exists_natIso_eilenbergMacLaneGrpFunctor hC P
    hq hlim m₀ hm₀
  have hz₀ (z : Z _⦋0⦌) : (mapHomotopyCategory m₀).obj (HomotopyCategory.mk z) =
      (P.fibreFunctorAt z).obj W :=
    congrArg HomotopyCategory.mk
      (((evalAtVertex_app_functionSpaceVertexEquiv m₀ z).symm).trans (congrArg _ hm₀))
  -- The pullback of the truncation is an equivalence at every vertex.
  have hiso (z : Z _⦋0⦌) : IsIso (homMk ((P.arrow τ).map (evalAtVertex z C))) := by
    have hsq {s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom Z).obj C} (hs : IsPullbackSquare s) :=
      SliceClassification.isPullbackSquare_evaluation (isCartesianFibration_of_admits hC') hs z
    have hs' : IsFinal C ((evalAtVertex z C).app (op ⦋0⦌)
        (functionSpaceVertexEquiv Z C (G ≫ (pointedObjects C).ι ≫ arrowEndpoint C 0))) := by
      rw [evalAtVertex_app_functionSpaceVertexEquiv]
      exact isFinal_of_mem_pointedObjects (G.app (op ⦋0⦌) z).2
    have hl := (hsq (P.isPullbackSquare_objectSquare t)).isPullbackObject
      ((P.isSquareWithSides_objectSquare t).map' (evalAtVertex z C))
    refine isIso_homMk_of_isLocalizationMorphism_zero
      (hC.isLocalizationMorphism_of_isPullbackObject hs' hl (ht z) (hτ z)
        (hsq ((isPullbackSquare_swap _).2 (P.isPullbackSquare_morphismSquare _)))
        ((P.isSquareWithSides_morphismSquare τ).swapSelfProduct.map' (evalAtVertex z C))
        (Iso.refl _) (Category.id_comp _).symm) ?_
    exact isTruncatedObject_of_iso_discrete _ (A₀.app (HomotopyCategory.mk z) ≪≫ eqToIso (hz₀ z))
  obtain ⟨B, hB⟩ := exists_natIso_of_edge (P.arrow τ) hiso m₀ m hm₀ hm
  refine ⟨A₀ ≪≫ B, fun z _ s' e' P' _ θ hq' hlim' _ hG h ↦ ?_⟩
  let _ := sphereEvaluationGrpObj (n := 0) hq' hlim'
  let _ := (P.fibreFunctorAt z).monObjObj W
  let _ := (discreteObjectsInclusion C).monObjObj
    ((eilenbergMacLaneGrpFunctor hC).obj (HomotopyCategory.mk z)).X
  let _ := P'.fibreFunctor.monObjObj
    (HomotopyCategory.mk ((pointSliceMap (evalAtVertex z C) g).app (op ⦋0⦌) t))
  let _ := P'.fibreFunctor.monObjObj
    (HomotopyCategory.mk (cotensorEvaluation _ hq' (boundaryLastVertex 1)))
  have h₁ := hA₀ z (hz₀ z)
  have h₂ := isMonHom_fibreAt_natIso P hq hlim z hq' hlim' P' θ
  have h₃ := hG
  have h₄ : IsMonHom (P'.fibreFunctor.map (homMk (cotensorEdgeAt z τ hq'))) :=
    inferInstance
  have key := isMonHom_comp h₁ (isMonHom_comp h₂ h₄)
  have h₅ : P'.fibreFunctor.map (eqToHom (congrArg HomotopyCategory.mk
        (pointSliceMap_cotensorEvaluation (evalAtVertex z C) hq hq'
          (boundaryLastVertex 1)))) ≫
      P'.fibreFunctor.map (homMk (cotensorEdgeAt z τ hq')) =
      P'.fibreFunctor.map (homMk (τ.map (pointSliceMap (evalAtVertex z C) g))) := by
    rw [← Functor.map_comp, eqToHom_comp_homMk_ofEq]
  have h₆ : (P.fibreFunctorAt z).map (homMk τ) ≫ θ.hom.app (HomotopyCategory.mk t) =
      θ.hom.app W ≫ P'.fibreFunctor.map (homMk (τ.map (pointSliceMap (evalAtVertex z C) g))) :=
    θ.hom.naturality (homMk τ)
  have h₇ : B.hom.app (HomotopyCategory.mk z) ≫ eqToHom h =
      eqToHom (hz₀ z) ≫ (P.fibreFunctorAt z).map (homMk τ) := hB z (hz₀ z) h
  have h₈ : (A₀ ≪≫ B).hom.app (HomotopyCategory.mk z) ≫ eqToHom h ≫
      θ.hom.app (HomotopyCategory.mk t) = (A₀.hom.app (HomotopyCategory.mk z) ≫ eqToHom (hz₀ z)) ≫
        θ.hom.app W ≫
          P'.fibreFunctor.map (homMk (τ.map (pointSliceMap (evalAtVertex z C) g))) := by
    rw [← h₆]
    exact comp_comp_eq h₇ _ _
  have h₉ := h₈.trans (congrArg (fun f ↦ (A₀.hom.app (HomotopyCategory.mk z) ≫ eqToHom (hz₀ z)) ≫ f)
    ((congrArg (θ.hom.app W ≫ ·) h₅.symm).trans (Category.assoc _ _ _).symm))
  exact h₉ ▸ key

/-- **The functor `π₁` to group objects.** In the situation of
`exists_natIso_eilenbergMacLaneOne_homotopyGroup`, let `D` be the functor `v ↦ v^* t`, with values
in the discrete objects. There is a functor `F` to the nerve of `Grp(Disc C)` whose underlying
functor is `D`, strictly, such that the group structure of `F(z)` is the pullback of the one of
`t(z)`. It is homotopic to `eilenbergMacLaneOneToGrp`. -/
theorem exists_grpFunctor_homotopyGroup [(discreteObjectsInclusion C).Monoidal]
    (P : SlicePullback (SSet.const _) (SSet.const (eilenbergMacLaneTargetVertex C 1))
      (SSet.yonedaEquiv.symm (basePointEdge (Subcomplex.homOfLE
        (eilenbergMacLaneObjects_le_pointedObjects (C := C) 1))).edge))
    {q : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[2] : SSet.{u}) ⟶
      (ihom (eilenbergMacLaneObjects C 1 : SSet.{u})).obj C}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const (eilenbergMacLaneTargetVertex C 1))
    (hlim : IsLimitDiagram q)
    {t : (simplicialOvercategory (SSet.const (eilenbergMacLaneTargetVertex C 1) :
      (Δ[0] : SSet.{u}) ⟶ (ihom (eilenbergMacLaneObjects C 1 : SSet.{u})).obj C)) _⦋0⦌}
    (τ : Edge (cotensorEvaluation q hq (boundaryLastVertex 1)) t)
    (hτ : ∀ z, IsNConnective 1
      ((τ.map (simplicialOvercategoryProjection _)).map (evalAtVertex z C)))
    (ht : ∀ z, IsTruncatedMorphism 0 ((overVertexEdgeStruct _ t).map (evalAtVertex z C)))
    (D : (eilenbergMacLaneObjects C 1 : SSet.{u}) ⟶ (truncatedObjects 0 C : SSet.{u}))
    (hD : functionSpaceVertexEquiv _ C (D ≫ (truncatedObjects 0 C).ι) =
      (simplicialOvercategoryProjection _).app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) t)) :
    ∃ F : (eilenbergMacLaneObjects C 1 : SSet.{u}) ⟶
        nerve (Grp (discreteObjectsCategory C)),
      F ≫ nerveMap (Grp.forget _) = D ≫ truncatedObjectsZeroToNerve C ∧
      AreHomotopic F (eilenbergMacLaneOneToGrp hC) ∧
      ∀ (z : (eilenbergMacLaneObjects C 1 : SSet.{u}) _⦋0⦌)
        [CartesianMonoidalCategory (simplicialOvercategory (SSet.const
          ((evalAtVertex z C).app (op ⦋0⦌) (eilenbergMacLaneTargetVertex C 1)) :
            (Δ[0] : SSet.{u}) ⟶ C)).HomotopyCategory]
        {s' : C _⦋0⦌}
        {e' : Edge s' ((evalAtVertex z C).app (op ⦋0⦌) (eilenbergMacLaneTargetVertex C 1))}
        (P' : SlicePullback (SSet.const s') (SSet.const _) (SSet.yonedaEquiv.symm e'.edge))
        [P'.fibreFunctor.Monoidal]
        (θ : P.fibreFunctorAt z ≅
          mapHomotopyCategory (pointSliceMap (evalAtVertex z C) _) ⋙ P'.fibreFunctor)
        (hq' : simplicialJoinInr _ _ ≫ q ≫ evalAtVertex z C = SSet.const _)
        (hlim' : IsLimitDiagram (q ≫ evalAtVertex z C))
        [GrpObj (HomotopyCategory.mk (sliceValueAt z t))]
        (_ : letI := sphereEvaluationGrpObj (n := 0) hq' hlim'
          IsMonHom (homMk (cotensorEdgeAt z τ hq')))
        (h : (discreteObjectsInclusion C).obj (nerveEquiv (F.app (op ⦋0⦌) z)).X =
          (P.fibreFunctorAt z).obj (HomotopyCategory.mk t)),
        letI := (discreteObjectsInclusion C).monObjObj (nerveEquiv (F.app (op ⦋0⦌) z)).X
        letI := P'.fibreFunctor.monObjObj
          (HomotopyCategory.mk (sliceValueAt z t))
        IsMonHom (M := (discreteObjectsInclusion C).obj (nerveEquiv (F.app (op ⦋0⦌) z)).X)
          (N := P'.fibreFunctor.obj
            (HomotopyCategory.mk (sliceValueAt z t)))
          (eqToHom h ≫ θ.hom.app (HomotopyCategory.mk t)) := by
  let Z : SSet.{u} := eilenbergMacLaneObjects C 1
  have : (truncatedObjects 0 C : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨A, hA⟩ := exists_natIso_eilenbergMacLaneOne_homotopyGroup hC P hq hlim τ hτ ht
    _ hD
  let T := eilenbergMacLaneGrpFunctor hC
  obtain ⟨ff⟩ : Nonempty (discreteObjectsInclusion C).FullyFaithful :=
    (isFullyFaithful_fullSubcategory_ι _).ordinary
  have := ff.full
  have := ff.faithful
  let κ := IntervalCorrespondence.mapHomotopyCategoryCompIso D (truncatedObjects 0 C).ι
  let A' : T ⋙ Grp.forget _ ≅ mapHomotopyCategory D :=
    Functor.fullyFaithfulCancelRight (discreteObjectsInclusion C)
      (Functor.associator _ _ _ ≪≫ A ≪≫ κ)
  obtain ⟨T', B, hT', hB⟩ := exists_grpFunctor_of_iso A'
  let F : Z ⟶ nerve (Grp (discreteObjectsCategory C)) :=
    nerveAdjunction.unit.app Z ≫ nerveMap T'
  have hF : F ≫ nerveMap (Grp.forget _) = D ≫ truncatedObjectsZeroToNerve C := by
    have h₁ : nerveMap T' ≫ nerveMap (Grp.forget _) = nerveMap (mapHomotopyCategory D) := by
      rw [← hT']
      rfl
    exact ((Category.assoc _ _ _).trans (congrArg (nerveAdjunction.unit.app Z ≫ ·) h₁)).trans
      (nerveAdjunction.unit.naturality D).symm
  have hT : nerveAdjunction.unit.app Z ≫ nerveMap T = eilenbergMacLaneOneToGrp hC :=
    unit_comp_transposed (E := Cat.of (Grp (discreteObjectsCategory C)))
      (eilenbergMacLaneOneToGrp hC)
  refine ⟨F, hF, ?_, ?_⟩
  · rw [← hT]
    exact (areHomotopic_nerveMap_of_iso B.symm).comp_left _
  · intro z _ s' e' P' _ θ hq' hlim' _ hG h
    have hz : nerveEquiv (F.app (op ⦋0⦌) z) = T'.obj (HomotopyCategory.mk z) :=
      congrArg T'.obj (nerveAdjunction_unit_vertex z)
    have key {M : Grp (discreteObjectsCategory C)} (hM : M = T'.obj (HomotopyCategory.mk z))
        (h : (discreteObjectsInclusion C).obj M.X =
          (P.fibreFunctorAt z).obj (HomotopyCategory.mk t)) :
        letI := (discreteObjectsInclusion C).monObjObj M.X
        letI := P'.fibreFunctor.monObjObj
          (HomotopyCategory.mk (sliceValueAt z t))
        IsMonHom (M := (discreteObjectsInclusion C).obj M.X) (N := P'.fibreFunctor.obj
            (HomotopyCategory.mk (sliceValueAt z t)))
          (eqToHom h ≫ θ.hom.app (HomotopyCategory.mk t)) := by
      subst hM
      let _ := (discreteObjectsInclusion C).monObjObj (T.obj (HomotopyCategory.mk z)).X
      let _ := (discreteObjectsInclusion C).monObjObj (T'.obj (HomotopyCategory.mk z)).X
      let _ := P'.fibreFunctor.monObjObj
        (HomotopyCategory.mk (sliceValueAt z t))
      have h₁ : (mapHomotopyCategory (D ≫ (truncatedObjects 0 C).ι)).obj (HomotopyCategory.mk z) =
          (P.fibreFunctorAt z).obj (HomotopyCategory.mk t) :=
        congrArg HomotopyCategory.mk
          (((evalAtVertex_app_functionSpaceVertexEquiv _ z).symm).trans (congrArg _ hD))
      have h₂ := hA z P' θ hq' hlim' hG h₁
      let b := B.app (HomotopyCategory.mk z)
      have h₃ : IsMonHom ((discreteObjectsInclusion C).map b.inv.hom.hom) := inferInstance
      have h₄ : (discreteObjectsInclusion C).map b.hom.hom.hom ≫ eqToHom h =
          A.hom.app (HomotopyCategory.mk z) ≫ eqToHom h₁ := by
        have h₆ : (discreteObjectsInclusion C).map (A'.hom.app (HomotopyCategory.mk z)) =
            A.hom.app (HomotopyCategory.mk z) ≫ 𝟙 _ :=
          (Functor.map_preimage _ _).trans (Category.id_comp _)
        exact map_comp_eqToHom (discreteObjectsInclusion C) (hB (HomotopyCategory.mk z))
          (h₆.trans (Category.comp_id _)) h h₁
      have h₅ : eqToHom h ≫ θ.hom.app (HomotopyCategory.mk t) =
          (discreteObjectsInclusion C).map b.inv.hom.hom ≫
            A.hom.app (HomotopyCategory.mk z) ≫ eqToHom h₁ ≫ θ.hom.app (HomotopyCategory.mk t) := by
        refine comp_eq_of_inv ?_ h₄ _
        exact (((discreteObjectsInclusion C).map_comp _ _).symm.trans (congrArg (fun f ↦
          (discreteObjectsInclusion C).map f.hom.hom) b.inv_hom_id)).trans
            ((discreteObjectsInclusion C).map_id _)
      exact h₅ ▸ isMonHom_comp h₃ h₂
    exact key hz h

end EilenbergMacLane

/-! ### The functor `π₁` of an ∞-topos -/

section InfinityTopos

variable {X : SSet.{u + 1}} [X.Quasicategory]
  [CartesianMonoidalCategory (discreteObjectsCategory X)]
  [CartesianMonoidalCategory X.HomotopyCategory] [(discreteObjectsInclusion X).Monoidal]

/-- **HTT Proposition 7.2.2.12, clause (2), for the functor `π₁`.** Let `X` be an ∞-topos.
Let `x` be the functor `(1 ⟶ x) ↦ x` on `EM_1(X)`, and let `b : id_x ⟶ t` be its homotopy group
`π₁(x)`, formed in the slice of `Fun(EM_1(X), X)` over `x`. Let `P` be the pullback along the base
points `1 ⟶ x`, and `q` a limit cone which gives `x ^ S¹`. There are a truncation
`τ : x ^ S¹ ⟶ t` and functors `L`, `D` and `F` on `EM_1(X)` such that

- `L` is the pullback of `b`, that is, the functor `π₁` to pointed objects, and `D` is its
  underlying functor to the discrete objects;
- `F` is an equivalence to the nerve of `Grp(Disc X)`, homotopic to `eilenbergMacLaneOneToGrp`,
  and `D` is its underlying functor;
- for every `z : 1 ⟶ x(z)` the morphism `τ(z) : x(z) ^ S¹ ⟶ t(z)` is a `0`-truncation, and the
  homotopy group `π₁(x(z)) = t(z)` has a group structure for which `τ(z)` is a homomorphism. Its
  unit is the base point `b(z)`, its multiplication is induced by the comultiplication of the
  circle, and the group structure of `F(z)` is its pullback along `z`: the identity of the object
  underlying `F(z)`, followed by the comparison `θ` with the pullback of `t(z)`, is a homomorphism.

The pair `(t, b)` exists by `IsInfinityTopos.exists_isSphereHomotopyGroupFamily`, and its values are
the homotopy groups of
[HTT Definition 6.5.1.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=676) by
`IsSphereHomotopyGroupFamily.isSphereHomotopyGroup`. The isomorphism `θ` exists by
`SlicePullback.nonempty_fibreFunctorAt_iso`. -/
theorem IsInfinityTopos.exists_homotopyGroupFunctor_grp_natural
    (hX : IsInfinityTopos.{u, u + 1} X) {k : (∂Δ[2] : SSet.{u + 1}) _⦋0⦌}
    {t : (simplicialOvercategory (SSet.const (eilenbergMacLaneTargetVertex X 1) :
      (Δ[0] : SSet.{u + 1}) ⟶
        (ihom (eilenbergMacLaneObjects X 1 : SSet.{u + 1})).obj X)) _⦋0⦌}
    {b : Edge (overcategoryVertex (Edge.id (eilenbergMacLaneTargetVertex X 1))) t}
    (hb : IsSphereHomotopyGroupFamily 1 k b)
    (P : SlicePullback (SSet.const _) (SSet.const (eilenbergMacLaneTargetVertex X 1))
      (SSet.yonedaEquiv.symm (basePointEdge (Subcomplex.homOfLE
        (eilenbergMacLaneObjects_le_pointedObjects (C := X) 1))).edge))
    {q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[2] : SSet.{u + 1}) ⟶
      (ihom (eilenbergMacLaneObjects X 1 : SSet.{u + 1})).obj X}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const (eilenbergMacLaneTargetVertex X 1))
    (hlim : IsLimitDiagram q) :
    ∃ (τ : Edge (cotensorEvaluation q hq (boundaryLastVertex 1)) t)
      (L : (eilenbergMacLaneObjects X 1 : SSet.{u + 1}) ⟶ (pointedObjects X : SSet.{u + 1}))
      (D : (eilenbergMacLaneObjects X 1 : SSet.{u + 1}) ⟶
        (truncatedObjects 0 X : SSet.{u + 1}))
      (F : (eilenbergMacLaneObjects X 1 : SSet.{u + 1}) ⟶
        nerve (Grp (discreteObjectsCategory X))),
      (basePointEdge L).edge = (P.arrow b).edge ∧
      IsPointedHomotopyGroupFunctor 1 k (Subcomplex.homOfLE
        (eilenbergMacLaneObjects_le_pointedObjects 1)) L ∧
      D ≫ (truncatedObjects 0 X).ι = L ≫ pointedObjectsTarget X ∧
      F ≫ nerveMap (Grp.forget _) = D ≫ truncatedObjectsZeroToNerve X ∧
      AreHomotopic F (eilenbergMacLaneOneToGrp hX.connectivityAmbient) ∧
      SimplicialMap.IsCategoricalEquivalence F ∧
      ∀ (z : (eilenbergMacLaneObjects X 1 : SSet.{u + 1}) _⦋0⦌)
        [CartesianMonoidalCategory (simplicialOvercategory (SSet.const
          ((evalAtVertex z X).app (op ⦋0⦌) (eilenbergMacLaneTargetVertex X 1)) :
            (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory]
        (hq' : simplicialJoinInr _ _ ≫ q ≫ evalAtVertex z X = SSet.const _)
        (hlim' : IsLimitDiagram (q ≫ evalAtVertex z X)),
        letI := sphereEvaluationGrpObj (n := 0) hq' hlim'
        IsLocalizationMorphism (truncatedObjectProperty 0 _)
          (SSet.yonedaEquiv.symm (cotensorEdgeAt z τ hq').edge) ∧
        ∃ _ : GrpObj (HomotopyCategory.mk (sliceValueAt z t)),
          IsMonHom (homMk (cotensorEdgeAt z τ hq')) ∧
          homMk (slicePointAt z b) = toUnit _ ≫ η ∧
          IsInducedByComultiplication hq' hlim' (cotensorEdgeAt z τ hq') ∧
          ∃ h : (discreteObjectsInclusion X).obj (nerveEquiv (F.app (op ⦋0⦌) z)).X =
              (P.fibreFunctorAt z).obj (HomotopyCategory.mk t),
          ∀ {s' : X _⦋0⦌} {e' : Edge s'
              ((evalAtVertex z X).app (op ⦋0⦌) (eilenbergMacLaneTargetVertex X 1))}
            (P' : SlicePullback (SSet.const s') (SSet.const _) (SSet.yonedaEquiv.symm e'.edge))
            [P'.fibreFunctor.Monoidal]
            (θ : P.fibreFunctorAt z ≅
              mapHomotopyCategory (pointSliceMap (evalAtVertex z X) _) ⋙ P'.fibreFunctor),
            letI := (discreteObjectsInclusion X).monObjObj (nerveEquiv (F.app (op ⦋0⦌) z)).X
            letI := P'.fibreFunctor.monObjObj
              (HomotopyCategory.mk (sliceValueAt z t))
            IsMonHom (M := (discreteObjectsInclusion X).obj (nerveEquiv (F.app (op ⦋0⦌) z)).X)
              (N := P'.fibreFunctor.obj
                (HomotopyCategory.mk (sliceValueAt z t)))
              (eqToHom h ≫ θ.hom.app (HomotopyCategory.mk t)) := by
  let Z : SSet.{u + 1} := eilenbergMacLaneObjects X 1
  let G : Z ⟶ (pointedObjects X : SSet.{u + 1}) :=
    Subcomplex.homOfLE (eilenbergMacLaneObjects_le_pointedObjects 1)
  have hC := hX.connectivityAmbient
  obtain ⟨κ, h⟩ := hlim.exists_isConstantConeMorphism hq
  obtain ⟨⟨τ, hτb, hτ⟩, ht⟩ := hb.exists_edge h hlim (boundaryLastVertex 1)
  obtain ⟨L, hLb⟩ := P.exists_basePointEdge_edge_eq_arrow b
  have hL : IsPointedHomotopyGroupFunctor 1 k G L := ⟨t, b, hb, P, .of_edge_eq hLb⟩
  let D : Z ⟶ (truncatedObjects 0 X : SSet.{u + 1}) := Subcomplex.lift (L ≫ pointedObjectsTarget X)
    (range_le_fullSubcategory_of_vertices _ _ fun z ↦ hL.isTruncatedObject_zero hC z)
  have hD : D ≫ (truncatedObjects 0 X).ι = L ≫ pointedObjectsTarget X := Subcomplex.lift_ι _ _
  have hD' : functionSpaceVertexEquiv _ X (D ≫ (truncatedObjects 0 X).ι) =
      (simplicialOvercategoryProjection _).app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) t) := by
    rw [hD, ← (P.arrow b).tgt_eq, ← hLb, (basePointEdge L).tgt_eq]
  obtain ⟨F, hF, hF', hFG⟩ := exists_grpFunctor_homotopyGroup hC P
    hq hlim τ hτ ht D hD'
  have : Z.Quasicategory := fullSubcategory_quasicategory _
  refine ⟨τ, L, D, F, hLb, hL, hD, hF, hF',
    (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
      (categoricalEquivalences_of_areHomotopic hF'.symm
        ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1
          (hX.isCategoricalEquivalence_eilenbergMacLaneOneToGrp))), fun z _ hq' hlim' ↦ ?_⟩
  obtain ⟨hloc, hb'⟩ := h.truncation_evalAtVertex hC hτb hτ ht z
  let _ := sphereEvaluationGrpObj (n := 0) hq' hlim'
  obtain ⟨E, hE, -⟩ := hX.existsUnique_grpObj_sphereHomotopyGroup hq' hlim' hloc
  have hFz : (discreteObjectsInclusion X).obj (nerveEquiv (F.app (op ⦋0⦌) z)).X =
      (P.fibreFunctorAt z).obj (HomotopyCategory.mk t) := by
    have h₀ : (nerveMap (Grp.forget (discreteObjectsCategory X))).app (op ⦋0⦌)
        (F.app (op ⦋0⦌) z) = (truncatedObjectsZeroToNerve X).app (op ⦋0⦌) (D.app (op ⦋0⦌) z) :=
      congrArg (fun f : Z ⟶ nerve (discreteObjectsCategory X) ↦ f.app (op ⦋0⦌) z) hF
    have h₁ : (nerveEquiv (F.app (op ⦋0⦌) z)).X = HomotopyCategory.mk (D.app (op ⦋0⦌) z) :=
      nerveEquiv_nerveMap_app (Grp.forget (discreteObjectsCategory X)) h₀
        (nerveAdjunction_unit_vertex _)
    exact (congrArg (discreteObjectsInclusion X).obj h₁).trans (congrArg HomotopyCategory.mk
      (((evalAtVertex_app_functionSpaceVertexEquiv _ z).symm).trans (congrArg _ hD')))
  exact ⟨hloc, E, hE, (h.comp (evalAtVertex z X)).homMk_basePoint_eq hlim' hb' hE,
    fun _ _ _ _ _ _ _ _ hc _ hp hplim _ hm ν ↦
      hX.sphereHomotopyGroup_mul_iff hc hq' hlim' hp hplim hm hloc hE ν,
    hFz, fun P' _ θ ↦ hFG z P' θ hq' hlim' hE hFz⟩

end InfinityTopos

end

end HigherToposTheory
