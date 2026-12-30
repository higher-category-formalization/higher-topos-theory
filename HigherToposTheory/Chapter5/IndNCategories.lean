module

public import HigherToposTheory.Chapter5.IndObjects
public import HigherToposTheory.Chapter5.TruncatedObjects
public import HigherToposTheory.Chapter2.NCategoryTruncation
import HigherToposTheory.Chapter1.MappingSpaces
import HigherToposTheory.Chapter2.LeftMappingSpaces
import HigherToposTheory.Chapter2.TruncatedKanSimplexExtensions
import HigherToposTheory.Chapter2.RightMappingComparison
import HigherToposTheory.Chapter5.PrintedPresheafDensityColimit
import HigherToposTheory.Chapter5.PrintedPresheafSmallSlices
import HigherToposTheory.Chapter5.RepresentableSliceComparison
import HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter7.LeftExactFilteredColimits
import all HigherToposTheory.Chapter7.FunctorFilteredColimits
import HigherToposTheory.Chapter7.SheafLimits
import all HigherToposTheory.Chapter5.DiagramsIntoTruncated
import all HigherToposTheory.Chapter5.PrintedPresheafEvaluation
import all HigherToposTheory.Chapter5.PrintedOppositeYonedaRestriction
import LeanFormalizations.Quasicategories.OvercategoryOpposite
import LeanFormalizations.Quasicategories.OppositeCoconeFibers
import LeanFormalizations.Quasicategories.FilteredUniverse

/-!
# Ind-objects of an `n`-category

[HTT Remark 5.3.5.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=423), printed p. 405.

Let `C` be a small `∞`-category and `κ` a regular cardinal.

* `isKappaFiltered_printedYonedaDensityIndex_iff`: a presheaf is an object of `Ind_κ(C)` if and
  only if the index of its density colimit is `κ`-filtered.
* `isTruncatedObject_colimitConeApex_printedPresheaves`: the presheaves with values in
  `k`-truncated spaces are stable under small filtered colimits.
* `IsIndObject.isTruncatedObject_value_of_nCategory`: if `C` is equivalent to an `n`-category, then
  the objects of `Ind_κ(C)` take `(n - 1)`-truncated values.
* `exists_isNCategory_isCategoricalEquivalence_indObjects`: in this case `Ind_κ(C)` is equivalent
  to an `n`-category.

## The argument

The value `F(x)` is `k`-truncated if and only if the mapping space from the representable presheaf
`j(x)` to `F` is, by the Yoneda lemma. So the values of `j(y)` are
as truncated as the mapping spaces of `C`. An object `F` of `Ind_κ(C)` is the colimit of the
representable presheaves over it, and the index of this colimit is `κ`-filtered
(`isKappaFiltered_printedYonedaDensityIndex_iff`).
-/

public section

open CategoryTheory Limits MonoidalClosed MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

/-! ### Truncation of the values of a presheaf -/

/-- Equivalent left fibrations have `k`-truncated fibres over the same vertices of the base. -/
private theorem isHomotopyTruncated_fiber_iff_of_zigzag {S : SSet.{u}} {P Q : Over S}
    (h : LeftFibrationCovariantZigzag P Q) (v : (Δ[0] : SSet.{u}) ⟶ S) (k : ℤ) :
    IsHomotopyTruncated k (pullback P.hom v) ↔ IsHomotopyTruncated k (pullback Q.hom v) := by
  induction h with
  | rel _ _ hfg =>
    obtain ⟨hp, hq, f, hf⟩ := hfg
    exact isHomotopyTruncated_iff_of_geometricWeakEquivalence
      ((covariantHEquivalences_iff_geometric_vertexFibres f hp hq).1 hf v) k
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The fibre of the undercategory of `x` over `y` is `k`-truncated if and only if the mapping
space from `x` to `y` is. -/
private theorem isHomotopyTruncated_undercategoryFiber_iff {C : SSet.{u}} [C.Quasicategory]
    (x y : C _⦋0⦌) (k : ℤ) :
    IsHomotopyTruncated k (pullback (simplicialUndercategoryProjection
      (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) ↔
      IsHomotopyTruncated k (rightMappingSpace x y) := by
  have : (leftMappingSpace x y).KanComplex := leftMappingSpace_kanComplex x y
  have : (rightMappingSpace x y).KanComplex := rightMappingSpace_kanComplex x y
  obtain ⟨f, hf⟩ := exists_hasSimplicialHomotopyInverse_rightMappingSpace_leftMappingSpace x y
  exact (isHomotopyTruncated_iff_of_geometricWeakEquivalence
    (simplicialGeometricWeakEquivalences.of_isIso
      (simplicialUndercategoryPointFiberIsoLeftMappingSpace x y).hom) k).trans
    (isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence hf k).symm

private abbrev presheafValue {C : SSet.{u}} (F : (printedPresheaves C) _⦋0⦌) (x : C _⦋0⦌) :
    spaces.{u} _⦋0⦌ :=
  (evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u}).app (op ⦋0⦌) F

/-- An object of `spaces` is `k`-truncated if the mapping space out of the one-point space is. -/
private theorem isTruncatedObject_of_onePointSpace {X : spaces.{u} _⦋0⦌} {k : ℤ}
    (h : IsHomotopyTruncated k (rightMappingSpace (spaces.ofKan onePointSpace.{u}) X)) :
    IsTruncatedObject k X := by
  let P := onePointSpace.{u}
  let K := spaces.vertexEquiv X
  have hX : X = spaces.ofKan K := (spaces.ofKan_vertexEquiv X).symm
  rw [hX] at h ⊢
  have : (rightMappingSpace (spaces.ofKan P) (spaces.ofKan K)).KanComplex :=
    rightMappingSpace_kanComplex _ _
  have : ((ihom P.obj).obj K.obj).KanComplex := KanCat.kanComplex_sHom P K
  have h' : IsHomotopyTruncated k ((ihom P.obj).obj K.obj) :=
    (isHomotopyTruncated_ulift_iff _ k).1 ((isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence
      (spacesInternalHomToRightMapping_homotopyInverse P K) k).2 h)
  have : K.obj.KanComplex := K.property
  refine (isTruncatedObject_spaces_iff k K.obj).2 ?_
  refine (isHomotopyTruncated_iff_exists_simplex_extension k).2 fun m hm a ↦ ?_
  obtain ⟨b, hb⟩ := (isHomotopyTruncated_iff_exists_simplex_extension k).1 h' m hm
    (curry (CartesianMonoidalCategory.snd P.obj _ ≫ a))
  have hs {Y : SSet.{u}} (g : Y ⟶ K.obj) :
      CartesianMonoidalCategory.lift (SSet.const (X := Y) (Y := P.obj) PUnit.unit) (𝟙 Y) ≫
        CartesianMonoidalCategory.snd P.obj Y ≫ g = g := by
    rw [← Category.assoc, CartesianMonoidalCategory.lift_snd, Category.id_comp]
  refine ⟨CartesianMonoidalCategory.lift (SSet.const PUnit.unit) (𝟙 _) ≫ uncurry b, ?_⟩
  have h₁ := congrArg uncurry hb
  rw [uncurry_curry, uncurry_natural_left] at h₁
  refine Eq.trans ?_ (hs a)
  rw [← h₁, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ uncurry b) ?_
  apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]

private theorem isTruncatedObject_value_iff {C : SSet.{u}} (F : (printedPresheaves C) _⦋0⦌)
    (x : C _⦋0⦌) (k : ℤ) :
    IsTruncatedObject k ((evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u}).app
      (op ⦋0⦌) F) ↔
      IsHomotopyTruncated k (rightMappingSpace (printedYonedaVertex x) F) := by
  let : (printedPresheaves C).Quasicategory := functorSimplicialSet_quasicategory _ spaces
  let q := evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u}
  have h₁ := isHomotopyTruncated_fiber_iff_of_zigzag (printedYonedaEvaluation_corepresentable x)
    (SSet.const F) k
  have h₂ : IsHomotopyTruncated k (pullback (pullback.snd pointedSpacesProjection q)
      (SSet.const F : (Δ[0] : SSet.{u + 1}) ⟶ _)) ↔
      IsHomotopyTruncated k (rightMappingSpace (spaces.ofKan onePointSpace.{u})
        (q.app (op ⦋0⦌) F)) := by
    refine (isHomotopyTruncated_iff_of_geometricWeakEquivalence
      (simplicialGeometricWeakEquivalences.of_isIso
        (pullbackLeftPullbackSndIso pointedSpacesProjection q (SSet.const F)).hom) k).trans ?_
    have h : ∀ v : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}, v = SSet.const (q.app (op ⦋0⦌) F) →
        (IsHomotopyTruncated k (pullback pointedSpacesProjection.{u} v) ↔
          IsHomotopyTruncated k (rightMappingSpace (spaces.ofKan onePointSpace.{u})
            (q.app (op ⦋0⦌) F))) := by
      rintro _ rfl
      exact isHomotopyTruncated_undercategoryFiber_iff (spaces.ofKan onePointSpace.{u}) _ k
    exact h _ (SSet.const_comp _ _)
  refine Iff.trans ⟨fun h ↦ h _, isTruncatedObject_of_onePointSpace⟩
    (h₂.symm.trans (h₁.symm.trans ?_))
  exact isHomotopyTruncated_undercategoryFiber_iff _ _ k

private def boundaryULiftIso (m : ℕ) :
    (SSet.uliftFunctor.{u + 1, u}).obj (boundary.{u} m : SSet.{u}) ≅
      (boundary.{u + 1} m : SSet.{u + 1}) :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun x ↦ ⟨ULift.up x.down.val.down, x.down.property⟩
      invFun := fun x ↦ ULift.up ⟨ULift.up x.val.down, x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }) (by intros; rfl)

private theorem boundaryULiftIso_ι (m : ℕ) :
    (boundaryULiftIso.{u} m).hom ≫ (boundary.{u + 1} m).ι =
      (SSet.uliftFunctor.{u + 1, u}).map (boundary.{u} m).ι ≫
        (LeanFormalizations.Quasicategories.uliftStdIso.{u, u + 1} ⦋m⦌).hom := rfl

private def unliftHom {A B : SSet.{u}} (f : (SSet.uliftFunctor.{u + 1, u}).obj A ⟶
    (SSet.uliftFunctor.{u + 1, u}).obj B) : A ⟶ B where
  app d := TypeCat.ofHom fun z ↦ (f.app d (ULift.up z)).down
  naturality d e a := by
    apply ConcreteCategory.hom_ext
    intro z
    let w : ((SSet.uliftFunctor.{u + 1, u}).obj A).obj d := ULift.up z
    exact congrArg ULift.down (ConcreteCategory.congr_hom (f.naturality a) w)

/-- Universe lifts of quasicategories preserve `k`-truncated objects. -/
theorem IsTruncatedObject.uliftFunctor {C : SSet.{u}} [C.Quasicategory] {k : ℤ} {x : C _⦋0⦌}
    (hx : IsTruncatedObject k x) :
    IsTruncatedObject (C := (SSet.uliftFunctor.{u + 1, u}).obj C) k (ULift.up x) := by
  let : ((SSet.uliftFunctor.{u + 1, u}).obj C).Quasicategory :=
    (quasicategory_ulift_iff C).2 inferInstance
  refine isTruncatedObject_iff_exists_boundary_extension.2 fun m hm f hf ↦ ?_
  let f₀ : (∂Δ[m + 1] : SSet.{u}) ⟶ C := unliftHom ((boundaryULiftIso.{u} (m + 1)).hom ≫ f)
  have hf₀ : (SSet.uliftFunctor.{u + 1, u}).map f₀ = (boundaryULiftIso.{u} (m + 1)).hom ≫ f := rfl
  obtain ⟨g, hg⟩ := isTruncatedObject_iff_exists_boundary_extension.1 hx m hm f₀
    (congrArg ULift.down hf)
  refine ⟨(uliftStdIso.{u, u + 1} ⦋m + 1⦌).inv ≫ (SSet.uliftFunctor.{u + 1, u}).map g, ?_⟩
  apply (cancel_epi (boundaryULiftIso.{u} (m + 1)).hom).1
  rw [← hf₀, ← hg, Functor.map_comp, ← Category.assoc, boundaryULiftIso_ι, Category.assoc,
    Iso.hom_inv_id_assoc]

/-- If the mapping spaces of `C` are `k`-truncated, then so are the values of the representable
presheaves on `C`. -/
theorem isTruncatedObject_value_printedYonedaVertex {C : SSet.{u}} [C.Quasicategory] {k : ℤ}
    (hC : ∀ x y : C _⦋0⦌, IsHomotopyTruncated k (rightMappingSpace x y)) (x y : C _⦋0⦌) :
    IsTruncatedObject k ((evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u}).app
      (op ⦋0⦌) (printedYonedaVertex y)) := by
  let : ((SSet.uliftFunctor.{u + 1, u}).obj C).Quasicategory :=
    (quasicategory_ulift_iff C).2 inferInstance
  let : (printedPresheaves C).Quasicategory := functorSimplicialSet_quasicategory _ spaces
  refine (isTruncatedObject_value_iff _ x k).2 ?_
  have h := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap
    _).1 (printedYonedaEmbedding_isFullyFaithful C) (ULift.up x) (ULift.up y)
  have : (rightMappingSpace (C := (SSet.uliftFunctor.{u + 1, u}).obj C)
    (ULift.up x) (ULift.up y)).KanComplex := rightMappingSpace_kanComplex _ _
  have : (rightMappingSpace (printedYonedaVertex x) (printedYonedaVertex y)).KanComplex :=
    rightMappingSpace_kanComplex _ _
  exact (isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence h k).1
    (IsTruncatedObject.uliftFunctor (fun z ↦ hC z y) (ULift.up x))

/-! ### The slice of the Yoneda embedding over an Ind-object -/

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_joinExtensionsRestrict_of_iso {A B X : SSet.{u}} (e : A ≅ B) (p : B ⟶ X) :
    IsIso (joinExtensionsRestrict e.hom p) := by
  apply (NatTrans.isIso_iff_isIso_app _).2
  intro d
  apply (CategoryTheory.isIso_iff_bijective _).2
  let T := SSet.stdSimplex.{u}.obj d.unop
  let k := simplicialJoinBifunctor.mapIso (e.prod (Iso.refl T))
  refine ⟨fun x y h ↦ ?_, fun y ↦ ?_⟩
  · have h' : k.hom ≫ x.right = k.hom ≫ y.right :=
      congrArg (fun z : (joinExtensions (e.hom ≫ p)).obj d ↦ z.right) h
    exact Under.UnderMorphism.ext ((cancel_epi k.hom).mp h')
  · have hy : LeanFormalizations.Quasicategories.simplicialJoinInl B T ≫ k.inv ≫ y.right = p := by
      rw [← Category.assoc, show LeanFormalizations.Quasicategories.simplicialJoinInl B T ≫ k.inv =
        e.inv ≫ LeanFormalizations.Quasicategories.simplicialJoinInl A T from
          LeanFormalizations.Quasicategories.simplicialJoinInl_naturality _ _,
        Category.assoc, show LeanFormalizations.Quasicategories.simplicialJoinInl A T ≫ y.right =
          e.hom ≫ p from Under.w y, Iso.inv_hom_id_assoc]
    exact ⟨Under.homMk (k.inv ≫ y.right) hy, Under.UnderMorphism.ext (k.hom_inv_id_assoc y.right)⟩

/-- The opposite of the overcategory of an object is the undercategory of the same object in the
opposite simplicial set, compatibly with the projections. -/
private theorem exists_pointOvercategory_op_iso {D : SSet.{u}} (x : D _⦋0⦌) :
    ∃ e : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ D)).op ≅
        simplicialUndercategory (SSet.const (opObjEquiv.symm x) : (Δ[0] : SSet.{u}) ⟶ D.op),
      e.hom ≫ simplicialUndercategoryProjection _ =
        SSet.opFunctor.map
          (simplicialOvercategoryProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ D)) := by
  let p : (Δ[0] : SSet.{u}) ⟶ D := SSet.const x
  let c : (Δ[0] : SSet.{u}) ⟶ D.op := SSet.const (opObjEquiv.symm x)
  let k := SSet.stdSimplex.opIso.{u} ⦋0⦌
  have h : SSet.opFunctor.map p = k.hom ≫ c := opFunctor_map_const_vertex x
  have hiso := isIso_joinExtensionsRestrict_of_iso k c
  have ht {q r : (Δ[0] : SSet.{u}).op ⟶ D.op} (h : q = r) :
      (eqToIso (congrArg joinExtensions h)).hom ≫ joinExtensionsProjection r =
        joinExtensionsProjection q := by
    subst h
    simp
  have hr : inv (joinExtensionsRestrict k.hom c) ≫ joinExtensionsProjection c =
      joinExtensionsProjection (k.hom ≫ c) := by
    rw [IsIso.inv_comp_eq, joinExtensionsRestrict_projection]
  have hc : (simplicialUndercategoryIsoShared c).inv ≫ simplicialUndercategoryProjection c =
      joinExtensionsProjection c := by
    rw [← simplicialUndercategoryIsoShared_projection, Iso.inv_hom_id_assoc]
  refine ⟨SSet.opFunctor.mapIso (simplicialOvercategoryIsoShared p) ≪≫ leftJoinExtensionsOpIso p ≪≫
    eqToIso (congrArg joinExtensions h) ≪≫ (asIso (joinExtensionsRestrict k.hom c)).symm ≪≫
    (simplicialUndercategoryIsoShared c).symm, ?_⟩
  simp only [Iso.trans_hom, Iso.symm_hom, asIso_inv, Category.assoc, Functor.mapIso_hom]
  change _ ≫ _ ≫ _ ≫ _ ≫ (simplicialUndercategoryIsoShared c).inv ≫
    simplicialUndercategoryProjection c = _
  rw [hc, hr, ht h, leftJoinExtensionsOpIso_projection, ← Functor.map_comp,
    simplicialOvercategoryIsoShared_projection]

/-- Up to isomorphism, the base change of an overcategory along `G : Up A ⟶ D` is the opposite of
the base change of the undercategory in `D.op`. -/
private theorem nonempty_pullback_overcategory_iso {A : SSet.{u}} {D : SSet.{u + 1}}
    (G : (SSet.uliftFunctor.{u + 1, u}).obj A ⟶ D) (x : D _⦋0⦌) :
    Nonempty (pullback G (simplicialOvercategoryProjection (SSet.const x : Δ[0] ⟶ D)) ≅
      ((Over.pullback ((liftedOpposite A).hom ≫ SSet.opFunctor.map G)).obj
        (Over.mk (simplicialUndercategoryProjection
          (SSet.const (opObjEquiv.symm x) : Δ[0] ⟶ D.op)))).left.op) := by
  obtain ⟨e, he⟩ := exists_pointOvercategory_op_iso x
  let r := simplicialOvercategoryProjection (SSet.const x : Δ[0] ⟶ D)
  let : PreservesLimits SSet.opFunctor.{u + 1} :=
    SSet.opEquivalence.toAdjunction.rightAdjoint_preservesLimits
  have sq := ((IsPullback.of_hasPullback G r).flip.map SSet.opFunctor).of_iso (Iso.refl _) e
    (liftedOpposite A).symm (Iso.refl _)
    (snd' := SSet.opFunctor.map (pullback.fst G r) ≫ (liftedOpposite A).inv)
    (g' := (liftedOpposite A).hom ≫ SSet.opFunctor.map G)
    (Category.id_comp _).symm (Category.id_comp _).symm
    ((Category.comp_id _).trans he.symm) (by simp)
  exact ⟨(opFunctorCompOpFunctorIso.app _).symm ≪≫ SSet.opFunctor.mapIso sq.isoPullback⟩

/-- A presheaf is an Ind-object if and only if the index of its canonical colimit by representable
presheaves is `κ`-filtered. -/
theorem isKappaFiltered_printedYonedaDensityIndex_iff {C : SSet.{u}} [C.Quasicategory]
    {κ : Cardinal.{v}} (F : (printedPresheaves C) _⦋0⦌) :
    IsKappaFiltered (printedYonedaDensityIndex C F) κ ↔ IsIndObject C κ F := by
  let : C.op.Quasicategory := quasicategory_op
  let : ((SSet.uliftFunctor.{u + 1, u}).obj C.op).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  obtain ⟨e⟩ := nonempty_pullback_overcategory_iso (printedYonedaEmbedding C) F
  have hz := printedOppositeYonedaRepresentedFamily_zigzag_of_original C (printedPresheafMap C F)
  unfold printedOppositeYonedaRepresentedFamily at hz
  rw [Equiv.apply_symm_apply] at hz
  exact ((HigherToposTheory.isKappaFiltered_iff_of_iso (pullbackSymmetry _ _ ≪≫ e) κ)).trans
    (hz.isKappaFiltered_op_iff κ)

/-! ### Ind-objects of a quasicategory with truncated mapping spaces -/

section Truncated

variable {C : SSet.{u}} [C.Quasicategory] {κ : Cardinal.{v}} {k : ℤ}

omit [C.Quasicategory] in
/-- An object of the presheaf quasicategory is `k`-truncated if and only if all its values are
`k`-truncated spaces, that is, if it belongs to `P_{≤ k}(C) = Fun(Cᵒᵖ, τ_{≤ k} 𝒮)`. -/
private theorem isTruncatedObject_presheaf_iff_value {F : (printedPresheaves C) _⦋0⦌} :
    IsTruncatedObject k F ↔ ∀ x : C _⦋0⦌, IsTruncatedObject k
      ((evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u}).app (op ⦋0⦌) F) := by
  refine ⟨fun h x ↦ (isTruncatedObject_value_iff F x k).2 (h _), fun h ↦ ?_⟩
  obtain ⟨F, rfl⟩ := (functionSpaceVertexEquiv _ _).surjective F
  refine isTruncatedObject_functionSpaceVertexEquiv F fun z ↦ ?_
  rw [← eval_functionSpaceVertex]
  exact h (SSet.opObjEquiv z.down)

omit [C.Quasicategory] in
/-- The `k`-truncated presheaves are stable under small filtered colimits in the presheaf
quasicategory. -/
theorem isTruncatedObject_colimitConeApex_printedPresheaves {I : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} I] (hI : IsFiltered I)
    {q : simplicialRightCone I ⟶ printedPresheaves C}
    (hq : IsColimitDiagram q)
    (h : ∀ i : I _⦋0⦌, IsTruncatedObject k
      ((simplicialRightConeDiagram.app I ≫ q).app (op ⦋0⦌) i)) :
    IsTruncatedObject k (colimitConeApex q) := by
  let : (printedPresheaves C).Quasicategory := functorSimplicialSet_quasicategory _ spaces
  obtain ⟨L⟩ := FunctorFilteredColimits.hasLeftExactFilteredColimits_functorCategory
    ((SSet.uliftFunctor.{u + 1, u}).obj C.op) spaces.{u} admitsFiniteColimits_op_spaces
    FunctorFilteredColimits.hasLeftExactFilteredColimits_spaces I hI
  exact L.isTruncatedObject_colimitConeApex
    (FunctorFilteredColimits.admitsFiniteLimits_functor _ _ admitsFiniteColimits_op_spaces) hq h

omit [C.Quasicategory] in
/-- A `κ`-filtered simplicial set is filtered. -/
theorem IsKappaFiltered.isFiltered (hC : IsKappaFiltered C κ) : IsFiltered C :=
  (isFiltered_iff C).2 ⟨hC.1, fun _ _ f ↦
    hC.2.2 (hasCardinalLT_of_finite _ _ hC.2.1.aleph0_le) f⟩

/-- If the mapping spaces of `C` are `k`-truncated, then every object of `Ind_κ(C)` is a
`k`-truncated object of the presheaf quasicategory. -/
theorem IsIndObject.isTruncatedObject
    (hC : ∀ x y : C _⦋0⦌, IsHomotopyTruncated k (rightMappingSpace x y))
    {F : (printedPresheaves C) _⦋0⦌} (hF : IsIndObject C κ F) : IsTruncatedObject k F := by
  let : (printedPresheaves C).Quasicategory := functorSimplicialSet_quasicategory _ spaces
  have hI := ((isKappaFiltered_printedYonedaDensityIndex_iff F).2 hF).isFiltered
  have : FunctorToTypes.Small.{u} (printedYonedaDensityIndex C F) :=
    printedYonedaDensityIndex_degreewiseSmall C F
  have h := isTruncatedObject_colimitConeApex_printedPresheaves hI
    (isColimitDiagram_printedYonedaDensityCone C F) (k := k) fun z ↦ by
      rw [printedYonedaDensityCone_diagram]
      exact isTruncatedObject_presheaf_iff_value.2 fun x ↦
        isTruncatedObject_value_printedYonedaVertex hC x _
  have hF' : colimitConeApex (printedYonedaDensityCone C F) = F :=
    (congrArg SSet.yonedaEquiv (printedYonedaDensityCone_apex C F)).trans
      (SSet.yonedaEquiv_const F)
  exact hF' ▸ h

/-- If the mapping spaces of `C` are `k`-truncated, then the values of every object of `Ind_κ(C)`
are `k`-truncated spaces. -/
theorem IsIndObject.isTruncatedObject_value
    (hC : ∀ x y : C _⦋0⦌, IsHomotopyTruncated k (rightMappingSpace x y))
    {F : (printedPresheaves C) _⦋0⦌} (hF : IsIndObject C κ F) (x : C _⦋0⦌) :
    IsTruncatedObject k
      ((evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u}).app (op ⦋0⦌) F) :=
  isTruncatedObject_presheaf_iff_value.1 (hF.isTruncatedObject hC) x

/-- If the mapping spaces of `C` are `k`-truncated, then so are those of `Ind_κ(C)`. -/
theorem isHomotopyTruncated_rightMappingSpace_indObjects
    (hC : ∀ x y : C _⦋0⦌, IsHomotopyTruncated k (rightMappingSpace x y))
    (F G : (indObjects C κ : SSet.{u + 1}) _⦋0⦌) :
    IsHomotopyTruncated k (rightMappingSpace F G) := by
  let : (printedPresheaves C).Quasicategory := functorSimplicialSet_quasicategory _ spaces
  let i := (indObjects C κ).ι
  have hG : IsIndObject C κ (i.app (op ⦋0⦌) G) :=
    (mem_indObjects_obj_zero C κ _).1 G.property
  have h := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap
    i).1 (isFullyFaithful_fullSubcategory_ι _) F G
  have : (rightMappingSpace F G).KanComplex := rightMappingSpace_kanComplex _ _
  have : (rightMappingSpace (i.app (op ⦋0⦌) F) (i.app (op ⦋0⦌) G)).KanComplex :=
    rightMappingSpace_kanComplex _ _
  exact (isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence h k).2
    (hG.isTruncatedObject hC _)

end Truncated

/-! ### Ind-objects of an `n`-category -/

section NCategory

variable {C : SSet.{u}} [C.Quasicategory] {n : ℤ}

/-- The mapping spaces of a quasicategory which is equivalent to an `n`-category are
`(n - 1)`-truncated. -/
private theorem isHomotopyTruncated_rightMappingSpace_of_nCategory (hn : -1 ≤ n)
    (hC : ∃ (D : SSet.{u}) (f : D ⟶ C), IsNCategory n D ∧ SimplicialMap.IsCategoricalEquivalence f)
    (x y : C _⦋0⦌) : IsHomotopyTruncated (n - 1) (rightMappingSpace x y) := by
  have h := ((tfae_categoricalEquivalence_isNCategory (C := C) hn).out 2 3).1 hC
  exact h x y

/-- **HTT Remark 5.3.5.6**, `Ind(C) ⊆ P_{≤ n - 1}(C)`. Let `C` be a small `∞`-category which is
equivalent to an `n`-category. Then every object of `Ind_κ(C)` takes `(n - 1)`-truncated values. -/
theorem IsIndObject.isTruncatedObject_value_of_nCategory (hn : -1 ≤ n)
    (hC : ∃ (D : SSet.{u}) (f : D ⟶ C), IsNCategory n D ∧ SimplicialMap.IsCategoricalEquivalence f)
    {κ : Cardinal.{v}} {F : (printedPresheaves C) _⦋0⦌} (hF : IsIndObject C κ F) (x : C _⦋0⦌) :
    IsTruncatedObject (n - 1)
      ((evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u}).app (op ⦋0⦌) F) :=
  hF.isTruncatedObject_value (isHomotopyTruncated_rightMappingSpace_of_nCategory hn hC) x

/-- **HTT Remark 5.3.5.6**, first part. Let `C` be a small `∞`-category which is equivalent to an
`n`-category. Then `Ind_κ(C)` is equivalent to an `n`-category. -/
theorem exists_isNCategory_isCategoricalEquivalence_indObjects (hn : -1 ≤ n)
    (hC : ∃ (D : SSet.{u}) (f : D ⟶ C), IsNCategory n D ∧ SimplicialMap.IsCategoricalEquivalence f)
    (κ : Cardinal.{v}) :
    ∃ (D : SSet.{u + 1}) (f : D ⟶ (indObjects C κ : SSet.{u + 1})),
      IsNCategory n D ∧ SimplicialMap.IsCategoricalEquivalence f :=
  ((tfae_categoricalEquivalence_isNCategory (C := (indObjects C κ : SSet.{u + 1})) hn).out 3 2).1
    (isHomotopyTruncated_rightMappingSpace_indObjects
      (isHomotopyTruncated_rightMappingSpace_of_nCategory hn hC))

end NCategory

end

end HigherToposTheory
