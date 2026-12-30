module

public import HigherToposTheory.Chapter5.IndObjects
public import HigherToposTheory.Chapter5.KappaClosed
public import HigherToposTheory.Chapter5.RightExact
public import HigherToposTheory.Chapter4.OppositeLimitDiagrams
public import LeanFormalizations.Quasicategories.KappaRightExactUniverse
import HigherToposTheory.Chapter5.IndAmbientCones
import HigherToposTheory.Chapter5.OppositeYonedaColimitEnlargement
import HigherToposTheory.Chapter5.RepresentableSliceComparison
import HigherToposTheory.Chapter5.RightExactColimits
import HigherToposTheory.Chapter5.RightExactUniverse
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter4.PointedLimitSectionCriterion
import all HigherToposTheory.Chapter4.ClassifiedLeftFibrationLimits
import HigherToposTheory.Chapter5.SmallLimitsOpposite
import all HigherToposTheory.Chapter5.PrintedPresheafEvaluation
import all HigherToposTheory.Chapter5.PrintedOppositeYonedaRestriction
import LeanFormalizations.Quasicategories.FilteredUniverse
import LeanFormalizations.Quasicategories.OvercategoryOpposite
import LeanFormalizations.Quasicategories.OppositeCoconeFibers

/-!
# The Yoneda embedding into Ind-objects and colimits

[HTT Propositions 5.3.5.13 and 5.3.5.14](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=427),
printed pp. 409-410.

Let `C` be a small `∞`-category, `κ` a regular cardinal and `J : C ⟶ Ind_κ(C)` the Yoneda embedding.

* `isKappaRightExact_yoneda_indObjects`: `J` is `κ`-right exact.
* `isColimitDiagram_yoneda_indObjects` (HTT Proposition 5.3.5.14): `J` carries every colimit cone
  in `C` on a `κ`-small simplicial set to a colimit cone in `Ind_κ(C)`. No other colimits are
  assumed to exist in `C`.
* `IsIndObject.isLimitDiagram_printedPresheafMap`: a presheaf in `Ind_κ(C)` carries every limit cone
  in `Cᵒᵖ` on a `κ`-small simplicial set to a limit cone of spaces. This is one implication of
  HTT Corollary 5.3.5.4, without its hypothesis that `C` admits `κ`-small colimits.
* `isKappaRightExact_iff_exists_indObjects_restriction` (HTT Proposition 5.3.5.13, (1) ⇔ (2)):
  `f : C ⟶ C'` is `κ`-right exact if and only if composition with `f` restricts to a functor
  `Ind_κ(C') ⟶ Ind_κ(C)`.

The map `J` is not a new definition. It is the only map with
`J ≫ (indObjects C κ).ι = printedYonedaEmbedding C` (`existsUnique_yoneda_indObjects`), and the
statements take any `J` with this property.

The proof of Proposition 5.3.5.14 differs from the printed one, which says that the functor
`C ⟶ Sᵒᵖ` given by an object of `Ind_κ(C)` is `κ`-right exact. Since `Sᵒᵖ` has a final object, that
can only hold when `C` itself is `κ`-filtered, compare HTT Remark 5.3.2.11. Here `J` is
shown to be `κ`-right exact, by the criterion of Proposition 5.3.2.5: for an object `X` of
`Ind_κ(C)`, the `∞`-category
`C ×_{Ind_κ(C)} Ind_κ(C)_{/X}` is equivalent to the total space of the right fibration classified by
`X`, by the Yoneda lemma (HTT Lemma 5.5.2.1), so it is `κ`-filtered. Then Proposition 5.3.2.9
applies to `J`.
-/

public section

open CategoryTheory Limits MonoidalClosed MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

section Slices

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

end Slices

section RepresentedFamily

variable {C : SSet.{u}} {D : SSet.{u + 1}} [C.Quasicategory] [D.Quasicategory]
  {J : (SSet.uliftFunctor.{u + 1, u}).obj C ⟶ D} {q : D ⟶ printedPresheaves C}

omit [C.Quasicategory] in
set_option backward.isDefEq.respectTransparency false in
/-- If the Yoneda embedding of `C` factors as `J ≫ q` with `q` fully faithful, then the restriction
to `C` of the functor represented by an object `x` of `D` is the presheaf `q x`. -/
private theorem representedFamily_zigzag (hq : SimplicialMap.IsFullyFaithful q)
    (hJ : J ≫ q = printedYonedaEmbedding C) (x : D _⦋0⦌) :
    LeftFibrationCovariantZigzag
      ((Over.pullback ((liftedOpposite C).hom ≫ SSet.opFunctor.map J)).obj
        (Over.mk (simplicialUndercategoryProjection
          (SSet.const (opObjEquiv.symm x) : Δ[0] ⟶ D.op))))
      (Over.mk (pullback.snd pointedSpacesProjection
        (printedPresheafMap C (q.app (op ⦋0⦌) x)))) := by
  let : (printedPresheaves C).Quasicategory := functorSimplicialSet_quasicategory _ spaces
  let : D.op.Quasicategory := quasicategory_op
  let : (printedPresheaves C).op.Quasicategory := quasicategory_op
  let b := (liftedOpposite C).hom ≫ SSet.opFunctor.map J
  have hb : b ≫ SSet.opFunctor.map q = printedOppositeYonedaEmbedding C := by
    change ((liftedOpposite C).hom ≫ SSet.opFunctor.map J) ≫ SSet.opFunctor.map q =
      (liftedOpposite C).hom ≫ SSet.opFunctor.map (printedYonedaEmbedding C)
    rw [Category.assoc, ← Functor.map_comp, hJ]
  have hop := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap
    _).1 (SimplicialMap.isFullyFaithful_op hq)
  have h := pointUnderComparison_pullback_zigzag (SSet.opFunctor.map q) (opObjEquiv.symm x) b
    (fun y ↦ simplicialGeometricWeakEquivalences_of_homotopyInverse (hop _ _))
  have hy := printedOppositeYonedaRepresentedFamily_zigzag_of_original C
    (printedPresheafMap C (q.app (op ⦋0⦌) x))
  have hcast {b' : (SSet.uliftFunctor.{u + 1, u}).obj C.op ⟶ (printedPresheaves C).op}
      (P : Over (printedPresheaves C).op) (h : b ≫ SSet.opFunctor.map q = b') :
      (Over.pullback (b ≫ SSet.opFunctor.map q)).obj P = (Over.pullback b').obj P := by
    subst h
    rfl
  refine Relation.EqvGen.trans _ _ _ (hcast _ hb ▸ h) ?_
  unfold printedOppositeYonedaRepresentedFamily at hy
  rw [Equiv.apply_symm_apply] at hy
  exact hy

/-- Restriction of presheaves along `g : A ⟶ C` corresponds to composition with `gᵒᵖ`. -/
private theorem printedPresheafMap_restrict {A C : SSet.{u}} (g : A ⟶ C)
    (F : (printedPresheaves C) _⦋0⦌) :
    printedPresheafMap A (((pre ((SSet.uliftFunctor.{u + 1, u}).map (SSet.opFunctor.map g))).app
      spaces.{u}).app (op ⦋0⦌) F) =
      (SSet.uliftFunctor.{u + 1, u}).map (SSet.opFunctor.map g) ≫ printedPresheafMap C F := by
  obtain ⟨F, rfl⟩ := (functionSpaceVertexEquiv _ _).surjective F
  rw [functionSpaceVertexEquiv_pre]
  exact ((functionSpaceVertexEquiv _ _).symm_apply_apply _).trans
    (congrArg _ ((functionSpaceVertexEquiv _ _).symm_apply_apply _).symm)

omit [C.Quasicategory] in
set_option backward.isDefEq.respectTransparency false in
/-- Let the Yoneda embedding of `C` factor as `J ≫ q` with `q : D ⟶ P(C)` fully faithful, and let
`g : A ⟶ C` be a functor. For an object `x` of `D`, the `∞`-category `A ×_D D_{/x}` is `κ`-filtered
if and only if the restriction of the presheaf `q x` along `g` belongs to `Ind_κ(A)`. -/
theorem isKappaFiltered_pullback_overcategory_iff_isIndObject_restrict {A : SSet.{u}}
    [A.Quasicategory] (g : A ⟶ C) (hq : SimplicialMap.IsFullyFaithful q)
    (hJ : J ≫ q = printedYonedaEmbedding C) (x : D _⦋0⦌) (κ : Cardinal.{v}) :
    IsKappaFiltered (pullback ((SSet.uliftFunctor.{u + 1, u}).map g ≫ J)
      (simplicialOvercategoryProjection (SSet.const x : Δ[0] ⟶ D))) κ ↔
    IsIndObject A κ (((pre ((SSet.uliftFunctor.{u + 1, u}).map (SSet.opFunctor.map g))).app
      spaces.{u}).app (op ⦋0⦌) (q.app (op ⦋0⦌) x)) := by
  let : A.op.Quasicategory := quasicategory_op
  let : ((SSet.uliftFunctor.{u + 1, u}).obj A.op).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  let h := (SSet.uliftFunctor.{u + 1, u}).map (SSet.opFunctor.map g)
  let b := (liftedOpposite C).hom ≫ SSet.opFunctor.map J
  let P := Over.mk (simplicialUndercategoryProjection
    (SSet.const (opObjEquiv.symm x) : Δ[0] ⟶ D.op))
  let S := Over.mk pointedSpacesProjection.{u}
  let F := printedPresheafMap C (q.app (op ⦋0⦌) x)
  have hb : (liftedOpposite A).hom ≫
      SSet.opFunctor.map ((SSet.uliftFunctor.{u + 1, u}).map g ≫ J) = h ≫ b := by
    rw [Functor.map_comp]
    rfl
  obtain ⟨e⟩ := nonempty_pullback_overcategory_iso ((SSet.uliftFunctor.{u + 1, u}).map g ≫ J) x
  have hz := (zigzag_pullback h (representedFamily_zigzag hq hJ x)).isKappaFiltered_op_iff κ
  have e₁ : ((Over.pullback (h ≫ b)).obj P).left.op ≅
      ((Over.pullback h).obj ((Over.pullback b).obj P)).left.op :=
    SSet.opFunctor.mapIso ((Over.forget _).mapIso ((Over.pullbackComp h b).app P))
  have e₂ : ((Over.pullback (h ≫ F)).obj S).left.op ≅
      ((Over.pullback h).obj ((Over.pullback F).obj S)).left.op :=
    SSet.opFunctor.mapIso ((Over.forget _).mapIso ((Over.pullbackComp h F).app S))
  have h₁ : IsKappaFiltered (pullback ((SSet.uliftFunctor.{u + 1, u}).map g ≫ J)
      (simplicialOvercategoryProjection (SSet.const x : Δ[0] ⟶ D))) κ ↔
      IsKappaFiltered ((Over.pullback (h ≫ b)).obj P).left.op κ := by
    rw [HigherToposTheory.isKappaFiltered_iff_of_iso e]
    exact Iff.of_eq (congrArg (fun t ↦ IsKappaFiltered (pullback P.hom t).op κ) hb)
  have h₂ : IsIndObject A κ (((pre h).app spaces.{u}).app (op ⦋0⦌) (q.app (op ⦋0⦌) x)) ↔
      IsKappaFiltered ((Over.pullback (h ≫ F)).obj S).left.op κ :=
    Iff.of_eq (congrArg (fun t ↦ IsKappaFiltered (pullback pointedSpacesProjection t).op κ)
      (printedPresheafMap_restrict g _))
  exact h₁.trans ((HigherToposTheory.isKappaFiltered_iff_of_iso e₁ κ).trans (hz.trans
    ((HigherToposTheory.isKappaFiltered_iff_of_iso e₂ κ).symm.trans h₂.symm)))

/-- Let the Yoneda embedding of `C` factor as `J ≫ q` with `q : D ⟶ P(C)` fully faithful. For an
object `x` of `D`, the `∞`-category `C ×_D D_{/x}` is `κ`-filtered if and only if the presheaf `q x`
belongs to `Ind_κ(C)`. -/
theorem isKappaFiltered_pullback_overcategory_iff_isIndObject
    (hq : SimplicialMap.IsFullyFaithful q) (hJ : J ≫ q = printedYonedaEmbedding C) (x : D _⦋0⦌)
    (κ : Cardinal.{v}) :
    IsKappaFiltered (pullback J
      (simplicialOvercategoryProjection (SSet.const x : Δ[0] ⟶ D))) κ ↔
    IsIndObject C κ (q.app (op ⦋0⦌) x) := by
  have h := isKappaFiltered_pullback_overcategory_iff_isIndObject_restrict (𝟙 C) hq hJ x κ
  have h₁ : (SSet.uliftFunctor.{u + 1, u}).map (𝟙 C) ≫ J = J := by
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
  have h₂ : printedPresheafMap C (((pre ((SSet.uliftFunctor.{u + 1, u}).map
      (SSet.opFunctor.map (𝟙 C)))).app spaces.{u}).app (op ⦋0⦌) (q.app (op ⦋0⦌) x)) =
        printedPresheafMap C (q.app (op ⦋0⦌) x) := by
    refine (printedPresheafMap_restrict (𝟙 C) _).trans ?_
    rw [CategoryTheory.Functor.map_id]
    exact (congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans (Category.id_comp _)
  exact (Iff.of_eq (congrArg (fun t ↦ IsKappaFiltered (pullback t
    (simplicialOvercategoryProjection (SSet.const x : Δ[0] ⟶ D))) κ) h₁.symm)).trans (h.trans
      (Iff.of_eq (congrArg (fun t ↦ IsKappaFiltered (pullback pointedSpacesProjection t).op κ) h₂)))

end RepresentedFamily

variable {C : SSet.{u}} [C.Quasicategory] {κ : Cardinal.{v}}

/-- The part of HTT Remark 5.3.5.2 used here: every representable presheaf is an Ind-object. -/
theorem range_printedYonedaEmbedding_le_indObjects (C : SSet.{u}) [C.Quasicategory]
    (hκ : κ.IsRegular) : Subcomplex.range (printedYonedaEmbedding C) ≤ indObjects C κ := by
  let : ((SSet.uliftFunctor.{u + 1, u}).obj C).Quasicategory :=
    (quasicategory_ulift_iff C).2 inferInstance
  refine range_le_fullSubcategory_of_vertices _ _ fun x ↦ ?_
  refine (isKappaFiltered_pullback_overcategory_iff_isIndObject
    (printedYonedaEmbedding_isFullyFaithful C) (Category.id_comp _) x κ).1 ?_
  exact (HigherToposTheory.isKappaFiltered_iff_of_iso
    (asIso (pullback.snd (𝟙 _) (simplicialOvercategoryProjection _))) κ).2
    (isKappaFiltered_simplicialOvercategory_point hκ x)

/-- There is exactly one map `J : C ⟶ Ind_κ(C)` whose composite with the inclusion into presheaves
is the Yoneda embedding. The results below are stated for this map. -/
theorem existsUnique_yoneda_indObjects (C : SSet.{u}) [C.Quasicategory] (hκ : κ.IsRegular) :
    ∃! J : (SSet.uliftFunctor.{u + 1, u}).obj C ⟶ (indObjects C κ : SSet.{u + 1}),
      J ≫ (indObjects C κ).ι = printedYonedaEmbedding C :=
  ⟨Subcomplex.lift _ (range_printedYonedaEmbedding_le_indObjects C hκ), Subcomplex.lift_ι _ _,
    fun _ h ↦ (cancel_mono (indObjects C κ).ι).1 (h.trans (Subcomplex.lift_ι _ _).symm)⟩

variable {J : (SSet.uliftFunctor.{u + 1, u}).obj C ⟶ (indObjects C κ : SSet.{u + 1})}

/-- The Yoneda embedding `C ⟶ Ind_κ(C)` is `κ`-right exact. -/
theorem isKappaRightExact_yoneda_indObjects (hκ : κ.IsRegular)
    (hJ : J ≫ (indObjects C κ).ι = printedYonedaEmbedding C) : IsKappaRightExact J κ := by
  let : ((SSet.uliftFunctor.{u + 1, u}).obj C).Quasicategory :=
    (quasicategory_ulift_iff C).2 inferInstance
  let : (printedPresheaves C).Quasicategory := functorSimplicialSet_quasicategory _ spaces
  refine isKappaRightExact_of_isKappaFiltered_pullback_simplicialOvercategoryProjection hκ J
    fun x ↦ ?_
  exact (isKappaFiltered_pullback_overcategory_iff_isIndObject
    (isFullyFaithful_fullSubcategory_ι _) hJ x κ).2 ((mem_indObjects_obj_zero C κ _).1 x.property)

/-- **HTT Proposition 5.3.5.14**, for diagrams in the lift of `C` to the universe of `Ind_κ(C)`. -/
theorem isColimitDiagram_yoneda_indObjects_of_lift (hκ : κ.IsRegular)
    (hJ : J ≫ (indObjects C κ).ι = printedYonedaEmbedding C) {K : SSet.{u + 1}}
    (hK : HasCardinalLT K.N κ)
    {c : simplicialRightCone K ⟶ (SSet.uliftFunctor.{u + 1, u}).obj C} (hc : IsColimitDiagram c) :
    IsColimitDiagram (c ≫ J) :=
  (isKappaRightExact_yoneda_indObjects hκ hJ).isColimitDiagram_postcomp hK hc

/-- **HTT Proposition 5.3.5.14.** Let `C` be a small `∞`-category and `κ` a regular cardinal. The
Yoneda embedding `J : C ⟶ Ind_κ(C)` carries every colimit cone in `C` on a `κ`-small simplicial set
to a colimit cone in `Ind_κ(C)`. -/
theorem isColimitDiagram_yoneda_indObjects (hκ : κ.IsRegular)
    (hJ : J ≫ (indObjects C κ).ι = printedYonedaEmbedding C) {K : SSet.{u}}
    (hK : HasCardinalLT K.N κ) {c : simplicialRightCone K ⟶ C} (hc : IsColimitDiagram c) :
    IsColimitDiagram ((uliftJoinStdIso.{u, u + 1} K ⦋0⦌).inv ≫
      (SSet.uliftFunctor.{u + 1, u}).map c ≫ J) := by
  have hc' : IsColimitDiagram ((uliftJoinStdIso.{u, u + 1} K ⦋0⦌).inv ≫
      (SSet.uliftFunctor.{u + 1, u}).map c) :=
    (IndAmbient.isColimitDiagram_liftCone_iff.{u, u + 1} c).2 hc
  have hK' : HasCardinalLT ((SSet.uliftFunctor.{u + 1, u}).obj K).N κ :=
    (LeanFormalizations.Quasicategories.isKappaSmall_ulift_iff.{u, u + 1} K κ).2 hK
  exact (congrArg IsColimitDiagram (Category.assoc _ _ _)).mp
    (isColimitDiagram_yoneda_indObjects_of_lift hκ hJ hK' hc')

/-- If `C` admits `κ`-small colimits, then every `κ`-small diagram in `C` has a colimit cone which
the Yoneda embedding `C ⟶ Ind_κ(C)` carries to a colimit cone. -/
theorem IsKappaClosed.exists_colimitDiagram_yoneda_indObjects (hC : IsKappaClosed C κ)
    (hJ : J ≫ (indObjects C κ).ι = printedYonedaEmbedding C) {K : SSet.{u}}
    (hK : HasCardinalLT K.N κ) (p : K ⟶ C) :
    ∃ c : simplicialRightCone K ⟶ C, simplicialRightConeDiagram.app K ≫ c = p ∧
      IsColimitDiagram c ∧ IsColimitDiagram ((uliftJoinStdIso.{u, u + 1} K ⦋0⦌).inv ≫
        (SSet.uliftFunctor.{u + 1, u}).map c ≫ J) := by
  obtain ⟨c, hp, hc⟩ := hC.exists_colimitDiagram hK p
  exact ⟨c, hp, hc, isColimitDiagram_yoneda_indObjects hC.isRegular hJ hK hc⟩

/-- The case `κ = ω` of **HTT Proposition 5.3.5.14**: the Yoneda embedding `C ⟶ Ind(C)` carries
every colimit cone in `C` on a finite simplicial set to a colimit cone. -/
theorem isColimitDiagram_yoneda_indObjects_of_finite
    {J : (SSet.uliftFunctor.{u + 1, u}).obj C ⟶ (indObjects C Cardinal.aleph0.{v} : SSet.{u + 1})}
    (hJ : J ≫ (indObjects C Cardinal.aleph0.{v}).ι = printedYonedaEmbedding C) {K : SSet.{u}}
    [K.Finite] {c : simplicialRightCone K ⟶ C} (hc : IsColimitDiagram c) :
    IsColimitDiagram ((uliftJoinStdIso.{u, u + 1} K ⦋0⦌).inv ≫
      (SSet.uliftFunctor.{u + 1, u}).map c ≫ J) :=
  isColimitDiagram_yoneda_indObjects Cardinal.isRegular_aleph0 hJ
    (hasCardinalLT_of_finite _ _ le_rfl) hc

section Limits

set_option backward.isDefEq.respectTransparency false in
/-- The implication (2) ⇒ (3) of HTT Corollary 5.3.5.4 without the hypothesis that `C` admits
`κ`-small colimits: a presheaf `F` in `Ind_κ(C)`, viewed as a functor from `Cᵒᵖ` to spaces, carries
every limit cone in `Cᵒᵖ` on a `κ`-small simplicial set to a limit cone of spaces. -/
theorem IsIndObject.isLimitDiagram_printedPresheafMap {F : (printedPresheaves C) _⦋0⦌}
    (hF : IsIndObject C κ F) {K : SSet.{u + 1}} (hK : HasCardinalLT K.N κ)
    {c : simplicialLeftCone K ⟶ (SSet.uliftFunctor.{u + 1, u}).obj C.op} (hc : IsLimitDiagram c) :
    IsLimitDiagram (c ≫ printedPresheafMap C F) := by
  obtain ⟨J, hJ, -⟩ := existsUnique_yoneda_indObjects C hF.2.1
  let I : SSet.{u + 1} := indObjects C κ
  let ι := SSet.opFunctorCompOpFunctorIso.{u + 1}
  let U := (SSet.uliftFunctor.{u + 1, u}).obj C
  let : U.Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  let : (printedPresheaves C).Quasicategory := functorSimplicialSet_quasicategory _ spaces
  let : I.op.Quasicategory := quasicategory_op
  let : I.op.op.Quasicategory := quasicategory_op
  let : C.op.Quasicategory := quasicategory_op
  let : ((SSet.uliftFunctor.{u + 1, u}).obj C.op).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  let : ((SSet.uliftFunctor.{u + 1, u}).obj C.op).op.Quasicategory := quasicategory_op
  let b : (SSet.uliftFunctor.{u + 1, u}).obj C.op ⟶ I.op :=
    (liftedOpposite C).hom ≫ SSet.opFunctor.map J
  have hκ := hF.2.1
  let k : ((SSet.uliftFunctor.{u + 1, u}).obj C.op).op ⟶ U :=
    SSet.opFunctor.map (liftedOpposite C).hom ≫ ι.hom.app U
  let j : I ⟶ I.op.op := ι.inv.app I
  have : IsIso k :=
    inferInstanceAs (IsIso (SSet.opFunctor.map (liftedOpposite C).hom ≫ ι.hom.app U))
  have : IsIso j := inferInstanceAs (IsIso (ι.inv.app I))
  have hb : SSet.opFunctor.map b =
      k ≫ J ≫ j := by
    have hn := ι.inv.naturality J
    change J ≫ ι.inv.app I = ι.inv.app U ≫ SSet.opFunctor.map (SSet.opFunctor.map J) at hn
    change _ = (SSet.opFunctor.map (liftedOpposite C).hom ≫ ι.hom.app U) ≫ J ≫ ι.inv.app I
    rw [hn, Category.assoc, Iso.hom_inv_id_app_assoc, ← Functor.map_comp]
  have hexact : IsKappaRightExact (SSet.opFunctor.map b) κ := by
    rw [hb]
    exact (isKappaRightExact_of_isIso hκ k).comp
      ((isKappaRightExact_yoneda_indObjects hκ hJ).comp (isKappaRightExact_of_isIso hκ j))
  have hlim : IsLimitDiagram (c ≫ b) := by
    rw [isLimitDiagram_iff_isColimitDiagram_opposite] at hc ⊢
    have h : oppositeLimitConeDiagram (c ≫ b) =
        oppositeLimitConeDiagram c ≫ SSet.opFunctor.map b := by
      simp only [oppositeLimitConeDiagram, Functor.map_comp, Category.assoc]
    rw [h]
    exact hexact.isColimitDiagram_postcomp ((hasCardinalLT_nondegenerate_op_iff K κ).2 hK) hc
  let x : I _⦋0⦌ := ⟨F, (mem_indObjects_obj_zero C κ F).2 hF⟩
  let r := simplicialUndercategoryProjection (SSet.const (opObjEquiv.symm x) : Δ[0] ⟶ I.op)
  have hr : leftFibrations r :=
    (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _)
  have hsec := (sectionRestriction_iff_baseChange hr (c ≫ b) _).1
    ((isLimitDiagram_iff_representableSectionRestriction (c ≫ b)).1 hlim (opObjEquiv.symm x))
  refine (isLimitDiagram_iff_classifiedSectionRestriction _ _ ?_).2 hsec
  have hz := zigzag_pullback c (representedFamily_zigzag (isFullyFaithful_fullSubcategory_ι _) hJ x)
  exact Relation.EqvGen.trans _ _ _ (LeftFibrationCovariantZigzag.of_iso
      ((Over.pullbackComp c b).app (Over.mk r)) (leftFibrations.pullback_snd _ _
        (leftFibrations.pullback_snd _ _ hr)))
    (Relation.EqvGen.trans _ _ _ hz (Relation.EqvGen.symm _ _ (LeftFibrationCovariantZigzag.of_iso
      ((Over.pullbackComp c (printedPresheafMap C F)).app (Over.mk pointedSpacesProjection))
      (leftFibrations.pullback_snd _ _
        (leftFibrations.pullback_snd _ _ leftFibrations_pointedSpacesProjection)))))

end Limits

section Restriction

/-- A map restricts to a map from a simplicial subset to a full subcategory if and only if it does
so on vertices. -/
private theorem exists_lift_fullSubcategory_iff {X Y : SSet.{u}} (R : X ⟶ Y) (A : X.Subcomplex)
    (P : ObjectProperty Y.HomotopyCategory) :
    (∃ g : (A : SSet.{u}) ⟶ (fullSubcategory Y P : SSet.{u}),
      g ≫ (fullSubcategory Y P).ι = A.ι ≫ R) ↔
    ∀ x : X _⦋0⦌, x ∈ A.obj (op ⦋0⦌) → R.app (op ⦋0⦌) x ∈ (fullSubcategory Y P).obj (op ⦋0⦌) := by
  constructor
  · rintro ⟨g, hg⟩ x hx
    have h : (g.app (op ⦋0⦌) ⟨x, hx⟩).val = R.app (op ⦋0⦌) x :=
      congrArg (fun t : (A : SSet.{u}) ⟶ Y ↦ t.app (op ⦋0⦌) ⟨x, hx⟩) hg
    exact h ▸ (g.app (op ⦋0⦌) ⟨x, hx⟩).property
  · intro h
    exact ⟨Subcomplex.lift _ (range_le_fullSubcategory_of_vertices _ _ fun x ↦
      (mem_fullSubcategory_obj_zero _ _).1 (h x.val x.property)), Subcomplex.lift_ι _ _⟩

/-- The objectwise form of the equivalence (1) ⇔ (2) in **HTT Proposition 5.3.5.13**: a functor
`f : C ⟶ C'` between small `∞`-categories is `κ`-right exact if and only if composition with `f`
carries every object of `Ind_κ(C')` to an object of `Ind_κ(C)`. -/
theorem isKappaRightExact_iff_forall_isIndObject_restrict {C' : SSet.{u}} [C'.Quasicategory]
    (hκ : κ.IsRegular) (f : C ⟶ C') :
    IsKappaRightExact f κ ↔ ∀ F : (printedPresheaves C') _⦋0⦌, IsIndObject C' κ F →
      IsIndObject C κ (((pre ((SSet.uliftFunctor.{u + 1, u}).map (SSet.opFunctor.map f))).app
        spaces.{u}).app (op ⦋0⦌) F) := by
  let : ((SSet.uliftFunctor.{u + 1, u}).obj C).Quasicategory :=
    (quasicategory_ulift_iff C).2 inferInstance
  let : ((SSet.uliftFunctor.{u + 1, u}).obj C').Quasicategory :=
    (quasicategory_ulift_iff C').2 inferInstance
  let : (printedPresheaves C').Quasicategory := functorSimplicialSet_quasicategory _ spaces
  constructor
  · intro hf F hF
    have hid : SimplicialMap.IsFullyFaithful (𝟙 (printedPresheaves C')) :=
      ((SimplicialMap.isGeometricEquivalence_iff _).1
        (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
          (categoricalEquivalences.of_isIso _))).1
    refine (isKappaFiltered_pullback_overcategory_iff_isIndObject_restrict f hid
      (Category.comp_id _) F κ).1 ?_
    have hF' := (isKappaFiltered_pullback_overcategory_iff_isIndObject hid
      (Category.comp_id (printedYonedaEmbedding C')) F κ).2 hF
    let r := simplicialOvercategoryProjection (SSet.const F : Δ[0] ⟶ printedPresheaves C')
    have hr : IsRightFibration (pullback.fst (printedYonedaEmbedding C') r) :=
      (isRightFibration_iff_rightFibrations _).2 (rightFibrations.pullback_fst _ _
        ((isRightFibration_iff_rightFibrations _).1
          (isRightFibration_simplicialOvercategoryProjection _)))
    have h := ((isKappaRightExact_ulift_iff.{u, u + 1} f κ).2 hf).2.2.2 _ hr hF'
    exact (HigherToposTheory.isKappaFiltered_iff_of_iso
      (pullbackRightPullbackFstIso (printedYonedaEmbedding C') r _) κ).1 h
  · intro h
    refine (isKappaRightExact_ulift_iff.{u, u + 1} f κ).1 ?_
    refine isKappaRightExact_of_isKappaFiltered_pullback_simplicialOvercategoryProjection hκ _
      fun y ↦ ?_
    have hy := (isKappaFiltered_pullback_overcategory_iff_isIndObject_restrict f
      (printedYonedaEmbedding_isFullyFaithful C') (Category.id_comp _) y κ).2 (h _
        ((mem_indObjects_obj_zero C' κ _).1
          (range_printedYonedaEmbedding_le_indObjects C' hκ _ ⟨y, rfl⟩)))
    exact (Iff.of_eq (congrArg (fun t ↦ IsKappaFiltered (pullback t
      (simplicialOvercategoryProjection (SSet.const y : Δ[0] ⟶ _))) κ) (Category.comp_id _))).1 hy

/-- **HTT Proposition 5.3.5.13, (1) ⇔ (2).** A functor `f : C ⟶ C'` between small `∞`-categories is
`κ`-right exact if and only if the functor `P(C') ⟶ P(C)` given by composition with `f` restricts to
a functor `Ind_κ(C') ⟶ Ind_κ(C)`. -/
theorem isKappaRightExact_iff_exists_indObjects_restriction {C' : SSet.{u}} [C'.Quasicategory]
    (hκ : κ.IsRegular) (f : C ⟶ C') :
    IsKappaRightExact f κ ↔
      ∃ g : (indObjects C' κ : SSet.{u + 1}) ⟶ (indObjects C κ : SSet.{u + 1}),
      g ≫ (indObjects C κ).ι = (indObjects C' κ).ι ≫
        (pre ((SSet.uliftFunctor.{u + 1, u}).map (SSet.opFunctor.map f))).app spaces.{u} := by
  rw [isKappaRightExact_iff_forall_isIndObject_restrict hκ]
  refine Iff.trans (forall_congr' fun F ↦ ?_) (exists_lift_fullSubcategory_iff _ _ _).symm
  exact imp_congr (mem_indObjects_obj_zero C' κ F).symm (mem_indObjects_obj_zero C κ _).symm

end Restriction

end

end HigherToposTheory
