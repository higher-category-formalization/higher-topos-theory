module

public import HigherToposTheory.Chapter5.CompactYonedaInInd
public import HigherToposTheory.Chapter5.IndOrdinaryCategories
public import HigherToposTheory.Chapter6.CompactObjectsEssentiallySmall
public import Mathlib.CategoryTheory.Limits.FintypeCat
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter5.IndYonedaColimits
import HigherToposTheory.Chapter5.PrintedPresheafDensityColimit
import HigherToposTheory.Chapter5.PrintedPresheafSmallSlices
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactLimitStability
import HigherToposTheory.Chapter6.CompactSubobjectStability.SubobjectBoundedness
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms
import Mathlib.CategoryTheory.Limits.Indization.IndObject

/-!
# Sets as an accessible ∞-category that is not essentially small

Let `Fin` be the skeleton of the category of finite sets. The quasicategory `Ind(N(Fin))` is
`ℵ₀`-accessible. A set `X` gives the Ind-object `n ↦ Hom(n, X)`, and equivalent Ind-objects come
from equipotent sets. There are too many cardinalities for a small set, so `Ind(N(Fin))` is not
essentially small.

By HTT Remark 5.4.2.11 its full subcategory of `κ`-compact objects is essentially small for every
`κ`. So for every cardinal `κ` there is a set which is not `κ`-compact in `Ind(N(Fin))`, although
each single set is `κ`-compact for some regular cardinal `κ`.
-/

public section

open CategoryTheory Limits Opposite SSet HigherToposTheory
open HigherToposTheory.PointwiseKanExtension
open LeanFormalizations.Quasicategories (quasicategory_ulift_iff)
open scoped Simplicial

universe u v

namespace HigherToposTheory.Examples.CompactObjectsEssentiallySmall

noncomputable section

/-! ### Accessibility of `Ind_κ(C)` -/

/-- Every object of `Ind_κ(C)` is the apex of a small `κ`-filtered colimit cone on representable
objects. The shape of the cone is `C ×_{P(C)} P(C)_{/F}`. -/
private theorem exists_colimitDiagram_printedIndYoneda {C : SSet.{u}} [C.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) (X : (indObjects C κ : SSet.{u + 1}) _⦋0⦌) :
    ∃ (D : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} D) (_ : IsKappaFiltered D κ)
      (d : D ⟶ (SSet.uliftFunctor.{u + 1, u}).obj C)
      (c : simplicialRightCone D ⟶ (indObjects C κ : SSet.{u + 1})),
      simplicialRightConeDiagram.app D ≫ c = d ≫ printedIndYoneda C hκ ∧ IsColimitDiagram c ∧
      Nonempty (HomotopyCategory.mk (c.app (op ⦋0⦌) (simplicialRightConeVertex D)) ≅
        HomotopyCategory.mk X) := by
  let U := (SSet.uliftFunctor.{u + 1, u}).obj C
  let i := (indObjects C κ).ι
  let F := i.app (op ⦋0⦌) X
  have hF : IsIndObject C κ F := (mem_indObjects_obj_zero C κ F).1 X.property
  let D := printedYonedaDensityIndex C F
  let d : D ⟶ U := linkProjection (printedYonedaEmbedding C) (SSet.const (X := Δ[0]) F)
  let : (printedPresheaves C).Quasicategory := functorSimplicialSet_quasicategory _ spaces
  have hid : SimplicialMap.IsFullyFaithful (𝟙 (printedPresheaves C)) :=
    ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
        (categoricalEquivalences.of_isIso _))).1
  have hD : IsKappaFiltered D κ :=
    (isKappaFiltered_iff_of_iso (pullbackSymmetry _ _) κ).2
      ((isKappaFiltered_pullback_overcategory_iff_isIndObject
        (J := printedYonedaEmbedding C) (q := 𝟙 _) hid (Category.comp_id _) F κ).2 hF)
  let q := printedYonedaDensityCone C F
  have hq : Subcomplex.range q ≤ indObjects C κ := by
    refine range_le_fullSubcategory_of_vertices _ q fun z ↦ ?_
    change IsIndObject C κ (q.app (op ⦋0⦌) z)
    rcases simplicialJoin_vertex_mem_range D Δ[0] z with ⟨k, rfl⟩ | ⟨t, rfl⟩
    · have e := congrArg (fun m : D ⟶ printedPresheaves C ↦ m.app (op ⦋0⦌) k)
        (printedYonedaDensityCone_diagram C F)
      exact (show _ = _ from e) ▸ isIndObject_printedYonedaVertex hκ (d.app (op ⦋0⦌) k).down
    · have e := congrArg (fun m : Δ[0] ⟶ printedPresheaves C ↦ m.app (op ⦋0⦌) t)
        (printedYonedaDensityCone_apex C F)
      exact (show _ = _ from e) ▸ hF
  let c : simplicialRightCone D ⟶ (indObjects C κ : SSet.{u + 1}) := Subcomplex.lift q hq
  have hc : c ≫ i = q := Subcomplex.lift_ι q hq
  refine ⟨D, printedYonedaDensityIndex_degreewiseSmall C F, hD, d, c, ?_,
    isColimitDiagram_of_fullSubcategory _ c
      (hc.symm ▸ isColimitDiagram_printedYonedaDensityCone C F), ⟨eqToIso ?_⟩⟩
  · apply (cancel_mono i).1
    rw [Category.assoc, Category.assoc, printedIndYoneda_ι]
    exact (congrArg (simplicialRightConeDiagram.app D ≫ ·) hc).trans
      (printedYonedaDensityCone_diagram C F)
  · refine congrArg HomotopyCategory.mk (Subtype.ext ?_)
    have h := congrArg SSet.yonedaEquiv (printedYonedaDensityCone_apex C F)
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp] at h
    exact h

/-- `Ind_κ(C)` is `κ`-accessible for every small quasicategory `C`, with the image of the Yoneda
embedding as compact generators. -/
private theorem isKappaAccessibleQuasicategory_ind (C : SSet.{u}) [C.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    IsKappaAccessibleQuasicategory.{u + 1, v, u} (indObjects C κ : SSet.{u + 1}) κ :=
  ⟨hasSmallKappaFilteredColimits_indObjects C hκ, (SSet.uliftFunctor.{u + 1, u}).obj C,
    (quasicategory_ulift_iff _).2 inferInstance,
    fun _ ↦ small_of_injective (f := ULift.down) ULift.down_injective, printedIndYoneda C hκ,
    printedIndYoneda_isFullyFaithful C hκ,
    fun b ↦ isKappaCompactObject_printedIndYonedaVertex hκ b.down,
    exists_colimitDiagram_printedIndYoneda hκ⟩

/-! ### Sets -/

/-- The skeleton of the category of finite sets. -/
abbrev FiniteSets := FintypeCat.Skeleton.{u}

/-- `Ind(N(Fin))`. -/
abbrev Sets : SSet.{u + 1} := (indObjects (nerve FiniteSets.{u}) Cardinal.aleph0.{u}).toSSet

/-- The presheaf `n ↦ Hom(n, X)` on finite sets given by a set `X`. -/
def setPresheaf : Type u ⥤ (FiniteSets.{u}ᵒᵖ ⥤ Type u) :=
  yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj (FintypeCat.Skeleton.incl ⋙ FintypeCat.incl).op

private theorem isIndObject_setPresheaf (X : Type u) :
    CategoryTheory.Limits.IsIndObject (setPresheaf.obj X) := by
  have : FintypeCat.Skeleton.incl.{u}.IsEquivalence :=
    FintypeCat.Skeleton.equivalence.isEquivalence_functor
  have : HasFiniteColimits FiniteSets.{u} :=
    ⟨fun J _ _ ↦ Adjunction.hasColimitsOfShape_of_equivalence FintypeCat.Skeleton.incl.{u}⟩
  have : Limits.PreservesFiniteColimits (FintypeCat.Skeleton.incl.{u} ⋙ FintypeCat.incl.{u}) :=
    comp_preservesFiniteColimits _ _
  have : Limits.PreservesFiniteLimits (FintypeCat.Skeleton.incl.{u} ⋙ FintypeCat.incl.{u}).op :=
    preservesFiniteLimits_op _
  rw [isIndObject_iff_preservesFiniteLimits]
  exact comp_preservesFiniteLimits (FintypeCat.Skeleton.incl.{u} ⋙ FintypeCat.incl.{u}).op
    (yoneda.obj X)

private theorem isIndObject_iff_lift (F : (printedPresheaves (nerve FiniteSets.{u})) _⦋0⦌) :
    HigherToposTheory.IsIndObject (nerve FiniteSets.{u}) Cardinal.aleph0.{u + 1} F ↔
      HigherToposTheory.IsIndObject (nerve FiniteSets.{u}) Cardinal.aleph0.{u} F := by
  have h := isKappaFiltered_lift_iff.{u + 1, u, u + 1}
    (pullback pointedSpacesProjection (printedPresheafMap (nerve FiniteSets.{u}) F)).op
    Cardinal.aleph0.{u}
  rwa [Cardinal.lift_aleph0] at h

/-- A set as an object of `Ind(N(Fin))`. -/
def setObject (X : Type u) : Sets.{u} _⦋0⦌ :=
  ⟨discretePresheaf (setPresheaf.obj X), (mem_indObjects_obj_zero _ _ _).2
    ((isIndObject_iff_lift _).1 ((isIndObject_discretePresheaf_iff _).2
      (isIndObject_setPresheaf X)))⟩

private local instance : (nerve FiniteSets.{u}).Quasicategory := inferInstance

private local instance : Sets.{u}.Quasicategory :=
  (hasSmallKappaFilteredColimits_indObjects (nerve FiniteSets.{u})
    Cardinal.isRegular_aleph0.{u}).quasicategory

private local instance : (printedPresheaves (nerve FiniteSets.{u})).Quasicategory :=
  functorSimplicialSet_quasicategory _ spaces

/-- The functor from the homotopy category of `Ind(N(Fin))` to presheaves of sets on `Fin`. -/
def components : Sets.{u}.HomotopyCategory ⥤ (FiniteSets.{u}ᵒᵖ ⥤ Type u) :=
  mapHomotopyCategory (indObjects (nerve FiniteSets.{u}) Cardinal.aleph0.{u}).ι ⋙
    presheafπ₀ FiniteSets.{u}

/-- The presheaf of a set `X` is `n ↦ Hom(n, X)`. -/
def componentsSetObjectIso (X : Type u) :
    components.obj (.mk (setObject X)) ≅ setPresheaf.obj X :=
  presheafπ₀DiscretePresheafIso _

private theorem isTruncatedObject_sets (A : Sets.{u} _⦋0⦌) : IsTruncatedObject 0
    ((indObjects (nerve FiniteSets.{u}) Cardinal.aleph0.{u}).ι.app (op ⦋0⦌) A) :=
  isTruncatedObject_of_isIndObject_nerve ((mem_indObjects_obj_zero _ _ _).1 A.property)

private def fullyFaithfulInclusion : (mapHomotopyCategory
    (indObjects (nerve FiniteSets.{u}) Cardinal.aleph0.{u}).ι).FullyFaithful :=
  (isFullyFaithful_fullSubcategory_ι _).ordinary.some

/-- Sets whose Ind-objects are equivalent are equipotent. -/
theorem nonempty_equiv_of_iso {X Y : Type u}
    (e : HomotopyCategory.mk (setObject X) ≅ HomotopyCategory.mk (setObject Y)) :
    Nonempty (X ≃ Y) := by
  let one : FiniteSets.{u}ᵒᵖ := op (FintypeCat.Skeleton.mk 1)
  let φ : (setPresheaf.obj X).obj one ≅ (setPresheaf.obj Y).obj one :=
    ((componentsSetObjectIso X).symm ≪≫ components.mapIso e ≪≫ componentsSetObjectIso Y).app one
  let ev (Z : Type u) : (setPresheaf.obj Z).obj one ≃ Z :=
    { toFun f := (show ULift.{u} (Fin 1) ⟶ Z from f) ⟨0⟩
      invFun z := show ULift.{u} (Fin 1) ⟶ Z from TypeCat.ofHom fun _ ↦ z
      left_inv f := by
        apply ConcreteCategory.hom_ext (X := ULift.{u} (Fin 1))
        rintro ⟨i⟩
        obtain rfl : i = 0 := Subsingleton.elim _ _
        rfl
      right_inv _ := rfl }
  exact ⟨(ev X).symm.trans (φ.toEquiv.trans (ev Y))⟩

/-- `Ind(N(Fin))` is accessible. -/
theorem isAccessibleQuasicategory_sets : IsAccessibleQuasicategory.{u, u + 1} Sets.{u} :=
  have h := isKappaAccessibleQuasicategory_ind (nerve FiniteSets.{u}) Cardinal.isRegular_aleph0.{u}
  ⟨locallySmall_of_isKappaAccessible h, _, h⟩

/-- A functor from an essentially small quasicategory to `Ind(N(Fin))` does not reach all sets, even
up to equivalence. -/
theorem exists_setObject_not_mem_essImage {D : SSet.{u + 1}} [D.Quasicategory]
    (hD : IsEssentiallySmallQuasicategory.{u} D) (j : D ⟶ Sets.{u}) :
    ∃ X : Type u, ∀ d : D _⦋0⦌,
      IsEmpty (HomotopyCategory.mk (j.app (op ⦋0⦌) d) ≅ HomotopyCategory.mk (setObject X)) := by
  by_contra! h
  choose d i using h
  have := (isEssentiallySmallQuasicategory_iff_small_isomorphismClasses.1 hD).1
  let q (c : Cardinal.{u}) : (hoFunctor ⋙ isomorphismClasses).obj D :=
    Quotient.mk (isIsomorphicSetoid _) (HomotopyCategory.mk (d c.out))
  refine not_small_cardinal (small_of_injective (f := q) fun a b hab ↦ ?_)
  obtain ⟨k⟩ := Quotient.exact hab
  obtain ⟨e⟩ := nonempty_equiv_of_iso
    ((i a.out).some.symm ≪≫ (mapHomotopyCategory j).mapIso k ≪≫ (i b.out).some)
  rw [← a.mk_out, ← b.mk_out, Cardinal.mk_congr e]

/-- The accessible quasicategory `Ind(N(Fin))` is not essentially small. -/
theorem not_isEssentiallySmallQuasicategory_sets :
    ¬ IsEssentiallySmallQuasicategory.{u} Sets.{u} := fun h ↦
  have ⟨X, hX⟩ := exists_setObject_not_mem_essImage h (𝟙 _)
  (hX (setObject X)).false (Iso.refl _)

/-- For every cardinal `κ` there is a set which is not a `κ`-compact object of `Ind(N(Fin))`,
because the `κ`-compact objects form an essentially small quasicategory. -/
theorem exists_set_not_compact (κ : Cardinal.{u}) :
    ∃ X : Type u, ¬ IsKappaCompactObject.{u + 1, u, u} κ (setObject X) := by
  let : (kappaCompactObjects.{u + 1, u, u} Sets.{u} κ).toSSet.Quasicategory :=
    fullSubcategory_quasicategory _
  obtain ⟨X, hX⟩ := exists_setObject_not_mem_essImage
    (isAccessibleQuasicategory_sets.isEssentiallySmallQuasicategory_kappaCompactObjects κ)
    (kappaCompactObjects.{u + 1, u, u} Sets.{u} κ).ι
  exact ⟨X, fun h ↦ (hX ⟨_, (mem_kappaCompactObjects_obj_zero _).2 h⟩).false (Iso.refl _)⟩

/-- Every set is a `κ`-compact object of `Ind(N(Fin))` for some regular cardinal `κ`. -/
theorem exists_compact_rank (X : Type u) :
    ∃ κ : Cardinal.{u}, κ.IsRegular ∧ IsKappaCompactObject.{u + 1, u, u} κ (setObject X) :=
  have ⟨κ, hκ, _, h⟩ := (isKappaAccessibleQuasicategory_ind (nerve FiniteSets.{u})
    Cardinal.isRegular_aleph0.{u}).exists_compact_rank (setObject X)
  ⟨κ, hκ, h⟩

end

end HigherToposTheory.Examples.CompactObjectsEssentiallySmall
