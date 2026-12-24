module

public import HigherToposTheory.Chapter6.UndercategoryAccessibility
public import HigherToposTheory.Chapter5.CompactYonedaInInd
public import HigherToposTheory.Chapter5.IndOrdinaryCategories
public import Mathlib.CategoryTheory.Limits.FintypeCat
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter5.IndYonedaColimits
import HigherToposTheory.Chapter5.PrintedPresheafDensityColimit
import HigherToposTheory.Chapter5.PrintedPresheafSmallSlices
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactColimitClosure
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactLimitStability
import HigherToposTheory.Chapter6.CompactSubobjectStability.SubobjectBoundedness
import all HigherToposTheory.Chapter6.SlicePresentability
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms
import Mathlib.CategoryTheory.Limits.Indization.IndObject

/-!
# Pointed sets as an undercategory

Let `Fin` be the skeleton of the category of finite sets. The quasicategory `Ind(N(Fin))` is
`ℵ₀`-accessible. A set `X` gives the Ind-object `n ↦ Hom(n, X)`, and this object is compact exactly
when `X` is finite.

HTT Proposition 5.4.5.15 for `K = Δ⁰` and the one-point set `∗` shows that the quasicategory
`Ind(N(Fin))_{∗/}` of pointed objects is `ℵ₀`-accessible, and that a pointed set `(X, x)` is a
compact object of it exactly when `X` is finite. So `Fin 3` with a base point is compact, and `ℕ`
with a base point is not.
-/

public section

open CategoryTheory Limits Opposite SSet HigherToposTheory
open HigherToposTheory.PointwiseKanExtension
open LeanFormalizations.Quasicategories (quasicategory_ulift_iff)
open scoped Simplicial

universe u v

namespace HigherToposTheory.Examples.UndercategoryAccessibility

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

/-- Maps in the homotopy category of `Ind(N(Fin))` are maps of presheaves of sets. -/
theorem bijective_components_map (A B : Sets.{u} _⦋0⦌) : Function.Bijective
    fun φ : HomotopyCategory.mk A ⟶ HomotopyCategory.mk B ↦ components.map φ :=
  (bijective_presheafπ₀_map _ _ (isTruncatedObject_sets B)).comp
    (fullyFaithfulInclusion.map_bijective _ _)

private theorem nonempty_iso_of_components {A B : Sets.{u} _⦋0⦌}
    (e : components.obj (.mk A) ≅ components.obj (.mk B)) :
    Nonempty (HomotopyCategory.mk A ≅ HomotopyCategory.mk B) := by
  obtain ⟨f, hf⟩ := (bijective_components_map A B).2 e.hom
  obtain ⟨g, hg⟩ := (bijective_components_map B A).2 e.inv
  dsimp only at hf hg
  exact ⟨⟨f, g, (bijective_components_map A A).1 (by
      dsimp only
      rw [Functor.map_comp, hf, hg, e.hom_inv_id, CategoryTheory.Functor.map_id]),
    (bijective_components_map B B).1 (by
      dsimp only
      rw [Functor.map_comp, hf, hg, e.inv_hom_id, CategoryTheory.Functor.map_id])⟩⟩

private abbrev finiteObject (n : FiniteSets.{u}) : Sets.{u} _⦋0⦌ :=
  printedIndYonedaVertex Cardinal.isRegular_aleph0.{u} (nerveVertex n)

private theorem nonempty_componentsFiniteObjectIso (n : FiniteSets.{u}) :
    Nonempty (components.obj (.mk (finiteObject n)) ≅ yoneda.obj n) :=
  (congrArg (fun F ↦ Nonempty ((presheafπ₀ FiniteSets.{u}).obj (.mk F) ≅ yoneda.obj n))
    (printedIndYonedaVertex_ι Cardinal.isRegular_aleph0.{u} (nerveVertex n))).mpr
    (nonempty_presheafπ₀_printedYonedaVertex_iso n)

private def restrictedYonedaIso (n : FiniteSets.{u}) :
    setPresheaf.obj (ULift.{u} (Fin n.len)) ≅ yoneda.obj n :=
  (NatIso.ofComponents (fun k ↦ ((Functor.FullyFaithful.ofFullyFaithful
    (FintypeCat.Skeleton.incl.{u} ⋙ FintypeCat.incl.{u})).homEquiv (X := k.unop) (Y := n)).toIso)
    fun f ↦ by ext; rfl).symm

/-- A set is a compact object of `Ind(N(Fin))` if and only if it is finite. -/
theorem isKappaCompactObject_setObject_iff (X : Type u) :
    IsKappaCompactObject.{u + 1, u, u} Cardinal.aleph0.{u} (setObject X) ↔ Finite X := by
  constructor
  · intro hX
    obtain ⟨b, ⟨r⟩⟩ := exists_retract_of_compact_generator
      (f := printedIndYoneda _ Cardinal.isRegular_aleph0.{u})
      (exists_colimitDiagram_printedIndYoneda Cardinal.isRegular_aleph0.{u}) hX
    obtain ⟨n, hn⟩ : ∃ n : FiniteSets.{u}, nerveVertex n = b.down :=
      ⟨nerveEquiv b.down, nerveEquiv.symm_apply_apply b.down⟩
    have hb : (printedIndYoneda (nerve FiniteSets.{u}) Cardinal.isRegular_aleph0.{u}).app
        (op ⦋0⦌) b = finiteObject n :=
      congrArg (fun z ↦ (printedIndYoneda (nerve FiniteSets.{u}) Cardinal.isRegular_aleph0.{u}).app
        (op ⦋0⦌) (ULift.up z)) hn.symm
    rw [hb] at r
    obtain ⟨e⟩ := nonempty_componentsFiniteObjectIso n
    let one : FiniteSets.{u}ᵒᵖ := op (FintypeCat.Skeleton.mk 1)
    let R : Retract ((setPresheaf.obj X).obj one) ((yoneda.obj n).obj one) :=
      (((Retract.ofIso (componentsSetObjectIso X).symm).trans (r.map components)).trans
        (Retract.ofIso e)).map ((evaluation _ (Type u)).obj one)
    have : Finite ((yoneda.obj n).obj one) :=
      inferInstanceAs (Finite (ULift.{u} (Fin 1) → ULift.{u} (Fin n.len)))
    let c : X → (setPresheaf.obj X).obj one := fun x ↦ TypeCat.ofHom fun _ ↦ x
    refine Finite.of_injective (fun x ↦ R.i (c x)) fun x y h ↦ ?_
    have h' : c x = c y := by
      have := congrArg R.r h
      simpa only [← ConcreteCategory.comp_apply, R.retract, ConcreteCategory.id_apply] using this
    exact ConcreteCategory.congr_hom h' (⟨0⟩ : ULift.{u} (Fin 1))
  · intro hX
    obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin X
    let n : FiniteSets.{u} := FintypeCat.Skeleton.mk m
    obtain ⟨i⟩ := nonempty_componentsFiniteObjectIso n
    let t : X ≅ ULift.{u} (Fin m) := (e.trans Equiv.ulift.symm).toIso
    let j : setPresheaf.obj X ≅ yoneda.obj n :=
      setPresheaf.mapIso t ≪≫ restrictedYonedaIso n
    obtain ⟨k⟩ := nonempty_iso_of_components (i ≪≫ j.symm ≪≫ (componentsSetObjectIso X).symm)
    exact (isKappaCompactObject_printedIndYonedaVertex Cardinal.isRegular_aleph0.{u}
      (nerveVertex n)).of_iso k

/-! ### Pointed objects -/

private theorem const_app_zero {X Y : SSet.{u}} (y : Y _⦋0⦌) (w : X _⦋0⦌) :
    (SSet.const y : X ⟶ Y).app (op ⦋0⦌) w = y := by
  change Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y = y
  rw [SimplexCategory.const_eq_id, op_id, Y.map_id_apply]

private theorem simplicialJoinInl_joinStdIso00 :
    simplicialJoinInl (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
        (simplicialJoinStdIso.{u} 0 0).hom =
      stdSimplex.δ (1 : Fin 2) := by
  rw [simplicialJoinStdIso_inl 0 0]
  congr 1
  ext i
  fin_cases i
  rfl

private theorem simplicialJoinInr_joinStdIso00 :
    simplicialJoinInr (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
        (simplicialJoinStdIso.{u} 0 0).hom =
      stdSimplex.δ (0 : Fin 2) := by
  rw [simplicialJoinStdIso_inr 0 0]
  congr 1
  ext i
  fin_cases i
  rfl

/-- The diagram `Δ⁰ ⟶ Ind(N(Fin))` at the one-point set. -/
abbrev point : (Δ[0] : SSet.{u + 1}) ⟶ Sets.{u} := SSet.const (setObject PUnit)

/-- The quasicategory `Ind(N(Fin))_{∗/}` of pointed objects. -/
abbrev PointedSets : SSet.{u + 1} := simplicialUndercategory point.{u}

/-- An arrow `∗ ⟶ X` of `Ind(N(Fin))` inducing the map `∗ ↦ x`. -/
theorem exists_basePoint {X : Type u} (x : X) :
    ∃ e : Sets.{u}.Edge (setObject PUnit) (setObject X),
      (componentsSetObjectIso PUnit).inv ≫ components.map (HomotopyCategory.homMk e) ≫
        (componentsSetObjectIso X).hom = setPresheaf.map (TypeCat.ofHom fun _ ↦ x) := by
  obtain ⟨φ, hφ⟩ := (bijective_components_map (setObject PUnit) (setObject X)).2
    ((componentsSetObjectIso PUnit).hom ≫ setPresheaf.map (TypeCat.ofHom fun _ ↦ x) ≫
      (componentsSetObjectIso X).inv)
  obtain ⟨e, rfl⟩ := homMk_surjective φ
  exact ⟨e, by dsimp only at hφ; rw [hφ]; simp⟩

private def pointedSetMap {X : Type u} (x : X) : (Δ[0] : SSet.{u + 1}) ⟶ PointedSets.{u} :=
  (simplicialUndercategoryHomEquiv point.{u} Δ[0]).symm
    ⟨(simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm (exists_basePoint x).choose.edge, by
      rw [← Category.assoc, simplicialJoinInl_joinStdIso00]
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
      exact (exists_basePoint x).choose.src_eq⟩

/-- The pointed set `(X, x)` as an object of `Ind(N(Fin))_{∗/}`. -/
def pointedSet {X : Type u} (x : X) : PointedSets.{u} _⦋0⦌ :=
  SSet.yonedaEquiv (pointedSetMap x)

/-- The object underlying `(X, x)` is `X`. -/
theorem pointedSet_projection {X : Type u} (x : X) :
    (simplicialUndercategoryProjection point.{u}).app (op ⦋0⦌) (pointedSet x) = setObject X := by
  rw [pointedSet, ← SSet.yonedaEquiv_comp, simplicialUndercategoryProjection_homEquiv,
    pointedSetMap, Equiv.apply_symm_apply, ← Category.assoc, simplicialJoinInr_joinStdIso00,
    stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
  exact (exists_basePoint x).choose.tgt_eq

/-- Pointed objects of `Ind(N(Fin))` form an `ℵ₀`-accessible quasicategory. -/
theorem isKappaAccessibleQuasicategory_pointedSets :
    IsKappaAccessibleQuasicategory.{u + 1, u, u} PointedSets.{u} Cardinal.aleph0.{u} :=
  ((isKappaAccessibleQuasicategory_ind _ Cardinal.isRegular_aleph0).simplicialUndercategory
    (hasCardinalLT_of_finite _ _ le_rfl) _ fun k ↦ by
      rw [const_app_zero]
      exact (isKappaCompactObject_setObject_iff PUnit).2 inferInstance).1

/-- A pointed set is a compact object of `Ind(N(Fin))_{∗/}` if and only if it is finite. -/
theorem isKappaCompactObject_pointedSet_iff {X : Type u} (x : X) :
    IsKappaCompactObject.{u + 1, u, u} Cardinal.aleph0.{u} (pointedSet x) ↔ Finite X := by
  rw [← isKappaCompactObject_setObject_iff, ← pointedSet_projection x]
  exact ((isKappaAccessibleQuasicategory_ind _
    Cardinal.isRegular_aleph0).simplicialUndercategory (hasCardinalLT_of_finite _ _ le_rfl) _
      fun k ↦ by
        rw [const_app_zero]
        exact (isKappaCompactObject_setObject_iff PUnit).2 inferInstance).2 _

/-- The three-element pointed set is compact, and the pointed set `(ℕ, 0)` is not. -/
theorem compact_and_noncompact :
    IsKappaCompactObject.{1, 0, 0} Cardinal.aleph0.{0} (pointedSet (0 : Fin 3)) ∧
      ¬ IsKappaCompactObject.{1, 0, 0} Cardinal.aleph0.{0} (pointedSet (0 : ℕ)) :=
  ⟨(isKappaCompactObject_pointedSet_iff _).2 inferInstance,
    fun h ↦ not_finite_iff_infinite.2 inferInstance ((isKappaCompactObject_pointedSet_iff _).1 h)⟩

/-- Pointed objects of `Ind(N(Fin))` form an accessible quasicategory, by Corollary 5.4.5.16. -/
theorem isAccessibleQuasicategory_pointedSets :
    IsAccessibleQuasicategory.{u, u + 1} PointedSets.{u} := by
  have : FunctorToTypes.Small.{u} (Δ[0] : SSet.{u + 1}) := fun _ ↦
    small_of_injective (f := SSet.stdSimplex.objEquiv) SSet.stdSimplex.objEquiv.injective
  have h := isKappaAccessibleQuasicategory_ind (nerve FiniteSets.{u})
    Cardinal.isRegular_aleph0.{u}
  exact IsAccessibleQuasicategory.simplicialUndercategory
    ⟨locallySmall_of_isKappaAccessible h, _, h⟩ _

end

end HigherToposTheory.Examples.UndercategoryAccessibility
