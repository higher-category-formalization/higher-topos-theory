module

public import HigherToposTheory.Chapter5.KappaCompactLeftFibrations
public import HigherToposTheory.Chapter6.SlicePresentability
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter5.CompactObjectRetracts
import HigherToposTheory.Chapter5.IndAmbientCones
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactLimitStability
import all HigherToposTheory.Chapter5.LocallySmallQuasicategories
import all HigherToposTheory.Chapter5.SmallIdempotentCompletion
import all HigherToposTheory.Chapter6.CompactSubobjectStability.SubobjectBoundedness

/-!
# Compact objects of an accessible ∞-category form an essentially small ∞-category

[HTT Remark 5.4.2.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=444)
(April 9, 2017, printed p. 426). Let `C` be an accessible ∞-category and `κ` a regular cardinal.
Then the full subcategory `C^κ` of `κ`-compact objects is essentially small.

* `isEssentiallySmallQuasicategory_iff_small_isomorphismClasses`: a quasicategory is essentially
  small if and only if it is locally small and its equivalence classes of objects form a small set.
* `IsEssentiallySmallQuasicategory.fullSubcategory_mono`: for properties `P ≤ Q` of objects, if the
  full subcategory on `Q` is essentially small, so is the full subcategory on `P`.
* `isEssentiallySmallQuasicategory_iff_exists_smallModel`: a quasicategory is essentially small if
  and only if it receives a categorical equivalence from a quasicategory of the small universe.
* `isEssentiallySmallQuasicategory_kappaCompactObjects_of_le`: the remark for a locally small `C`
  in any universe that is `τ`-accessible for some `τ ≥ κ`.
* `IsAccessibleQuasicategory.isEssentiallySmallQuasicategory_kappaCompactObjects`: the remark.

## Proof

As in the book, `κ` may be enlarged, because `C^κ` is contained in `C^τ` for `κ ≤ τ`. By HTT
Proposition 5.4.2.9 there is `τ ≥ κ` such that `C` is `τ`-accessible. In that case each
`τ`-compact object is a retract of one of the small set of generators, so it is determined up to
equivalence by a generator `b` and an idempotent of `b` in the homotopy category.
-/

public section

open CategoryTheory MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories hiding rightMappingSpace rightMappingSpaceMap
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

/-! ### Essential smallness and equivalence classes of objects -/

/-- A quasicategory is essentially small if and only if it is locally small and its equivalence
classes of objects form a small set. -/
theorem isEssentiallySmallQuasicategory_iff_small_isomorphismClasses {C : SSet.{v}}
    [C.Quasicategory] :
    IsEssentiallySmallQuasicategory.{u} C ↔
      Small.{u} ((hoFunctor ⋙ isomorphismClasses).obj C) ∧ IsLocallySmallQuasicategory.{u} C := by
  refine ⟨fun h ↦ ⟨?_, essentiallySmall_rightMappingSpace h⟩,
    fun h ↦ essentiallySmall_of_smallClasses h.1 h.2⟩
  obtain ⟨D, hDs, hDq, f, hf⟩ := h
  have hEss := ((SimplicialMap.isGeometricEquivalence_iff f).1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hf)).2
  have : Small.{u} (D _⦋0⦌) := hDs (op ⦋0⦌)
  refine small_of_surjective (f := fun d : D _⦋0⦌ ↦
    Quotient.mk (isIsomorphicSetoid _) (HomotopyCategory.mk (f.app (op ⦋0⦌) d))) ?_
  apply Quotient.ind
  intro y
  obtain ⟨z, ⟨i⟩⟩ := hEss.mem_essImage y
  obtain ⟨d, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective z
  exact ⟨d, Quotient.sound ⟨i⟩⟩

/-- A quasicategory is essentially small if and only if it receives a categorical equivalence from
a quasicategory of the small universe. -/
theorem isEssentiallySmallQuasicategory_iff_exists_smallModel {C : SSet.{max u v}} :
    IsEssentiallySmallQuasicategory.{u} C ↔
      ∃ (D : SSet.{u}) (_ : D.Quasicategory) (f : (SSet.uliftFunctor.{v, u}).obj D ⟶ C),
        categoricalEquivalences f := by
  constructor
  · rintro ⟨D, hDs, hDq, f, hf⟩
    let e := IndAmbient.shrinkLiftIso.{u, v} D
    exact ⟨FunctorToTypes.shrink.{u} D, (quasicategory_ulift_iff _).1 (quasicategory_of_iso e),
      e.hom ≫ f, categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _) hf⟩
  · rintro ⟨D, hD, f, hf⟩
    exact ⟨_, fun _ ↦ small_of_injective (f := ULift.down) ULift.down_injective,
      (quasicategory_ulift_iff D).2 hD, f, hf⟩

/-- The equivalence classes of the objects of `C` with the property `P`. -/
private def objectClasses (C : SSet.{v}) (P : ObjectProperty C.HomotopyCategory) :
    Set (Quotient (isIsomorphicSetoid C.HomotopyCategory)) :=
  {z | ∃ x, P x ∧ Quotient.mk _ x = z}

private theorem small_objectClasses_of_essentiallySmall {C : SSet.{v}} [C.Quasicategory]
    {P : ObjectProperty C.HomotopyCategory}
    (h : IsEssentiallySmallQuasicategory.{u} (fullSubcategory C P).toSSet) :
    Small.{u} (objectClasses C P) := by
  let : (fullSubcategory C P).toSSet.Quasicategory := fullSubcategory_quasicategory P
  have := (isEssentiallySmallQuasicategory_iff_small_isomorphismClasses.1 h).1
  let F := mapHomotopyCategory (fullSubcategory C P).ι
  let q : Quotient (isIsomorphicSetoid (fullSubcategory C P).toSSet.HomotopyCategory) →
      Quotient (isIsomorphicSetoid C.HomotopyCategory) :=
    Quotient.map F.obj fun _ _ ⟨i⟩ ↦ ⟨F.mapIso i⟩
  have : Small.{u} (Set.range q) := small_range (α := (hoFunctor ⋙ isomorphismClasses).obj _) q
  refine small_subset (s := Set.range q) ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective x
  exact ⟨Quotient.mk _ (HomotopyCategory.mk ⟨x, (mem_fullSubcategory_obj_zero P x).2 hx⟩), rfl⟩

private theorem essentiallySmall_of_small_objectClasses {C : SSet.{v}} [C.Quasicategory]
    {P : ObjectProperty C.HomotopyCategory}
    (hC : ∀ x y : C _⦋0⦌, P (HomotopyCategory.mk x) → P (HomotopyCategory.mk y) →
      IsEssentiallySmallSpace.{u} (rightMappingSpace x y))
    (h : Small.{u} (objectClasses C P)) :
    IsEssentiallySmallQuasicategory.{u} (fullSubcategory C P).toSSet := by
  let : (fullSubcategory C P).toSSet.Quasicategory := fullSubcategory_quasicategory P
  let F := mapHomotopyCategory (fullSubcategory C P).ι
  obtain ⟨ff⟩ := (isFullyFaithful_fullSubcategory_ι P).ordinary
  have hF (z : (fullSubcategory C P).toSSet.HomotopyCategory) : P (F.obj z) := by
    obtain ⟨z, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective z
    exact (mem_fullSubcategory_obj_zero P z.val).1 z.property
  refine isEssentiallySmallQuasicategory_iff_small_isomorphismClasses.2 ⟨?_, fun x y ↦ ?_⟩
  · let q : (hoFunctor ⋙ isomorphismClasses).obj (fullSubcategory C P).toSSet →
        objectClasses C P := Quotient.lift
      (s := isIsomorphicSetoid (fullSubcategory C P).toSSet.HomotopyCategory)
      (fun z ↦ (⟨Quotient.mk _ (F.obj z), _, hF z, rfl⟩ : objectClasses C P))
      fun _ _ ⟨i⟩ ↦ Subtype.ext (Quotient.sound ⟨F.mapIso i⟩)
    refine small_of_injective (f := q) ?_
    refine Quotient.ind fun a ↦ Quotient.ind fun b hab ↦ ?_
    obtain ⟨i⟩ := Quotient.exact (congrArg Subtype.val hab)
    exact Quotient.sound ⟨ff.preimageIso i⟩
  · have := isIso_bookRightMap_full P x y
    exact essentiallySmallSpace_iso
      (asIso (rightMappingSpaceMap (fullSubcategory C P).ι x y)).symm (hC x.val y.val
        ((mem_fullSubcategory_obj_zero P _).1 x.property)
        ((mem_fullSubcategory_obj_zero P _).1 y.property))

/-- If the full subcategory of `C` on the objects with the property `Q` is essentially small, then
so is the full subcategory on the objects with a stronger property `P`. -/
theorem IsEssentiallySmallQuasicategory.fullSubcategory_mono {C : SSet.{v}} [C.Quasicategory]
    {P Q : ObjectProperty C.HomotopyCategory} (hPQ : P ≤ Q)
    (hQ : IsEssentiallySmallQuasicategory.{u} (fullSubcategory C Q).toSSet) :
    IsEssentiallySmallQuasicategory.{u} (fullSubcategory C P).toSSet := by
  let : (fullSubcategory C Q).toSSet.Quasicategory := fullSubcategory_quasicategory Q
  have := small_objectClasses_of_essentiallySmall hQ
  refine essentiallySmall_of_small_objectClasses (fun x y hx hy ↦ ?_)
    (small_subset (s := objectClasses C Q) ?_)
  · let x' : (fullSubcategory C Q).toSSet _⦋0⦌ :=
      ⟨x, (mem_fullSubcategory_obj_zero Q x).2 (hPQ _ hx)⟩
    let y' : (fullSubcategory C Q).toSSet _⦋0⦌ :=
      ⟨y, (mem_fullSubcategory_obj_zero Q y).2 (hPQ _ hy)⟩
    exact essentiallySmallSpace_iso (@asIso _ _ _ _
      (rightMappingSpaceMap (fullSubcategory C Q).ι x' y') (isIso_bookRightMap_full Q x' y'))
      (essentiallySmall_rightMappingSpace hQ x' y')
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hPQ x hx, rfl⟩

/-! ### Compact objects -/

/-- If `x` is `κ`-compact and equivalent to the apex of a small `κ`-filtered colimit cone, then `x`
is a retract of an object of the diagram. -/
private theorem exists_retract_of_filteredColimit {C K : SSet.{v}} [C.Quasicategory]
    [FunctorToTypes.Small.{u} K] {κ : Cardinal.{w}} (hK : IsKappaFiltered K κ)
    (c : simplicialRightCone K ⟶ C) (hc : IsColimitDiagram c) {x : C _⦋0⦌}
    (hx : IsKappaCompactObject.{v, w, u} κ x)
    (i : HomotopyCategory.mk (c.app (op ⦋0⦌) (simplicialRightConeVertex K)) ≅
      HomotopyCategory.mk x) :
    ∃ k : K _⦋0⦌, Nonempty (Retract (HomotopyCategory.mk x)
      (HomotopyCategory.mk ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k))) := by
  have hy : simplicialRightConePoint.app K ≫ c =
      SSet.const (c.app (op ⦋0⦌) (simplicialRightConeVertex K)) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp]
    rfl
  obtain ⟨g, hg⟩ : ∃ g : C.Edge x (c.app (op ⦋0⦌) (simplicialRightConeVertex K)),
      HomotopyCategory.homMk g = i.inv := exists_edge_of_homotopyCategory_hom i.inv
  obtain ⟨k, T, h₀, h₁⟩ := hx.exists_triangle_along_filteredConeLeg hK c hc hy g
  let leg := coneLegEdge c hy k
  have d₀ : C.δ (0 : Fin 3) (SSet.yonedaEquiv T) = leg.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, h₀]
    rfl
  have d₁ : C.δ (1 : Fin 3) (SSet.yonedaEquiv T) = g.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, h₁, Equiv.apply_symm_apply]
  let s : C.Edge x ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k) :=
    Edge.mk (C.δ (2 : Fin 3) (SSet.yonedaEquiv T))
      ((ConcreteCategory.congr_hom (C.δ_comp_δ_self (i := (1 : Fin 2)))
        (SSet.yonedaEquiv T)).symm.trans ((congrArg (C.δ 1) d₁).trans g.src_eq))
      ((ConcreteCategory.congr_hom (C.δ_comp_δ (i := (0 : Fin 2)) (j := 1) (by decide))
        (SSet.yonedaEquiv T)).trans ((congrArg (C.δ 1) d₀).trans leg.src_eq))
  have hs : HomotopyCategory.homMk s ≫ HomotopyCategory.homMk leg = i.inv :=
    (HomotopyCategory.homMk_comp_homMk
      (Edge.CompStruct.mk (SSet.yonedaEquiv T) rfl d₀ d₁)).trans hg
  exact ⟨k, ⟨{
    i := HomotopyCategory.homMk s
    r := HomotopyCategory.homMk leg ≫ i.hom
    retract := by rw [← Category.assoc, hs, i.inv_hom_id] }⟩⟩

private abbrev IsCompactClass (C : SSet.{v}) (κ : Cardinal.{w}) :
    ObjectProperty C.HomotopyCategory :=
  fun x ↦ IsKappaCompactObject.{v, w, u} κ (HomotopyCategory.objEquiv x)

/-- A `κ`-compact object of a `κ`-accessible quasicategory is determined up to equivalence by a
generator and an idempotent of this generator in the homotopy category. -/
private theorem small_compactClasses {C : SSet.{v}} {κ : Cardinal.{w}}
    (hC : IsKappaAccessibleQuasicategory.{v, w, u} C κ) :
    Small.{u} (objectClasses C (IsCompactClass.{u} C κ)) := by
  obtain ⟨hCol, B, hBq, hBs, f, hf, -, hGen⟩ := hC
  let : C.Quasicategory := hCol.quasicategory
  let F := mapHomotopyCategory f
  obtain ⟨ff⟩ := hf.ordinary
  have : Small.{u} (B _⦋0⦌) := hBs (op ⦋0⦌)
  have (b : B _⦋0⦌) : Small.{u} (HomotopyCategory.mk b ⟶ HomotopyCategory.mk b) :=
    small_hom_of_degreewiseSmall hBs _ _
  let I := Σ b : B _⦋0⦌, (HomotopyCategory.mk b ⟶ HomotopyCategory.mk b)
  let J := {p : I // ∃ (x : C.HomotopyCategory) (r : Retract x (F.obj (HomotopyCategory.mk p.1))),
    r.r ≫ r.i = F.map p.2}
  let q : J → Quotient (isIsomorphicSetoid C.HomotopyCategory) :=
    fun p ↦ Quotient.mk _ p.property.choose
  have : Small.{u} (Set.range q) := small_range q
  refine small_subset (s := Set.range q) ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective x
  obtain ⟨K, hKs, hK, d, c, hcd, hc, ⟨i⟩⟩ := hGen x
  obtain ⟨k, ⟨r⟩⟩ := exists_retract_of_filteredColimit hK c hc hx i
  rw [hcd] at r
  change Retract (HomotopyCategory.mk x) (F.obj (HomotopyCategory.mk (d.app (op ⦋0⦌) k))) at r
  let p : J := ⟨⟨d.app (op ⦋0⦌) k, ff.preimage (r.r ≫ r.i)⟩, _, r, (ff.map_preimage _).symm⟩
  obtain ⟨s, hs⟩ := p.property.choose_spec
  exact ⟨p, Quotient.sound ⟨sameIdempotentIso s r (hs.trans (ff.map_preimage _))⟩⟩

/-- **HTT Remark 5.4.2.11** in any universe, for a locally small `C` that is `τ`-accessible for
some `τ ≥ κ`: the full subcategory of `κ`-compact objects is essentially small. For `κ = τ` this is
the smallness statement in HTT Proposition 5.4.2.2(2). -/
theorem isEssentiallySmallQuasicategory_kappaCompactObjects_of_le {C : SSet.{v}}
    {κ τ : Cardinal.{w}} (hLoc : IsLocallySmallQuasicategory.{u} C)
    (hC : IsKappaAccessibleQuasicategory.{v, w, u} C τ) (hκτ : κ ≤ τ) :
    IsEssentiallySmallQuasicategory.{u} (kappaCompactObjects.{v, w, u} C κ).toSSet := by
  let : C.Quasicategory := hC.1.quasicategory
  exact .fullSubcategory_mono (Q := IsCompactClass.{u} C τ)
    (fun _ hx ↦ hx.of_le hC.1.isRegular hκτ)
    (essentiallySmall_of_small_objectClasses (fun x y _ _ ↦ hLoc x y) (small_compactClasses hC))

/-- **HTT Remark 5.4.2.11.** Let `C` be an accessible quasicategory and let `κ` be a regular
cardinal. Then the full subcategory `C^κ` of `κ`-compact objects is essentially small. Regularity
of `κ` is not assumed, because it is part of `κ`-compactness: for a singular `κ` there are no
`κ`-compact objects. -/
theorem IsAccessibleQuasicategory.isEssentiallySmallQuasicategory_kappaCompactObjects
    {C : SSet.{u + 1}} (hC : IsAccessibleQuasicategory.{u} C) (κ : Cardinal.{u}) :
    IsEssentiallySmallQuasicategory.{u} (kappaCompactObjects.{u + 1, u, u} C κ).toSSet := by
  obtain ⟨hLoc, ρ, hρ⟩ := hC
  let μ : Cardinal.{u} := max Cardinal.aleph0 (max ρ κ)
  have hμ : Cardinal.aleph0 ≤ μ := le_max_left _ _
  have hτ : (Order.succ ((2 : Cardinal.{u}) ^ μ)).IsRegular :=
    Cardinal.isRegular_succ (hμ.trans (Cardinal.cantor μ).le)
  exact isEssentiallySmallQuasicategory_kappaCompactObjects_of_le hLoc
    (hρ.of_hasSharpCardinalBound hτ
      (hasSharpCardinalBound_succ_two_pow ((le_max_left _ _).trans (le_max_right _ _)) hμ))
    (((le_max_right _ _).trans (le_max_right _ _)).trans
      ((Cardinal.cantor μ).le.trans (Order.le_succ _)))

/-- **HTT Remark 5.4.2.11**, with a small model: if `C` is accessible, there are a quasicategory `D`
of the small universe and a categorical equivalence from `D` to the full subcategory `C^κ` of
`κ`-compact objects. -/
theorem IsAccessibleQuasicategory.exists_smallModel_kappaCompactObjects
    {C : SSet.{u + 1}} (hC : IsAccessibleQuasicategory.{u} C) (κ : Cardinal.{u}) :
    ∃ (D : SSet.{u}) (_ : D.Quasicategory)
      (f : (SSet.uliftFunctor.{u + 1, u}).obj D ⟶ (kappaCompactObjects.{u + 1, u, u} C κ).toSSet),
      categoricalEquivalences f :=
  isEssentiallySmallQuasicategory_iff_exists_smallModel.1
    (hC.isEssentiallySmallQuasicategory_kappaCompactObjects κ)

end

end HigherToposTheory
