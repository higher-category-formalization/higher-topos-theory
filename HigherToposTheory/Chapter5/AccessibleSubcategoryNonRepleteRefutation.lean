module

public import HigherToposTheory.Chapter5.AccessibleSubcategoryIntersections
public import HigherToposTheory.Chapter5.LiteralAccessibleProducts
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter2.UndercategoryLeftFibration
import HigherToposTheory.Chapter4.InitialObjectDuality
import HigherToposTheory.Chapter4.OrdinaryNerveCocones
import HigherToposTheory.Chapter5.AccessibleQuasicategoryComparison
import HigherToposTheory.Chapter5.Filtered
import HigherToposTheory.Chapter6.OrdinaryNerveFunctors
import HigherToposTheory.Chapter6.PresentableOrdinaryCategories
import HigherToposTheory.Chapter6.ZeroToposClassification
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.CategoryTheory.Presentable.Type
import Mathlib.Order.Cofinal
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Ordinal.FixedPoint

/-!
# Refutation of literal HTT Proposition 5.4.7.10 without repleteness (Hub #3700)

This module formalizes a Lean counterexample refuting the literal printed statement of
[HTT Proposition 5.4.7.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=470)
(April 9, 2017, printed p. 452) without repleteness (Hub #3700).

The corrected replete form of HTT Proposition 5.4.7.10 is proved unconditionally in
`HigherToposTheory/Chapter5/AccessibleIntersections.lean` (`isIndAccessibleSubcategory_iInter`,
`isAccessibleFullSubcategory_iInter`).

## Main statements

* `NonRepleteIntersectionCounterexample.DuplicatedSet`: a category equivalent to `Type u` with
  two isomorphic copies `⟨X, true⟩` and `⟨X, false⟩` of every set `X : Type u`.
* `NonRepleteIntersectionCounterexample.nonRepleteFamily`: two non-replete accessible
  subcategories of `nerve DuplicatedSet.{u}` (each equivalent to `nerve (Type u)`).
* `NonRepleteIntersectionCounterexample.not_isIndAccessibleSubcategory_nonRepleteFamily_iInter`:
  the intersection omits all subsingletons and is not an accessible subcategory of
  `nerve DuplicatedSet.{u}` (the intersection is not accessible as a subcategory).
* `exists_nonReplete_isIndAccessibleSubcategory_not_iInter`: universe-polymorphic refutation of
  the literal printed statement of HTT Proposition 5.4.7.10 without repleteness.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open scoped Cardinal Simplicial

universe u

namespace HigherToposTheory

noncomputable section

namespace NonRepleteIntersectionCounterexample

/-- Category equivalent to `Type u` with two isomorphic copies `⟨X, true⟩` and `⟨X, false⟩`
of every `u`-small set `X : Type u`, with morphisms lifted to `Type (u + 1)` so that
`DuplicatedSet.{u}` is a `SmallCategory.{u + 1}`. -/
structure DuplicatedSet : Type (u + 1) where
  carrier : Type u
  tag : Bool

instance : SmallCategory.{u + 1} DuplicatedSet.{u} where
  Hom A B := ULift.{u + 1} (A.carrier → B.carrier)
  id _ := ULift.up id
  comp f g := ULift.up (g.down ∘ f.down)
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Forget the tag `Bool` to land in `AsSmall.{u + 1} (Type u)`. -/
def forgetToAsSmall : DuplicatedSet.{u} ⥤ AsSmall.{u + 1} (Type u) where
  obj A := AsSmall.up.obj A.carrier
  map f := AsSmall.up.map (TypeCat.ofHom f.down)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Embed `AsSmall.{u + 1} (Type u)` into `DuplicatedSet.{u}` at a fixed tag `b : Bool`. -/
def tagInclusion (b : Bool) : AsSmall.{u + 1} (Type u) ⥤ DuplicatedSet.{u} where
  obj X := ⟨AsSmall.down.obj X, b⟩
  map f := ULift.up (AsSmall.down.map f)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `DuplicatedSet.{u}` is equivalent to `AsSmall.{u + 1} (Type u)` via `forgetToAsSmall` and
`tagInclusion b`. -/
def duplicatedSetEquivAsSmall (b : Bool) :
    DuplicatedSet.{u} ≌ AsSmall.{u + 1} (Type u) where
  functor := forgetToAsSmall
  inverse := tagInclusion b
  unitIso := NatIso.ofComponents
    (fun A ↦
      { hom := ULift.up id
        inv := ULift.up id
        hom_inv_id := rfl
        inv_hom_id := rfl })
    (fun _ ↦ by
      apply ULift.ext
      rfl)
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by
    simp [forgetToAsSmall, tagInclusion]
    rfl)
  functor_unitIso_comp _ := by
    simp [forgetToAsSmall, tagInclusion]
    rfl

/-- The canonical functor identifying the homotopy category of `nerve DuplicatedSet.{u}` with
`DuplicatedSet.{u}`. -/
abbrev objOfHomotopy : (nerve DuplicatedSet.{u}).HomotopyCategory ⥤ DuplicatedSet.{u} :=
  Truncated.HomotopyCategory.descOfTruncation
    (𝟙 ((truncation 2).obj (nerve DuplicatedSet.{u})))

/-- Two non-replete object properties on `nerve DuplicatedSet.{u}`:
- `true`: keeps every `⟨X, true⟩`;
- `false`: keeps every `⟨X, false⟩`, and also keeps `⟨X, true⟩` when `¬ Subsingleton X`.
Their intersection keeps only `⟨X, true⟩` with `¬ Subsingleton X`. -/
@[expose] def nonRepleteFamily (b : Bool) :
    ObjectProperty (nerve DuplicatedSet.{u}).HomotopyCategory :=
  match b with
  | true => fun x ↦ (objOfHomotopy.obj x).tag = true
  | false => fun x ↦ (objOfHomotopy.obj x).tag = false ∨ ¬ Subsingleton (objOfHomotopy.obj x).carrier

private def nerveAsSmallTypeIso :
    (nerve (AsSmall.{u + 1} (Type u)) : SSet.{u + 1}) ≅ nerve (Type u) where
  hom := { app _ := TypeCat.ofHom fun x ↦ (x ⋙ AsSmall.down : ComposableArrows _ _) }
  inv := { app _ := TypeCat.ofHom fun x ↦ (x ⋙ AsSmall.up : ComposableArrows _ _) }

/-- `nerve DuplicatedSet.{u}` is literally accessible (`IsIndAccessible.{u}`). -/
theorem isIndAccessible_nerve_duplicatedSet :
    IsIndAccessible.{u} (nerve DuplicatedSet.{u}) := by
  have : Fact Cardinal.aleph0.{u}.IsRegular := ⟨Cardinal.isRegular_aleph0⟩
  have hType : IsIndAccessible.{u} (nerve (Type u)) :=
    ⟨Cardinal.aleph0.{u},
      (isIndKappaAccessible_and_admitsSmallColimits_nerve_largeCategory_iff.2 inferInstance).1⟩
  have hAsSmall : IsIndAccessible.{u} (nerve (AsSmall.{u + 1} (Type u))) :=
    isIndAccessible_iff.2 ((isIndAccessible_iff.1 hType).of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso nerveAsSmallTypeIso.{u}.inv))
  have : (tagInclusion.{u} true).IsEquivalence :=
    (duplicatedSetEquivAsSmall.{u} true).isEquivalence_inverse
  exact isIndAccessible_iff.2 ((isIndAccessible_iff.1 hAsSmall).of_categoricalEquivalences
    (categoricalEquivalences_nerveMap (tagInclusion.{u} true)))

private def nonRepleteProp (b : Bool) : ObjectProperty DuplicatedSet.{u} :=
  match b with
  | true => fun A ↦ A.tag = true
  | false => fun A ↦ A.tag = false ∨ ¬ Subsingleton A.carrier

private theorem nonRepleteFamily_iff_nonRepleteProp (b : Bool)
    (x : (nerve DuplicatedSet.{u}) _⦋0⦌) :
    nonRepleteFamily.{u} b (HomotopyCategory.mk x) ↔ nonRepleteProp.{u} b (x.obj 0) := by
  cases b <;> rfl

private theorem nonRepleteProp_range_le (b : Bool) :
    SSet.Subcomplex.range (nerveMap (nonRepleteProp.{u} b).ι) ≤
      fullSubcategory (nerve DuplicatedSet.{u}) (nonRepleteFamily.{u} b) := by
  apply range_le_fullSubcategory_of_vertices
  intro x
  exact (nonRepleteFamily_iff_nonRepleteProp b _).2 (x.obj 0).2

private def nonRepleteSubIso (b : Bool) :
    nerve (nonRepleteProp.{u} b).FullSubcategory ≅
      (fullSubcategory (nerve DuplicatedSet.{u}) (nonRepleteFamily.{u} b) : SSet.{u + 1}) where
  hom := Subcomplex.lift (nerveMap (nonRepleteProp.{u} b).ι) (nonRepleteProp_range_le b)
  inv :=
    { app := fun ⟨d⟩ ↦ d.rec fun n ↦ TypeCat.ofHom fun x ↦
        { obj := fun i ↦ ⟨x.1.obj i,
            (nonRepleteFamily_iff_nonRepleteProp b _).1
              (x.2 (SimplexCategory.const ⦋0⦌ ⦋n⦌ i))⟩
          map := fun g ↦ ⟨x.1.map g⟩
          map_id := fun i ↦ by ext; exact x.1.map_id i
          map_comp := fun g h ↦ by ext; exact x.1.map_comp g h }
      naturality := by
        rintro ⟨d₁⟩ ⟨d₂⟩ f
        induction d₁ using SimplexCategory.rec with | _ n₁ =>
        induction d₂ using SimplexCategory.rec with | _ n₂ =>
        apply ConcreteCategory.hom_ext
        intro x
        exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ by simp; rfl) }
  hom_inv_id := by
    apply SSet.hom_ext
    rintro ⟨d⟩
    induction d using SimplexCategory.rec with | _ n =>
    apply ConcreteCategory.hom_ext
    intro x
    exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ by simp; rfl)
  inv_hom_id := by
    apply SSet.hom_ext
    rintro ⟨d⟩
    induction d using SimplexCategory.rec with | _ n =>
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ by simp; rfl)

private def nonRepleteSubEquiv (b : Bool) :
    (nonRepleteProp.{u} b).FullSubcategory ≌ DuplicatedSet.{u} where
  functor := (nonRepleteProp.{u} b).ι
  inverse :=
    { obj := fun A ↦ ⟨⟨A.carrier, b⟩, by cases b <;> simp [nonRepleteProp]⟩
      map := fun f ↦ ⟨ULift.up f.down⟩
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  unitIso := NatIso.ofComponents
    (fun _ ↦
      { hom := ⟨ULift.up id⟩
        inv := ⟨ULift.up id⟩
        hom_inv_id := rfl
        inv_hom_id := rfl })
    (fun _ ↦ by ext; rfl)
  counitIso := NatIso.ofComponents
    (fun _ ↦
      { hom := ULift.up id
        inv := ULift.up id
        hom_inv_id := rfl
        inv_hom_id := rfl })
    (fun _ ↦ by apply ULift.ext; rfl)
  functor_unitIso_comp _ := by apply ULift.ext; rfl

private theorem isCategoricalEquivalence_nonRepleteFamily_ι (b : Bool) :
    SSet.categoricalEquivalences
      (fullSubcategory (nerve DuplicatedSet.{u}) (nonRepleteFamily.{u} b)).ι := by
  have hNerveEq : SSet.categoricalEquivalences (nerveMap (nonRepleteSubEquiv.{u} b).functor) := by
    have : (nonRepleteSubEquiv.{u} b).functor.IsEquivalence :=
      (nonRepleteSubEquiv.{u} b).isEquivalence_functor
    exact categoricalEquivalences_nerveMap (nonRepleteSubEquiv.{u} b).functor
  have hComp : (nonRepleteSubIso.{u} b).hom ≫
      (fullSubcategory (nerve DuplicatedSet.{u}) (nonRepleteFamily.{u} b)).ι =
      nerveMap (nonRepleteSubEquiv.{u} b).functor :=
    Subcomplex.lift_ι (nerveMap (nonRepleteProp.{u} b).ι) (nonRepleteProp_range_le b)
  exact SSet.categoricalEquivalences.of_precomp _ _
    (SSet.categoricalEquivalences.of_isIso (nonRepleteSubIso.{u} b).hom) (hComp ▸ hNerveEq)

/-- Both members `nonRepleteFamily true` and `nonRepleteFamily false` are literally accessible
subcategories of `nerve DuplicatedSet.{u}` (in fact their inclusions are categorical
equivalences). -/
theorem isIndAccessibleSubcategory_nonRepleteFamily (b : Bool) :
    IsIndAccessibleSubcategory.{u} (nerve DuplicatedSet.{u}) (nonRepleteFamily.{u} b) := by
  let P := nonRepleteFamily.{u} b
  let : (fullSubcategory (nerve DuplicatedSet.{u}) P : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory P
  have hEq := isCategoricalEquivalence_nonRepleteFamily_ι.{u} b
  have hInd : IsIndAccessible.{u} (fullSubcategory (nerve DuplicatedSet.{u}) P : SSet.{u + 1}) := by
    have hAccD : IsAccessibleQuasicategory.{u, u + 1} (nerve DuplicatedSet.{u}) :=
      isIndAccessible_iff.1 isIndAccessible_nerve_duplicatedSet
    obtain ⟨g, hg, -⟩ := categoricalEquivalences.exists_inverse_adjunctions hEq
    exact isIndAccessible_iff.2 (hAccD.of_categoricalEquivalences hg)
  exact ⟨hInd, AccessibleFunctorsDefinition.IsAccessibleFunctor.of_categoricalEquivalences hEq
    (AccessibleFunctorsDefinition.isAccessible_iff_isIndAccessible.2 hInd)⟩

/-! #### The `κ`-filtered collapsing diagram whose colimit is a singleton -/

private def tailDiagram (κ : Cardinal.{u}) :
    ULift.{u + 1} κ.ord.ToType ⥤ DuplicatedSet.{u} where
  obj i := ⟨Option {x : κ.ord.ToType // i.down ≤ x}, true⟩
  map {i j} _ := ULift.up fun z ↦
    match z with
    | none => none
    | some ⟨x, _⟩ => if h : j.down ≤ x then some ⟨x, h⟩ else none
  map_id i := by
    apply ULift.ext
    funext z
    cases z with
    | none => rfl
    | some x =>
      change (if h : i.down ≤ x.1 then some ⟨x.1, h⟩ else none) = some x
      simp [x.2]
  map_comp {i j k} _ g := by
    have hjk : j.down ≤ k.down := leOfHom (X := ULift.{u + 1} κ.ord.ToType) g
    apply ULift.ext
    funext z
    cases z with
    | none => rfl
    | some x =>
      dsimp only [CategoryStruct.comp, Function.comp_apply]
      by_cases hkx : k.down ≤ x.1
      · have hjx : j.down ≤ x.1 := hjk.trans hkx
        simp [hjx, hkx]
      · by_cases hjx : j.down ≤ x.1
        · simp [hjx, hkx]
        · simp [hjx, hkx]

private theorem tailDiagram_range_le (κ : Cardinal.{u}) :
    SSet.Subcomplex.range (nerveMap (tailDiagram κ)) ≤
      fullSubcategory (nerve DuplicatedSet.{u}) (fun x ↦ ∀ b, nonRepleteFamily.{u} b x) := by
  apply range_le_fullSubcategory_of_vertices
  intro v b
  cases b with
  | true => exact rfl
  | false =>
    refine Or.inr fun hSub ↦ ?_
    have hEq : (none : Option {x : κ.ord.ToType // (v.obj 0).down ≤ x}) =
        some ⟨(v.obj 0).down, le_rfl⟩ :=
      hSub.elim _ _
    cases hEq

private theorem isKappaFiltered_nerve_ord {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    IsKappaFiltered (nerve (ULift.{u + 1} κ.ord.ToType)) κ := by
  refine (isKappaFiltered_nerve_iff hκ).2 fun S hS ↦ ?_
  have hImage : HasCardinalLT (ULift.down '' S : Set κ.ord.ToType) κ := by
    apply hS.of_surjective (fun j : S ↦ (⟨j.val.down, ⟨j.val, j.2, rfl⟩⟩ : ULift.down '' S))
    rintro ⟨_, j, hj, rfl⟩
    exact ⟨⟨j, hj⟩, rfl⟩
  have hBound : ∃ k : κ.ord.ToType, ∀ l ∈ (ULift.down '' S : Set κ.ord.ToType), l ≤ k := by
    by_contra! h
    have hc : _root_.IsCofinal (ULift.down '' S : Set κ.ord.ToType) :=
      fun k ↦ let ⟨l, hl, hkl⟩ := h k; ⟨l, hl, hkl.le⟩
    have hcof := Order.cof_le hc
    rw [Ordinal.cof_toType, hκ.cof_ord] at hcof
    exact ((hasCardinalLT_iff_cardinal_mk_lt _ _).1 hImage).not_ge hcof
  obtain ⟨k, hk⟩ := hBound
  exact ⟨ULift.up k, fun j hj ↦ hk j.down ⟨j, hj, rfl⟩⟩

private def tailColimitCocone (κ : Cardinal.{u}) : Cocone (tailDiagram κ) where
  pt := ⟨PUnit.{u + 1}, true⟩
  ι :=
    { app _ := ULift.up fun _ ↦ PUnit.unit
      naturality _ _ _ := rfl }

private def tailColimitIsColimit {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    IsColimit (tailColimitCocone κ) := by
  have hNonempty : Nonempty κ.ord.ToType :=
    Cardinal.nonempty_ord_toType (ne_of_gt (Cardinal.aleph0_pos.trans_le hκ.aleph0_le))
  have hNoMax : NoMaxOrder κ.ord.ToType := Cardinal.noMaxOrder hκ.aleph0_le
  let i₀ : ULift.{u + 1} κ.ord.ToType := ULift.up (Classical.arbitrary κ.ord.ToType)
  refine
    { desc := fun s ↦ ULift.up fun _ ↦ (s.ι.app i₀).down none
      fac := fun s i ↦ ?_
      uniq := fun s m hm ↦ ?_ }
  · apply ULift.ext
    funext z
    change (s.ι.app i₀).down none = (s.ι.app i).down z
    have hNone (j : ULift.{u + 1} κ.ord.ToType) :
        (s.ι.app j).down none = (s.ι.app i₀).down none := by
      let m : ULift.{u + 1} κ.ord.ToType := ULift.up (max j.down i₀.down)
      have hjm : j ≤ m := le_max_left j.down i₀.down
      have hi₀m : i₀ ≤ m := le_max_right j.down i₀.down
      have h1 := congrFun (congrArg ULift.down (s.w (homOfLE hjm))) none
      have h2 := congrFun (congrArg ULift.down (s.w (homOfLE hi₀m))) none
      exact h1.symm.trans h2
    cases z with
    | none => exact (hNone i).symm
    | some x =>
      obtain ⟨k, hxk⟩ := hNoMax.exists_gt x.1
      let k' : ULift.{u + 1} κ.ord.ToType := ULift.up k
      have hik : i ≤ k' := x.2.trans hxk.le
      have hw := congrFun (congrArg ULift.down (s.w (homOfLE hik))) (some x)
      have hmap : ((tailDiagram κ).map (homOfLE hik)).down (some x) = none := by
        change (if h : k ≤ x.1 then some (⟨x.1, h⟩ : {y // k ≤ y}) else none) = none
        simp [hxk.not_ge]
      change (s.ι.app k').down (((tailDiagram κ).map (homOfLE hik)).down (some x)) =
        (s.ι.app i).down (some x) at hw
      rw [hmap] at hw
      exact (hNone k').symm.trans hw
  · apply ULift.ext
    funext u
    cases u
    have h0 := congrFun (congrArg ULift.down (hm i₀)) none
    exact h0

private theorem apex_iso_of_isColimitDiagram {K C : SSet.{u + 1}} [C.Quasicategory]
    {p : K ⟶ C} {f₁ f₂ : simplicialRightCone K ⟶ C}
    (hf₁ : simplicialRightConeDiagram.app K ≫ f₁ = p)
    (hf₂ : simplicialRightConeDiagram.app K ≫ f₂ = p)
    (hc₁ : IsColimitDiagram f₁) (hc₂ : IsColimitDiagram f₂) :
    Nonempty
      (HomotopyCategory.mk (f₁.app (op ⦋0⦌) (simplicialRightConeVertex K)) ≅
        HomotopyCategory.mk (f₂.app (op ⦋0⦌) (simplicialRightConeVertex K))) := by
  let : (simplicialUndercategory p).Quasicategory := quasicategory_simplicialUndercategory p
  let v₁ : (simplicialUndercategory p) _⦋0⦌ := (simplicialUndercategoryVertexEquiv p).symm ⟨f₁, hf₁⟩
  let v₂ : (simplicialUndercategory p) _⦋0⦌ := (simplicialUndercategoryVertexEquiv p).symm ⟨f₂, hf₂⟩
  have hv₁ : IsInfinityColimit p v₁ := by
    rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
    exact hc₁
  have hv₂ : IsInfinityColimit p v₂ := by
    rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
    exact hc₂
  obtain ⟨hi₁⟩ := ((SimplicialMap.isHInitial_iff_isInitial v₁).2 hv₁).isInitial_homotopyCategory
  obtain ⟨hi₂⟩ := ((SimplicialMap.isHInitial_iff_isInitial v₂).2 hv₂).isInitial_homotopyCategory
  have hProj (f : simplicialRightCone K ⟶ C) (hf : simplicialRightConeDiagram.app K ≫ f = p) :
      (simplicialUndercategoryProjection p).app (op ⦋0⦌)
        ((simplicialUndercategoryVertexEquiv p).symm ⟨f, hf⟩) =
        f.app (op ⦋0⦌) (simplicialRightConeVertex K) := by
    let v := (simplicialUndercategoryVertexEquiv p).symm ⟨f, hf⟩
    have hv : SSet.yonedaEquiv (SSet.yonedaEquiv.symm v ≫ simplicialUndercategoryProjection p) =
        (simplicialUndercategoryProjection p).app (op ⦋0⦌) v := by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [← hv, simplicialUndercategoryProjection_homEquiv]
    have hVal : (simplicialUndercategoryHomEquiv p Δ[0] (SSet.yonedaEquiv.symm v)).val = f := by
      rw [← simplicialUndercategoryVertexEquiv_apply_val]
      simp only [v, Equiv.apply_symm_apply]
      rfl
    rw [hVal]
    change SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ f) = _
    rw [SSet.yonedaEquiv_comp]
    rfl
  refine ⟨(eqToIso (congrArg HomotopyCategory.mk (hProj f₁ hf₁))).symm ≪≫
    (mapHomotopyCategory (simplicialUndercategoryProjection p)).mapIso (hi₁.uniqueUpToIso hi₂) ≪≫
    eqToIso (congrArg HomotopyCategory.mk (hProj f₂ hf₂))⟩

/-- The intersection of `nonRepleteFamily true` and `nonRepleteFamily false` is NOT an accessible
subcategory of `nerve DuplicatedSet.{u}`: for every `u`-small regular cardinal `κ`, the
`κ`-filtered collapsing diagram `tailDiagram κ` lands in the intersection and has colimit
`⟨PUnit, true⟩` in `nerve DuplicatedSet.{u}`, which lies outside the intersection, so the
intersection is not accessible as a subcategory. -/
theorem not_isIndAccessibleSubcategory_nonRepleteFamily_iInter :
    ¬ IsIndAccessibleSubcategory.{u} (nerve DuplicatedSet.{u})
      (fun x ↦ ∀ b, nonRepleteFamily.{u} b x) := by
  intro hSub
  obtain ⟨κ, hCont⟩ := hSub.2.2
  have hκ : κ.IsRegular := hCont.domain.isRegular
  let K : SSet.{u + 1} := nerve (ULift.{u + 1} κ.ord.ToType)
  have : FunctorToTypes.Small.{u} K := small_nerve_liftedPoset κ.ord.ToType
  have hKFilt : IsKappaFiltered K κ := isKappaFiltered_nerve_ord hκ
  let PInter : ObjectProperty (nerve DuplicatedSet.{u}).HomotopyCategory :=
    fun x ↦ ∀ b, nonRepleteFamily.{u} b x
  let dSub : K ⟶ (fullSubcategory (nerve DuplicatedSet.{u}) PInter : SSet.{u + 1}) :=
    Subcomplex.lift (nerveMap (tailDiagram κ)) (tailDiagram_range_le κ)
  obtain ⟨cSub, hcBase, hcCol⟩ := hCont.domain.exists_colimit hKFilt dSub
  have hcPres : IsColimitDiagram (cSub ≫ (fullSubcategory _ PInter).ι) :=
    hCont.preserves_colimit hKFilt cSub hcCol
  have hcPresBase : simplicialRightConeDiagram.app K ≫ (cSub ≫ (fullSubcategory _ PInter).ι) =
      nerveMap (tailDiagram κ) := by
    rw [← Category.assoc, hcBase, Subcomplex.lift_ι]
  have hcOrd : IsColimitDiagram (nerveCoconeDiagram (tailColimitCocone κ)) :=
    (isColimitDiagram_nerveCoconeDiagram_iff (tailColimitCocone κ)).2 ⟨tailColimitIsColimit hκ⟩
  have hcOrdBase : simplicialRightConeDiagram.app K ≫ nerveCoconeDiagram (tailColimitCocone κ) =
      nerveMap (tailDiagram κ) :=
    nerveCoconeDiagram_inl (tailColimitCocone κ)
  obtain ⟨hIsoHC⟩ := apex_iso_of_isColimitDiagram hcPresBase hcOrdBase hcPres hcOrd
  have hIsoDup :
      objOfHomotopy.obj
        (HomotopyCategory.mk ((cSub ≫ (fullSubcategory _ PInter).ι).app (op ⦋0⦌)
          (simplicialRightConeVertex K))) ≅
      objOfHomotopy.obj
        (HomotopyCategory.mk ((nerveCoconeDiagram (tailColimitCocone κ)).app (op ⦋0⦌)
          (simplicialRightConeVertex K))) :=
    objOfHomotopy.mapIso hIsoHC
  have hApexOrd :
      (nerveCoconeDiagram (tailColimitCocone κ)).app (op ⦋0⦌) (simplicialRightConeVertex K) =
        ComposableArrows.mk₀ ⟨PUnit.{u + 1}, true⟩ := by
    have hInr := nerveCoconeDiagram_inr (tailColimitCocone κ)
    have hpt := congrArg (SSet.yonedaEquiv (X := nerve DuplicatedSet.{u})) hInr
    rw [SSet.yonedaEquiv_comp] at hpt
    exact hpt.trans (SSet.yonedaEquiv.apply_symm_apply _)
  have hSubsing :
      Subsingleton
        (objOfHomotopy.obj
          (HomotopyCategory.mk ((cSub ≫ (fullSubcategory _ PInter).ι).app (op ⦋0⦌)
            (simplicialRightConeVertex K)))).carrier := by
    rw [hApexOrd] at hIsoDup
    have hObjEq : objOfHomotopy.obj
        (HomotopyCategory.mk (ComposableArrows.mk₀ (⟨PUnit.{u + 1}, true⟩ : DuplicatedSet.{u}))) =
        ⟨PUnit.{u + 1}, true⟩ := rfl
    let hIsoPUnit : objOfHomotopy.obj
        (HomotopyCategory.mk ((cSub ≫ (fullSubcategory _ PInter).ι).app (op ⦋0⦌)
          (simplicialRightConeVertex K))) ≅ ⟨PUnit.{u + 1}, true⟩ :=
      hIsoDup ≪≫ eqToIso hObjEq
    refine ⟨fun x y ↦ ?_⟩
    have h1 := congrFun (congrArg ULift.down hIsoPUnit.hom_inv_id) x
    have h2 := congrFun (congrArg ULift.down hIsoPUnit.hom_inv_id) y
    change hIsoPUnit.inv.down (hIsoPUnit.hom.down x) = x at h1
    change hIsoPUnit.inv.down (hIsoPUnit.hom.down y) = y at h2
    have hEq : hIsoPUnit.hom.down x = hIsoPUnit.hom.down y := PUnit.ext _ _
    rw [← h1, ← h2, hEq]
  have hMem : PInter (HomotopyCategory.mk ((cSub ≫ (fullSubcategory _ PInter).ι).app (op ⦋0⦌)
      (simplicialRightConeVertex K))) :=
    (mem_fullSubcategory_obj_zero PInter _).1
      (cSub.app (op ⦋0⦌) (simplicialRightConeVertex K)).property
  have hTrue : (objOfHomotopy.obj
      (HomotopyCategory.mk ((cSub ≫ (fullSubcategory _ PInter).ι).app (op ⦋0⦌)
        (simplicialRightConeVertex K)))).tag = true := hMem true
  rcases hMem false with hFalse | hNotSub
  · rw [hTrue] at hFalse
    exact Bool.noConfusion hFalse
  · exact hNotSub hSubsing

end NonRepleteIntersectionCounterexample

/-- **Refutation of literal HTT Proposition 5.4.7.10 without repleteness (Hub #3700).**
There exist a literally accessible ∞-category `C : SSet.{u + 1}` and two accessible full
subcategories `P true, P false` of `C` (not closed under equivalence) whose intersection
`∀ b, P b` is not an accessible subcategory of `C`. -/
theorem exists_nonReplete_isIndAccessibleSubcategory_not_iInter :
    ∃ (C : SSet.{u + 1}) (_ : C.Quasicategory) (P : Bool → ObjectProperty C.HomotopyCategory),
      IsIndAccessible.{u} C ∧
      (∀ b, IsIndAccessibleSubcategory.{u} C (P b)) ∧
      ¬ IsIndAccessibleSubcategory.{u} C (fun x ↦ ∀ b, P b x) :=
  ⟨nerve NonRepleteIntersectionCounterexample.DuplicatedSet.{u}, inferInstance,
    NonRepleteIntersectionCounterexample.nonRepleteFamily.{u},
    NonRepleteIntersectionCounterexample.isIndAccessible_nerve_duplicatedSet.{u},
    NonRepleteIntersectionCounterexample.isIndAccessibleSubcategory_nonRepleteFamily.{u},
    NonRepleteIntersectionCounterexample.not_isIndAccessibleSubcategory_nonRepleteFamily_iInter.{u}⟩

end

end HigherToposTheory
