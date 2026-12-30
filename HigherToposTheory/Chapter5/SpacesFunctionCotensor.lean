module

public import HigherToposTheory.Chapter5.SpacesCotensorPoints
import all HigherToposTheory.Chapter4.GeometricUniverseLift
import all HigherToposTheory.Chapter4.SpacesLimitExistence
import all HigherToposTheory.Chapter5.SpacesCotensorPoints
import LeanFormalizations.Quasicategories.CofinalComposition
import LeanFormalizations.Quasicategories.TriangleSectionFamilies

/-!
# The function complex as a limit in the ∞-category of spaces

Let `Y` be a space and `K` a small simplicial set. The limit `A` of the constant diagram
`K ⟶ spaces` with value `Y` is a model of the space of maps from `K` to `Y`
(the dual of [HTT Corollary 4.4.4.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=320)).
`HigherToposTheory.Chapter5.SpacesCotensorPoints` describes its path components. Here we compare the
whole space `A` with the function complex `Fun(K, Y)`.

## Main result

- `exists_functionComplex_homotopyEquivalence`: for every limit cone over the constant diagram there
  is a homotopy equivalence from `Fun(K, Y)` to the apex. It carries evaluation at a vertex of `K`
  to the leg of the cone, and it induces the bijection of `conePointClass` on path components.

## The construction

As in `SpacesCotensorPoints`, points of spaces are sections of the left fibration of pointed spaces.
We do the same with a simplicial set `T` of parameters: a family `T × K ⟶ Y` and a map `T ⟶ A`
correspond to each other if a section over `T × q` restricts to both, up to homotopy
(`FamilyCorresponds`). Restriction of sections along the shape of a limit cone is a homotopy
equivalence of section spaces, so this correspondence is bijective on homotopy classes, for every
`T`. The universal family over `T = Fun(K, Y)` gives the equivalence.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed
open MorphismProperty Opposite
open LeanFormalizations.Quasicategories
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory

noncomputable section

section Parametrized

variable {E B X D T : SSet.{u}} {p : E ⟶ B} (hp : leftFibrations p) {b : X ⟶ B}

/-- Homotopic families of sections, as maps to the section space, are homotopic over the base. -/
private theorem family_sectionHomotopic_iff (f f' : T ⟶ sectionSpace p b) :
    SectionHomotopic p (fst X T ≫ b) (sectionSpaceHomEquiv p b T f).val
      (sectionSpaceHomEquiv p b T f').val ↔ Nonempty (SSet.Homotopy f f') := by
  constructor
  · rintro ⟨H, h₀, h₁, h⟩
    let K : T ⊗ Δ[1] ⟶ sectionSpace p b := (sectionSpaceHomEquiv p b _).symm
      ⟨(α_ X T Δ[1]).inv ≫ H, by rw [Category.assoc, h]; simp⟩
    have hK : (sectionSpaceHomEquiv p b _ K).val = (α_ X T Δ[1]).inv ≫ H :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    refine ⟨simplicialHomotopyOfCylinder K ?_ ?_⟩
    · apply sectionSpace_hom_ext
      rw [sectionSpaceHomEquiv_comp_parameter, hK, ← h₀, ← Category.assoc]
      rfl
    · apply sectionSpace_hom_ext
      rw [sectionSpaceHomEquiv_comp_parameter, hK, ← h₁, ← Category.assoc]
      rfl
  · rintro ⟨H⟩
    obtain ⟨K, rfl, rfl⟩ : ∃ K : T ⊗ Δ[1] ⟶ sectionSpace p b, SSet.ι₀ ≫ K = f ∧ SSet.ι₁ ≫ K = f' :=
      ⟨H.h, H.h₀, H.h₁⟩
    refine ⟨(α_ X T Δ[1]).hom ≫ (sectionSpaceHomEquiv p b _ K).val, ?_, ?_, ?_⟩
    · rw [sectionSpaceHomEquiv_comp_parameter, ← Category.assoc]
      rfl
    · rw [sectionSpaceHomEquiv_comp_parameter, ← Category.assoc]
      rfl
    · rw [Category.assoc, (sectionSpaceHomEquiv p b _ K).property]
      simp

variable {i : D ⟶ X}

include hp in
private theorem sectionHomotopic_of_restrict_family
    (hi : HasSimplicialHomotopyInverse (sectionSpaceRestriction i p b)) {t t' : X ⊗ T ⟶ E}
    (ht : t ≫ p = fst X T ≫ b) (ht' : t' ≫ p = fst X T ≫ b)
    (h : SectionHomotopic p (fst D T ≫ i ≫ b) ((i ▷ T) ≫ t) ((i ▷ T) ≫ t')) :
    SectionHomotopic p (fst X T ≫ b) t t' := by
  let : (sectionSpace p b).KanComplex := kanComplex_sectionSpace_left hp b
  let : (sectionSpace p (i ≫ b)).KanComplex := kanComplex_sectionSpace_left hp _
  have := (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hi
  obtain ⟨s, hs⟩ : ∃ s, sectionSpaceHomEquiv p b T s = ⟨t, ht⟩ := (Equiv.surjective _ _)
  obtain ⟨s', hs'⟩ : ∃ s, sectionSpaceHomEquiv p b T s = ⟨t', ht'⟩ := (Equiv.surjective _ _)
  obtain rfl : t = (sectionSpaceHomEquiv p b T s).val := by rw [hs]
  obtain rfl : t' = (sectionSpaceHomEquiv p b T s').val := by rw [hs']
  rw [← sectionSpaceHomEquiv_comp_restriction, ← sectionSpaceHomEquiv_comp_restriction,
    family_sectionHomotopic_iff, ← toKanHomotopyCategory_map_eq_iff_homotopy, Functor.map_comp,
    Functor.map_comp, cancel_mono, toKanHomotopyCategory_map_eq_iff_homotopy] at h
  exact (family_sectionHomotopic_iff _ _).2 h

private theorem exists_family_of_restrict
    (hi : HasSimplicialHomotopyInverse (sectionSpaceRestriction i p b)) {s : D ⊗ T ⟶ E}
    (hs : s ≫ p = fst D T ≫ i ≫ b) : ∃ t : X ⊗ T ⟶ E, t ≫ p = fst X T ≫ b ∧
      SectionHomotopic p (fst D T ≫ i ≫ b) ((i ▷ T) ≫ t) s := by
  obtain ⟨r, -, ⟨H⟩⟩ := hi
  obtain ⟨z, hz⟩ : ∃ z, sectionSpaceHomEquiv p (i ≫ b) T z = ⟨s, hs⟩ := (Equiv.surjective _ _)
  obtain rfl : s = (sectionSpaceHomEquiv p (i ≫ b) T z).val := by rw [hz]
  refine ⟨_, (sectionSpaceHomEquiv p b T (z ≫ r)).property, ?_⟩
  rw [← sectionSpaceHomEquiv_comp_restriction, family_sectionHomotopic_iff, Category.assoc]
  simpa only [Category.comp_id] using KanHomotopyCategory.homotopy_precomp z H

end Parametrized

section Cones

variable {S T : SSet.{u + 1}} {A Y : KanCat.{u}}

/-- The relation `Corresponds` for families of points of the apex and of maps from the shape, with
parameters in `T`. -/
private def FamilyCorresponds (q : simplicialLeftCone S ⟶ spaces.{u})
    (a : Δ[0] ⊗ T ⟶ lifted A) (g : S ⊗ T ⟶ lifted Y) : Prop :=
  ∃ t : simplicialLeftCone S ⊗ T ⟶ Pointed, t ≫ proj = fst _ _ ≫ q ∧
    SectionHomotopic proj (at' A) ((point S ▷ T) ≫ t) (family a) ∧
    SectionHomotopic proj (at' Y) ((base S ▷ T) ≫ t) (family g)

variable {q : simplicialLeftCone S ⟶ spaces.{u}}

private theorem fst_at {S : SSet.{u + 1}} {q' : S ⟶ spaces.{u}} (h : q' = at' Y) :
    fst S T ≫ q' = at' Y := by
  rw [h, SSet.comp_const]

private theorem exists_familyCorresponds (hA : point S ≫ q = at' A) (hY : base S ≫ q = at' Y)
    (a : Δ[0] ⊗ T ⟶ lifted A) : ∃ g : S ⊗ T ⟶ lifted Y, FamilyCorresponds q a g := by
  obtain ⟨t, ht, h⟩ := exists_family_of_restrict (T := T) (point_restriction q)
    ((family_over a).trans (fst_at hA).symm)
  obtain ⟨g, hg⟩ := exists_family (X := Y) (t := (base S ▷ T) ≫ t)
    (by rw [Category.assoc, ht, whiskerRight_fst_assoc, fst_at hY])
  exact ⟨g, t, ht, fst_at (T := T) hA ▸ h, hg⟩

private theorem exists_familyCorresponds_of_isLimit (hA : point S ≫ q = at' A)
    (hY : base S ≫ q = at' Y) (hq : IsLimitDiagram q) (g : S ⊗ T ⟶ lifted Y) :
    ∃ a : Δ[0] ⊗ T ⟶ lifted A, FamilyCorresponds q a g := by
  obtain ⟨t, ht, h⟩ := exists_family_of_restrict (T := T) (base_restriction hq)
    ((family_over g).trans (fst_at hY).symm)
  obtain ⟨a, ha⟩ := exists_family (X := A) (t := (point S ▷ T) ≫ t)
    (by rw [Category.assoc, ht, whiskerRight_fst_assoc, fst_at hA])
  exact ⟨a, t, ht, ha, fst_at (T := T) hY ▸ h⟩

private theorem FamilyCorresponds.homotopic (hA : point S ≫ q = at' A) (hY : base S ≫ q = at' Y)
    {a a' : Δ[0] ⊗ T ⟶ lifted A} {g g' : S ⊗ T ⟶ lifted Y} (h : FamilyCorresponds q a g)
    (h' : FamilyCorresponds q a' g') (H : Nonempty (SSet.Homotopy a a')) :
    Nonempty (SSet.Homotopy g g') := by
  obtain ⟨t, ht, h₁, h₂⟩ := h
  obtain ⟨t', ht', h₁', h₂'⟩ := h'
  have h₃ := (h₁.trans hproj ((family_homotopic_iff a a').2 H)).trans hproj (h₁'.symm hproj)
  have h₄ := sectionHomotopic_of_restrict_family hproj (point_restriction q) ht ht'
    ((fst_at (T := T) hA).symm ▸ h₃)
  have h₅ := h₄.restrict (base S ▷ T) (b' := at' Y) (by rw [whiskerRight_fst_assoc, fst_at hY])
  exact (family_homotopic_iff g g').1 ((h₂.symm hproj).trans hproj (h₅.trans hproj h₂'))

private theorem FamilyCorresponds.homotopic_point (hA : point S ≫ q = at' A)
    (hY : base S ≫ q = at' Y) (hq : IsLimitDiagram q) {a a' : Δ[0] ⊗ T ⟶ lifted A}
    {g g' : S ⊗ T ⟶ lifted Y} (h : FamilyCorresponds q a g) (h' : FamilyCorresponds q a' g')
    (H : Nonempty (SSet.Homotopy g g')) : Nonempty (SSet.Homotopy a a') := by
  obtain ⟨t, ht, h₁, h₂⟩ := h
  obtain ⟨t', ht', h₁', h₂'⟩ := h'
  have h₃ := (h₂.trans hproj ((family_homotopic_iff g g').2 H)).trans hproj (h₂'.symm hproj)
  have h₄ := sectionHomotopic_of_restrict_family hproj (base_restriction hq) ht ht'
    ((fst_at (T := T) hY).symm ▸ h₃)
  have h₅ := h₄.restrict (point S ▷ T) (b' := at' A) (by rw [whiskerRight_fst_assoc, fst_at hA])
  exact (family_homotopic_iff a a').1 ((h₁.symm hproj).trans hproj (h₅.trans hproj h₁'))

private theorem FamilyCorresponds.precomp {a : Δ[0] ⊗ T ⟶ lifted A} {g : S ⊗ T ⟶ lifted Y}
    (h : FamilyCorresponds q a g) {T' : SSet.{u + 1}} (k : T' ⟶ T) :
    FamilyCorresponds q ((Δ[0] ◁ k) ≫ a) ((S ◁ k) ≫ g) := by
  obtain ⟨t, ht, h₁, h₂⟩ := h
  refine ⟨(_ ◁ k) ≫ t, by rw [Category.assoc, ht, whiskerLeft_fst_assoc], ?_, ?_⟩
  · rw [← comp_family, ← whisker_exchange_assoc]
    exact h₁.restrict _ (SSet.comp_const _ _)
  · rw [← comp_family, ← whisker_exchange_assoc]
    exact h₂.restrict _ (SSet.comp_const _ _)

/-- Evaluation at a vertex of the shape is composition with the leg of the cone, in families. -/
private theorem FamilyCorresponds.evaluation {a : Δ[0] ⊗ T ⟶ lifted A} {g : S ⊗ T ⟶ lifted Y}
    (h : FamilyCorresponds q a g) (s : Δ[0] ⟶ S) (k : Δ[1] ⟶ simplicialLeftCone S)
    (h₀ : SSet.stdSimplex.δ 1 ≫ k = point S) (h₁ : SSet.stdSimplex.δ 0 ≫ k = s ≫ base S)
    (e : SSet.Edge (spaces.ofKan A) (spaces.ofKan Y)) (he : k ≫ q = SSet.yonedaEquiv.symm e.edge) :
    Nonempty (SSet.Homotopy ((s ▷ T) ≫ g)
      (a ≫ (SSet.uliftFunctor.{u + 1, u}).map (spacesHom e).hom)) := by
  obtain ⟨t, ht, h₂, h₃⟩ := h
  have hι₀ : (SSet.ι₀ : (Δ[0] ⊗ T) ⟶ (Δ[0] ⊗ T) ⊗ Δ[1]) ≫ lift (snd _ _ ≫ k) (fst _ _ ≫ snd _ _) =
      point S ▷ T := by
    rw [← h₀]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, SSet.ι₀_snd_assoc, whiskerRight_fst,
        SSet.stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.const_comp, SSet.comp_const]
    · rw [Category.assoc, lift_snd, SSet.ι₀_fst_assoc, whiskerRight_snd]
  have hι₁ : (SSet.ι₁ : (Δ[0] ⊗ T) ⟶ (Δ[0] ⊗ T) ⊗ Δ[1]) ≫ lift (snd _ _ ≫ k) (fst _ _ ≫ snd _ _) =
      (s ▷ T) ≫ (base S ▷ T) := by
    rw [← comp_whiskerRight, ← h₁]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, SSet.ι₁_snd_assoc, whiskerRight_fst,
        SSet.stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.const_comp, SSet.comp_const]
    · rw [Category.assoc, lift_snd, SSet.ι₁_fst_assoc, whiskerRight_snd]
  have h₄ := family_transport e a (l := lift (snd _ _ ≫ k) (fst _ _ ≫ snd _ _) ≫ t)
    (by rw [Category.assoc, ht, lift_fst_assoc, Category.assoc, he])
    (by rw [← Category.assoc, hι₀]; exact h₂)
  rw [← Category.assoc, hι₁, Category.assoc] at h₄
  rw [← family_homotopic_iff, ← comp_family]
  exact ((h₃.restrict (s ▷ T) (SSet.comp_const _ _)).symm hproj).trans hproj h₄

/-- The member of a family at a point of the parameters. -/
private theorem FamilyCorresponds.atPoint {a : Δ[0] ⊗ T ⟶ lifted A} {g : S ⊗ T ⟶ lifted Y}
    (h : FamilyCorresponds q a g) (z : T _⦋0⦌) :
    Corresponds q (lift (𝟙 _) (SSet.const z) ≫ a) (lift (𝟙 _) (SSet.const z) ≫ g) := by
  obtain ⟨t, ht, h₁, h₂⟩ := h
  have hz {L L' : SSet.{u + 1}} (f : L ⟶ L') :
      f ≫ lift (𝟙 L') (SSet.const z) = lift (𝟙 L) (SSet.const z) ≫ (f ▷ T) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  refine ⟨lift (𝟙 _) (SSet.const z) ≫ t, by rw [Category.assoc, ht, lift_fst_assoc,
    Category.id_comp], ?_, ?_⟩
  · rw [← Category.assoc, hz, Category.assoc, ← comp_family]
    exact h₁.restrict _ (SSet.comp_const _ _)
  · rw [← Category.assoc, hz, Category.assoc, ← comp_family]
    exact h₂.restrict _ (SSet.comp_const _ _)

end Cones

section FunctionComplex

variable {K : SSet.{u}} {S : SSet.{u + 1}} (j : (SSet.uliftFunctor.{u + 1, u}).obj K ≅ S)
  {A Y : KanCat.{u}}

/-- A family of maps `K ⟶ Y` with parameters in `Z`, on the shape `S`. -/
private def liftFamily {Z : SSet.{u}} (g : K ⊗ Z ⟶ Y.obj) :
    S ⊗ (SSet.uliftFunctor.{u + 1, u}).obj Z ⟶ lifted Y :=
  (j.inv ▷ _) ≫ Functor.LaxMonoidal.μ (SSet.uliftFunctor.{u + 1, u}) K Z ≫
    (SSet.uliftFunctor.{u + 1, u}).map g

private theorem whiskerLeft_liftFamily {Z Z' : SSet.{u}} (h : Z' ⟶ Z) (g : K ⊗ Z ⟶ Y.obj) :
    (S ◁ (SSet.uliftFunctor.{u + 1, u}).map h) ≫ liftFamily j g = liftFamily j ((K ◁ h) ≫ g) := by
  rw [liftFamily, liftFamily, whisker_exchange_assoc,
    Functor.LaxMonoidal.μ_natural_right_assoc, Functor.map_comp]

private theorem isIso_μ (Z : SSet.{u}) :
    IsIso (Functor.LaxMonoidal.μ (SSet.uliftFunctor.{u + 1, u}) K Z) := by
  infer_instance

private theorem liftFamily_homotopic_iff {Z : SSet.{u}} (g g' : K ⊗ Z ⟶ Y.obj) :
    Nonempty (SSet.Homotopy (liftFamily j g) (liftFamily j g')) ↔
      Nonempty (SSet.Homotopy g g') := by
  let : Y.obj.KanComplex := Y.property
  let : (lifted Y).KanComplex := inferInstance
  have := isIso_μ (K := K) Z
  rw [← homotopy_ulift_iff.{u, u + 1}, ← toKanHomotopyCategory_map_eq_iff_homotopy, liftFamily,
    liftFamily, Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp, cancel_epi,
    cancel_epi, toKanHomotopyCategory_map_eq_iff_homotopy]

private theorem exists_liftFamily {Z : SSet.{u}}
    (g : S ⊗ (SSet.uliftFunctor.{u + 1, u}).obj Z ⟶ lifted Y) : ∃ g', liftFamily j g' = g := by
  have := isIso_μ (K := K) Z
  refine ⟨fullyFaithfulSSetULift.{u, u + 1}.preimage
    (inv (Functor.LaxMonoidal.μ (SSet.uliftFunctor.{u + 1, u}) K Z) ≫ (j.hom ▷ _) ≫ g), ?_⟩
  rw [liftFamily, fullyFaithfulSSetULift.map_preimage, IsIso.hom_inv_id_assoc,
    inv_hom_whiskerRight_assoc]

/-- The projection of `Δ⁰ × T` to `T`. -/
private def pointProduct (T : SSet.{u + 1}) : Δ[0] ⊗ T ≅ T where
  hom := snd _ _
  inv := lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _)
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    · rw [Category.assoc, lift_snd, Category.comp_id, Category.id_comp]
  inv_hom_id := lift_snd _ _

private theorem const_liftFamily {Z : SSet.{u}} (g : K ⊗ Z ⟶ Y.obj) (s : K _⦋0⦌) :
    ((SSet.const (j.hom.app (op ⦋0⦌) (ULift.up s)) : Δ[0] ⟶ S) ▷ _) ≫ liftFamily j g =
      (pointProduct _).hom ≫
        (SSet.uliftFunctor.{u + 1, u}).map (lift (SSet.const s) (𝟙 Z) ≫ g) := by
  have h₂ : (SSet.const (j.hom.app (op ⦋0⦌) (ULift.up s)) : Δ[0] ⟶ S) ≫ j.inv =
      SSet.const (ULift.up s) := by
    rw [SSet.const_comp]
    refine congrArg SSet.const ?_
    change (j.hom ≫ j.inv).app (op ⦋0⦌) (ULift.up s) = _
    rw [j.hom_inv_id]
    rfl
  rw [liftFamily, ← comp_whiskerRight_assoc, h₂, Functor.map_comp, ← Category.assoc,
    ← Category.assoc]
  refine congrArg (· ≫ _) ?_
  rw [← Functor.Monoidal.lift_μ, ← Category.assoc]
  refine congrArg (· ≫ _) ?_
  apply CartesianMonoidalCategory.hom_ext
  · rw [whiskerRight_fst, Category.assoc, lift_fst]
    rfl
  · rw [whiskerRight_snd, Category.assoc, lift_snd, CategoryTheory.Functor.map_id, Category.comp_id]
    rfl

/-- Homotopies of families are homotopies of maps to the function complex. -/
private theorem homotopy_of_uncurry {Z X : SSet.{u}} {h h' : Z ⟶ (ihom K).obj X}
    (H : Nonempty (SSet.Homotopy (uncurry h) (uncurry h'))) : Nonempty (SSet.Homotopy h h') := by
  obtain ⟨H⟩ := H
  obtain ⟨L, h₀, h₁⟩ : ∃ L : (K ⊗ Z) ⊗ Δ[1] ⟶ X, SSet.ι₀ ≫ L = uncurry h ∧
      SSet.ι₁ ≫ L = uncurry h' := ⟨H.h, H.h₀, H.h₁⟩
  refine ⟨simplicialHomotopyOfCylinder (curry ((α_ K Z Δ[1]).inv ≫ L)) ?_ ?_⟩
  · apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, ← h₀, ← Category.assoc]
    rfl
  · apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, ← h₁, ← Category.assoc]
    rfl

/-- **The function complex is the limit of a constant diagram.** Let `q` be a limit cone in the
∞-category of spaces with apex `A` over the constant diagram with value `Y`, on a shape `S` which is
the universe lift of a small simplicial set `K`. There is a homotopy equivalence `φ` from the
function complex `Fun(K, Y)` to `A`, and the leg of `q` at a vertex `s` corresponds to the
evaluation at `s`. The component of `A` which `φ` assigns to a map `g : K ⟶ Y` is the one of class
`g` in the sense of `conePointClass`. -/
theorem exists_functionComplex_homotopyEquivalence (q : simplicialLeftCone S ⟶ spaces.{u})
    (hA : simplicialLeftConePoint.app S ≫ q = SSet.const (spaces.ofKan A))
    (hY : simplicialLeftConeDiagram.app S ≫ q = SSet.const (spaces.ofKan Y))
    (hq : IsLimitDiagram q) :
    ∃ φ : (ihom K).obj Y.obj ⟶ A.obj, HasSimplicialHomotopyInverse φ ∧
      (∀ (s : K _⦋0⦌) (e : SSet.Edge (spaces.ofKan A) (spaces.ofKan Y)),
        SSet.yonedaEquiv.symm e.edge =
          simplicialLeftConeLeg (j.hom.app (op ⦋0⦌) (ULift.up s)) ≫ q →
        Nonempty (SSet.Homotopy (φ ≫ (spacesHom e).hom) (evalAtVertex s Y.obj))) ∧
      ∀ g : K ⟶ Y.obj, conePointClass (a := spaces.ofKan A) (y := spaces.ofKan Y) j q hA hY
        (SSet.π₀.mk (φ.app (op ⦋0⦌) (SSet.functionSpaceVertexEquiv K Y.obj g))) =
          simplicialMapClass g := by
  let U := SSet.uliftFunctor.{u + 1, u}
  let M : SSet.{u} := (ihom K).obj Y.obj
  let : A.obj.KanComplex := A.property
  let : (lifted A).KanComplex := inferInstance
  let : Y.obj.KanComplex := Y.property
  let : (lifted Y).KanComplex := inferInstance
  let l (Z : SSet.{u}) : Δ[0] ⊗ U.obj Z ≅ U.obj Z := pointProduct (U.obj Z)
  have hl {Z X : SSet.{u}} [X.KanComplex] {f f' : Z ⟶ X} :
      Nonempty (SSet.Homotopy ((l Z).hom ≫ U.map f) ((l Z).hom ≫ U.map f')) ↔
        Nonempty (SSet.Homotopy f f') := by
    have : (U.obj X).KanComplex := inferInstance
    have : IsIso (toKanHomotopyCategory.map (l Z).hom) :=
      Functor.map_isIso _ (pointProduct (U.obj Z)).hom
    rw [← homotopy_ulift_iff.{u, u + 1}, ← toKanHomotopyCategory_map_eq_iff_homotopy,
      Functor.map_comp, Functor.map_comp, cancel_epi, toKanHomotopyCategory_map_eq_iff_homotopy]
  let g₀ : K ⊗ M ⟶ Y.obj := (ihom.ev K).app Y.obj
  obtain ⟨a₀, ha₀⟩ := exists_familyCorresponds_of_isLimit hA hY hq (liftFamily j g₀)
  obtain ⟨φ, rfl⟩ : ∃ φ : M ⟶ A.obj, (l M).hom ≫ U.map φ = a₀ :=
    ⟨fullyFaithfulSSetULift.{u, u + 1}.preimage ((l M).inv ≫ a₀), by
      rw [fullyFaithfulSSetULift.map_preimage, Iso.hom_inv_id_assoc]⟩
  -- The map `h : Z ⟶ Fun(K, Y)` corresponds to the family `K × Z ⟶ Y`.
  have hφ {Z : SSet.{u}} (h : Z ⟶ M) :
      FamilyCorresponds q ((l Z).hom ≫ U.map (h ≫ φ)) (liftFamily j (uncurry h)) := by
    have h₁ := ha₀.precomp (U.map h)
    rw [whiskerLeft_liftFamily] at h₁
    rw [uncurry_eq, Functor.map_comp]
    rwa [← Category.assoc, show Δ[0] ◁ U.map h ≫ (l M).hom = (l Z).hom ≫ U.map h from
      whiskerLeft_snd _ _, Category.assoc] at h₁
  have hinj {Z : SSet.{u}} {h h' : Z ⟶ M} (H : Nonempty (SSet.Homotopy (h ≫ φ) (h' ≫ φ))) :
      Nonempty (SSet.Homotopy h h') :=
    homotopy_of_uncurry ((liftFamily_homotopic_iff j _ _).1
      ((hφ h).homotopic hA hY (hφ h') (hl.2 H)))
  obtain ⟨ψ, hψ⟩ : ∃ ψ : A.obj ⟶ M, Nonempty (SSet.Homotopy (ψ ≫ φ) (𝟙 _)) := by
    obtain ⟨g, hg⟩ := exists_familyCorresponds hA hY ((l A.obj).hom ≫ U.map (𝟙 _))
    obtain ⟨g, rfl⟩ := exists_liftFamily j g
    refine ⟨curry g, hl.1 (FamilyCorresponds.homotopic_point hA hY hq (hφ _) hg ?_)⟩
    rw [uncurry_curry, liftFamily_homotopic_iff, ← toKanHomotopyCategory_map_eq_iff_homotopy]
  refine ⟨φ, ⟨ψ, hinj ?_, hψ⟩, fun s e he ↦ ?_, fun g ↦ ?_⟩
  · obtain ⟨H⟩ := hψ
    simpa only [Category.assoc, Category.id_comp, Category.comp_id] using
      KanHomotopyCategory.homotopy_precomp φ H
  · have h := ha₀.evaluation (SSet.const (j.hom.app (op ⦋0⦌) (ULift.up s))) _
      (simplicialLeftConeLeg_source _) (simplicialLeftConeLeg_target _) e he.symm
    generalize (spacesHom e).hom = ε at h ⊢
    change A.obj ⟶ Y.obj at ε
    have h₃ : evalAtVertex s Y.obj = lift (SSet.const s) (𝟙 M) ≫ g₀ := by
      rw [← Category.id_comp (evalAtVertex s Y.obj), comp_evalAtVertex, uncurry_id_eq_ev]
    have h' : Nonempty (SSet.Homotopy ((l M).hom ≫ U.map (evalAtVertex s Y.obj))
        ((l M).hom ≫ U.map (φ ≫ ε))) := by
      rw [h₃, Functor.map_comp U φ, ← Category.assoc, ← const_liftFamily j g₀ s]
      exact h
    replace h' := hl.1 h'
    exact (toKanHomotopyCategory_map_eq_iff_homotopy (Y := Y.obj) _ _).1
      ((toKanHomotopyCategory_map_eq_iff_homotopy _ _).2 h').symm
  · let v : M _⦋0⦌ := SSet.functionSpaceVertexEquiv K Y.obj g
    have h := ha₀.atPoint (ULift.up v : (U.obj M) _⦋0⦌)
    refine conePointClass_eq (a := spaces.ofKan A) (y := spaces.ofKan Y) j q hA hY ?_
    have h₁ : lift (𝟙 _) (SSet.const (ULift.up v : (U.obj M) _⦋0⦌)) ≫ (l M).hom ≫ U.map φ =
        vertexMap (φ.app (op ⦋0⦌) v) :=
      (lift_snd_assoc _ _ _).trans (SSet.const_comp _ _)
    have h₂ : lift (𝟙 _) (SSet.const (ULift.up v : (U.obj M) _⦋0⦌)) ≫ liftFamily j g₀ =
        liftMap j g := by
      have h₃ : lift (𝟙 K) (SSet.const v) ≫ g₀ = g := by
        have h₄ := congrArg
          (lift (𝟙 K) (SSet.const (X := K) (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ ·)
          (uncurry_const_functionSpaceVertex (T := Δ[0]) g)
        rw [lift_fst_assoc, Category.id_comp, uncurry_eq, lift_whiskerLeft_assoc,
          SSet.const_comp] at h₄
        exact h₄
      have h₅ : lift (𝟙 S) (SSet.const (ULift.up v : (U.obj M) _⦋0⦌)) ≫ (j.inv ▷ _) =
          j.inv ≫ lift (U.map (𝟙 K)) (U.map (SSet.const v)) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, whiskerRight_fst, lift_fst_assoc, lift_fst,
            CategoryTheory.Functor.map_id, Category.id_comp]
          exact (Category.comp_id _).symm
        · rw [Category.assoc, whiskerRight_snd, lift_snd, Category.assoc, lift_snd]
          rfl
      rw [liftFamily, ← Category.assoc, h₅, Category.assoc, Functor.Monoidal.lift_μ_assoc,
        ← Functor.map_comp, h₃]
    rw [h₁, h₂] at h
    exact h

end FunctionComplex

end
end HigherToposTheory
