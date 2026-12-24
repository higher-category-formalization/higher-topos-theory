module

public import HigherToposTheory.Chapter2.ContravariantFibrantObjects
public import HigherToposTheory.Chapter2.ContravariantRightFibrationInclusion
public import LeanFormalizations.Quasicategories.SimplicialNerve.Quasicategory
import HigherToposTheory.Chapter1.KanComplexes
import all HigherToposTheory.Chapter2.CoherentUnstraighteningEnrichment

/-!
# The category `RFib(S)` of right fibrations over a simplicial set

[HTT Notation 2.2.3.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=101)
(April 9, 2017, printed p. 83): for every simplicial set `S`, `RFib S` denotes
the full subcategory of `Over S` (`(Set_Δ)_{/S}`) spanned by those maps
`p : X ⟶ S` which are right fibrations.

This module builds on the shared `RightFibrationSlice` full subcategory and
simplicial enrichment from `ContravariantRightFibrationInclusion` (HTT Lemma
2.2.3.9) and the contravariant fibrancy characterization from
`ContravariantFibrantObjects` (HTT Corollary 2.2.3.12):

* `RFib S` is defined directly as `RightFibrationSlice S`, the full subcategory
  of `Over S` on `rightFibrationProperty S` (`fun A ↦ rightFibrations A.hom`,
  equivalent to `IsRightFibration A.hom`).
* `Over S` (scoped in `SimplicialUnstraightening`) and `RFib S` carry full
  `SimplicialCategory` (`EnrichedOrdinaryCategory SSet`) structures extending
  `sliceSimplicialEnrichment` and `rightFibrationSliceEnrichment` so that
  `0`-simplices of the simplicial mapping spaces recover ordinary morphisms in
  `Over S`.
* Every mapping space `(A ⟶[SSet] B)` in `RFib S` is isomorphic to the section
  space `sectionSpace B.obj.hom A.obj.hom`, hence is a Kan complex
  (`RFib.kanComplex_sHom`), so the simplicial nerve `SimplicialNerve (RFib S)`
  is a quasicategory (`RFib.quasicategory_simplicialNerve`).
* Combining the dual of HTT Proposition 2.1.4.9(3) and HTT Corollary 2.2.3.12,
  membership in `RFib S` coincides identically with fibrancy (and bifibrancy) in
  the contravariant model structure on `Over S`, yielding a strict enriched
  isomorphism between `RFib S` and `ContravariantBifibrantSlice S` inverse to
  `contravariantBifibrantToRightFibration S`, as well as an equivalence with the
  full subcategory of contravariantly fibrant objects of any model structure on
  `Over S` with the printed contravariant fibrations.
* `RFib S` is closed under isomorphisms in `Over S` and stable under pullback
  along any map of simplicial sets `f : S' ⟶ S`, inducing both an ordinary
  pullback functor `RFib.pullback f : RFib S ⥤ RFib S'` and a simplicially
  enriched pullback functor `RFib.pullbackEnriched f`.
-/

public section

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory Limits HomotopicalAlgebra
  MonoidalCategory MorphismProperty Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial SimplicialUnstraightening

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Simplicial category structure on `Over S` -/

/-- `sliceZeroHomEquiv` sends the identity morphism in `Over S` to the enriched
identity `eId SSet A` under `unitHomEquiv`. -/
theorem sliceUnitHomEquiv_id {S : SSet.{u}} (A : Over S) :
    (sliceEnrichedMapping A A).unitHomEquiv.symm (sliceZeroHomEquiv A A (𝟙 A)) =
      eId SSet.{u} A := by
  apply (sliceEnrichedMapping A A).unitHomEquiv.injective
  rw [Equiv.apply_symm_apply]
  apply Subtype.ext
  change fst A.left Δ[0] ≫ 𝟙 A.left = fst A.left Δ[0]
  exact Category.comp_id _

set_option backward.isDefEq.respectTransparency false in
/-- `sliceZeroHomEquiv` respects composition in `Over S` with the enriched
composition `eComp SSet A B C` under `unitHomEquiv`. -/
theorem sliceUnitHomEquiv_comp {S : SSet.{u}} {A B C : Over S}
    (f : A ⟶ B) (g : B ⟶ C) :
    (sliceEnrichedMapping A C).unitHomEquiv.symm (sliceZeroHomEquiv A C (f ≫ g)) =
      (λ_ (𝟙_ SSet.{u})).inv ≫
        ((sliceEnrichedMapping A B).unitHomEquiv.symm (sliceZeroHomEquiv A B f) ⊗ₘ
          (sliceEnrichedMapping B C).unitHomEquiv.symm (sliceZeroHomEquiv B C g)) ≫
        eComp SSet.{u} A B C := by
  apply (sliceEnrichedMapping A C).unitHomEquiv.injective
  rw [Equiv.apply_symm_apply]
  apply Subtype.ext
  change fst A.left Δ[0] ≫ (f ≫ g).left =
    lift ((sliceEnrichedMapping A B).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op
        (sliceZeroHomEquiv A B f)).val (snd A.left Δ[0]) ≫
      ((sliceEnrichedMapping B C).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op
        (sliceZeroHomEquiv B C g)).val
  have hconst : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ :=
    SimplexCategory.isTerminalZero.hom_ext _ _
  have hAB : (sliceEnrichedMapping A B).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op
      (sliceZeroHomEquiv A B f) = sliceZeroHomEquiv A B f := by
    rw [hconst, op_id, CategoryTheory.Functor.map_id]
    rfl
  have hBC : (sliceEnrichedMapping B C).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op
      (sliceZeroHomEquiv B C g) = sliceZeroHomEquiv B C g := by
    rw [hconst, op_id, CategoryTheory.Functor.map_id]
    rfl
  rw [hAB, hBC]
  change fst A.left Δ[0] ≫ f.left ≫ g.left =
    lift (fst A.left Δ[0] ≫ f.left) (snd A.left Δ[0]) ≫ fst B.left Δ[0] ≫ g.left
  rw [CartesianMonoidalCategory.lift_fst_assoc, Category.assoc]

/-- The simplicial category (`EnrichedOrdinaryCategory SSet`) structure on
`Over S`, extending `sliceSimplicialEnrichment S` so that `0`-simplices of
`sliceEnrichedMapping A B` recover ordinary morphisms `A ⟶ B`. -/
@[expose, instance_reducible]
def sliceSimplicialCategory (S : SSet.{u}) : SimplicialCategory (Over S) where
  toEnrichedCategory := sliceSimplicialEnrichment S
  homEquiv {A B} := (sliceZeroHomEquiv A B).trans (sliceEnrichedMapping A B).unitHomEquiv.symm
  homEquiv_id A := sliceUnitHomEquiv_id A
  homEquiv_comp f g := sliceUnitHomEquiv_comp f g

scoped[SimplicialUnstraightening] attribute [instance]
  HigherToposTheory.sliceSimplicialCategory

/-! ### Definition of `RFib S` (HTT Notation 2.2.3.8) -/

/-- The object property on `Over S` selecting maps `p : X ⟶ S` that are right
fibrations (HTT Notation 2.2.3.8). -/
abbrev rightFibrationProperty (S : SSet.{u}) : ObjectProperty (Over S) :=
  fun A ↦ rightFibrations A.hom

/-- **HTT Notation 2.2.3.8.** For every simplicial set `S`, `RFib S` denotes
the full subcategory of `Over S` (`(Set_Δ)_{/S}`) spanned by those maps
`X ⟶ S` which are right fibrations. It coincides definitionally with the shared
`RightFibrationSlice S`. -/
abbrev RFib (S : SSet.{u}) : Type (u + 1) :=
  RightFibrationSlice S

namespace RFib

variable {S : SSet.{u}}

/-- An object `A : Over S` satisfies `rightFibrationProperty S` if and only if
its structure map `A.hom` is a right fibration (`IsRightFibration`). -/
theorem mem_iff (A : Over S) : rightFibrationProperty S A ↔ IsRightFibration A.hom :=
  (isRightFibration_iff_rightFibrations A.hom).symm

/-- An object `A : Over S` satisfies `rightFibrationProperty S` if and only if
`rightFibrations A.hom`. -/
theorem mem_iff_rightFibrations (A : Over S) :
    rightFibrationProperty S A ↔ rightFibrations A.hom :=
  Iff.rfl

/-- A map `p : X ⟶ S` lies in `rightFibrationProperty S` if and only if `p` is
a right fibration. -/
theorem mem_overMk_iff {X : SSet.{u}} (p : X ⟶ S) :
    rightFibrationProperty S (Over.mk p) ↔ IsRightFibration p :=
  (isRightFibration_iff_rightFibrations p).symm

/-- Construct an object of `RFib S` from a map `p : X ⟶ S` satisfying
`IsRightFibration p`. -/
@[expose] def mk {X : SSet.{u}} (p : X ⟶ S) (hp : IsRightFibration p) : RFib S :=
  ⟨Over.mk p, (isRightFibration_iff_rightFibrations p).1 hp⟩

/-- Construct an object of `RFib S` from a map `p : X ⟶ S` in
`rightFibrations`. -/
@[expose] def ofRightFibrations {X : SSet.{u}} (p : X ⟶ S) (hp : rightFibrations p) : RFib S :=
  ⟨Over.mk p, hp⟩

/-- Every object of `RFib S` has a right fibration as its structure map. -/
theorem isRightFibration (A : RFib S) : IsRightFibration A.obj.hom :=
  (isRightFibration_iff_rightFibrations A.obj.hom).2 A.property

/-- Every object of `RFib S` has its structure map in `rightFibrations`. -/
theorem rightFibrations_hom (A : RFib S) : rightFibrations A.obj.hom :=
  A.property

/-- The full inclusion functor `RFib S ⥤ Over S`. -/
abbrev inclusion (S : SSet.{u}) : RFib S ⥤ Over S :=
  (rightFibrationProperty S).ι

/-- The inclusion `RFib S ⥤ Over S` is fully faithful. -/
@[expose] def fullyFaithfulInclusion (S : SSet.{u}) : (inclusion S).FullyFaithful :=
  (rightFibrationProperty S).fullyFaithfulι

/-! ### Simplicial category structure and Kan mapping spaces -/

/-- `RFib S` is a simplicial category (`EnrichedOrdinaryCategory SSet`),
extending `rightFibrationSliceEnrichment S` and inheriting the canonical
simplicial enrichment of `Over S`. -/
instance simplicialCategory (S : SSet.{u}) : SimplicialCategory (RFib S) where
  toEnrichedCategory := rightFibrationSliceEnrichment S
  homEquiv {A B} := (rightFibrationProperty S).fullyFaithfulι.homEquiv.trans
    ((sliceZeroHomEquiv A.obj B.obj).trans (sliceEnrichedMapping A.obj B.obj).unitHomEquiv.symm)
  homEquiv_id A := sliceUnitHomEquiv_id A.obj
  homEquiv_comp f g := sliceUnitHomEquiv_comp f.hom g.hom

/-- The simplicial mapping space in `RFib S` is the ambient slice mapping
simplicial set. -/
theorem sHom_eq (A B : RFib S) : (A ⟶[SSet.{u}] B) = sliceEnrichedMapping A.obj B.obj :=
  rfl

/-- The `0`-simplices of the mapping space `A ⟶[SSet] B` in `RFib S` identify
with ordinary slice morphisms `A.obj ⟶ B.obj` via `sliceZeroHomEquiv`. -/
theorem homEquiv'_apply {A B : RFib S} (f : A ⟶ B) :
    SimplicialCategory.homEquiv' A B f = sliceZeroHomEquiv A.obj B.obj f.hom := by
  change (sliceEnrichedMapping A.obj B.obj).unitHomEquiv
    ((sliceEnrichedMapping A.obj B.obj).unitHomEquiv.symm (sliceZeroHomEquiv A.obj B.obj f.hom)) = _
  exact Equiv.apply_symm_apply _ _

/-- The full inclusion `RFib S ⥤ Over S` as a simplicially enriched functor,
acting by the identity on simplicial mapping spaces. -/
@[expose] def inclusionEnriched (S : SSet.{u}) : EnrichedFunctor SSet.{u} (RFib S) (Over S) where
  obj A := A.obj
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp _ _ _ := by
    change eComp SSet _ _ _ ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp SSet _ _ _
    simp

/-- The simplicial mapping space between two objects of `RFib S` is isomorphic
to the space of sections `sectionSpace B.obj.hom A.obj.hom`. -/
@[expose] def sHomIsoSectionSpace (A B : RFib S) :
    (A ⟶[SSet.{u}] B) ≅ sectionSpace B.obj.hom A.obj.hom :=
  rightFibrationSliceHomIso A B

private theorem kanComplex_of_iso {A B : SSet.{u}} [A.KanComplex] (e : A ≅ B) : B.KanComplex := by
  apply (kanComplex_iff_hornFilling B).2
  intro n i f
  obtain ⟨l, hl⟩ := (kanComplex_iff_hornFilling A).1 inferInstance n i (f ≫ e.inv)
  exact ⟨l ≫ e.hom, by rw [← Category.assoc, hl, Category.assoc, Iso.inv_hom_id, Category.comp_id]⟩

/-- Every mapping space in `RFib S` is a Kan complex. -/
instance kanComplex_sHom (A B : RFib S) : (A ⟶[SSet.{u}] B).KanComplex := by
  let : (sectionSpace B.obj.hom A.obj.hom).KanComplex :=
    sectionSpace_kanComplex_of_rightFibration B.obj.hom B.property A.obj.hom
  exact kanComplex_of_iso (sHomIsoSectionSpace A B).symm

/-- Because every mapping space in `RFib S` is a Kan complex, the simplicial
nerve `SimplicialNerve (RFib S)` is a quasicategory (HTT Proposition 1.1.5.10). -/
instance quasicategory_simplicialNerve (S : SSet.{u}) :
    (SimplicialNerve (RFib S)).Quasicategory :=
  SimplicialNerve.quasicategory (RFib S)

/-! ### Exact agreement with contravariant fibrant objects -/

/-- **HTT Notation 2.2.3.8 (forward direction, from Proposition 2.1.4.9).**
Every fibrant object of the contravariant model structure on `Over S` belongs
to `RFib S`. -/
theorem mem_of_isFibrant [ModelCategory (Over S)]
    (hF : fibrations (Over S) = contravariantHFibrations S) {A : Over S} (hA : IsFibrant A) :
    rightFibrationProperty S A :=
  (isFibrant_iff_rightFibrations hF A).1 hA

/-- **HTT Notation 2.2.3.8 (converse direction, from Corollary 2.2.3.12).**
Every object of `RFib S` is fibrant in the contravariant model structure on
`Over S`. -/
theorem isFibrant_of_mem [ModelCategory (Over S)]
    (hF : fibrations (Over S) = contravariantHFibrations S) {A : Over S}
    (hA : rightFibrationProperty S A) : IsFibrant A :=
  (isFibrant_iff_rightFibrations hF A).2 hA

/-- Every object of `RFib S` is fibrant in the contravariant model structure on
`Over S`. -/
theorem isFibrant [ModelCategory (Over S)]
    (hF : fibrations (Over S) = contravariantHFibrations S) (A : RFib S) :
    IsFibrant A.obj :=
  isFibrant_of_mem hF A.property

/-- Every object of `RFib S` is cofibrant in the contravariant model structure
on `Over S`. -/
theorem isCofibrant [ModelCategory (Over S)]
    (hC : cofibrations (Over S) = contravariantCofibrations S) (A : RFib S) :
    IsCofibrant A.obj := by
  rw [isCofibrant_iff, cofibration_iff, hC, contravariantCofibrations_iff]
  exact (initialIsInitial.isInitialObj (Over.forget S)).mono_from _

/-- **HTT Notation 2.2.3.8 (exact contravariant fibrancy equivalence).**
Combining Proposition 2.1.4.9 and Corollary 2.2.3.12, an object `A : Over S`
belongs to `RFib S` if and only if `A` is fibrant in any model structure on
`Over S` with the printed contravariant fibrations. -/
theorem mem_iff_isFibrant [ModelCategory (Over S)]
    (hF : fibrations (Over S) = contravariantHFibrations S) (A : Over S) :
    rightFibrationProperty S A ↔ IsFibrant A :=
  (isFibrant_iff_rightFibrations hF A).symm

/-- **HTT Notation 2.2.3.8 (for a map `p : X ⟶ S`).**
`Over.mk p` lies in `RFib S` if and only if `Over.mk p` is fibrant in the
contravariant model structure on `Over S`. -/
theorem mem_overMk_iff_isFibrant [ModelCategory (Over S)]
    (hF : fibrations (Over S) = contravariantHFibrations S) {X : SSet.{u}} (p : X ⟶ S) :
    rightFibrationProperty S (Over.mk p) ↔ IsFibrant (Over.mk p) :=
  rightFibrations_iff_isFibrant_overMk hF p

/-- Since every object of the contravariant model structure is cofibrant, an
object of `Over S` belongs to `RFib S` if and only if it is bifibrant. -/
theorem mem_iff_isCofibrant_and_isFibrant [ModelCategory (Over S)]
    (hC : cofibrations (Over S) = contravariantCofibrations S)
    (hF : fibrations (Over S) = contravariantHFibrations S) (A : Over S) :
    rightFibrationProperty S A ↔ IsCofibrant A ∧ IsFibrant A := by
  rw [← contravariantTerminalTriangle_fibration_iff_bifibrant hC hF A]
  exact (contravariantHFibrations_terminal_iff_rightFibrations _).symm

/-- Model-instance-free form of the contravariant fibrancy equivalence:
`A : Over S` belongs to `RFib S` if and only if its terminal map
`contravariantTerminalTriangle A` is a contravariant fibration (the defining
predicate of `ContravariantBifibrantSlice S`). -/
theorem mem_iff_contravariantBifibrant (A : Over S) :
    rightFibrationProperty S A ↔ contravariantHFibrations S (contravariantTerminalTriangle A) :=
  (contravariantHFibrations_terminal_iff_rightFibrations _).symm

/-- The inverse enriched functor from `RFib S` to
`ContravariantBifibrantSlice S`, acting as the identity on underlying slice
objects and simplicial mapping spaces. -/
@[expose] def toContravariantBifibrant (S : SSet.{u}) :
    EnrichedFunctor SSet.{u} (RFib S) (ContravariantBifibrantSlice S) where
  obj A := ⟨A.obj, (mem_iff_contravariantBifibrant A.obj).1 A.property⟩
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp _ _ _ := by
    change eComp SSet _ _ _ ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp SSet _ _ _
    simp

/-- `toContravariantBifibrant S` followed by
`contravariantBifibrantToRightFibration S` is strictly the identity enriched
functor on `RFib S`. -/
theorem toContravariantBifibrant_comp (S : SSet.{u}) :
    (toContravariantBifibrant S).comp SSet.{u} (contravariantBifibrantToRightFibration S) =
      EnrichedFunctor.id SSet.{u} (RFib S) :=
  EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) (fun _ _ ↦ by
    simp [EnrichedFunctor.comp, EnrichedFunctor.id, toContravariantBifibrant,
      contravariantBifibrantToRightFibration])

/-- `contravariantBifibrantToRightFibration S` followed by
`toContravariantBifibrant S` is strictly the identity enriched functor on
`ContravariantBifibrantSlice S`. -/
theorem contravariantBifibrantToRightFibration_comp (S : SSet.{u}) :
    (contravariantBifibrantToRightFibration S).comp SSet.{u} (toContravariantBifibrant S) =
      EnrichedFunctor.id SSet.{u} (ContravariantBifibrantSlice S) :=
  EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) (fun _ _ ↦ by
    simp [EnrichedFunctor.comp, EnrichedFunctor.id, toContravariantBifibrant,
      contravariantBifibrantToRightFibration])

/-- Ordinary equivalence of categories between `RFib S` and
`ContravariantBifibrantSlice S`. -/
@[expose] def equivContravariantBifibrant (S : SSet.{u}) : RFib S ≌ ContravariantBifibrantSlice S where
  functor :=
    { obj A := ⟨A.obj, (mem_iff_contravariantBifibrant A.obj).1 A.property⟩
      map f := ObjectProperty.homMk f.hom }
  inverse :=
    { obj A := ⟨A.obj, rightFibration_of_bifibrantSlice A⟩
      map f := ObjectProperty.homMk f.hom }
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by
    simp only [Functor.id_obj, Functor.comp_obj, Iso.refl_hom, Category.comp_id, Category.id_comp]
    rfl)
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by
    simp only [Functor.id_obj, Functor.comp_obj, Iso.refl_hom, Category.comp_id, Category.id_comp]
    rfl)

/-- For any model structure on `Over S` with the printed contravariant
fibrations, `RFib S` is equivalent to the full subcategory of fibrant objects of
`Over S`. -/
@[expose] def equivContravariantFibrant (S : SSet.{u}) [ModelCategory (Over S)]
    (hF : fibrations (Over S) = contravariantHFibrations S) :
    RFib S ≌ ObjectProperty.FullSubcategory (IsFibrant (C := Over S)) where
  functor :=
    { obj A := ⟨A.obj, isFibrant hF A⟩
      map f := ObjectProperty.homMk f.hom }
  inverse :=
    { obj A := ⟨A.obj, mem_of_isFibrant hF A.property⟩
      map f := ObjectProperty.homMk f.hom }
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by
    simp only [Functor.id_obj, Functor.comp_obj, Iso.refl_hom, Category.comp_id, Category.id_comp]
    rfl)
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by
    simp only [Functor.id_obj, Functor.comp_obj, Iso.refl_hom, Category.comp_id, Category.id_comp]
    rfl)

/-! ### Closure under isomorphisms and pullback base change -/

/-- `RFib S` is closed under isomorphisms in `Over S`. -/
instance isClosedUnderIsomorphisms (S : SSet.{u}) :
    (rightFibrationProperty S).IsClosedUnderIsomorphisms where
  of_iso {A B} e hA := by
    let α : Arrow.mk A.hom ≅ Arrow.mk B.hom :=
      Arrow.isoMk ((Over.forget S).mapIso e) (Iso.refl S) (by simp)
    exact (rightFibrations.arrow_mk_iso_iff α).1 hA

/-- Membership in `RFib S` is invariant under isomorphisms in `Over S`. -/
theorem mem_iff_of_iso {A B : Over S} (e : A ≅ B) :
    rightFibrationProperty S A ↔ rightFibrationProperty S B :=
  ⟨fun h ↦ (rightFibrationProperty S).prop_of_iso e h,
    fun h ↦ (rightFibrationProperty S).prop_of_iso e.symm h⟩

/-- Right fibrations are closed under arbitrary pullback squares. -/
theorem mem_of_isPullback {S' X' X : SSet.{u}} {f : S' ⟶ S} {p : X ⟶ S} {p' : X' ⟶ S'}
    {g : X' ⟶ X} (sq : IsPullback g p' p f) (hp : rightFibrationProperty S (Over.mk p)) :
    rightFibrationProperty S' (Over.mk p') :=
  rightFibrations.of_isPullback sq hp

/-- `RFib` is closed under base change `Over.pullback f` along any map of
simplicial sets `f : S' ⟶ S`. -/
theorem mem_pullback {S' : SSet.{u}} (f : S' ⟶ S) {A : Over S}
    (hA : rightFibrationProperty S A) :
    rightFibrationProperty S' ((Over.pullback f).obj A) :=
  rightFibrations.of_isPullback (IsPullback.of_hasPullback A.hom f) hA

/-- The pullback functor `RFib S ⥤ RFib S'` induced by any map of simplicial
sets `f : S' ⟶ S`. -/
@[expose] def pullback {S' : SSet.{u}} (f : S' ⟶ S) : RFib S ⥤ RFib S' :=
  (rightFibrationProperty S').lift (inclusion S ⋙ Over.pullback f)
    (fun A ↦ mem_pullback f A.property)

/-- On underlying slice objects, `RFib.pullback f` acts as `Over.pullback f`. -/
theorem pullback_obj_obj {S' : SSet.{u}} (f : S' ⟶ S) (A : RFib S) :
    ((pullback f).obj A).obj = (Over.pullback f).obj A.obj :=
  rfl

/-- `RFib.pullback f` commutes strictly with the full inclusions into `Over`. -/
theorem pullback_comp_inclusion {S' : SSet.{u}} (f : S' ⟶ S) :
    pullback f ⋙ inclusion S' = inclusion S ⋙ Over.pullback f :=
  rfl

/-- On morphisms, `RFib.pullback f` acts as `(Over.pullback f).map`. -/
theorem pullback_map_hom {S' : SSet.{u}} (f : S' ⟶ S) {A B : RFib S} (u : A ⟶ B) :
    ((pullback f).map u).hom = (Over.pullback f).map u.hom :=
  rfl

/-- Pull back a parameterized slice map along `f : S' ⟶ S`. -/
@[expose] def pullbackParameterizedMap {S' : SSet.{u}} (f : S' ⟶ S) {A B : Over S} {I : SSet.{u}}
    (a : SliceParameterizedMap A B I) :
    SliceParameterizedMap ((Over.pullback f).obj A) ((Over.pullback f).obj B) I :=
  ⟨Limits.pullback.lift
      ((Limits.pullback.fst A.hom f ▷ I) ≫ a.val)
      (fst (Limits.pullback A.hom f) I ≫ Limits.pullback.snd A.hom f)
      (by
        rw [Category.assoc, a.property, ← Category.assoc,
          CartesianMonoidalCategory.whiskerRight_fst, Category.assoc, Category.assoc,
          Limits.pullback.condition (f := A.hom) (g := f)]),
    Limits.pullback.lift_snd _ _ _⟩

/-- The simplicial map on slice mapping spaces induced by base change along `f : S' ⟶ S`. -/
@[expose] def pullbackEnrichedHom {S' : SSet.{u}} (f : S' ⟶ S) (A B : Over S) :
    sliceEnrichedMapping A B ⟶
      sliceEnrichedMapping ((Over.pullback f).obj A) ((Over.pullback f).obj B) where
  app _ := ↾fun a ↦ pullbackParameterizedMap f a
  naturality _ _ r := by
    apply ConcreteCategory.hom_ext
    intro a
    apply Subtype.ext
    apply Limits.pullback.hom_ext
    · change Limits.pullback.lift _ _ _ ≫ Limits.pullback.fst B.hom f =
        (Limits.pullback A.hom f ◁ stdSimplex.map r.unop) ≫
          Limits.pullback.lift _ _ _ ≫ Limits.pullback.fst B.hom f
      rw [Limits.pullback.lift_fst, Limits.pullback.lift_fst]
      change (Limits.pullback.fst A.hom f ▷ _) ≫ (A.left ◁ stdSimplex.map r.unop) ≫ a.val =
        (Limits.pullback A.hom f ◁ stdSimplex.map r.unop) ≫
          (Limits.pullback.fst A.hom f ▷ _) ≫ a.val
      rw [← Category.assoc, ← Category.assoc, whisker_exchange]
    · change Limits.pullback.lift _ _ _ ≫ Limits.pullback.snd B.hom f =
        (Limits.pullback A.hom f ◁ stdSimplex.map r.unop) ≫
          Limits.pullback.lift _ _ _ ≫ Limits.pullback.snd B.hom f
      rw [Limits.pullback.lift_snd, Limits.pullback.lift_snd,
        CartesianMonoidalCategory.whiskerLeft_fst_assoc]

/-- Base change along any simplicial map `f : S' ⟶ S` as a simplicially
enriched functor `RFib S ⟶ RFib S'`. -/
@[expose] def pullbackEnriched {S' : SSet.{u}} (f : S' ⟶ S) :
    EnrichedFunctor SSet.{u} (RFib S) (RFib S') where
  obj := (pullback f).obj
  map A B := pullbackEnrichedHom f A.obj B.obj
  map_id A := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨⟩
    apply Subtype.ext
    apply Limits.pullback.hom_ext
    · change Limits.pullback.lift _ _ _ ≫ Limits.pullback.fst A.obj.hom f =
        fst (Limits.pullback A.obj.hom f) _ ≫ Limits.pullback.fst A.obj.hom f
      rw [Limits.pullback.lift_fst]
      change (Limits.pullback.fst A.obj.hom f ▷ _) ≫ fst A.obj.left _ = _
      exact CartesianMonoidalCategory.whiskerRight_fst _ _
    · change Limits.pullback.lift _ _ _ ≫ Limits.pullback.snd A.obj.hom f =
        fst (Limits.pullback A.obj.hom f) _ ≫ Limits.pullback.snd A.obj.hom f
      rw [Limits.pullback.lift_snd]
  map_comp A B C := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨a, b⟩
    apply Subtype.ext
    apply Limits.pullback.hom_ext
    · change Limits.pullback.lift _ _ _ ≫ Limits.pullback.fst C.obj.hom f =
        lift (Limits.pullback.lift _ _ _) (snd _ _) ≫
          Limits.pullback.lift _ _ _ ≫ Limits.pullback.fst C.obj.hom f
      rw [Limits.pullback.lift_fst, Limits.pullback.lift_fst]
      have hwhisker : lift (pullbackParameterizedMap f a).val (snd _ _) ≫
          (Limits.pullback.fst B.obj.hom f ▷ _) =
        (Limits.pullback.fst A.obj.hom f ▷ _) ≫ lift a.val (snd _ _) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [pullbackParameterizedMap]
        · simp
      rw [← Category.assoc]
      exact (congrArg (· ≫ b.val) hwhisker).symm.trans (Category.assoc _ _ _)
    · change Limits.pullback.lift _ _ _ ≫ Limits.pullback.snd C.obj.hom f =
        lift (pullbackParameterizedMap f a).val (snd (Limits.pullback A.obj.hom f) _) ≫
          Limits.pullback.lift _ _ _ ≫ Limits.pullback.snd C.obj.hom f
      rw [Limits.pullback.lift_snd, Limits.pullback.lift_snd]
      exact ((CartesianMonoidalCategory.lift_fst_assoc (pullbackParameterizedMap f a).val
        (snd _ _) (Limits.pullback.snd B.obj.hom f)).trans
        (pullbackParameterizedMap f a).property).symm

/-- On `0`-simplices, `pullbackEnriched f` agrees with `(RFib.pullback f).map`. -/
theorem pullbackEnriched_map_zero {S' : SSet.{u}} (f : S' ⟶ S) {A B : RFib S} (u : A ⟶ B) :
    ((pullbackEnriched f).map A B).app (op ⦋0⦌) (SimplicialCategory.homEquiv' A B u) =
      SimplicialCategory.homEquiv' ((pullback f).obj A) ((pullback f).obj B)
        ((pullback f).map u) := by
  rw [homEquiv'_apply, homEquiv'_apply]
  have hfst : ((Over.pullback f).map u.hom).left ≫ Limits.pullback.fst B.obj.hom f =
      Limits.pullback.fst A.obj.hom f ≫ u.hom.left :=
    Limits.pullback.lift_fst _ _ _
  have hsnd : ((Over.pullback f).map u.hom).left ≫ Limits.pullback.snd B.obj.hom f =
      Limits.pullback.snd A.obj.hom f :=
    Limits.pullback.lift_snd _ _ _
  apply Subtype.ext
  apply Limits.pullback.hom_ext
  · change Limits.pullback.lift _ _ _ ≫ Limits.pullback.fst B.obj.hom f =
      (fst (Limits.pullback A.obj.hom f) Δ[0] ≫ ((Over.pullback f).map u.hom).left) ≫
        Limits.pullback.fst B.obj.hom f
    rw [Limits.pullback.lift_fst, Category.assoc, hfst]
    change (Limits.pullback.fst A.obj.hom f ▷ Δ[0]) ≫ fst A.obj.left Δ[0] ≫ u.hom.left = _
    rw [CartesianMonoidalCategory.whiskerRight_fst_assoc]
  · change Limits.pullback.lift _ _ _ ≫ Limits.pullback.snd B.obj.hom f =
      (fst (Limits.pullback A.obj.hom f) Δ[0] ≫ ((Over.pullback f).map u.hom).left) ≫
        Limits.pullback.snd B.obj.hom f
    rw [Limits.pullback.lift_snd, Category.assoc, hsnd]

/-- The induced functor of quasicategories `SimplicialNerve (RFib S) ⟶ SimplicialNerve (RFib S')`
associated to base change along `f : S' ⟶ S`. -/
@[expose] def pullbackNerveMap {S' : SSet.{u}} (f : S' ⟶ S) :
    SimplicialNerve (RFib S) ⟶ SimplicialNerve (RFib S') :=
  SimplicialNerve.map (pullbackEnriched f)

end RFib

end

end HigherToposTheory
