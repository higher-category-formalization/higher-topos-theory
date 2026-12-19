module

public import HigherToposTheory.Chapter1.GeometricKanComparison
import Mathlib.CategoryTheory.HomCongr

/-!
# Localized maps into Kan complexes

For a simplicial set `X` and a Kan complex `Y`, the morphisms from `X` to `Y`
in the geometric homotopy category are the ordinary simplicial homotopy
classes of maps `X ⟶ Y`. The anodyne replacement of `X` lets maps into `Y`
extend, and the replacement of `Y` represents the same object in the
homotopy category of Kan complexes. This supplies the map comparison used to
express the sphere condition of filteredness in the homotopy category
([HTT Remark 5.3.1.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=400)).
-/

public section

open CategoryTheory Limits SSet HomotopicalAlgebra
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.KanHomotopyCategory
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

private theorem exists_extension_along_kanReplacementUnit {X Y : SSet.{u}}
    [Y.KanComplex] (f : X ⟶ Y) :
    ∃ t : kanReplacement.obj X ⟶ Y, kanReplacementUnit.app X ≫ t = f := by
  have sq : CommSq f (kanReplacementUnit.app X) (terminal.from Y)
      (terminal.from (kanReplacement.obj X)) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  obtain ⟨fill⟩ :=
    ((anodyneExtensions_kanReplacementUnit X (terminal.from Y) (mem_fibrations _)).sq_hasLift
      sq).exists_lift
  exact ⟨fill.l, fill.fac_left⟩

private def kanReplacementClassIso (Y : KanHomotopyCategory.{u}) :
    Y ≅ toKanHomotopyCategory.obj Y.obj := by
  let i := classOf (X := Y) (Y := replacementClassObj Y.obj) (kanReplacementUnit.app Y.obj)
  have hi : IsIso i := (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2
    (hasSimplicialHomotopyInverse_kanReplacementUnit Y.obj)
  exact @asIso _ _ _ _ i hi

private theorem toKanHomotopyCategory_map_eq_classOf_extension {X : SSet.{u}}
    {Y : KanHomotopyCategory.{u}} (f : X ⟶ Y.obj) (t : kanReplacement.obj X ⟶ Y.obj)
    (ht : kanReplacementUnit.app X ≫ t = f) :
    toKanHomotopyCategory.map f =
      classOf (X := replacementClassObj X) (Y := Y) t ≫ (kanReplacementClassIso Y).hom := by
  change classOf (X := replacementClassObj X) (Y := replacementClassObj Y.obj)
      (kanReplacement.map f) = classOf t ≫ classOf (kanReplacementUnit.app Y.obj)
  let : (kanReplacement.obj Y.obj).KanComplex := kanComplex_kanReplacement Y.obj
  have h : kanReplacementUnit.app X ≫ kanReplacement.map f =
      kanReplacementUnit.app X ≫ (t ≫ kanReplacementUnit.app Y.obj) := by
    rw [← Category.assoc, ht]
    exact (kanReplacementUnit.naturality f).symm
  obtain ⟨H, _, h₀, h₁⟩ := exists_cylinderExtension_of_anodyne _
    (anodyneExtensions_kanReplacementUnit X) (kanReplacement.map f)
    (t ≫ kanReplacementUnit.app Y.obj)
    (CartesianMonoidalCategory.fst X Δ[1] ≫ kanReplacementUnit.app X ≫ kanReplacement.map f)
    (SSet.ι₀_fst_assoc _ _) ((SSet.ι₁_fst_assoc _ _).trans h)
  exact ((classOf_eq_iff_homotopy (X := replacementClassObj X)
    (Y := replacementClassObj Y.obj) _ _).2 ⟨simplicialHomotopyOfCylinder H h₀ h₁⟩).trans
      (classOf_comp (X := replacementClassObj X) (Y := Y)
        (Z := replacementClassObj Y.obj) t (kanReplacementUnit.app Y.obj))

private theorem surjective_toKanHomotopyCategory_map {X Y : SSet.{u}} [Y.KanComplex] :
    Function.Surjective (toKanHomotopyCategory.map (X := X) (Y := Y)) := by
  intro k
  let B : KanHomotopyCategory.{u} := ⟨Y, inferInstance⟩
  obtain ⟨t, ht⟩ := Quot.mk_surjective (k ≫ (kanReplacementClassIso B).inv)
  refine ⟨kanReplacementUnit.app X ≫ t, ?_⟩
  rw [toKanHomotopyCategory_map_eq_classOf_extension (Y := B) _ t rfl]
  change Quot.mk _ t ≫ (kanReplacementClassIso B).hom = k
  rw [ht, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Equality in the Kan homotopy category is simplicial homotopy for maps into a Kan complex. -/
theorem toKanHomotopyCategory_map_eq_iff_homotopy {X Y : SSet.{u}} [Y.KanComplex]
    (f g : X ⟶ Y) :
    toKanHomotopyCategory.map f = toKanHomotopyCategory.map g ↔
      Nonempty (SSet.Homotopy f g) := by
  constructor
  · intro h
    let B : KanHomotopyCategory.{u} := ⟨Y, inferInstance⟩
    obtain ⟨t, ht⟩ := exists_extension_along_kanReplacementUnit f
    obtain ⟨s, hs⟩ := exists_extension_along_kanReplacementUnit g
    have he := (toKanHomotopyCategory_map_eq_classOf_extension (Y := B) f t ht).symm.trans
      (h.trans (toKanHomotopyCategory_map_eq_classOf_extension (Y := B) g s hs))
    obtain ⟨H⟩ := (classOf_eq_iff_homotopy _ _).1 ((cancel_mono _).1 he)
    simpa only [ht, hs] using homotopy_precomp (kanReplacementUnit.app X) H
  · rintro ⟨H⟩
    exact map_eq_of_homotopy_of_inverts_anodyneExtensions toKanHomotopyCategory
      (fun _ _ _ hi ↦ isIso_toKanHomotopyCategory_map_of_anodyneExtensions hi) H

variable {D : Type*} [Category* D]
variable (L : SSet.{u} ⥤ D) [L.IsLocalization simplicialGeometricWeakEquivalences]

private def localizedKanHomEquiv (X Y : SSet.{u}) :
    (toKanHomotopyCategory.obj X ⟶ toKanHomotopyCategory.obj Y) ≃ (L.obj X ⟶ L.obj Y) :=
  let E := Localization.uniq toKanHomotopyCategory L simplicialGeometricWeakEquivalences
  let e := Localization.compUniqFunctor toKanHomotopyCategory L
    simplicialGeometricWeakEquivalences
  E.fullyFaithfulFunctor.homEquiv.trans (Iso.homCongr (e.app X) (e.app Y))

private theorem localizedKanHomEquiv_map {X Y : SSet.{u}} (f : X ⟶ Y) :
    localizedKanHomEquiv L X Y (toKanHomotopyCategory.map f) = L.map f := by
  let e := Localization.compUniqFunctor toKanHomotopyCategory L
    simplicialGeometricWeakEquivalences
  change e.inv.app X ≫ (toKanHomotopyCategory ⋙ _).map f ≫ e.hom.app Y = L.map f
  rw [e.hom.naturality f, ← Category.assoc, e.inv_hom_id_app, Category.id_comp]

/-- Every morphism into a Kan complex in the geometric localization has a simplicial
representative, for an arbitrary simplicial source. -/
theorem surjective_map_into_kan_of_geometric_localization {X Y : SSet.{u}} [Y.KanComplex] :
    Function.Surjective (L.map (X := X) (Y := Y)) := by
  intro k
  obtain ⟨f, hf⟩ := surjective_toKanHomotopyCategory_map ((localizedKanHomEquiv L X Y).symm k)
  exact ⟨f, by rw [← localizedKanHomEquiv_map L f, hf, Equiv.apply_symm_apply]⟩

/-- Two maps into a Kan complex agree in the geometric localization exactly when
they are simplicially homotopic. -/
theorem map_into_kan_eq_iff_homotopy_of_geometric_localization {X Y : SSet.{u}} [Y.KanComplex]
    (f g : X ⟶ Y) : L.map f = L.map g ↔ Nonempty (SSet.Homotopy f g) := by
  rw [← localizedKanHomEquiv_map L f, ← localizedKanHomEquiv_map L g, Equiv.apply_eq_iff_eq]
  exact toKanHomotopyCategory_map_eq_iff_homotopy f g

/-- The quotient of simplicial maps by simplicial homotopy, used for Kan targets. -/
abbrev SimplicialHomotopyClasses (X Y : SSet.{u}) :=
  Quot (fun f g : X ⟶ Y ↦ Nonempty (SSet.Homotopy f g))

/-- The map sending a simplicial homotopy class into a Kan complex to the corresponding
morphism in any geometric localization is a bijection. -/
def simplicialHomotopyClassesEquivLocalizedHom (X Y : SSet.{u}) [Y.KanComplex] :
    SimplicialHomotopyClasses X Y ≃ (L.obj X ⟶ L.obj Y) := by
  let forward : SimplicialHomotopyClasses X Y → (L.obj X ⟶ L.obj Y) :=
    Quot.lift (fun f ↦ L.map f)
      (fun f g h ↦ (map_into_kan_eq_iff_homotopy_of_geometric_localization L f g).2 h)
  refine Equiv.ofBijective forward ⟨?_, ?_⟩
  · intro a b
    obtain ⟨f, rfl⟩ := Quot.mk_surjective a
    obtain ⟨g, rfl⟩ := Quot.mk_surjective b
    exact fun h ↦ Quot.sound ((map_into_kan_eq_iff_homotopy_of_geometric_localization L f g).1 h)
  · intro k
    obtain ⟨f, hf⟩ := surjective_map_into_kan_of_geometric_localization L k
    exact ⟨Quot.mk _ f, hf⟩

@[simp]
theorem simplicialHomotopyClassesEquivLocalizedHom_mk {X Y : SSet.{u}} [Y.KanComplex]
    (f : X ⟶ Y) : simplicialHomotopyClassesEquivLocalizedHom L X Y (Quot.mk _ f) = L.map f := by
  rfl

end

end HigherToposTheory
