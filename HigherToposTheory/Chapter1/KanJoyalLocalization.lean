module

public import HigherToposTheory.Chapter1.BousfieldLocalizationDerived
public import HigherToposTheory.Chapter1.KanJoyalModelComparison
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter4.SingularGroupoidCompletion
import HigherToposTheory.Chapter5.JoyalHomotopyPullbacks

/-!
# The homotopy theory of spaces as a localization of the homotopy theory of `∞`-categories

[HTT Remark 1.2.5.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=54), April 2017,
printed pp. 36–37. The category of simplicial sets carries the Joyal model structure, whose
homotopy theory is that of `∞`-categories, and the Kan–Quillen model structure, whose homotopy
theory is that of spaces. The file proves the assertions of the remark.

* The two structures have the same cofibrations, the monomorphisms
  (`joyal_kanQuillen_cofibrations`, proved earlier).
* The Joyal structure has strictly fewer weak equivalences
  (`joyal_weakEquivalences_lt_kanQuillen`) and strictly more fibrant objects, all
  quasicategories and not only the Kan complexes (`kanQuillen_isFibrant_iff_kanComplex`,
  `kanQuillen_isFibrant_lt_joyal`). The map `Δ[1] ⟶ Δ[0]` and the object `Δ[1]` show that the
  inclusions are strict.
* The Kan–Quillen structure is a left Bousfield localization of the Joyal structure
  (`kanQuillenBousfieldLocalization`), so the identity functor is a Quillen adjunction between
  them (`joyal_kanQuillen_identity_isQuillen`, proved earlier).
* On homotopy categories the left derived functor `joyalToKanHoCat` of the identity is the
  localization functor which inverts the weak homotopy equivalences, and the right derived functor
  `kanToJoyalHoCat` is fully faithful with essential image the Kan complexes. The latter plays the
  role of the inclusion `i` of Kan complexes into `∞`-categories. The former plays the role of its
  left adjoint: the unit at `S` is the map `S ⟶ Sing |S|`.

These statements concern homotopy categories. The universal property of `S ⟶ Sing |S|` on whole
mapping spaces is `hasSimplicialHomotopyInverse_pre_singularRealizationUnit`.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

/-! ### Fibrant objects and weak equivalences of the two model structures -/

/-- The fibrant objects of the Kan–Quillen model structure are the Kan complexes. -/
theorem kanQuillen_isFibrant_iff_kanComplex (X : SSet.{u}) :
    modelIsFibrant kanQuillenModelCategory.{u} X ↔ X.KanComplex :=
  Iff.rfl

/-- Every fibrant object of the Kan–Quillen model structure is fibrant for the Joyal model
structure, and `Δ[1]` is fibrant only for the latter. -/
theorem kanQuillen_isFibrant_lt_joyal :
    (∀ X : SSet.{u}, modelIsFibrant kanQuillenModelCategory.{u} X →
      modelIsFibrant joyalModelCategory.{u} X) ∧
    modelIsFibrant joyalModelCategory.{u} Δ[1] ∧
      ¬ modelIsFibrant kanQuillenModelCategory.{u} Δ[1] := by
  refine ⟨fun X hX ↦ ?_, ?_, not_kanComplex_stdSimplex_one⟩
  · have : X.KanComplex := hX
    exact (joyalModelCategory_isFibrant_iff X).2 inferInstance
  · exact (joyalModelCategory_isFibrant_iff _).2 inferInstance

/-- Every weak equivalence of the Joyal model structure is one of the Kan–Quillen model
structure, and `Δ[1] ⟶ Δ[0]` is a weak equivalence only for the latter. -/
theorem joyal_weakEquivalences_lt_kanQuillen :
    modelWeakEquivalences joyalModelCategory.{u} <
      modelWeakEquivalences kanQuillenModelCategory.{u} := by
  refine lt_of_le_of_ne joyal_weakEquivalences_le_kanQuillen fun he ↦ ?_
  let f := stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})
  have hf : modelWeakEquivalences kanQuillenModelCategory.{u} f :=
    simplicialGeometricWeakEquivalences_stdSimplex f
  rw [← he] at hf
  change (@weakEquivalences SSet.{u} _ joyalModelCategory.categoryWithWeakEquivalences) f at hf
  rw [joyalModelCategory_classes.{u}.2.1] at hf
  exact SimplicialMap.not_isCategoricalEquivalence_stdSimplex_one_toPoint
    (.of_categoricalEquivalences _ hf)

/-! ### The localization -/

/-- The Kan–Quillen model structure is a left Bousfield localization of the Joyal model
structure. -/
@[expose] noncomputable def kanQuillenBousfieldLocalization :
    @LeftBousfieldLocalization SSet.{u} _ joyalModelCategory.{u} :=
  @LeftBousfieldLocalization.mk SSet.{u} _ joyalModelCategory.{u} kanQuillenModelCategory.{u}
    joyal_kanQuillen_cofibrations.symm joyal_weakEquivalences_le_kanQuillen

/-- The homotopy category of the Joyal model structure, that is, of `∞`-categories. -/
abbrev JoyalHoCat : Type (u + 1) :=
  (modelWeakEquivalences joyalModelCategory.{u}).Localization

/-- The homotopy category of the Kan–Quillen model structure, that is, of spaces. -/
abbrev KanQuillenHoCat : Type (u + 1) :=
  (modelWeakEquivalences kanQuillenModelCategory.{u}).Localization

/-- The functor from simplicial sets to the homotopy category of `∞`-categories. -/
abbrev toJoyalHoCat : SSet.{u} ⥤ JoyalHoCat.{u} :=
  (modelWeakEquivalences joyalModelCategory.{u}).Q

/-- The functor from simplicial sets to the homotopy category of spaces. -/
abbrev toKanQuillenHoCat : SSet.{u} ⥤ KanQuillenHoCat.{u} :=
  (modelWeakEquivalences kanQuillenModelCategory.{u}).Q

/-- A map of simplicial sets is invertible in the homotopy category of `∞`-categories exactly when
it is a categorical equivalence. -/
theorem isIso_toJoyalHoCat_map_iff {X Y : SSet.{u}} (f : X ⟶ Y) :
    IsIso (toJoyalHoCat.map f) ↔ SimplicialMap.IsCategoricalEquivalence f := by
  let := joyalModelCategory.{u}
  refine (weakEquivalence_iff_localization_isIso f).symm.trans ((weakEquivalence_iff f).trans ?_)
  rw [joyalModelCategory_classes.{u}.2.1]
  exact (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences f).symm

/-- A map of simplicial sets is invertible in the homotopy category of spaces exactly when it is a
weak homotopy equivalence. -/
theorem isIso_toKanQuillenHoCat_map_iff {X Y : SSet.{u}} (f : X ⟶ Y) :
    IsIso (toKanQuillenHoCat.map f) ↔ simplicialGeometricWeakEquivalences f := by
  let := kanQuillenModelCategory.{u}
  exact (weakEquivalence_iff_localization_isIso f).symm.trans (weakEquivalence_iff f)

/-- The left derived functor of the identity, from the homotopy category of `∞`-categories to
that of spaces. -/
noncomputable abbrev joyalToKanHoCat : JoyalHoCat.{u} ⥤ KanQuillenHoCat.{u} :=
  @LeftBousfieldLocalization.leftDerivedIdentity SSet.{u} _ joyalModelCategory.{u}
    kanQuillenBousfieldLocalization.{u}

/-- The right derived functor of the identity, from the homotopy category of spaces to that of
`∞`-categories. -/
noncomputable abbrev kanToJoyalHoCat : KanQuillenHoCat.{u} ⥤ JoyalHoCat.{u} :=
  @LeftBousfieldLocalization.rightDerivedIdentity SSet.{u} _ joyalModelCategory.{u}
    kanQuillenBousfieldLocalization.{u}

/-- The derived adjunction of the identity Quillen adjunction. -/
noncomputable abbrev joyalKanHoCatAdjunction :
    joyalToKanHoCat.{u} ⊣ kanToJoyalHoCat.{u} :=
  @LeftBousfieldLocalization.derivedIdentityAdjunction SSet.{u} _ joyalModelCategory.{u}
    kanQuillenBousfieldLocalization.{u}

/-- The left derived functor does nothing to simplicial sets and maps between them. -/
noncomputable def joyalToKanHoCatIso :
    toJoyalHoCat.{u} ⋙ joyalToKanHoCat.{u} ≅ toKanQuillenHoCat.{u} :=
  @LeftBousfieldLocalization.leftDerivedIdentityIso SSet.{u} _ joyalModelCategory.{u}
    kanQuillenBousfieldLocalization.{u}

/-- The homotopy category of spaces is the localization of the homotopy category of
`∞`-categories at the classes of the weak homotopy equivalences. -/
instance joyalToKanHoCat_isLocalization : joyalToKanHoCat.{u}.IsLocalization
    (simplicialGeometricWeakEquivalences.{u}.map toJoyalHoCat.{u}) :=
  @LeftBousfieldLocalization.leftDerivedIdentity_isLocalization SSet.{u} _ joyalModelCategory.{u}
    kanQuillenBousfieldLocalization.{u}

/-- The homotopy category of spaces embeds fully faithfully in that of `∞`-categories. -/
noncomputable def kanToJoyalHoCatFullyFaithful : kanToJoyalHoCat.{u}.FullyFaithful :=
  @LeftBousfieldLocalization.rightDerivedIdentityFullyFaithful SSet.{u} _ joyalModelCategory.{u}
    kanQuillenBousfieldLocalization.{u}

/-- The embedding sends a Kan complex to itself, regarded as an `∞`-category. -/
noncomputable def kanToJoyalHoCatIso (K : SSet.{u}) [hK : K.KanComplex] :
    toJoyalHoCat.obj K ≅ kanToJoyalHoCat.obj (toKanQuillenHoCat.obj K) :=
  @LeftBousfieldLocalization.rightDerivedIdentityIso SSet.{u} _ joyalModelCategory.{u}
    kanQuillenBousfieldLocalization.{u} K hK

/-- The essential image of the embedding consists of the Kan complexes. -/
theorem kanToJoyalHoCat_essImage_iff (X : JoyalHoCat.{u}) :
    kanToJoyalHoCat.essImage X ↔
      ∃ K : SSet.{u}, K.KanComplex ∧ Nonempty (toJoyalHoCat.obj K ≅ X) :=
  @LeftBousfieldLocalization.rightDerivedIdentity_essImage_iff SSet.{u} _ joyalModelCategory.{u}
    kanQuillenBousfieldLocalization.{u} X

/-- The reflection of `S` into spaces is `S ⟶ Sing |S|`: up to an isomorphism under `S`, this is
the unit of the derived adjunction. -/
theorem exists_joyalKanHoCat_unit_iso (S : SSet.{u}) :
    ∃ e : kanToJoyalHoCat.obj (joyalToKanHoCat.obj (toJoyalHoCat.obj S)) ≅
        toJoyalHoCat.obj (TopCat.toSSet.obj (toTop.obj S)),
      joyalKanHoCatAdjunction.unit.app (toJoyalHoCat.obj S) ≫ e.hom =
        toJoyalHoCat.map (sSetTopAdj.unit.app S) :=
  @LeftBousfieldLocalization.exists_derivedUnit_iso SSet.{u} _ joyalModelCategory.{u}
    kanQuillenBousfieldLocalization.{u} _ _ (sSetTopAdj.unit.app S)
    (simplicialGeometricWeakEquivalences_unit S) (singularSet_kanComplex (toTop.obj S))

/-- Precomposition with a weak homotopy equivalence is bijective on maps into a Kan complex in
the homotopy category of `∞`-categories: Kan complexes are local. -/
theorem bijective_toJoyalHoCat_precomp {X Y K : SSet.{u}} [hK : K.KanComplex]
    (f : X ⟶ Y) (hf : simplicialGeometricWeakEquivalences f) :
    Function.Bijective fun g : toJoyalHoCat.obj Y ⟶ toJoyalHoCat.obj K ↦
      toJoyalHoCat.map f ≫ g :=
  @LeftBousfieldLocalization.bijective_precomp_of_weakEquivalence SSet.{u} _
    joyalModelCategory.{u} kanQuillenBousfieldLocalization.{u} X Y K f hf hK

end HigherToposTheory
