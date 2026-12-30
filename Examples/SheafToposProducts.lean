module

import HigherToposTheory.Chapter7.SheafToposProducts
import HigherToposTheory.Chapter7.SheafToposRTopProduct

/-!
Moving (non-constant, non-discrete) instance of **HTT Theorem 7.3.3.9**
(`HigherToposTheory.Chapter7.SheafToposProducts` and
`HigherToposTheory.Chapter7.SheafToposRTopProduct`):

* `Sierpinski : Type 1` is the two-point Sierpiński space (`ULift.{1} Bool`) whose open sets are
  `∅`, `{ULift.up true}`, and `Set.univ`. It is small (`Small.{0} Sierpinski`), non-discrete
  (`¬ IsOpen {ULift.up false}`), and non-indiscrete (`⊥ < sierpinskiMidOpen < ⊤`).
* `sierpinskiSheaves` is the non-trivial coefficient ∞-topos `Shv(Sierpinski; 𝒮)` equipped with
  its global-sections geometric morphism `Γ : Shv(Sierpinski; 𝒮) ⟶ 𝒮`.
* `sierpinskiDoubleSheaves` is `Shv(Sierpinski; Shv(Sierpinski; 𝒮))`.

We verify every clause of Theorem 7.3.3.9 on this non-trivial moving pair:
1. `isInfinityTopos_sierpinskiDoubleSheaves`: `Shv(Sierpinski; Shv(Sierpinski))` is an ∞-topos.
2. `sheafToposProductComparison_sierpinski_id`: the comparison functor sends the identity geometric
   morphism of `Shv(Sierpinski; Shv(Sierpinski))` to `(Γ, π_*)`.
3. `categoricalEquivalences_sheafToposProductComparison_sierpinski` and
   `categoricalEquivalences_funGeometricMorphismsSheafProductComparison_sierpinski`:
   `Fun_*(𝒴, Shv(Sierpinski; 𝒳)) ⟶ Fun_*(𝒴, 𝒳) × Fun_*(𝒴, Shv(Sierpinski))` is a categorical
   equivalence for `𝒴 = Shv(Sierpinski; Shv(Sierpinski))`.
4. `hasSimplicialHomotopyInverse_sheafToposProductComparison_sierpinski`: the induced map on
   equivalence cores (`RTop` mapping spaces) is a simplicial homotopy equivalence.
5. `isProductDiagram_sierpinskiDoubleSheaves`, `sierpinskiDoubleSheaves_cone_point`, and
   `sierpinskiDoubleSheaves_cone_diagram_vertices`: the literal binary product cone in
   `ProperGeometricMorphisms.rTop.{0}` exhibits `Shv(Sierpinski; Shv(Sierpinski))` as the product
   of `Shv(Sierpinski)` and `Shv(Sierpinski)` in `RTop`.
-/

open CategoryTheory Opposite SSet TopologicalSpace
open HigherToposTheory HigherToposTheory.PresheafProductTopoi
open HigherToposTheory.SheafToposProducts
open HigherToposTheory.ProperGeometricMorphisms (rTop toposVertex)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse)
open scoped Simplicial

namespace HigherToposTheory.Examples.SheafToposProducts

noncomputable section

/-- The two-point Sierpiński space in `Type 1`. -/
def Sierpinski : Type 1 := ULift.{1} Bool

/-- The Sierpiński topology on `ULift.{1} Bool`: open sets are `∅`, `{ULift.up true}`, and
`Set.univ`. -/
instance : TopologicalSpace Sierpinski where
  IsOpen s := s = ∅ ∨ s = {ULift.up true} ∨ s = Set.univ
  isOpen_univ := Or.inr (Or.inr rfl)
  isOpen_inter s t hs ht := by
    rcases hs with rfl | rfl | rfl
    · exact Or.inl (Set.empty_inter t)
    · rcases ht with rfl | rfl | rfl
      · exact Or.inl (Set.inter_empty _)
      · exact Or.inr (Or.inl (Set.inter_self _))
      · exact Or.inr (Or.inl (Set.inter_univ _))
    · rwa [Set.univ_inter]
  isOpen_sUnion S hS := by
    by_cases hU : Set.univ ∈ S
    · exact Or.inr (Or.inr (Set.eq_univ_of_forall fun x ↦ Set.mem_sUnion.2 ⟨Set.univ, hU, trivial⟩))
    · by_cases hT : ({ULift.up true} : Set Sierpinski) ∈ S
      · refine Or.inr (Or.inl (Set.Subset.antisymm ?_ ?_))
        · intro x hx
          rcases Set.mem_sUnion.1 hx with ⟨t, htS, hxt⟩
          rcases hS t htS with rfl | rfl | rfl
          · exact False.elim hxt
          · exact hxt
          · exact False.elim (hU htS)
        · exact Set.subset_sUnion_of_mem hT
      · refine Or.inl (Set.eq_empty_iff_forall_notMem.2 fun x hx ↦ ?_)
        rcases Set.mem_sUnion.1 hx with ⟨t, htS, hxt⟩
        rcases hS t htS with rfl | rfl | rfl
        · exact hxt
        · exact hT htS
        · exact hU htS

instance : Small.{0} Sierpinski :=
  ⟨Bool, ⟨Equiv.ulift⟩⟩

/-- The proper nonempty open set `{ULift.up true}` of the Sierpiński space. -/
def sierpinskiMidOpen : Opens Sierpinski :=
  ⟨{ULift.up true}, Or.inr (Or.inl rfl)⟩

/-- `Sierpinski` is non-indiscrete: `⊥ < {true} < ⊤` in `Opens Sierpinski`. -/
theorem sierpinskiMidOpen_strict_between :
    (⊥ : Opens Sierpinski) < sierpinskiMidOpen ∧ sierpinskiMidOpen < (⊤ : Opens Sierpinski) := by
  constructor
  · refine lt_of_le_of_ne bot_le fun h ↦ ?_
    have hmem : (ULift.up true : Sierpinski) ∈ (⊥ : Opens Sierpinski) := by
      rw [h]; exact Set.mem_singleton _
    exact hmem
  · refine lt_of_le_of_ne le_top fun h ↦ ?_
    have hmem : (ULift.up false : Sierpinski) ∈ sierpinskiMidOpen := by
      rw [h]; trivial
    exact Bool.false_ne_true (congrArg ULift.down hmem)

/-- `Sierpinski` is non-discrete: the closed singleton `{ULift.up false}` is not open. -/
theorem not_isOpen_sierpinski_false :
    ¬ IsOpen ({ULift.up false} : Set Sierpinski) := by
  rintro (h | h | h)
  · exact Set.singleton_ne_empty (ULift.up false : Sierpinski) h
  · have hmem : (ULift.up false : Sierpinski) ∈ ({ULift.up true} : Set Sierpinski) := by
      rw [← h]; exact Set.mem_singleton _
    exact Bool.false_ne_true (congrArg ULift.down hmem)
  · have hmem : (ULift.up true : Sierpinski) ∈ ({ULift.up false} : Set Sierpinski) := by
      rw [h]; trivial
    exact Bool.false_ne_true (congrArg ULift.down hmem).symm

/-- The non-trivial moving coefficient ∞-topos `𝒳 = Shv(Sierpinski; 𝒮)`. -/
abbrev sierpinskiSheaves : SSet.{1} := sheavesOfSpace Sierpinski spaces.{0}

/-- The double-sheaf ∞-topos `Shv(Sierpinski; Shv(Sierpinski; 𝒮))`. -/
abbrev sierpinskiDoubleSheaves : SSet.{1} := sheavesOfSpace Sierpinski sierpinskiSheaves

/-- `Shv(Sierpinski; 𝒮)` is an ∞-topos. -/
theorem isInfinityTopos_sierpinskiSheaves : IsInfinityTopos.{0, 1} sierpinskiSheaves :=
  isInfinityTopos_sheavesOfSpace Sierpinski

/-- Global sections `Γ : Shv(Sierpinski; 𝒮) ⟶ 𝒮` is a geometric morphism. -/
theorem isGeometricPushforward_sierpinskiGlobalSections :
    IsGeometricPushforward (sheafEvaluation spaces.{0} (⊤ : Opens Sierpinski) :
      sierpinskiSheaves ⟶ spaces.{0}) :=
  isGeometricPushforward_sheafGlobalSections Sierpinski isInfinityTopos_spaces.{0}

/-- HTT Theorem 7.3.3.9 (clause 1): `Shv(Sierpinski; Shv(Sierpinski; 𝒮))` is an ∞-topos. -/
theorem isInfinityTopos_sierpinskiDoubleSheaves :
    IsInfinityTopos.{0, 1} sierpinskiDoubleSheaves :=
  isInfinityTopos_sheavesOfSpace_with_topos Sierpinski isInfinityTopos_sierpinskiSheaves

/-- The identity geometric morphism of `Shv(Sierpinski; Shv(Sierpinski; 𝒮))`. -/
def idDoubleSheavesVertex :
    (geometricMorphisms sierpinskiDoubleSheaves sierpinskiDoubleSheaves : SSet.{1}) _⦋0⦌ :=
  have := isInfinityTopos_sierpinskiDoubleSheaves.quasicategory_ambient
  geometricPushforwardVertex (𝟙 _) ⟨𝟙 _,
    isQuasicategoryLeftAdjoint_of_areHomotopic_id
      (by rw [Category.comp_id]; exact AreHomotopic.refl _)
      (by rw [Category.comp_id]; exact AreHomotopic.refl _),
    isLeftExact_of_isIso (𝟙 _)⟩

/-- The product comparison sends the identity of `Shv(Sierpinski; Shv(Sierpinski; 𝒮))` to
`(Γ, π_*)`. -/
theorem sheafToposProductComparison_sierpinski_id :
    geometricVertexFunctor ((sheafToposProductComparison Sierpinski
        isInfinityTopos_sierpinskiSheaves isGeometricPushforward_sierpinskiGlobalSections
        sierpinskiDoubleSheaves).app (op ⦋0⦌) idDoubleSheavesVertex).1 =
      sheafEvaluation sierpinskiSheaves (⊤ : Opens Sierpinski) ∧
    geometricVertexFunctor ((sheafToposProductComparison Sierpinski
        isInfinityTopos_sierpinskiSheaves isGeometricPushforward_sierpinskiGlobalSections
        sierpinskiDoubleSheaves).app (op ⦋0⦌) idDoubleSheavesVertex).2 =
      sheavesPostcomp Sierpinski
        (sheafEvaluation spaces.{0} (⊤ : Opens Sierpinski) : sierpinskiSheaves ⟶ spaces.{0})
        ⟨_, isGeometricPushforward_sierpinskiGlobalSections.choose_spec.1⟩ := by
  have hid : geometricVertexFunctor idDoubleSheavesVertex = 𝟙 _ :=
    (functorSimplicialSetVertexEquiv _ _).apply_symm_apply _
  obtain ⟨h₁, h₂⟩ := sheafToposProductComparison_vertex Sierpinski
    isInfinityTopos_sierpinskiSheaves isGeometricPushforward_sierpinskiGlobalSections
    idDoubleSheavesVertex
  rw [hid, Category.id_comp] at h₁ h₂
  exact ⟨h₁, h₂⟩

/-- HTT Theorem 7.3.3.9 (`Fun_*` categorical equivalence) on `Shv(Sierpinski; Shv(Sierpinski))`. -/
theorem categoricalEquivalences_sheafToposProductComparison_sierpinski :
    SSet.categoricalEquivalences (sheafToposProductComparison Sierpinski
      isInfinityTopos_sierpinskiSheaves isGeometricPushforward_sierpinskiGlobalSections
      sierpinskiDoubleSheaves) :=
  categoricalEquivalences_sheafToposProductComparison Sierpinski
    isInfinityTopos_sierpinskiSheaves isInfinityTopos_sierpinskiDoubleSheaves
    isGeometricPushforward_sierpinskiGlobalSections

/-- HTT Theorem 7.3.3.9 (`RTop` mapping-space homotopy equivalence) on
`Shv(Sierpinski; Shv(Sierpinski))`. -/
theorem hasSimplicialHomotopyInverse_sheafToposProductComparison_sierpinski :
    HasSimplicialHomotopyInverse (equivalenceCoreMap
      (sheafToposProductComparison Sierpinski
        isInfinityTopos_sierpinskiSheaves isGeometricPushforward_sierpinskiGlobalSections
        sierpinskiDoubleSheaves)) :=
  hasSimplicialHomotopyInverse_equivalenceCoreMap_sheafToposProductComparison Sierpinski
    isInfinityTopos_sierpinskiSheaves isInfinityTopos_sierpinskiDoubleSheaves
    isGeometricPushforward_sierpinskiGlobalSections

/-- HTT Theorem 7.3.3.9 (`funGeometricMorphisms` categorical equivalence) on
`Shv(Sierpinski; Shv(Sierpinski))`. -/
theorem categoricalEquivalences_funGeometricMorphismsSheafProductComparison_sierpinski :
    SSet.categoricalEquivalences (funGeometricMorphismsSheafProductComparison Sierpinski
      isInfinityTopos_sierpinskiSheaves isInfinityTopos_sierpinskiDoubleSheaves
      isGeometricPushforward_sierpinskiGlobalSections) :=
  categoricalEquivalences_funGeometricMorphismsSheafProductComparison Sierpinski
    isInfinityTopos_sierpinskiSheaves isInfinityTopos_sierpinskiDoubleSheaves
    isGeometricPushforward_sierpinskiGlobalSections

/-- HTT Theorem 7.3.3.9 (literal binary product diagram in `ProperGeometricMorphisms.rTop.{0}`)
exhibiting `Shv(Sierpinski; Shv(Sierpinski))` as `Shv(Sierpinski) × Shv(Sierpinski)` in `RTop`. -/
theorem isProductDiagram_sierpinskiDoubleSheaves :
    IsProductDiagram (sheafToposRTopProductCone Sierpinski
      isInfinityTopos_sierpinskiSheaves isGeometricPushforward_sierpinskiGlobalSections) :=
  isProductDiagram_sheafToposRTopProductCone Sierpinski
    isInfinityTopos_sierpinskiSheaves isGeometricPushforward_sierpinskiGlobalSections

/-- The cone point of the `RTop` product diagram is `Shv(Sierpinski; Shv(Sierpinski))`. -/
theorem sierpinskiDoubleSheaves_cone_point :
    SSet.yonedaEquiv
        (simplicialLeftConePoint.app (nerve RTopBinaryIndex.{0}) ≫
          sheafToposRTopProductCone Sierpinski
            isInfinityTopos_sierpinskiSheaves isGeometricPushforward_sierpinskiGlobalSections) =
      toposVertex isInfinityTopos_sierpinskiDoubleSheaves :=
  sheafToposRTopProductCone_point Sierpinski
    isInfinityTopos_sierpinskiSheaves isGeometricPushforward_sierpinskiGlobalSections

/-- Both base vertices of the `RTop` product diagram are `Shv(Sierpinski)`. -/
theorem sierpinskiDoubleSheaves_cone_diagram_vertices :
    (simplicialLeftConeDiagram.app (nerve RTopBinaryIndex.{0}) ≫
        sheafToposRTopProductCone Sierpinski
          isInfinityTopos_sierpinskiSheaves isGeometricPushforward_sierpinskiGlobalSections).app
        (op ⦋0⦌) (nerveEquiv.symm ⟨⟨false⟩⟩) =
        toposVertex isInfinityTopos_sierpinskiSheaves ∧
      (simplicialLeftConeDiagram.app (nerve RTopBinaryIndex.{0}) ≫
        sheafToposRTopProductCone Sierpinski
          isInfinityTopos_sierpinskiSheaves isGeometricPushforward_sierpinskiGlobalSections).app
        (op ⦋0⦌) (nerveEquiv.symm ⟨⟨true⟩⟩) =
        toposVertex isInfinityTopos_sierpinskiSheaves :=
  sheafToposRTopProductCone_diagram_vertices Sierpinski
    isInfinityTopos_sierpinskiSheaves isGeometricPushforward_sierpinskiGlobalSections

end

end HigherToposTheory.Examples.SheafToposProducts
