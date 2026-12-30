module

import HigherToposTheory.Chapter2.NerveCategoryOfElements
import HigherToposTheory.Chapter2.OneSidedFibrationsKanBase
import HigherToposTheory.Chapter5.OrdinarySiftedCategories
import HigherToposTheory.Chapter6.SpacesRelativeZeroTruncation

/-!
Examples for the fibrewise path components of a Kan fibration and the `0`-truncation over a base.
-/

open CategoryTheory HigherToposTheory SSet HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen

namespace SpacesRelativeZeroTruncationExamples

/-- The group `ℤ/2`, written multiplicatively. -/
abbrev Z2 : Type := Multiplicative (ZMod 2)

/-- The action of `ℤ/2` on itself by translation, as a functor on the one-object groupoid. -/
def translation : SingleObj Z2 ⥤ Type where
  obj _ := Z2
  map g := ↾(fun x : Z2 ↦ (show Z2 from g) * x)
  map_id _ := by ext x; exact one_mul x
  map_comp f g := by
    ext x
    change ((show Z2 from g) * (show Z2 from f)) * x = (show Z2 from g) * ((show Z2 from f) * x)
    exact mul_assoc _ _ x

instance : (nerve (SingleObj Z2)).KanComplex := kanComplex_nerve_of_isGroupoid _

/-- The base: the nerve of the one-object groupoid with automorphism group `ℤ/2`. -/
abbrev base : KanCat.{0} := KanCat.of (nerve (SingleObj Z2))

/-- The double cover of the base. -/
abbrev coverMap : nerve translation.Elements ⟶ nerve (SingleObj Z2) :=
  nerveMap (Functor.Elements.π translation)

instance : Fibration coverMap :=
  fibration_of_isLeftFibration_of_kanComplex _ (isLeftFibration_nerveMap_elementsπ translation)

instance : (nerve translation.Elements).KanComplex := isFibrant_of_fibration coverMap

/-- The total space of the double cover, as a Kan complex. -/
abbrev total : KanCat.{0} := KanCat.of (nerve translation.Elements)

/-- The double cover as a morphism of Kan complexes. -/
abbrev cover : total ⟶ base := ObjectProperty.homMk coverMap

instance : Fibration cover.hom := inferInstanceAs (Fibration coverMap)

/-- The point of the total space over the base point labelled by `a : ℤ/2`. -/
abbrev point (a : Z2) : (nerve translation.Elements) _⦋0⦌ :=
  nerveEquiv.symm (translation.elementsMk (SingleObj.star Z2) a)

/-- Points in the same fibre component have the same label: the vertical edges of the double
cover are identities. -/
theorem label_eq_of_sameFibreComponent {u v : (nerve translation.Elements) _⦋0⦌}
    (h : SameFibreComponent coverMap u v) : (nerveEquiv u).2 = (nerveEquiv v).2 := by
  induction h with
  | rel u v h =>
    obtain ⟨e, h₁, h₀, he⟩ := h
    obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective u
    obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective v
    obtain ⟨φ, hφ⟩ := nerve.edgeMk_surjective (Edge.mk e h₁ h₀)
    have hφ' : e = ComposableArrows.mk₁ φ := by rw [← nerve.edgeMk_edge φ, hφ]; rfl
    rw [hφ'] at he
    change _ = (nerve (SingleObj Z2)).σ 0 (nerveEquiv.symm (SingleObj.star Z2)) at he
    rw [nerve.σ_zero_nerveEquiv_symm] at he
    have h1 := congrArg (fun F : ComposableArrows (SingleObj Z2) 1 ↦ (show Z2 from F.map' 0 1)) he
    change φ.1 = (1 : Z2) at h1
    have h2 := φ.2
    change (show Z2 from φ.1) * (show Z2 from a.2) = (show Z2 from b.2) at h2
    rw [h1, one_mul] at h2
    exact h2
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- The two points over the base point lie in different fibre components. -/
theorem fibrewiseComponentsMap_point_ne :
    (fibrewiseComponentsMap coverMap).app _ (point 1) ≠
      (fibrewiseComponentsMap coverMap).app _ (point (Multiplicative.ofAdd 1)) := by
  rw [Ne, fibrewiseComponentsMap_app_zero_eq_iff]
  intro h
  have h' : (1 : Z2) = Multiplicative.ofAdd 1 := label_eq_of_sameFibreComponent h
  exact absurd h' (by decide)

/-- Both points lie over the base point. -/
theorem fibrewiseComponentsProj_point (a : Z2) :
    (fibrewiseComponentsProj coverMap).app _ ((fibrewiseComponentsMap coverMap).app _ (point a)) =
      nerveEquiv.symm (SingleObj.star Z2) :=
  rfl

/-- **Nontrivial monodromy.** The two points of the fibre of `π₀(Y/X) ⟶ X` over the base point lie
in the same path component of `π₀(Y/X)`, although they are distinct in the fibre. So the
`0`-truncation of the double cover over `X` is not a product family. (These two points are the only
vertices, so `π₀(Y/X)` is in fact connected; that last step is not formalised here.) -/
theorem π₀_mk_fibrewiseComponentsMap_point_eq :
    π₀.mk ((fibrewiseComponentsMap coverMap).app _ (point 1)) =
      π₀.mk ((fibrewiseComponentsMap coverMap).app _ (point (Multiplicative.ofAdd 1))) := by
  let φ : translation.elementsMk (SingleObj.star Z2) (1 : Z2) ⟶
      translation.elementsMk (SingleObj.star Z2) (Multiplicative.ofAdd 1 : Z2) :=
    ⟨(Multiplicative.ofAdd 1 : Z2), mul_one (Multiplicative.ofAdd (1 : ZMod 2))⟩
  exact π₀.sound ((nerve.edgeMk φ).map (fibrewiseComponentsMap coverMap))

/-- The `0`-truncation of the double cover in the slice `spaces_{/X}`. -/
theorem exists_isLocalizationMorphism_cover :
    ∃ m : Edge (overcategoryVertex (spacesEdgeOfHom cover))
        (overcategoryVertex (spacesEdgeOfHom (kanFibrewiseComponentsProj cover))),
      (m.map (simplicialOvercategoryProjection _)).edge =
          (spacesEdgeOfHom (kanFibrewiseComponentsMap cover)).edge ∧
        IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm m.edge) :=
  exists_isLocalizationMorphism_kanFibrewiseComponents cover

/-- The base point of `X = N(B(ℤ/2))`. -/
abbrev basePoint : (nerve (SingleObj Z2)) _⦋0⦌ := nerveEquiv.symm (SingleObj.star Z2)

/-- The fibre of `π₀(Y/X) ⟶ X` over the base point is the discrete simplicial set on the path
components of the fibre of the double cover over the base point. -/
theorem isPullback_fibre_cover :
    IsPullback (fibreComponentsInclusion coverMap basePoint)
      (SSet.stdSimplex.isTerminalObj₀.from _) (fibrewiseComponentsProj coverMap)
      (SSet.const basePoint) :=
  isPullback_fibreComponentsInclusion basePoint

/-- The fibre of the double cover over the base point has two distinct path components, given by
the two points over the base point. -/
theorem fibreVertex_point_ne :
    π₀.mk (fibreVertex (p := coverMap) (z := basePoint) (point 1) rfl) ≠
      π₀.mk (fibreVertex (p := coverMap) (z := basePoint) (point (Multiplicative.ofAdd 1))
        rfl) := by
  intro h
  apply fibrewiseComponentsMap_point_ne
  have := congrArg (fibreComponentsVertex coverMap basePoint) h
  rw [fibreComponentsVertex_mk, fibreComponentsVertex_mk] at this
  convert this using 2 <;> exact (fst_fibreVertex _ _).symm

end SpacesRelativeZeroTruncationExamples
