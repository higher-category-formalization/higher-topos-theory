module

import HigherToposTheory.Chapter1.SliceNerve
import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.OrdinaryNerveAdjunction
import HigherToposTheory.Chapter6.ConnectivityBaseChange
import HigherToposTheory.Chapter6.DiagonalConnectivity
import HigherToposTheory.Chapter6.EtalePushforwardSections
import all HigherToposTheory.Chapter4.StrongRetractionColimit
import Mathlib.Order.Heyting.Basic

/-!
# Sections in a Heyting algebra

Let `H` be a Heyting algebra, for example the open subsets of a topological space, and let `U` be an
element of `H`. The projection `N(H)_{/U} ⟶ N(H)` has the right adjoint `W ↦ (W ⊓ U ≤ U)`, and this
functor has a right adjoint. The object of sections of `V ≤ U` is the Heyting implication `U ⇨ V`,
because `W ≤ U ⇨ V` if and only if `W ⊓ U ≤ V`. So `V ≤ U` has a global section only if `V = U`,
although the object of sections is not the bottom element in general.
-/

open CategoryTheory HigherToposTheory Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open HigherToposTheory.SliceClassification (homEdge)
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples.EtalePushforwardSections

noncomputable section

variable {H : Type u} [HeytingAlgebra H]

/-- An element of `H`, as an object of the nerve. -/
abbrev pt (a : H) : (nerve H) _⦋0⦌ := nerveEquiv.symm a

/-- An inequality, as an arrow of the nerve. -/
abbrev arrow {a b : H} (h : a ≤ b) : Edge (pt a) (pt b) := nerve.edgeMk (homOfLE h)

private theorem le_of_edge {x y : (nerve H) _⦋0⦌} (e : Edge x y) :
    nerveEquiv x ≤ nerveEquiv y := leOfHom (nerve.homEquiv e)

private theorem nonempty_edge {x y : (nerve H) _⦋0⦌} (h : nerveEquiv x ≤ nerveEquiv y) :
    Nonempty (Edge x y) := by
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective y
  exact ⟨arrow (by simpa using h)⟩

private theorem hom_eq {x y : (nerve H) _⦋0⦌} (e f : Edge x y) : homMk e = homMk f :=
  congrArg homMk (nerve.homEquiv.injective (Subsingleton.elim _ _))

/-- The slice of the nerve over an element of `H`. -/
abbrev slice (U : H) : SSet.{u} :=
  simplicialOvercategory (SSet.const (pt U) : (Δ[0] : SSet.{u}) ⟶ _)

/-- The projection of the slice. -/
abbrev proj (U : H) : slice U ⟶ nerve H := simplicialOvercategoryProjection _

/-! ### The adjoint functors exist -/

/-- The functor `W ↦ (W ⊓ U ≤ U)`. -/
def meet (U : H) : H ⥤ Over U where
  obj W := Over.mk (homOfLE (inf_le_right : W ⊓ U ≤ U))
  map f := Over.homMk (homOfLE (inf_le_inf_right U (leOfHom f)))

/-- The functor `(V ≤ U) ↦ (U ⇨ V)`. -/
def implication (U : H) : Over U ⥤ H where
  obj A := U ⇨ A.left
  map f := homOfLE (himp_le_himp_left (leOfHom f.left))

/-- `A ≤ W ⊓ U` if and only if `A ≤ W`, for `A ≤ U`. -/
def forgetMeet (U : H) : Over.forget U ⊣ meet U :=
  Adjunction.mkOfHomEquiv
    { homEquiv A W :=
        { toFun f := Over.homMk (homOfLE (le_inf (leOfHom f) (leOfHom A.hom)))
          invFun f := homOfLE ((leOfHom f.left).trans inf_le_left)
          left_inv _ := Subsingleton.elim _ _
          right_inv _ := by ext; exact Subsingleton.elim _ _ }
      homEquiv_naturality_left_symm _ _ := Subsingleton.elim _ _
      homEquiv_naturality_right _ _ := by ext; exact Subsingleton.elim _ _ }

/-- `W ⊓ U ≤ V` if and only if `W ≤ U ⇨ V`. -/
def meetImplication (U : H) : meet U ⊣ implication U :=
  Adjunction.mkOfHomEquiv
    { homEquiv W A :=
        { toFun f := homOfLE (le_himp_iff.2 (leOfHom f.left))
          invFun f := Over.homMk (homOfLE (le_himp_iff.1 (leOfHom f)))
          left_inv _ := by ext; exact Subsingleton.elim _ _
          right_inv _ := Subsingleton.elim _ _ }
      homEquiv_naturality_left_symm _ _ := by ext; exact Subsingleton.elim _ _
      homEquiv_naturality_right _ _ := Subsingleton.elim _ _ }

/-- The slice of the nerve is the nerve of the slice. -/
theorem exists_sliceIso (U : H) :
    ∃ e : slice U ≅ nerve (Over U), e.hom ≫ nerveMap (Over.forget U) = proj U := by
  have h : nervePoint U = SSet.const (pt U) := SSet.yonedaEquiv_symm_zero _
  change ∃ e : simplicialOvercategory (SSet.const (pt U)) ≅ nerve (Over U),
    e.hom ≫ nerveMap (Over.forget U) = simplicialOvercategoryProjection (SSet.const (pt U))
  rw [← h]
  refine ⟨nerveOvercategoryIso H U, ?_⟩
  apply NatTrans.ext
  funext ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  exact nerveOvercategoryIso_projection_app U n x

/-- The projection of the slice over `U` has a right adjoint `g`, and `g` has a right adjoint. -/
theorem exists_adjoints (U : H) : ∃ (g : nerve H ⟶ slice U) (h : slice U ⟶ nerve H),
    IsQuasicategoryLeftAdjoint (proj U) g ∧ IsQuasicategoryLeftAdjoint g h := by
  have : (slice U).Quasicategory := quasicategory_simplicialOvercategory _
  obtain ⟨e, he⟩ := exists_sliceIso U
  have h₁ : IsQuasicategoryLeftAdjoint e.hom e.inv := isQuasicategoryLeftAdjoint_of_areHomotopic_id
    (e.hom_inv_id ▸ .refl _) (e.inv_hom_id ▸ .refl _)
  have h₂ : IsQuasicategoryLeftAdjoint e.inv e.hom := isQuasicategoryLeftAdjoint_of_areHomotopic_id
    (e.inv_hom_id ▸ .refl _) (e.hom_inv_id ▸ .refl _)
  refine ⟨nerveMap (meet U) ≫ e.inv, e.hom ≫ nerveMap (implication U), ?_,
    isQuasicategoryLeftAdjoint_comp _ _ _ _ (isQuasicategoryLeftAdjoint_nerveMap
      (meetImplication U)) h₂⟩
  rw [← he]
  exact isQuasicategoryLeftAdjoint_comp _ _ _ _ h₁
    (isQuasicategoryLeftAdjoint_nerveMap (forgetMeet U))

/-! ### The object of sections -/

variable {U V : H} {g : nerve H ⟶ slice U} {h : slice U ⟶ nerve H}

/-- The source of `g W` is the product `W ⊓ U`. -/
theorem proj_app_eq_inf (hg : IsQuasicategoryLeftAdjoint (proj U) g) (W : H) :
    nerveEquiv ((proj U).app (op ⦋0⦌) (g.app (op ⦋0⦌) (pt W))) = W ⊓ U := by
  have : (slice U).Quasicategory := quasicategory_simplicialOvercategory _
  obtain ⟨ε, hε⟩ := hg.exists_isUniversalArrowTo
  apply le_antisymm
  · exact le_inf (by simpa using le_of_edge (homEdge ε (pt W)))
      (by simpa using le_of_edge (overVertexEdgeStruct (pt U) (g.app (op ⦋0⦌) (pt W))))
  · let x : (slice U) _⦋0⦌ := overcategoryVertex (arrow (inf_le_right : W ⊓ U ≤ U))
    have hx : (proj U).app (op ⦋0⦌) x = pt (W ⊓ U) :=
      simplicialOvercategoryProjection_overcategoryVertex _
    obtain ⟨t⟩ : Nonempty (Edge ((proj U).app (op ⦋0⦌) x) (pt W)) :=
      nonempty_edge (by rw [hx]; simp)
    obtain ⟨a, -⟩ := (hε (pt W)).exists_edge t
    have := le_of_edge (a.map (proj U))
    rwa [hx, Equiv.apply_symm_apply] at this

/-- Maps `W ⊓ U ⟶ V` over `U` are inequalities `W ⊓ U ≤ V`. -/
theorem nonempty_edge_slice_iff (hg : IsQuasicategoryLeftAdjoint (proj U) g) (hV : V ≤ U) (W : H) :
    Nonempty (Edge (g.app (op ⦋0⦌) (pt W)) (overcategoryVertex (arrow hV))) ↔ W ⊓ U ≤ V := by
  rw [← proj_app_eq_inf hg W]
  constructor
  · rintro ⟨e⟩
    have := le_of_edge (e.map (proj U))
    rwa [simplicialOvercategoryProjection_overcategoryVertex, Equiv.apply_symm_apply] at this
  · intro hW
    obtain ⟨a⟩ := nonempty_edge (y := pt V) (by simpa using hW)
    obtain ⟨c, hc⟩ := exists_edge_of_homotopyCategory_hom (homMk a ≫ homMk (arrow hV))
    obtain ⟨e, -⟩ := exists_edge_overcategoryVertex (h := a) (g := arrow hV)
      (f := overVertexEdgeStruct (pt U) (g.app (op ⦋0⦌) (pt W))) (hc.symm.trans (hom_eq _ _))
    exact ⟨e.ofEq (overcategoryVertex_overVertexEdgeStruct _ _) rfl⟩

/-- **The object of sections of `V ≤ U` is `U ⇨ V`.** -/
theorem sections_eq_himp (hg : IsQuasicategoryLeftAdjoint (proj U) g)
    (hgh : IsQuasicategoryLeftAdjoint g h) (hV : V ≤ U) :
    nerveEquiv (h.app (op ⦋0⦌) (overcategoryVertex (arrow hV))) = U ⇨ V := by
  have : (slice U).Quasicategory := quasicategory_simplicialOvercategory _
  obtain ⟨ε, hε⟩ := exists_universal_sections_of_adjoints hg hgh
  obtain ⟨hs, -⟩ := hε (arrow hV)
  have key (W : H) : W ≤ nerveEquiv (h.app (op ⦋0⦌) (overcategoryVertex (arrow hV))) ↔
      W ≤ U ⇨ V := by
    rw [le_himp_iff, ← nonempty_edge_slice_iff hg hV W]
    constructor
    · intro hW
      obtain ⟨a⟩ := nonempty_edge (x := pt W) (by simpa using hW)
      exact ⟨(exists_edge_of_homotopyCategory_hom
        (homMk (a.map g) ≫ homMk (homEdge ε (overcategoryVertex (arrow hV))))).choose⟩
    · rintro ⟨t⟩
      obtain ⟨a, -⟩ := hs.exists_edge t
      simpa using le_of_edge a
  exact le_antisymm ((key _).1 le_rfl) ((key _).2 le_rfl)

/-- `V ≤ U` has a global section if and only if `V = U`. -/
theorem nonempty_globalSection_iff (hg : IsQuasicategoryLeftAdjoint (proj U) g)
    (hgh : IsQuasicategoryLeftAdjoint g h) (hV : V ≤ U) :
    Nonempty (Edge (pt ⊤) (h.app (op ⦋0⦌) (overcategoryVertex (arrow hV)))) ↔ V = U := by
  constructor
  · rintro ⟨e⟩
    have := le_of_edge e
    rw [sections_eq_himp hg hgh, Equiv.apply_symm_apply, le_himp_iff, top_inf_eq] at this
    exact le_antisymm hV this
  · rintro rfl
    exact nonempty_edge (by rw [sections_eq_himp hg hgh]; simp)

/-- The object of sections of `⊥ ≤ U` is the pseudocomplement of `U`, although `⊥ ≤ U` has no global
section for `U ≠ ⊥`. -/
theorem sections_bot (hg : IsQuasicategoryLeftAdjoint (proj U) g)
    (hgh : IsQuasicategoryLeftAdjoint g h) :
    nerveEquiv (h.app (op ⦋0⦌) (overcategoryVertex (arrow (bot_le : ⊥ ≤ U)))) = Uᶜ :=
  (sections_eq_himp hg hgh _).trans (himp_bot U)

/-- Both adjoint functors exist, and the object of sections of `⊥ ≤ U` is `Uᶜ`. For example, in the
subsets of `Bool` the object of sections of `∅ ⊆ {true}` is `{false}`. -/
theorem exists_adjoints_sections_bot (U : H) :
    ∃ (g : nerve H ⟶ slice U) (h : slice U ⟶ nerve H),
      IsQuasicategoryLeftAdjoint (proj U) g ∧ IsQuasicategoryLeftAdjoint g h ∧
        nerveEquiv (h.app (op ⦋0⦌) (overcategoryVertex (arrow (bot_le : ⊥ ≤ U)))) = Uᶜ := by
  obtain ⟨g, h, hg, hgh⟩ := exists_adjoints U
  exact ⟨g, h, hg, hgh, sections_bot hg hgh⟩

end

end HigherToposTheory.Examples.EtalePushforwardSections
