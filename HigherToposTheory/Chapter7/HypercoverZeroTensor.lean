module

public import HigherToposTheory.Chapter6.LocalModelStructure.FibrantLocality
public import HigherToposTheory.Chapter7.RelativeNerveMappingSections
import all HigherToposTheory.Chapter6.LocalModelStructure.SimplicialEnrichment
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# The original coefficient and zero-tensor coordinates

For the unpointed comparison of
[Dugger–Hollander–Isaksen, Theorem 8.6(b)](https://doi.org/10.1017/S0305004103007175),
use the actual constant simplicial presheaf and factor its terminal map using the supplied local
model factorization. The coordinate on degree-zero classes uses the Book's tensor with `Δ[0]`
and its cotensor adjunction. This is the coefficient and degree-zero tensor in the comparison
underlying [HTT Example 7.1.6.9(2)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=733).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open HomotopicalAlgebra MorphismProperty
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HypercoverZeroTensor

open LocalModelStructure

universe u

noncomputable section

variable {C : Type u} [SmallCategory C]

/-- The original constant simplicial presheaf on the site. -/
abbrev originalCoefficient (K : SSet.{u}) : Cᵒᵖ ⥤ SSet.{u} :=
  (Functor.const Cᵒᵖ).obj K

section Replacement

variable (M : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
  (dM : letI := M; FunctorialFactorizationData (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u}))
    (fibrations (Cᵒᵖ ⥤ SSet.{u})))

/-- The intermediate object of the supplied factorization of the coefficient's terminal map. -/
def coefficientReplacement (F : Cᵒᵖ ⥤ SSet.{u}) : Cᵒᵖ ⥤ SSet.{u} :=
  letI := M
  dM.Z.obj (Arrow.mk (terminal.from F))

/-- The coefficient map into the chosen replacement. -/
def coefficientUnit (F : Cᵒᵖ ⥤ SSet.{u}) : F ⟶ coefficientReplacement M dM F :=
  letI := M
  dM.i.app (Arrow.mk (terminal.from F))

theorem coefficientReplacement_fibrant (F : Cᵒᵖ ⥤ SSet.{u}) :
    let := M; IsFibrant (coefficientReplacement M dM F) := by
  let := M
  let a := Arrow.mk (terminal.from F)
  have h : terminal.from (coefficientReplacement M dM F) = dM.p.app a :=
    terminal.hom_ext _ _
  rw [isFibrant_iff, fibration_iff, h]
  exact dM.hp a

theorem coefficientUnit_isLocalEquivalence {J : GrothendieckTopology C}
    (hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J)
    (F : Cᵒᵖ ⥤ SSet.{u}) : IsLocalEquivalence J (coefficientUnit M dM F) := by
  let := M
  change localEquivalences J (coefficientUnit M dM F)
  rw [← hMw]
  exact (dM.hi (Arrow.mk (terminal.from F))).2

/-- The chosen replacement of the original constant coefficient. -/
def originalReplacement (K : SSet.{u}) : Cᵒᵖ ⥤ SSet.{u} :=
  coefficientReplacement M dM (originalCoefficient K)

/-- The original map into the chosen local fibrant replacement. -/
def originalUnit (K : SSet.{u}) : originalCoefficient K ⟶ originalReplacement M dM K :=
  coefficientUnit M dM (originalCoefficient K)

theorem originalReplacement_fibrant (K : SSet.{u}) :
    let := M; IsFibrant (originalReplacement M dM K) :=
  coefficientReplacement_fibrant M dM (originalCoefficient K)

theorem originalUnit_isLocalEquivalence {J : GrothendieckTopology C}
    (hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J) (K : SSet.{u}) :
    IsLocalEquivalence J (originalUnit M dM K) :=
  coefficientUnit_isLocalEquivalence M dM hMw (originalCoefficient K)

end Replacement

section Coordinates

attribute [local instance] diagramSimplicialEnrichment

set_option backward.isDefEq.respectTransparency false

private def tensorZeroIsoApp (P : Cᵒᵖ ⥤ SSet.{u}) :
    presheafTensor P (Δ[0] : SSet.{u}) ≅ P :=
  NatIso.ofComponents (fun T =>
    { hom := fst (P.obj T) Δ[0]
      inv := CartesianMonoidalCategory.lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _)
      hom_inv_id := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      inv_hom_id := lift_fst _ _ }) (fun f => (presheafTensorFst P Δ[0]).naturality f)

private def tensorZeroIso : (diagramTensorBifunctor Cᵒᵖ).flip.obj (Δ[0] : SSet.{u}) ≅ 𝟭 _ :=
  NatIso.ofComponents tensorZeroIsoApp fun f => by
    apply NatTrans.ext
    funext T
    exact whiskerRight_fst (f.app T) Δ[0]

private abbrev zeroTensorAdjunction :=
  (diagramSimplicialTensorCotensor Cᵒᵖ).tensorCotensor.adj (Δ[0] : SSet.{u})

/-- The actual cotensor by `Δ[0]`. -/
abbrev zeroCotensor (F : Cᵒᵖ ⥤ SSet.{u}) : Cᵒᵖ ⥤ SSet.{u} :=
  ((diagramCotensorBifunctor Cᵒᵖ).obj (op (Δ[0] : SSet.{u}))).obj F

/-- The original tensor–cotensor adjunction in degree zero. -/
def zeroTensorTranspose (P F : Cᵒᵖ ⥤ SSet.{u}) :
    (presheafTensor P Δ[0] ⟶ F) ≃ (P ⟶ zeroCotensor F) :=
  (zeroTensorAdjunction (C := C)).homEquiv P F

/-- The actual zero cotensor is isomorphic to the original coefficient, naturally in it. -/
def zeroCotensorIso : 𝟭 (Cᵒᵖ ⥤ SSet.{u}) ≅
    (diagramCotensorBifunctor Cᵒᵖ).obj (op (Δ[0] : SSet.{u})) :=
  Adjunction.id.rightAdjointUniq ((zeroTensorAdjunction (C := C)).ofNatIsoLeft tensorZeroIso)

/-- Transposing the map given by the original projection computes the zero coordinate. -/
theorem transpose_zeroTensorFst {P F : Cᵒᵖ ⥤ SSet.{u}} (f : P ⟶ F) :
    zeroTensorTranspose P F (presheafTensorFst P Δ[0] ≫ f) =
      f ≫ zeroCotensorIso.hom.app F := by
  let A := zeroTensorAdjunction (C := C)
  let B := A.ofNatIsoLeft tensorZeroIso
  have h := Adjunction.homEquiv_symm_rightAdjointUniq_hom_app Adjunction.id B F
  change (B.homEquiv F F).symm (zeroCotensorIso.hom.app F) = 𝟙 _ at h
  have h' : B.homEquiv F F (𝟙 _) = zeroCotensorIso.hom.app F :=
    (B.homEquiv F F).symm.injective (by rw [Equiv.symm_apply_apply, h])
  rw [← h', ← B.homEquiv_naturality_left]
  change _ = B.homEquiv P F (f ≫ 𝟙 F)
  rw [Category.comp_id, Adjunction.homEquiv_ofNatIsoLeft_apply]
  rfl

/-- A map from the literal zero tensor gives a class via the actual tensor–cotensor adjunction. -/
def zeroTensorClass {P F : Cᵒᵖ ⥤ SSet.{u}} (f : presheafTensor P Δ[0] ⟶ F) :
    π₀ (simplicialPresheafMappingSpace P (zeroCotensor F)) :=
  π₀.mk (simplicialPresheafMappingVertexEquiv _ _ (zeroTensorTranspose P F f))

/-- The ordinary mapping components and the original zero-tensor classes have the same
coordinates. -/
def zeroCotensorClassesEquiv (P F : Cᵒᵖ ⥤ SSet.{u}) :
    π₀ (simplicialPresheafMappingSpace P F) ≃
      π₀ (simplicialPresheafMappingSpace P (zeroCotensor F)) := by
  let i := zeroCotensorIso.app F
  let m := simplicialPresheafMappingPostcomp P i.hom
  have : IsIso m := by
    refine ⟨⟨simplicialPresheafMappingPostcomp P i.inv, ?_, ?_⟩⟩
    · ext n a
      change (a ≫ i.hom) ≫ i.inv = a
      simp
    · ext n a
      change (a ≫ i.inv) ≫ i.hom = a
      simp
  exact Equiv.ofBijective (mapπ₀ m) ((isIso_iff_bijective (π₀Functor.map m)).1 inferInstance)

theorem zeroCotensorClassesEquiv_mk {P F : Cᵒᵖ ⥤ SSet.{u}} (f : P ⟶ F) :
    zeroCotensorClassesEquiv P F (π₀.mk (simplicialPresheafMappingVertexEquiv P F f)) =
      zeroTensorClass (presheafTensorFst P Δ[0] ≫ f) := by
  change mapπ₀ (simplicialPresheafMappingPostcomp P (zeroCotensorIso.hom.app F))
    (π₀.mk (simplicialPresheafMappingVertexEquiv P F f)) = _
  rw [mapπ₀_mk, simplicialPresheafMappingVertexEquiv_apply]
  change π₀.mk (X := simplicialPresheafMappingSpace P (zeroCotensor F))
    ((presheafTensorFst P Δ[0] ≫ f) ≫ zeroCotensorIso.hom.app F) = _
  rw [zeroTensorClass, transpose_zeroTensorFst, simplicialPresheafMappingVertexEquiv_apply,
    Category.assoc]

end Coordinates

end

end HigherToposTheory.HypercoverZeroTensor
